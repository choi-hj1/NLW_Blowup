module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Small motion on the outer ray

The ray symbol bounds the angular speed. In the expanded radial equation,
Young's inequality absorbs the mixed angular term into the positive radial gap.
The phase and control errors are retained in the pointwise estimates.
-/

public section

namespace NLW

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Replacing the actual control by the frozen control in the radial equation
changes the radial derivative by the stated multiple of their difference.
Both equations use the same angular velocity in `angularPairing`. -/
theorem ray_small_motion_radial_control_error
    {α R κDot κDotStar v vStar b n Ga angularPairing : ℝ}
    (hα : 0 < α) (hR : 0 < R)
    (hactual : -α * R * κDot + 2 * α * v * Ga - 2 * α * angularPairing =
      (2 - b) * n - v * b)
    (hfrozen : -α * R * κDotStar + 2 * α * vStar * Ga - 2 * α * angularPairing =
      (2 - b) * n - vStar * b) :
    κDot - κDotStar = (v - vStar) * (b + 2 * α * Ga) / (α * R) := by
  apply (eq_div_iff (mul_pos hα hR).ne').2
  linarith only [hactual, hfrozen]

/-- The angular ray-motion estimate in (7.30). The bound on the symbol coefficient is written as `2
* C * R ≤ A ^ 2`. The last term quantifies the replacement of the actual control by `√(1 + 2 * α)`.
-/
theorem ray_small_motion_angular {η U yDot : E} {α R k C n v A : ℝ}
    (hα : 0 < α) (hαUpper : α ≤ 1) (hR : 0 < R) (hk : 0 < k) (hC : 0 < C)
    (hn : |n| ≤ 1) (hA : 0 ≤ A) (hCR : 2 * C * R ≤ A ^ 2)
    (hsymbol : C * ‖η‖ ^ 2 = k ^ 2 * (1 - n ^ 2))
    (hmotion : yDot = (C / (√α * k)) • η - (n + v) • U) :
    ‖yDot‖ ≤ A * √((1 - n) / α / R) + 3 * ‖U‖ +
      |v - √(1 + 2 * α)| * ‖U‖ := by
  have hsqrtα := Real.sqrt_pos.2 hα
  have hgap : 0 ≤ 1 - n := sub_nonneg.2 (le_of_abs_le hn)
  have hx : 0 ≤ (1 - n) / α / R := div_nonneg (div_nonneg hgap hα.le) hR.le
  have hlead : ‖(C / (√α * k)) • η‖ ≤ A * √((1 - n) / α / R) := by
    apply le_of_sq_le_sq _ (mul_nonneg hA (Real.sqrt_nonneg _))
    calc
      ‖(C / (√α * k)) • η‖ ^ 2 = C * (1 - n ^ 2) / α := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
          0 ≤ C / (√α * k)), mul_pow, div_pow, mul_pow, Real.sq_sqrt hα.le]
        calc
          C ^ 2 / (α * k ^ 2) * ‖η‖ ^ 2 =
              C * (C * ‖η‖ ^ 2) / (α * k ^ 2) := by ring
          _ = _ := by
            rw [hsymbol]
            field_simp [hα.ne', hk.ne']
      _ ≤ 2 * C * (1 - n) / α := by
        apply div_le_div_of_nonneg_right _ hα.le
        calc
          C * (1 - n ^ 2) ≤ C * (2 * (1 - n)) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (1 - n)]) hC.le
          _ = _ := by ring
      _ = (2 * C * R) * ((1 - n) / α / R) := by
        field_simp [hα.ne', hR.ne']
      _ ≤ A ^ 2 * ((1 - n) / α / R) := mul_le_mul_of_nonneg_right hCR hx
      _ = _ := by rw [mul_pow, Real.sq_sqrt hx]
  have hvStar : √(1 + 2 * α) ≤ 2 := by
    calc
      √(1 + 2 * α) ≤ √(2 ^ 2 : ℝ) :=
        Real.sqrt_le_sqrt (by linarith only [hαUpper])
      _ = 2 := by rw [Real.sqrt_sq (by norm_num)]
  have hcontrol : |n + v| ≤ 3 + |v - √(1 + 2 * α)| := by
    calc
      |n + v| = |(n + √(1 + 2 * α)) + (v - √(1 + 2 * α))| := by ring_nf
      _ ≤ |n + √(1 + 2 * α)| + |v - √(1 + 2 * α)| := abs_add_le _ _
      _ ≤ 3 + |v - √(1 + 2 * α)| := by
        have h := abs_add_le n (√(1 + 2 * α))
        rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h
        linarith only [h, hvStar, hn]
  have hU : ‖(n + v) • U‖ ≤ (3 + |v - √(1 + 2 * α)|) * ‖U‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hcontrol (norm_nonneg _)
  rw [hmotion]
  calc
    ‖(C / (√α * k)) • η - (n + v) • U‖ ≤
        ‖(C / (√α * k)) • η‖ + ‖(n + v) • U‖ := norm_sub_le _ _
    _ ≤ A * √((1 - n) / α / R) + (3 + |v - √(1 + 2 * α)|) * ‖U‖ :=
      add_le_add hlead hU
    _ = _ := by ring

/-- Absorb the angular coupling in the expanded radial equation. Here `J / R`
is the radial gap, `G` is the angular gradient, and `D` and `angularTime`
are the phase and time contributions to the speed bound. -/
theorem ray_small_motion_radial {G yDot : E}
    {J R P b κDot A D angularTime phaseError timeError : ℝ}
    (hJ : 0 ≤ J) (hR : 0 < R) (hbLower : 1 / 2 ≤ 2 - b) (hbUpper : 2 - b ≤ 3 / 2)
    (hy : ‖yDot‖ ≤ A * √(J / R) + D + angularTime)
    (hκ : κDot = (2 - b) * (J / R) - P - ‖G‖ ^ 2 / R ^ 2 -
      2 * ⟪G, yDot⟫_ℝ / R + phaseError + timeError) :
    let error := (4 * A ^ 2 + 2) * (‖G‖ / R) ^ 2 + D ^ 2 + |phaseError| +
      (2 * (‖G‖ / R) * angularTime + |timeError|)
    (J / R) / 4 - P - error ≤ κDot ∧
      |κDot| ≤ (7 / 4) * (J / R) + |P| + error := by
  dsimp only
  have hx : 0 ≤ J / R := div_nonneg hJ hR.le
  have hg : 0 ≤ ‖G‖ / R := div_nonneg (norm_nonneg _) hR.le
  have hmixed : |2 * ⟪G, yDot⟫_ℝ / R| ≤
      (J / R) / 4 + (4 * A ^ 2 + 1) * (‖G‖ / R) ^ 2 + D ^ 2 +
        2 * (‖G‖ / R) * angularTime := by
    calc
      |2 * ⟪G, yDot⟫_ℝ / R| = 2 * (|⟪G, yDot⟫_ℝ| / R) := by
        rw [abs_div, abs_mul, abs_of_pos hR, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        ring
      _ ≤ 2 * ((‖G‖ * ‖yDot‖) / R) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hR.le) (by norm_num)
      _ = 2 * (‖G‖ / R) * ‖yDot‖ := by ring
      _ ≤ 2 * (‖G‖ / R) * (A * √(J / R) + D + angularTime) :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) hg)
      _ ≤ _ := by
        have hYoung := sq_nonneg (√(J / R) / 2 - 2 * A * (‖G‖ / R))
        have hDrift := sq_nonneg (‖G‖ / R - D)
        nlinarith only [hYoung, hDrift, Real.sq_sqrt hx]
  have hlower := mul_le_mul_of_nonneg_right hbLower hx
  have hupper := mul_le_mul_of_nonneg_right hbUpper hx
  rw [← div_pow] at hκ
  constructor
  · linarith only [hκ, hlower, (abs_le.mp hmixed).2,
      neg_abs_le phaseError, neg_abs_le timeError]
  · apply abs_le.mpr
    have hGsq := sq_nonneg (‖G‖ / R)
    have hP := abs_le.mp (le_refl |P|)
    have hm := abs_le.mp hmixed
    constructor
    · linarith only [hκ, hlower, hx, hP.2, hm.2, neg_abs_le phaseError, neg_abs_le timeError]
    · linarith only [hκ, hupper, hGsq, hP.1, hm.1, le_abs_self phaseError, le_abs_self timeError]

/-- If the positive part of `P` is at most `ε`, the radial lower bound
controls the full nonnegative integrand `J / R + |P|` pointwise. -/
theorem ray_small_motion_gap_abs_le {J R P ε κDot error : ℝ}
    (hε : 0 ≤ ε) (hP : P ≤ ε)
    (hκ : (J / R) / 4 - P - error ≤ κDot) :
    J / R + |P| ≤ 4 * (κDot + 2 * ε + error) := by
  have hPabs : |P| ≤ 2 * ε - P := by
    apply abs_le.mpr
    constructor <;> linarith only [hε, hP]
  linarith only [hPabs, abs_nonneg P, hκ]

/-- The pointwise small-motion estimates for a ray in the outer range, from
the angular ray equation and the expanded equation for the radial derivative.
The control contribution to the angular bound is explicit and the signed
radial time residual is kept separate from the phase residual. -/
theorem ray_small_motion {κ : ℝ → ℝ} {s α R k C n v b A ε phaseError timeError : ℝ}
    {η U G yDot : E}
    (hα : 0 < α) (hαUpper : α ≤ 1) (hR : 0 < R) (hk : 0 < k) (hC : 0 < C)
    (hn : |n| ≤ 1) (hA : 0 ≤ A) (hCR : 2 * C * R ≤ A ^ 2)
    (hbLower : 1 / 2 ≤ 2 - b) (hbUpper : 2 - b ≤ 3 / 2)
    (hε : 0 ≤ ε) (hP : κ s - 1 / R ≤ ε)
    (hsymbol : C * ‖η‖ ^ 2 = k ^ 2 * (1 - n ^ 2))
    (hy : yDot = (C / (√α * k)) • η - (n + v) • U)
    (hκ : deriv κ s = (2 - b) * ((1 - n) / α / R) - (κ s - 1 / R) -
      ‖G‖ ^ 2 / R ^ 2 - 2 * ⟪G, yDot⟫_ℝ / R + phaseError + timeError) :
    let J := (1 - n) / α
    let P := κ s - 1 / R
    let angularTime := |v - √(1 + 2 * α)| * ‖U‖
    let error := (4 * A ^ 2 + 2) * (‖G‖ / R) ^ 2 + (3 * ‖U‖) ^ 2 + |phaseError| +
      (2 * (‖G‖ / R) * angularTime + |timeError|)
    ‖yDot‖ ≤ A * √(J / R) + 3 * ‖U‖ + angularTime ∧
      (J / R) / 4 - P - error ≤ deriv κ s ∧
      |deriv κ s| ≤ (7 / 4) * (J / R) + |P| + error ∧
      J / R + |P| ≤ 4 * (deriv κ s + 2 * ε + error) := by
  have hJ : 0 ≤ (1 - n) / α :=
    div_nonneg (sub_nonneg.2 (le_of_abs_le hn)) hα.le
  have hangular := ray_small_motion_angular hα hαUpper hR hk hC hn hA hCR hsymbol hy
  obtain ⟨hlower, hupper⟩ := ray_small_motion_radial hJ hR hbLower hbUpper hangular hκ
  exact ⟨hangular, hlower, hupper, ray_small_motion_gap_abs_le hε hP hlower⟩

end NLW
