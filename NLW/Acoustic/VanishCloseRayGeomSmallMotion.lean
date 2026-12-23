module

public import NLW.Acoustic.VanishCloseRayGeomRateBound
public import NLW.Acoustic.VanishCloseRayGeomClockJet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The motion near a null direction

(7.30). The control is `s w` with `s = ± 1` and `w = √(1 + 2 α)`. With `X = (1 - s n) / (α R)` and
`P₀ = κ - 1 / R` (`Y` and `Υ` in the paper), (7.31) gives `s κ' = (2 - b) X - P₀ + o(1) (1 + √X)`
and `|y'| ≤ C √X + o(1)`. Here the bounds `X / 4 - P₀ - o(1) ≤ s κ'`, `|κ'| ≤ 9 X / 4 + |P₀| + o(1)`
and the bound of `|y'|` are proved, under the hypotheses of `small_motion`. The two terms in `G_a`
cancel by (7.17). For another control the bounds of `κ'` lose `raySmallMotionLip` times the
difference.

* `oscillator_speed_bounds`: `w = 1 + α + O(α²)`.
* `small_motion_algebra`: the cancellation.
* `RayGeomChartAt.small_motion`: (7.30).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace NLW

local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- The copy speed `√(1 + 2 α)` to the second order. -/
theorem oscillator_speed_bounds {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    1 ≤ √(1 + 2 * α) ∧ √(1 + 2 * α) ≤ 1 + α ∧ 1 + α - α ^ 2 / 2 ≤ √(1 + 2 * α) := by
  refine ⟨Real.one_le_sqrt.mpr (by linarith only [hα]), Real.sqrt_le_iff.mpr
    ⟨by linarith only [hα], by linarith only [sq_nonneg α]⟩, Real.le_sqrt_of_sq_le ?_⟩
  have h₁ : α ^ 4 ≤ α ^ 3 := pow_le_pow_of_le_one hα hα₁ (by norm_num)
  have h₂ : 0 ≤ α ^ 3 := by positivity
  linarith only [h₁, h₂]

/-- The cancellation of `G_a` in (7.30): with `b = 1 - α (g + κ R / 2) + e` and the copy speed `w`,
`((1 + w) b - 2) / α + 2 w g = 1 - κ R` up to small terms. -/
theorem small_motion_algebra {α P w b g κ R e₀ : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hP : 1 ≤ P)
    (hw : 1 ≤ w) (hw₁ : w ≤ 1 + α) (hw₂ : 1 + α - α ^ 2 / 2 ≤ w) (hg : |g| ≤ P)
    (hκ : |κ * R| ≤ P ^ 2) (hb : |b - 1 + α * (g + κ * R / 2)| ≤ α * e₀) :
    |((1 + w) * b - 2) / α + 2 * w * g - (1 - κ * R)| ≤ 3 * e₀ + 3 * α * P ^ 2 := by
  let e := b - 1 + α * (g + κ * R / 2)
  have hid : ((1 + w) * b - 2) / α + 2 * w * g - (1 - κ * R) =
      ((w - 1) / α - 1) + (w - 1) * g - (w - 1) * (κ * R) / 2 + (1 + w) * (e / α) := by
    have hbe : b = 1 - α * (g + κ * R / 2) + e := by
      change b = 1 - α * (g + κ * R / 2) + (b - 1 + α * (g + κ * R / 2))
      ring
    rw [hbe]
    field_simp
    ring
  have hw₃ : |w - 1| ≤ α := abs_le.mpr ⟨by linarith only [hw, hα], by linarith only [hw₁]⟩
  have h₁ : |(w - 1) / α - 1| ≤ α := by
    have e₁ : (w - 1) / α - 1 = (w - 1 - α) / α := by field_simp
    rw [e₁, abs_div, abs_of_pos hα, div_le_iff₀ hα]
    exact abs_le.mpr ⟨by linarith only [hw₂, sq_nonneg α], by linarith only [hw₁, mul_pos hα hα]⟩
  have h₂ : |(w - 1) * g| ≤ α * P := by
    rw [abs_mul]
    gcongr
  have h₃ : |(w - 1) * (κ * R) / 2| ≤ α * P ^ 2 / 2 := by
    rw [abs_div, abs_two, abs_mul]
    gcongr
  have h₄ : |(1 + w) * (e / α)| ≤ 3 * e₀ := by
    have h₅ : |e / α| ≤ e₀ := by
      rw [abs_div, abs_of_pos hα, div_le_iff₀ hα]
      exact hb.trans_eq (mul_comm _ _)
    rw [abs_mul, abs_of_nonneg (by linarith only [hw])]
    exact mul_le_mul (by linarith only [hw₁, hα₁]) h₅ (abs_nonneg _) (by norm_num)
  have hPP : P ≤ P ^ 2 := le_self_pow₀ hP two_ne_zero
  have hP₂ : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have k₁ := mul_le_mul_of_nonneg_left hPP hα.le
  have k₂ := mul_le_mul_of_nonneg_left hP₂ hα.le
  rw [hid]
  have s₁ := abs_add_le (((w - 1) / α - 1) + (w - 1) * g - (w - 1) * (κ * R) / 2) ((1 + w) * (e / α))
  have s₂ := abs_sub (((w - 1) / α - 1) + (w - 1) * g) ((w - 1) * (κ * R) / 2)
  have s₃ := abs_add_le ((w - 1) / α - 1) ((w - 1) * g)
  have k₃ : 0 ≤ α * P ^ 2 := by positivity
  linarith only [h₁, h₂, h₃, h₄, k₁, k₂, k₃, s₁, s₂, s₃]

/-- The error `o(1)` of (7.30). The number `v₀` bounds the angular gradient of `G`. -/
@[expose] def raySmallMotionError (α P B C v₀ : ℝ) : ℝ :=
  115 * (C * B * P * v₀) ^ 2 + 39 * α * P ^ 7

/-- The Lipschitz constant of the rate of `κ` in the control. -/
@[expose] def raySmallMotionLip (α P B : ℝ) : ℝ := P * (2 / α + 2 * P + 2 * P * B)

namespace RayGeomChartAt

variable {Ω : Angles} {f : Base → ℝ} {α L P B C Λ v₀ : ℝ} {G : Profile → ℝ} {p : TorusPhase}
  {y : Space} {m : ℝ × Space}

/-- **(7.30)**. Here `m` are the momenta, `u` is the base velocity for the control `v`, given by
(7.12), and `X = (1 - s n) / (α R)` with the outer cosine `n`. The control `v` is compared with `s
√(1 + 2 α)`. -/
theorem small_motion (h : RayGeomChartAt Ω f α L P G p y) (hv₀ : 0 ≤ v₀) (hv₁ : v₀ ≤ 1)
    (hV : ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 (rayGeomKappa α L y)
      (sphereNormalize y)‖ ≤ v₀)
    (hj : RayOuterCoeff α Λ B (rayGeomKappa α L y) (1 / (12 * C))
      (rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)))
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hα₁ : 16 * (α * B) ≤ 1)
    (hRC : phaseGraphRadial G (0, rayGeomKappa α L y, (sphereNormalize y : Space)) ≤ C)
    (hk : 0 < (rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)).magnitude α m)
    {s v V : ℝ} (hs : s ^ 2 = 1) (hvV : |v| ≤ V) {u : Space}
    (hr : fderiv ℝ (pathOuterCoordinate f) (p, y) (-v • torusAngularVelocity Ω p, u) =
      (2 - (rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)).b) *
        (rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)).cosine α m -
          v * (rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)).b)
    (hY : rayGeomAngleRate (nullSphereRadius (α * L)) y u =
      (rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)).velocity α v m) :
    let R := phaseGraphRadial G (0, rayGeomKappa α L y, (sphereNormalize y : Space))
    let X := (1 - s * (rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)).cosine α m) / α / R
    let P₀ := rayGeomKappa α L y - 1 / R
    let loss := raySmallMotionLip α P B * |v - s * √(1 + 2 * α)|
    X / 4 - P₀ - (raySmallMotionError α P B C v₀ + loss) ≤ s * rayGeomKappaRate α L y u ∧
      |rayGeomKappaRate α L y u| ≤ 9 / 4 * X + |P₀| + raySmallMotionError α P B C v₀ + loss ∧
      ‖rayGeomAngleRate (nullSphereRadius (α * L)) y u‖ ≤ 5 * C ^ 2 * B * √X + 2 * P * (1 + V) * v₀ := by
  intro R X P₀ loss
  set J := nullSphereRadius (α * L)
  set j := rayGeomPacketJet α J Ω f (p, y) with hjdef
  set κ := rayGeomKappa α L y with hκdef
  set q : Profile := (0, κ, (sphereNormalize y : Space)) with hq
  set Vg := phaseGraphAngularGradient J G 0 κ (sphereNormalize y) with hVg
  set g := fderiv ℝ G q (1, 0, 0) with hg
  set n := j.cosine α m with hn
  set w := √(1 + 2 * α) with hw
  have hα := h.α_pos
  have hP := h.one_le
  have hP₀ : 0 < P := one_pos.trans_le hP
  have hB₀ : 0 < B := one_pos.trans_le hB
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hαle : α ≤ 1 := h.α_lt.le
  have hR : 0 < R := (div_pos one_pos hP₀).trans_le h.bounds.radial_lower
  have hRi : R⁻¹ ≤ P := by
    have h₁ := h.bounds.radial_lower
    change 1 / P ≤ R at h₁
    rw [one_div] at h₁
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hP₀) h₁
  have hRP : R ≤ P := h.bounds.radial_upper
  obtain ⟨hn₂, hX₀, -, -, he₁, -⟩ := j.angular_le hj hB₀ hC₀ hk hs
  have hn₁ : |n| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp hn₂
  obtain ⟨w₁, w₂, w₃⟩ := oscillator_speed_bounds hα.le hαle
  have hss : |s| = 1 := by
    have h₁ : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg s) two_ne_zero).mp h₁
  -- the size of the angular momentum
  let J₀ := (1 - s * n) / α
  have hJ₀ : 0 ≤ J₀ := div_nonneg hX₀ hα.le
  have hXJ : J₀ = R * X := by
    change _ = R * (J₀ / R)
    field_simp
  have hX : 0 ≤ X := div_nonneg hJ₀ hR.le
  let a := (j.C / (√α * j.magnitude α m)) • m.2
  have hsa : 0 < √α := Real.sqrt_pos.mpr hα
  have hCp : 0 ≤ j.C := (by positivity : 0 ≤ 1 / B).trans hj.C_lower
  have ha : ‖a‖ ≤ 5 * C * B * √J₀ := by
    have e₁ : ‖a‖ = j.C / √α * (‖m.2‖ / j.magnitude α m) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    have e₂ : ‖m.2‖ / j.magnitude α m ≤ √α * (5 * C * √J₀) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h₁ : √J₀ * √J₀ = J₀ := Real.mul_self_sqrt hJ₀
      have h₂ : √α * √α = α := Real.mul_self_sqrt hα.le
      have h₃ : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
      have h₄ : 1 - s * n = α * J₀ := (mul_div_cancel₀ _ hα.ne').symm
      have h₅ : 0 ≤ α * J₀ := by positivity
      calc (‖m.2‖ / j.magnitude α m) ^ 2 ≤ 24 * C * (α * J₀) := by rw [← h₄]; exact he₁
        _ ≤ 25 * C ^ 2 * (α * J₀) := by
          gcongr
          linarith only [h₃, sq_nonneg C]
        _ = 25 * C ^ 2 * (√α * √α * (√J₀ * √J₀)) := by rw [h₁, h₂]
        _ = _ := by ring
    rw [e₁]
    calc j.C / √α * (‖m.2‖ / j.magnitude α m) ≤ B / √α * (√α * (5 * C * √J₀)) := by
          gcongr
          exact hj.C_upper
      _ = _ := by field_simp
  have hU : ‖j.U‖ ≤ 2 * P * v₀ := h.values.2.2.trans (by gcongr)
  have hUB : ‖j.U‖ ≤ B := hj.U_le
  have hYa : rayGeomAngleRate J y u = a - (n + v) • j.U := hY
  -- the rate of `κ` is affine in the control
  have hκ' : rayGeomKappaRate α L y u =
      (-((2 - j.b) * n / α) + v * (j.b / α + 2 * g) - 2 * ⟪Vg, a⟫_ℝ +
        2 * ((n + v) * ⟪Vg, j.U⟫_ℝ)) / R := by
    have h₁ := h.kappaRate_eq (-v) u
    dsimp only at h₁
    have h₂ : ⟪Vg, a - (n + v) • j.U⟫_ℝ = ⟪Vg, a⟫_ℝ - (n + v) * ⟪Vg, j.U⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right Vg j.U (n + v)]
    rw [hr, hYa] at h₁
    rw [h₁]
    change -(((2 - j.b) * n - v * j.b) / α + 2 * (-v * g) + 2 * ⟪Vg, a - (n + v) • j.U⟫_ℝ) / R = _
    rw [h₂]
    change -(((2 - j.b) * n - v * j.b) / α + 2 * (-v * g) + 2 * (⟪Vg, a⟫_ℝ - (n + v) * ⟪Vg, j.U⟫_ℝ)) /
      R = _
    ring
  let κ₁ := (-((2 - j.b) * n / α) + s * w * (j.b / α + 2 * g) - 2 * ⟪Vg, a⟫_ℝ +
        2 * ((n + s * w) * ⟪Vg, j.U⟫_ℝ)) / R
  have hdiff : |rayGeomKappaRate α L y u - κ₁| ≤ loss := by
    have e₁ : rayGeomKappaRate α L y u - κ₁ =
        (v - s * w) * ((j.b / α + 2 * g + 2 * ⟪Vg, j.U⟫_ℝ) * R⁻¹) := by
      rw [hκ']
      change _ - _ / R = _
      field_simp
      ring
    have hb₂ : |j.b| ≤ 2 := by
      have := (abs_le.mp hj.b_sub).1
      exact abs_le.mpr ⟨by linarith only [this, hα₁], by linarith only [hj.b_le]⟩
    have h₂ : |j.b / α + 2 * g + 2 * ⟪Vg, j.U⟫_ℝ| ≤ 2 / α + 2 * P + 2 * P * B := by
      have h₃ : |j.b / α| ≤ 2 / α := by
        rw [abs_div, abs_of_pos hα]
        gcongr
      have h₄ : |⟪Vg, j.U⟫_ℝ| ≤ P * B :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul h.bounds.angular hUB (norm_nonneg _) hP₀.le)
      have h₅ : |g| ≤ P := h.bounds.slow
      have s₁ := abs_add_le (j.b / α + 2 * g) (2 * ⟪Vg, j.U⟫_ℝ)
      have s₂ := abs_add_le (j.b / α) (2 * g)
      rw [abs_mul, abs_two] at s₁ s₂
      linarith only [h₃, h₄, h₅, s₁, s₂]
    rw [e₁, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    calc |v - s * w| * (|j.b / α + 2 * g + 2 * ⟪Vg, j.U⟫_ℝ| * R⁻¹) ≤
        |v - s * w| * ((2 / α + 2 * P + 2 * P * B) * P) := by gcongr
      _ = P * (2 / α + 2 * P + 2 * P * B) * |v - s * w| := by ring
  -- the rate at the copy speed
  have hκR : |κ * R| ≤ P ^ 2 := by
    rw [abs_mul, abs_of_pos hR, pow_two]
    exact mul_le_mul h.bounds.kappa hRP hR.le hP₀.le
  have halg := small_motion_algebra (e₀ := P * v₀ ^ 2 + 12 * α * P ^ 6) hα hαle hP w₁ w₂ w₃
    h.bounds.slow hκR ((h.clock_value hv₀ hv₁ hV).trans_eq (by ring))
  have hVa : |⟪Vg, a⟫_ℝ| ≤ v₀ * (5 * C * B * √J₀) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hV ha (norm_nonneg _) hv₀)
  have hVU : |⟪Vg, j.U⟫_ℝ| ≤ v₀ * (2 * P * v₀) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hV hU (norm_nonneg _) hv₀)
  have hmain : |s * κ₁ * R - ((2 - j.b) * J₀ + (1 - κ * R))| ≤
      10 * (C * B * v₀ * √J₀) + 15 * P * v₀ ^ 2 + 39 * α * P ^ 6 := by
    have e₁ : s * κ₁ * R - ((2 - j.b) * J₀ + (1 - κ * R)) =
        (((1 + w) * j.b - 2) / α + 2 * w * g - (1 - κ * R)) - 2 * (s * ⟪Vg, a⟫_ℝ) +
          2 * ((s * n + w) * ⟪Vg, j.U⟫_ℝ) := by
      change s * ((_ - _ + _) / R) * R - ((2 - j.b) * ((1 - s * n) / α) + _) = _
      field_simp
      linear_combination (α * w * (2 * g + 2 * ⟪Vg, j.U⟫_ℝ) + w * j.b) * hs
    have h₂ : |s * ⟪Vg, a⟫_ℝ| ≤ v₀ * (5 * C * B * √J₀) := by rwa [abs_mul, hss, one_mul]
    have h₃ : |(s * n + w) * ⟪Vg, j.U⟫_ℝ| ≤ 3 * (v₀ * (2 * P * v₀)) := by
      rw [abs_mul]
      refine mul_le_mul ?_ hVU (abs_nonneg _) (by norm_num)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, hss, one_mul, abs_of_nonneg (show 0 ≤ w by linarith only [w₁])]
      linarith only [hn₁, w₂, hαle]
    have hP₆ : P ^ 2 ≤ P ^ 6 := pow_le_pow_right₀ hP (by norm_num)
    have k₁ := mul_le_mul_of_nonneg_left hP₆ hα.le
    rw [e₁]
    have s₁ := abs_add_le ((((1 + w) * j.b - 2) / α + 2 * w * g - (1 - κ * R)) - 2 * (s * ⟪Vg, a⟫_ℝ))
      (2 * ((s * n + w) * ⟪Vg, j.U⟫_ℝ))
    have s₂ := abs_sub (((1 + w) * j.b - 2) / α + 2 * w * g - (1 - κ * R)) (2 * (s * ⟪Vg, a⟫_ℝ))
    rw [abs_mul, abs_two] at s₁ s₂
    have halg' : |((1 + w) * j.b - 2) / α + 2 * w * g - (1 - κ * R)| ≤
      3 * (P * v₀ ^ 2 + 12 * α * P ^ 6) + 3 * α * P ^ 2 := halg
    linarith only [h₂, h₃, k₁, s₁, s₂, halg']
  have hsqX : √J₀ = √R * √X := by rw [hXJ, Real.sqrt_mul hR.le]
  have hκ₁ : |s * κ₁ - ((2 - j.b) * X - P₀)| ≤ X / 4 + raySmallMotionError α P B C v₀ := by
    have e₁ : s * κ₁ - ((2 - j.b) * X - P₀) =
        (s * κ₁ * R - ((2 - j.b) * J₀ + (1 - κ * R))) * R⁻¹ := by
      rw [hXJ]
      change _ - ((2 - j.b) * X - (κ - 1 / R)) = _
      field_simp
      ring
    have h₂ : √R * R⁻¹ ≤ P := by
      have h₃ : √R * √R = R := Real.mul_self_sqrt hR.le
      have h₄ : √R * R⁻¹ = (√R)⁻¹ := eq_inv_of_mul_eq_one_left (by
        calc √R * R⁻¹ * √R = √R * √R * R⁻¹ := by ring
          _ = 1 := by rw [h₃, mul_inv_cancel₀ hR.ne'])
      rw [h₄, ← Real.sqrt_inv]
      refine Real.sqrt_le_iff.mpr ⟨hP₀.le, hRi.trans (le_self_pow₀ hP two_ne_zero)⟩
    have h₅ : 10 * (C * B * v₀ * √J₀) * R⁻¹ ≤ X / 4 + 100 * (C * B * P * v₀) ^ 2 := by
      have h₆ : √X * √X = X := Real.mul_self_sqrt hX
      calc 10 * (C * B * v₀ * √J₀) * R⁻¹ = 10 * (C * B * v₀) * √X * (√R * R⁻¹) := by
            rw [hsqX]
            ring
        _ ≤ 10 * (C * B * v₀) * √X * P := by gcongr
        _ ≤ √X * √X / 4 + 100 * (C * B * P * v₀) ^ 2 := by
          have := sq_nonneg (√X / 2 - 10 * (C * B * P * v₀))
          linarith only [this]
        _ = _ := by rw [h₆]
    have h₇ : (15 * P * v₀ ^ 2 + 39 * α * P ^ 6) * R⁻¹ ≤
        15 * (C * B * P * v₀) ^ 2 + 39 * α * P ^ 7 := by
      have h₈ : 1 ≤ (C * B) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC hB)
      calc _ ≤ (15 * P * v₀ ^ 2 + 39 * α * P ^ 6) * P := by gcongr
        _ = 15 * (1 * (P * v₀) ^ 2) + 39 * α * P ^ 7 := by ring
        _ ≤ 15 * ((C * B) ^ 2 * (P * v₀) ^ 2) + 39 * α * P ^ 7 := by gcongr
        _ = _ := by ring
    rw [e₁, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    have h₉ := mul_le_mul_of_nonneg_right hmain (inv_pos.mpr hR).le
    rw [raySmallMotionError]
    linarith only [h₅, h₇, h₉]
  obtain ⟨c₁, c₂⟩ := abs_le.mp hκ₁
  have hsd : |s * rayGeomKappaRate α L y u - s * κ₁| ≤ loss := by
    rw [← mul_sub, abs_mul, hss, one_mul]
    exact hdiff
  obtain ⟨d₁, d₂⟩ := abs_le.mp hsd
  have b₁ : 1 / 2 * X ≤ (2 - j.b) * X :=
    mul_le_mul_of_nonneg_right (by linarith only [hj.b_le]) hX
  have b₂ : (2 - j.b) * X ≤ 2 * X := by
    refine mul_le_mul_of_nonneg_right ?_ hX
    linarith only [(abs_le.mp hj.b_sub).1, hα₁]
  refine ⟨by linarith only [c₁, d₁, b₁], ?_, ?_⟩
  · have e₁ : |rayGeomKappaRate α L y u| = |s * rayGeomKappaRate α L y u| := by
      rw [abs_mul, hss, one_mul]
    obtain ⟨p₁, p₂⟩ := abs_le.mp (le_refl |P₀|)
    rw [e₁]
    exact abs_le.mpr ⟨by linarith only [c₁, d₁, b₁, p₂, hX], by linarith only [c₂, d₂, b₂, p₁]⟩
  · rw [hYa]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine ha.trans ?_
      have h₂ : √R ≤ C := Real.sqrt_le_iff.mpr ⟨hC₀.le, hRC.trans (le_self_pow₀ hC two_ne_zero)⟩
      calc 5 * C * B * √J₀ = 5 * C * B * (√R * √X) := by rw [hsqX]
        _ ≤ 5 * C * B * (C * √X) := by gcongr
        _ = _ := by ring
    · rw [norm_smul]
      have h₂ : ‖n + v‖ ≤ 1 + V := (abs_add_le _ _).trans (add_le_add hn₁ hvV)
      calc ‖n + v‖ * ‖j.U‖ ≤ (1 + V) * (2 * P * v₀) :=
            mul_le_mul h₂ hU (norm_nonneg _) ((norm_nonneg _).trans h₂)
        _ = _ := by ring

end RayGeomChartAt

end NLW
