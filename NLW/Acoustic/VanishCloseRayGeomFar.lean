module

public import NLW.Acoustic.VanishCloseRayGeomData

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sign of the radial coefficient on `2 ≤ κ ≤ K`

Step 1 of the proof of Lemma 7.6, the outer slope. On `2 ≤ κ ≤ K` the bounds (2.8) give `- α C_r / C
≥ 1 / (8 C²)` with the numerical constant of Theorem 2, although all the other bounds of the
coefficients lose powers of `K`. The bound needs `α` small against a power of `K` (`hsmall` in
`farSign`).

* `RayPhaseBounds.farSign`: the numerical lower bound.
* `rayGeom_far_rates`: the total derivatives of the coefficients along a controlled ray, with the
  polynomial constant `raySlopeConst`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

variable {ι : Type*} {α L K ε Λ d C c : ℝ} {Ω rate : Angles} {f : Base → ℝ}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc : Seed → ℝ}
  {A : ℝ} {p : TorusPhase} {y : Space} {θ : Angles}

/-- The lower bound `1 / (8 C²)` of `- α C_r / C` on `2 ≤ κ ≤ A`, for `A ≤ K` and
`3200 C³ (5 C A) ^ 7 α ≤ 1`. -/
theorem RayPhaseBounds.farSign
    (hb : RayPhaseBounds (nullSphereRadius (α * L)) K ε Λ d C c rate center Gc)
    (h : RayGeomChartAt Ω f α L (5 * C * A) (rayGeomSlice rate θ Gc) p y)
    (hD : ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ ≠ 0)
    (hC : 1 ≤ C) (hA : 2 ≤ A) (hAK : A ≤ K) (hsmall : 3200 * C ^ 3 * (5 * C * A) ^ 7 * α ≤ 1)
    (hκ : rayGeomKappa α L y ∈ Icc (2 : ℝ) A) :
    let j := rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)
    1 / (8 * C ^ 2) ≤ -(α * j.Cr) / j.C := by
  intro j
  set P := 5 * C * A with hP
  set κ := rayGeomKappa α L y with hκdef
  have hα := h.α_pos
  have hP₁ := h.one_le
  have hP₀ : 0 < P := one_pos.trans_le hP₁
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hκ₀ : 0 < κ := two_pos.trans_le hκ.1
  have hCP : 10 * C ≤ P := by
    have := mul_le_mul_of_nonneg_left hA hC₀.le
    linarith only [this, hP]
  obtain ⟨-, d₂, -⟩ := h.radial_jet hD
  obtain ⟨-, v₂, -⟩ := h.values
  obtain ⟨-, h₃, -, h₁, -⟩ := hb.far θ κ ⟨hκ.1, hκ.2.trans hAK⟩ (sphereNormalize y)
  have hR := (div_pos one_pos hP₀).trans_le h.bounds.radial_lower
  set R := phaseGraphRadial (rayGeomSlice rate θ Gc) (0, κ, (sphereNormalize y : Space))
  set Rκ := fderiv ℝ (phaseGraphRadial (rayGeomSlice rate θ Gc))
    (0, κ, (sphereNormalize y : Space)) (0, 1, 0)
  have hRC : R ≤ C := h₃.trans (div_le_self hC₀.le (by linarith only [hκ.1]))
  have hRκ : R * κ ≤ C := by rwa [le_div_iff₀ hκ₀] at h₃
  -- the coefficient `C` is at most `1 / R`
  have hs₄ : 40 * α * P ^ 4 ≤ 1 / (2 * C) := by
    rw [le_div_iff₀ (by positivity)]
    calc 40 * α * P ^ 4 * (2 * C) = 80 * (C * P ^ 4 * α) := by ring
      _ ≤ 80 * (C ^ 3 * P ^ 7 * α) := by
          gcongr
          · exact le_self_pow₀ hC (by norm_num)
          · norm_num
      _ ≤ 1 := by linarith only [hsmall, (by positivity : 0 ≤ C ^ 3 * P ^ 7 * α)]
  have hCj : j.C ≤ 1 / R := by
    have e : 1 / R = 1 / (2 * R) + 1 / (2 * R) := by field_simp; norm_num
    have h₄ : 1 / (2 * C) ≤ 1 / (2 * R) := by gcongr
    have := (abs_le.mp v₂).2
    change rayGeomC α _ Ω f (p, y) ≤ _
    linarith only [this, e, h₄, hs₄]
  have hCj₀ : 0 < j.C := by
    have h₄ : 1 / (2 * C) ≤ 1 / (2 * R) := by gcongr
    have h₅ : 40 * α * P ^ 4 < 1 / (2 * C) := by
      rw [lt_div_iff₀ (by positivity)]
      calc 40 * α * P ^ 4 * (2 * C) = 80 * (C * P ^ 4 * α) := by ring
        _ ≤ 80 * (C ^ 3 * P ^ 7 * α) := by
            gcongr
            · exact le_self_pow₀ hC (by norm_num)
            · norm_num
        _ < 1 := by linarith only [hsmall, (by positivity : 0 < C ^ 3 * P ^ 7 * α)]
    have := (abs_le.mp v₂).1
    change 0 < rayGeomC α _ Ω f (p, y)
    linarith only [this, h₄, h₅]
  -- the radial derivative
  have h₅ : 1 / (4 * C ^ 2) / R ≤ -(Rκ / (2 * R ^ 3)) := by
    have e : -(Rκ / (2 * R ^ 3)) = -Rκ / (2 * R ^ 3) := by ring
    rw [e, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h₆ : 1 ≤ -Rκ * (2 * κ ^ 2) := by
      have := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2 * κ ^ 2)
      rw [neg_mul, one_div_mul_cancel (by positivity)] at this
      linarith only [this]
    have hRκ₂ : (R * κ) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) hRκ 2
    have hn : 0 ≤ -Rκ := by
      by_contra! hc
      have := mul_nonneg (neg_nonneg.mpr hc.le) (by positivity : 0 ≤ 2 * κ ^ 2)
      linarith only [this, h₆]
    have h₇ := mul_le_mul_of_nonneg_left hRκ₂ (mul_nonneg hn (by positivity : 0 ≤ 4 * R))
    have h₈ := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ 2 * R ^ 3)
    linarith only [h₇, h₈]
  have h₆ : 1 / (8 * C ^ 2) / R ≤ -(α * j.Cr) := by
    have h₇ := mul_le_mul_of_nonneg_left (abs_le.mp d₂).2 hα.le
    have e : α * (j.Cr - Rκ / (2 * α * R ^ 3)) = α * j.Cr - Rκ / (2 * R ^ 3) := by
      field_simp
    rw [e] at h₇
    have h₈ : α * (400 * P ^ 7) ≤ 1 / (8 * C ^ 2) / R := by
      rw [div_div, le_div_iff₀ (by positivity)]
      calc α * (400 * P ^ 7) * (8 * C ^ 2 * R) ≤ α * (400 * P ^ 7) * (8 * C ^ 2 * C) := by gcongr
        _ = 3200 * C ^ 3 * P ^ 7 * α := by ring
        _ ≤ 1 := hsmall
    have e₂ : 1 / (4 * C ^ 2) / R = 2 * (1 / (8 * C ^ 2) / R) := by field_simp; norm_num
    linarith only [h₅, h₇, h₈, e₂]
  rw [le_div_iff₀ hCj₀]
  calc 1 / (8 * C ^ 2) * j.C ≤ 1 / (8 * C ^ 2) * (1 / R) := by gcongr
    _ = 1 / (8 * C ^ 2) / R := by ring
    _ ≤ _ := h₆

/-- The polynomial constant of the outer slope for controls bounded by `V`. -/
@[expose] def raySlopeConst (V C A : ℝ) : ℝ :=
  let B := rayOuterConst C A
  400 * (5 * C * A) ^ 7 * (3 + 3 * V + (B ^ 2 + (1 + V) * B))

theorem rayOuterConst_le_raySlopeConst {V : ℝ} (hV : 0 ≤ V) (hC : 1 ≤ C) (hA : 2 ≤ A) :
    rayOuterConst C A ≤ raySlopeConst V C A := by
  have hB := one_le_rayOuterConst hC hA
  have hP : 1 ≤ 5 * C * A := by
    have := mul_le_mul hC hA zero_le_two (zero_le_one.trans hC)
    linarith only [this]
  have h₁ : 1 ≤ 400 * (5 * C * A) ^ 7 := by linarith only [one_le_pow₀ (n := 7) hP]
  have hB₀ := one_pos.trans_le hB
  set B := rayOuterConst C A
  calc B ≤ 1 * (3 + 3 * V + (B ^ 2 + (1 + V) * B)) := by
        have := mul_nonneg hV hB₀.le
        have := sq_nonneg B
        linarith only [‹0 ≤ V * B›, this, hV]
    _ ≤ _ := by
        change _ ≤ 400 * (5 * C * A) ^ 7 * _
        gcongr

/-- The total derivatives of the coefficients along a displacement with the velocity bounds of
(7.12): `r' = O(1)`, `a' = O(1)` and `y' = O(α^(-1/2))`. -/
theorem rayGeom_far_rates
    (h : RayGeomChartAt Ω f α L (5 * C * A) (rayGeomSlice rate θ Gc) p y)
    (hD : ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ ≠ 0) (hC : 1 ≤ C) (hA : 2 ≤ A)
    {V v : ℝ} (hv : |v| ≤ V) {u : Space}
    (hr : |fderiv ℝ (pathOuterCoordinate f) (p, y) (-v • torusAngularVelocity Ω p, u)| ≤ 3 + 2 * V)
    (hY : ‖rayGeomAngleRate (nullSphereRadius (α * L)) y u‖ ≤
      (rayOuterConst C A ^ 2 + (1 + V) * rayOuterConst C A) / √α) :
    let J := nullSphereRadius (α * L)
    let j := rayGeomPacketJet α J Ω f (p, y)
    let W : Base := (-v • torusAngularVelocity Ω p, u)
    let B := raySlopeConst V C A
    |fderiv ℝ (rayGeomB Ω f) (p, y) W| ≤ B ∧
      |fderiv ℝ (rayGeomC α J Ω f) (p, y) W - j.Cr * fderiv ℝ (pathOuterCoordinate f) (p, y) W| ≤
        B / √α ∧
      ‖fderiv ℝ (rayGeomU J Ω f) (p, y) W‖ ≤ B / α := by
  intro J j W B
  have hV : 0 ≤ V := (abs_nonneg v).trans hv
  have hα := h.α_pos
  have hα₁ := h.α_lt.le
  have ha : 0 < √α := Real.sqrt_pos.mpr hα
  have ha₁ : √α ≤ 1 := Real.sqrt_le_one.mpr hα₁
  have ha₂ : α ≤ √α := by
    calc α = √α * √α := (Real.mul_self_sqrt hα.le).symm
      _ ≤ √α * 1 := by gcongr
      _ = √α := mul_one _
  have hP₁ := h.one_le
  have hB₀ := one_pos.trans_le (one_le_rayOuterConst hC hA)
  obtain ⟨t₁, t₂, t₃⟩ := h.total_rates hD (-v) u
  set P := 5 * C * A
  set r' := fderiv ℝ (pathOuterCoordinate f) (p, y) (-v • torusAngularVelocity Ω p, u)
  set Q := rayOuterConst C A ^ 2 + (1 + V) * rayOuterConst C A with hQ
  have hQ₀ : 0 ≤ Q := by positivity
  have hB : B = 400 * P ^ 7 * (3 + 3 * V + Q) := rfl
  rw [abs_neg] at t₁ t₂ t₃
  have hY₁ : ‖rayGeomAngleRate J y u‖ ≤ Q / α :=
    hY.trans (div_le_div_of_nonneg_left hQ₀ hα ha₂)
  have hsum : |r'| / α + |v| + ‖rayGeomAngleRate J y u‖ ≤ (3 + 3 * V + Q) / α := by
    have h₁ : |r'| / α ≤ (3 + 2 * V) / α := by gcongr
    have h₂ : |v| ≤ V / α := hv.trans (le_div_self hV hα hα₁)
    have e : (3 + 3 * V + Q) / α = (3 + 2 * V) / α + V / α + Q / α := by ring
    linarith only [h₁, h₂, hY₁, e]
  refine ⟨t₁.trans ?_, t₂.trans ?_, t₃.trans ?_⟩
  · calc 360 * α * P ^ 7 * (|r'| / α + |v| + ‖rayGeomAngleRate J y u‖) ≤
          360 * α * P ^ 7 * ((3 + 3 * V + Q) / α) := by gcongr
      _ = 360 * P ^ 7 * (3 + 3 * V + Q) := by field_simp
      _ ≤ B := by
        rw [hB]
        gcongr
        norm_num
  · have h₂ : |v| ≤ V / √α := hv.trans (le_div_self hV ha ha₁)
    calc 14 * P ^ 5 * (|v| + ‖rayGeomAngleRate J y u‖) ≤ 14 * P ^ 5 * (V / √α + Q / √α) := by
          gcongr
      _ = 14 * P ^ 5 * (V + Q) / √α := by ring
      _ ≤ 400 * P ^ 7 * (3 + 3 * V + Q) / √α := by
        gcongr
        · norm_num
        · norm_num
        · linarith only [hV]
      _ = B / √α := by rw [hB]
  · calc 60 * P ^ 6 * (|r'| / α + |v| + ‖rayGeomAngleRate J y u‖) ≤
          60 * P ^ 6 * ((3 + 3 * V + Q) / α) := by gcongr
      _ = 60 * P ^ 6 * (3 + 3 * V + Q) / α := by ring
      _ ≤ 400 * P ^ 7 * (3 + 3 * V + Q) / α := by
        gcongr
        · norm_num
        · norm_num
      _ = B / α := by rw [hB]

end NLW
