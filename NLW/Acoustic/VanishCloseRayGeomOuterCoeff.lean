module

public import NLW.Acoustic.VanishCloseRayGeomPhase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer coefficients on a fixed range of `κ`

(7.18). On `-1/4 ≤ κ ≤ A` the jet of the coefficients in round coordinates satisfies the bounds used
in Lemma 7.5, with one constant depending on `C` and `A`. The lower bound `C ≥ (1 + κ₊) / (12 C)` is
numerical, and off the packets `C_r ≤ - c_A ε² / α`.

* `RayOuterCoeff`: the list of bounds at one point.
* `RayPhaseBounds.outerCoeff`: the bounds from Theorem 2.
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

/-- (7.18) for a coefficient jet at a point with null coordinate `κ`. -/
structure RayOuterCoeff (α Λ B : ℝ) (κ g : ℝ) (j : PacketRayJet Space) : Prop where
  b_le : j.b ≤ 3 / 2
  b_sub : |j.b - 1| ≤ B * α
  C_lower : 1 / B ≤ j.C
  C_upper : j.C ≤ B
  U_le : ‖j.U‖ ≤ B
  Cy_le : ‖j.Cy‖ ≤ B / Λ
  byy_le : ‖j.byy‖ ≤ B * α
  Uy_le : ‖j.Uy‖ ≤ B
  br_le : |j.br| ≤ B
  Ur_le : ‖j.Ur‖ ≤ B / α
  growth : g * (1 + max κ 0) ≤ j.C

/-- The constant of the coefficient bounds on the range `κ ≤ A`. -/
@[expose] def rayOuterConst (C A : ℝ) : ℝ := 1300 * (5 * C * A) ^ 8

theorem one_le_rayOuterConst {C A : ℝ} (hC : 1 ≤ C) (hA : 2 ≤ A) : 1 ≤ rayOuterConst C A := by
  have h₁ : 1 ≤ 5 * C * A := by
    have := mul_le_mul hC hA zero_le_two (zero_le_one.trans hC)
    linarith only [this]
  have := one_le_pow₀ (n := 8) h₁
  rw [rayOuterConst]
  linarith only [this]

variable {ι : Type*} {α L K ε Λ d C c : ℝ} {Ω rate : Angles} {f : Base → ℝ}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc : Seed → ℝ}
  {A : ℝ} {p : TorusPhase} {y : Space} {θ : Angles}

/-- (7.18) on `-1/4 ≤ κ ≤ A` from the phase bounds. -/
theorem RayPhaseBounds.outerCoeff
    (hb : RayPhaseBounds (nullSphereRadius (α * L)) K ε Λ d C c rate center Gc)
    (h : RayGeomChartAt Ω f α L (5 * C * A) (rayGeomSlice rate θ Gc) p y)
    (hD : ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ ≠ 0)
    (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hαΛ : α * Λ ≤ 1) (hε₁ : ε ≤ 1) (hA : 2 ≤ A)
    (hAK : A ≤ K) (hκ : rayGeomKappa α L y ∈ Icc (-(1 / 4 : ℝ)) A) :
    let j := rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)
    RayOuterCoeff α Λ (rayOuterConst C A) (rayGeomKappa α L y) (1 / (12 * C)) j ∧
      (rayGeomKappa α L y ≤ 2 → j.C ≤ C) := by
  intro j
  set P := 5 * C * A with hP
  set J := nullSphereRadius (α * L)
  set κ := rayGeomKappa α L y with hκdef
  have hκK : κ ∈ Icc (-(1 / 4 : ℝ)) K := ⟨hκ.1, hκ.2.trans hAK⟩
  have hα := h.α_pos
  have hP₁ := h.one_le
  have hP₀ : 0 < P := one_pos.trans_le hP₁
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hCP : 10 * C ≤ P := by
    have := mul_le_mul_of_nonneg_left hA hC₀.le
    linarith only [this, hP]
  have hs := h.small
  have pow (n : ℕ) (hn : n ≤ 8) : P ^ n ≤ P ^ 8 := by gcongr
  have pow₆ (n : ℕ) (hn : n ≤ 6) : α * P ^ n ≤ α * P ^ 6 := by gcongr
  have hP₈ : 1 ≤ P ^ 8 := one_le_pow₀ hP₁
  obtain ⟨r₁, r₂, r₃, -, -, r₆⟩ := hb.radial hC hΛ θ hκK (sphereNormalize y)
  obtain ⟨-, s₂, -⟩ := hb.slow θ κ hκK (sphereNormalize y)
  obtain ⟨v₁, v₂, v₃⟩ := h.values
  have hV₁ : ‖phaseGraphAngularGradient J (rayGeomSlice rate θ Gc) 0 κ (sphereNormalize y)‖ ≤
      C / Λ := by
    refine s₂.trans ?_
    have h₁ : Λ ≤ Λ ^ (5 / 2 : ℝ) := Real.self_le_rpow_of_one_le hΛ (by norm_num)
    calc C * ε / Λ ^ (5 / 2 : ℝ) ≤ C * 1 / Λ := by gcongr
      _ = C / Λ := by rw [mul_one]
  obtain ⟨a₁, a₂, a₃⟩ := h.angular_jet hD hV₁ r₆
  obtain ⟨d₁, -, d₃⟩ := h.radial_jet hD
  set R := phaseGraphRadial (rayGeomSlice rate θ Gc) (0, κ, (sphereNormalize y : Space))
  have hm : 0 < max 2 κ := two_pos.trans_le (le_max_left _ _)
  have hR : 0 < R := (by positivity : 0 < 1 / (C * max 2 κ)).trans_le r₁
  have hk₁ : 1 ≤ 1 + max κ 0 := by linarith only [le_max_right κ 0]
  have hg : 1 / (6 * C) * (1 + max κ 0) ≤ 1 / (2 * R) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [r₃]
  have hq : 40 * α * P ^ 4 ≤ 1 / (12 * C) := by
    rw [le_div_iff₀ (by positivity)]
    calc 40 * α * P ^ 4 * (12 * C) = 48 * (α * P ^ 4 * (10 * C)) := by ring
      _ ≤ 48 * (α * P ^ 4 * P) := by gcongr
      _ = 48 * (α * P ^ 5) := by ring
      _ ≤ 1 := by linarith only [pow₆ 5 (by norm_num), hs]
  have hgrow : 1 / (12 * C) * (1 + max κ 0) ≤ j.C := by
    have h₁ := (abs_le.mp v₂).1
    have h₂ : 1 / (12 * C) ≤ 1 / (12 * C) * (1 + max κ 0) :=
      le_mul_of_one_le_right (by positivity) hk₁
    have h₃ : 1 / (6 * C) * (1 + max κ 0) = 2 * (1 / (12 * C) * (1 + max κ 0)) := by
      field_simp
      norm_num
    change _ ≤ rayGeomC α J Ω f (p, y)
    linarith only [h₁, h₂, h₃, hg, hq]
  have hB : rayOuterConst C A = 1300 * P ^ 8 := rfl
  have hb₁ : |j.b - 1| ≤ 10 * (α * P ^ 3) := v₁.trans_eq (by ring)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgrow⟩, fun hκ₂ ↦ ?_⟩
  · linarith only [(abs_le.mp hb₁).2, pow₆ 3 (by norm_num), hs]
  · rw [hB]
    refine hb₁.trans ?_
    have := mul_le_mul_of_nonneg_left (pow 3 (by norm_num)) hα.le
    have h₂ : 0 ≤ α * P ^ 8 := by positivity
    linarith only [this, h₂]
  · refine le_trans ?_ (le_trans (le_mul_of_one_le_right (by positivity) hk₁) hgrow)
    refine one_div_le_one_div_of_le (by positivity) ?_
    have := pow 1 (by norm_num)
    rw [pow_one] at this
    rw [hB]
    linarith only [this, hCP, hC₀, hP₀]
  · have h₁ := (abs_le.mp v₂).2
    have h₂ : 1 / (2 * R) ≤ P := by
      have h₃ := h.bounds.radial_lower
      change 1 / P ≤ R at h₃
      rw [div_le_iff₀ hP₀] at h₃
      rw [div_le_iff₀ (by positivity)]
      linarith only [h₃]
    have h₄ := pow 1 (by norm_num)
    rw [pow_one] at h₄
    change rayGeomC α J Ω f (p, y) ≤ _
    rw [hB]
    linarith only [h₁, h₂, h₄, hP₈, pow₆ 4 (by norm_num), hs]
  · refine v₃.trans ?_
    rw [hB]
    calc 2 * P * ‖phaseGraphAngularGradient J (rayGeomSlice rate θ Gc) 0 κ (sphereNormalize y)‖ ≤
        2 * P * P := by
          gcongr
          exact h.bounds.angular
      _ = 2 * P ^ 2 := by ring
      _ ≤ 1300 * P ^ 8 := by linarith only [pow 2 (by norm_num), hP₈]
  · refine a₂.trans ?_
    rw [hB, le_div_iff₀ hΛ₀]
    have e : (P ^ 2 / 2 * (2 * P ^ 2 * (C / Λ) + C / Λ) + 1200 * α * P ^ 8) * Λ =
        C * P ^ 4 + C * P ^ 2 / 2 + 1200 * P ^ 8 * (α * Λ) := by
      field_simp
    have h₁ : C ≤ P := by linarith only [hCP, hC₀]
    have h₂ : C * P ^ 4 ≤ P ^ 5 := by
      calc C * P ^ 4 ≤ P * P ^ 4 := by gcongr
        _ = P ^ 5 := by ring
    have h₃ : C * P ^ 2 ≤ P ^ 3 := by
      calc C * P ^ 2 ≤ P * P ^ 2 := by gcongr
        _ = P ^ 3 := by ring
    have h₄ : 1200 * P ^ 8 * (α * Λ) ≤ 1200 * P ^ 8 * 1 := by gcongr
    rw [e]
    linarith only [h₂, h₃, h₄, pow 5 (by norm_num), pow 3 (by norm_num), hP₈]
  · refine a₁.trans ?_
    rw [hB]
    have := mul_le_mul_of_nonneg_left (pow 7 (by norm_num)) hα.le
    have h₂ : 0 ≤ α * P ^ 8 := by positivity
    linarith only [this, h₂]
  · refine a₃.trans ?_
    rw [hB]
    linarith only [pow 6 (by norm_num), hP₈]
  · refine d₁.trans ?_
    rw [hB]
    linarith only [pow 6 (by norm_num), hP₈]
  · refine d₃.trans ?_
    rw [hB]
    gcongr
    · norm_num
    · norm_num
  · have h₁ := (abs_le.mp v₂).2
    have h₂ : 1 / (2 * R) ≤ C / 2 := by
      have h₃ : 1 / C ≤ R := (hb.near θ κ ⟨hκ.1, hκ₂⟩ (sphereNormalize y)).1
      rw [div_le_iff₀ hC₀] at h₃
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith only [h₃]
    change rayGeomC α J Ω f (p, y) ≤ _
    linarith only [h₁, h₂, hC, pow₆ 4 (by norm_num), hs]

/-- The sign of `C_r` off the packets: `C_r = R_κ / (2 α R³) + O(1) ≤ - c_A ε² / α`, by (2.10) on
`𝒪` and by (2.8). The constant `c_A = min c 1 / (4 C³)` depends on `C` and `c`; the bound assumes
`α` small (`hsmall`). -/
theorem RayPhaseBounds.outerSign
    (hb : RayPhaseBounds (nullSphereRadius (α * L)) K ε Λ d C c rate center Gc)
    (h : RayGeomChartAt Ω f α L (5 * C * A) (rayGeomSlice rate θ Gc) p y)
    (hD : ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ ≠ 0)
    (hC : 1 ≤ C) (hc : 0 < c) (hε₁ : ε ^ 2 ≤ 1) (hAK : A ≤ K)
    (hsmall : 1600 * C ^ 3 * (5 * C * A) ^ 7 * α ≤ min c 1 * ε ^ 2)
    (hκ : rayGeomKappa α L y ∈ Icc (-(1 / 4 : ℝ)) A)
    (Y : Metric.sphere (0 : Space) (nullSphereRadius (α * L)))
    (hY : (Y : Space) = nullSphereRadius (α * L) • (sphereNormalize y : Space))
    (hO : ∀ i, d / 4 ≤ nullSphereRadius (α * L) * packetRoundAngle Y (center i)) :
    (rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)).Cr ≤
      -(min c 1 / (4 * C ^ 3) * ε ^ 2 / α) := by
  set P := 5 * C * A
  set κ := rayGeomKappa α L y with hκdef
  have hα := h.α_pos
  have hP₀ : 0 < P := one_pos.trans_le h.one_le
  have hC₀ : 0 < C := one_pos.trans_le hC
  obtain ⟨-, d₂, -⟩ := h.radial_jet hD
  set R := phaseGraphRadial (rayGeomSlice rate θ Gc) (0, κ, (sphereNormalize y : Space))
  set Rκ := fderiv ℝ (phaseGraphRadial (rayGeomSlice rate θ Gc))
    (0, κ, (sphereNormalize y : Space)) (0, 1, 0)
  set m := min c 1
  have hm₀ : 0 < m := lt_min hc one_pos
  have hR : 0 < R := (div_pos one_pos hP₀).trans_le h.bounds.radial_lower
  have key : Rκ * C ^ 3 ≤ -(m * ε ^ 2) * R ^ 3 := by
    rcases le_total κ 2 with h₂ | h₂
    · have h₁ : Rκ ≤ -(c * ε ^ 2) := hb.near_sign θ κ ⟨hκ.1, h₂⟩ (sphereNormalize y) Y hY hO
      have h₃ : R ≤ C := (hb.near θ κ ⟨hκ.1, h₂⟩ (sphereNormalize y)).2.1
      have h₄ : R ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ hR.le h₃ 3
      have h₅ : m * ε ^ 2 ≤ c * ε ^ 2 := by
        gcongr
        exact min_le_left _ _
      have h₆ : m * ε ^ 2 * R ^ 3 ≤ c * ε ^ 2 * C ^ 3 := by gcongr
      have h₇ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ C ^ 3)
      linarith only [h₆, h₇]
    · obtain ⟨-, h₃, -, h₁, -⟩ := hb.far θ κ ⟨h₂, hκ.2.trans hAK⟩ (sphereNormalize y)
      have hκ₀ : 0 < κ := two_pos.trans_le h₂
      have h₄ : R ^ 3 ≤ (C / κ) ^ 3 := pow_le_pow_left₀ hR.le h₃ 3
      have h₅ : m * ε ^ 2 ≤ 1 := by
        calc m * ε ^ 2 ≤ 1 * 1 := by
              gcongr
              exact min_le_right _ _
          _ = 1 := one_mul 1
      have h₆ : m * ε ^ 2 * R ^ 3 ≤ 1 * (C / κ) ^ 3 := by gcongr
      have h₇ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ C ^ 3)
      have h₈ : (C / κ) ^ 3 ≤ 1 / (2 * κ ^ 2) * C ^ 3 := by
        rw [div_pow, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h₉ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C ^ 3 * κ ^ 2)
        linarith only [h₉]
      linarith only [h₆, h₇, h₈]
  have h₁ : Rκ / (2 * α * R ^ 3) ≤ -(m / (2 * C ^ 3) * ε ^ 2 / α) := by
    have e : -(m / (2 * C ^ 3) * ε ^ 2 / α) = -(m * ε ^ 2) / (2 * α * C ^ 3) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 2 * α)
    linarith only [this]
  have h₂ : 400 * P ^ 7 ≤ m / (4 * C ^ 3) * ε ^ 2 / α := by
    have e : m / (4 * C ^ 3) * ε ^ 2 / α = m * ε ^ 2 / (4 * C ^ 3 * α) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith only [hsmall]
  have h₃ := (abs_le.mp d₂).2
  have e : m / (2 * C ^ 3) * ε ^ 2 / α = 2 * (m / (4 * C ^ 3) * ε ^ 2 / α) := by
    field_simp
    ring
  linarith only [h₁, h₂, h₃, e]

end NLW
