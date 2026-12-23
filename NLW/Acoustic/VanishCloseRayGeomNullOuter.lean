module

public import NLW.Acoustic.VanishCloseRayGeomNullJets
public import NLW.Acoustic.VanishClosePathEstOuter

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # (7.8) in the outer chart

Proof of Lemma 7.3: for `-1/8 ≤ κ ≤ K` the quotient of the null derivative of the phase by its
Lorentz square is comparable with `z + L (1 + κ₊)`, where `z = 1 - ⟪e, ω⟫`, at unit remaining time,
with a constant depending only on the bounds of `R` and of the angular gradient of the profile `G`.

* `inner_eq_radial_add_tangential`: the radial and the angular part of `⟪e, g⟫`.
* `outer_quotient_algebra`: the comparison for the scalars of the outer chart.
* `outerSimilarityGraph_light_quotient`: the comparison for the outer similarity graph.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

/-- The radial and the angular part of `⟪e, g⟫` for unit vectors `e` and `m`. -/
theorem inner_eq_radial_add_tangential {e g m : Space} (he : ‖e‖ = 1) (hm : ‖m‖ = 1) :
    ∃ T : ℝ, ⟪e, g⟫_ℝ = ⟪g, m⟫_ℝ * ⟪e, m⟫_ℝ + T ∧
      T ^ 2 ≤ 2 * (1 - ⟪e, m⟫_ℝ) * (‖g‖ ^ 2 - ⟪g, m⟫_ℝ ^ 2) := by
  have h (u : Space) : ‖u - ⟪u, m⟫_ℝ • m‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, m⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hm, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨⟪e - ⟪e, m⟫_ℝ • m, g - ⟪g, m⟫_ℝ • m⟫_ℝ, ?_, ?_⟩
  · rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hm, real_inner_comm g m]
    ring
  · have hc := abs_real_inner_le_norm (e - ⟪e, m⟫_ℝ • m) (g - ⟪g, m⟫_ℝ • m)
    have hs := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs, mul_pow, h, h, he] at hs
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ (h g ▸ sq_nonneg _))
    nlinarith only [sq_nonneg (1 - ⟪e, m⟫_ℝ)]

/-- The comparison of the quotient in the outer chart. Here `S` is the radial coefficient,
`H` the numerator of the Lorentz square, `u = 1 + κ₊`, `z = 1 - ⟪e, m⟫`, `b = α κ S` and `E` is the
angular term. -/
theorem outer_quotient_algebra {L S H u z b E w s C P : ℝ} (hL : 0 < L) (hC : 1 ≤ C)
    (hS : 0 < S) (hz : 0 ≤ z) (hz₂ : z ≤ 2) (hs : s ∈ Icc (1 : ℝ) 3)
    (hb : |b| ≤ 1 / 48) (hH : S ≤ H) (hH' : H ≤ 3 * S) (hw : w ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hSu : S * u ≤ 3 * C) (huS : 1 ≤ 2 * C * u * S) (hLu : 2 * C * L * u ≤ 1)
    (hE : E ^ 2 ≤ P * z) (hP : 16 * P ≤ L * S) :
    let M := L * s * (2 - z - b) + S * z + E
    let Q := z + L * u
    Q ≤ 72 * C * (w * |M| / H) ∧ w * |M| / H ≤ 72 * C * Q := by
  intro M Q
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  have hLs : 0 ≤ L * s := mul_nonneg hL.le (zero_le_one.trans hs.1)
  have hE' : |E| ≤ S * z / 8 + L / 8 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h₁ : P * z ≤ L * S / 16 * z :=
      mul_le_mul_of_nonneg_right (by linarith only [hP]) hz
    have h₂ : 0 ≤ (S * z / 8 - L / 8) ^ 2 := sq_nonneg _
    calc E ^ 2 ≤ L * S / 16 * z := hE.trans h₁
      _ ≤ (S * z / 8 + L / 8) ^ 2 := by linarith only [h₂]
  obtain ⟨hE₁, hE₂⟩ := abs_le.mp hE'
  have hSz : 0 ≤ S * z := mul_nonneg hS.le hz
  have hLS : L ≤ S := by
    have h := mul_le_mul_of_nonneg_left hLu hS.le
    have h' := mul_le_mul_of_nonneg_left huS hL.le
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * (2 * C * u * S) := h'
      _ = S * (2 * C * L * u) := by ring
      _ ≤ S * 1 := h
      _ = S := mul_one S
  have hlow : (L + S * z) / 4 ≤ M := by
    rcases le_total z 1 with h | h
    · have h₁ : L * (47 / 48) ≤ L * s * (2 - z - b) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hL.le
        have h₂ : (47 / 48 : ℝ) ≤ 2 - z - b := by linarith only [h, hb₂]
        exact h₂.trans (le_mul_of_one_le_left ((by norm_num : (0 : ℝ) ≤ 47 / 48).trans h₂) hs.1)
      change _ ≤ L * s * (2 - z - b) + S * z + E
      linarith only [h₁, hE₁, hSz, hL]
    · have h₁ : -(L / 16) ≤ L * s * (2 - z - b) := by
        have h₂ : -(1 / 48 : ℝ) ≤ 2 - z - b := by linarith only [hz₂, hb₂]
        have h₃ := mul_le_mul_of_nonneg_left h₂ hLs
        have h₄ := mul_le_mul_of_nonneg_left hs.2 hL.le
        linarith only [h₃, h₄]
      have h₅ : S ≤ S * z := le_mul_of_one_le_right hS.le h
      change _ ≤ L * s * (2 - z - b) + S * z + E
      linarith only [h₁, hE₁, h₅, hLS, hL]
  have hup : M ≤ 7 * L + 2 * (S * z) := by
    have h₁ : L * s * (2 - z - b) ≤ L * 3 * (2 + 1 / 48) :=
      (mul_le_mul_of_nonneg_left (by linarith only [hz, hb₁]) hLs).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 hL.le) (by norm_num))
    change L * s * (2 - z - b) + S * z + E ≤ _
    linarith only [h₁, hE₂, hSz, hL]
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hlow
  have hH₀ : 0 < H := hS.trans_le hH
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hu : 0 ≤ u := by
    by_contra! hu
    have h : 2 * C * u * S ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu.le) hS.le
    linarith only [h, huS]
  rw [abs_of_pos hM]
  constructor
  · have h₁ : S * Q ≤ 3 * C * (L + S * z) := by
      have h₂ := mul_le_mul_of_nonneg_left hSu hL.le
      have h₃ : S * z ≤ C * (S * z) := le_mul_of_one_le_left hSz hC
      have h₄ : 0 ≤ C * (S * z) := mul_nonneg hC₀.le hSz
      change S * (z + L * u) ≤ _
      linarith only [h₂, h₃, h₄]
    rw [mul_div_assoc', le_div_iff₀ hH₀]
    have h₅ : (1 / 2 : ℝ) * ((L + S * z) / 4) ≤ w * M :=
      mul_le_mul hw.1 hlow (by positivity) (by linarith only [hw.1])
    have hQ : 0 ≤ Q := add_nonneg hz (mul_nonneg hL.le hu)
    have h₆ := mul_le_mul_of_nonneg_left hH' hQ
    have h₇ := mul_le_mul_of_nonneg_left h₅ (by positivity : (0 : ℝ) ≤ 72 * C)
    linarith only [h₁, h₆, h₇]
  · rw [div_le_iff₀ hH₀]
    have h₁ : w * M ≤ 3 / 2 * (7 * L + 2 * (S * z)) :=
      mul_le_mul hw.2 hup hM.le (by norm_num)
    have h₂ : L ≤ 2 * C * (L * u * S) := by
      have h := mul_le_mul_of_nonneg_left huS hL.le
      linarith only [h]
    have h₃ : S * z ≤ C * (S * z) := le_mul_of_one_le_left hSz hC
    have h₄ : 72 * C * Q * S ≤ 72 * C * Q * H :=
      mul_le_mul_of_nonneg_left hH (mul_nonneg (by positivity) (add_nonneg hz
        (mul_nonneg hL.le hu)))
    have h₅ : 0 ≤ C * (L * u * S) := by positivity
    have h₆ : 72 * C * Q * S = 72 * (C * (S * z)) + 72 * (C * (L * u * S)) := by
      change 72 * C * (z + L * u) * S = _
      ring
    have h₇ : 0 ≤ C * (S * z) := mul_nonneg hC₀.le hSz
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇]

/-- (7.8) for `κ ≤ K`: the comparison for the outer similarity graph, with `S` between `1 / (2 C u)`
and `3 C / u`, where `u = 1 + κ₊`, and a bound `C` of the angular gradient. -/
theorem outerSimilarityGraph_light_quotient {α L C w : ℝ} {G : Profile → ℝ} {y e : Space}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hC : 1 ≤ C) (hy : y ≠ 0) (he : ‖e‖ = 1)
    (hy₂ : ‖y‖ ≤ 2)
    (hG : DifferentiableAt ℝ G
      (0, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)))
    (hw : w ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    let u := 1 + max κ 0
    let S := phaseGraphRadial G (0, κ, (sphereNormalize y : Space))
    let g := gradient (fun x ↦ outerSimilarityGraph α L G (0, x)) y
    let Q := 1 - ⟪e, radialDirection y⟫_ℝ + L * u
    let q := w * |1 - ⟪g, y⟫_ℝ + ⟪e, g⟫_ℝ| / pathJetRadicand g y;
    -(1 / 4) ≤ κ → 1 ≤ 2 * C * u * S → S * u ≤ 3 * C →
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ (sphereNormalize y)‖ ≤ C →
      nullAngularCoefficient (α * L) κ ≤ 4 → 2 * C * L * u ≤ 1 → 2304 * C ^ 3 * α * u ≤ 1 →
      Q ≤ 72 * C * q ∧ q ≤ 72 * C * Q := by
  intro κ u S g Q q hκ huS hSu hV hc hLu hsm
  set V := ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ (sphereNormalize y)‖ with hV'
  set c := nullAngularCoefficient (α * L) κ with hc'
  set ρ := ‖y‖ with hρ
  let H := phaseGraphMetricNumerator α L G 0 κ (sphereNormalize y)
  have hH₁ : H = 2 * S - α * κ * S ^ 2 - α * c * V ^ 2 := rfl
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hρ₀ : 0 < ρ := norm_pos_iff.mpr hy
  have hp : 0 < 1 + ρ := by positivity
  have hu₁ : 1 ≤ u := le_add_of_nonneg_right (le_max_right _ _)
  have hu₀ : 0 < u := one_pos.trans_le hu₁
  have hS : 0 < S := by
    by_contra! h
    have h' : 2 * C * u * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith only [h', huS]
  have hκu : |κ| ≤ u :=
    abs_le.mpr ⟨by linarith only [hκ, hu₁],
      (le_max_left κ 0).trans (le_add_of_nonneg_left one_pos.le)⟩
  have hb : |α * κ * S| ≤ 1 / 48 := by
    rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hS]
    have h₁ : |κ| * S ≤ 3 * C := (mul_le_mul_of_nonneg_right hκu hS.le).trans
      (by linarith only [hSu])
    have h₂ : C ≤ C ^ 3 * u := by
      have h₃ : C * 1 ≤ C * (C ^ 2 * u) := by
        gcongr
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hu₁
      linarith only [h₃]
    have h₄ := mul_le_mul_of_nonneg_left h₁ hα.le
    have h₅ := mul_le_mul_of_nonneg_left h₂ hα.le
    linarith only [h₄, h₅, hsm]
  have hc₀ : 0 ≤ c := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcV : c * V ^ 2 ≤ 4 * C ^ 2 :=
    mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) hV 2) (sq_nonneg _) (by norm_num)
  have hcV₀ : 0 ≤ c * V ^ 2 := mul_nonneg hc₀ (sq_nonneg _)
  have hαV : 288 * (α * (c * V ^ 2)) ≤ S := by
    have h₁ : 288 * (α * (c * V ^ 2)) ≤ 1152 * C ^ 2 * α := by
      have h := mul_le_mul_of_nonneg_left hcV hα.le
      linarith only [h]
    have h₂ : 0 ≤ 1152 * C ^ 2 * α := by positivity
    calc 288 * (α * (c * V ^ 2)) ≤ 1152 * C ^ 2 * α := h₁
      _ ≤ 1152 * C ^ 2 * α * (2 * C * u * S) := le_mul_of_one_le_right h₂ huS
      _ = 2304 * C ^ 3 * α * u * S := by ring
      _ ≤ 1 * S := mul_le_mul_of_nonneg_right hsm hS.le
      _ = S := one_mul S
  have hbS : |α * κ * S ^ 2| ≤ 1 / 48 * S := by
    rw [show α * κ * S ^ 2 = α * κ * S * S by ring, abs_mul, abs_of_pos hS]
    exact mul_le_mul_of_nonneg_right hb hS.le
  obtain ⟨hbS₁, hbS₂⟩ := abs_le.mp hbS
  have hαV₀ : 0 ≤ α * (c * V ^ 2) := mul_nonneg hα.le hcV₀
  have hinner : 1 - ⟪g, y⟫_ℝ = 1 / (1 + ρ) + ρ * S / (L * (1 + ρ) ^ 2) :=
    one_sub_inner_gradient_outerSimilarityGraph hy hα.ne' hL.ne' hG
  have hrad : pathJetRadicand g y = H / (L * (1 + ρ) ^ 2) :=
    physicalGraphRadicand_outerSimilarityGraph hy hα hL hαL hG
  have hκρ : α * κ * (L * (1 + ρ)) = 1 - ρ := by
    change α * ((1 - ρ) / (α * L * (1 + ρ))) * (L * (1 + ρ)) = _
    field_simp
  set m := radialDirection y with hm
  have hm₁ : ‖m‖ = 1 := norm_radialDirection hy
  have hgm : ⟪g, y⟫_ℝ = ρ * ⟪g, m⟫_ℝ := by
    rw [hm, radialDirection, real_inner_smul_right, mul_inv_cancel_left₀ hρ₀.ne']
  obtain ⟨T, hT, hT₂⟩ := inner_eq_radial_add_tangential (g := g) he hm₁
  set z := 1 - ⟪e, m⟫_ℝ with hz
  set gr := ⟪g, m⟫_ℝ with hgr
  have hgr' : gr = 1 / (1 + ρ) - S / (L * (1 + ρ) ^ 2) := by
    have h₁ : ρ * gr = 1 - (1 / (1 + ρ) + ρ * S / (L * (1 + ρ) ^ 2)) := by
      linarith only [hinner, hgm]
    refine mul_left_cancel₀ hρ₀.ne' (h₁.trans ?_)
    field_simp
    ring
  have hem : |⟪e, m⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm _ _).trans_eq (by rw [he, hm₁, mul_one])
  obtain ⟨hem₁, hem₂⟩ := abs_le.mp hem
  have hLρ : 0 < L * (1 + ρ) ^ 2 := by positivity
  have htan : (‖g‖ ^ 2 - gr ^ 2) * (L * (1 + ρ) ^ 2) = α * (c * V ^ 2) := by
    have h₁ : ‖g‖ ^ 2 = (1 - ⟪g, y⟫_ℝ) ^ 2 - pathJetRadicand g y := by
      rw [pathJetRadicand]
      ring
    have h₂ : pathJetRadicand g y * (L * (1 + ρ) ^ 2) = H := by
      rw [hrad, div_mul_cancel₀ _ hLρ.ne']
    have h₃ : ((1 - ⟪g, y⟫_ℝ) ^ 2 - gr ^ 2) * (L * (1 + ρ) ^ 2) = 2 * S - α * κ * S ^ 2 := by
      have h₄ : α * κ = (1 - ρ) / (L * (1 + ρ)) := by
        rw [eq_div_iff (by positivity)]
        exact hκρ
      rw [hinner, hgr', h₄]
      field_simp
      ring
    linear_combination (L * (1 + ρ) ^ 2) * h₁ - h₂ + h₃ - hH₁
  have hnum : (1 - ⟪g, y⟫_ℝ + ⟪e, g⟫_ℝ) * (L * (1 + ρ) ^ 2) =
      L * (1 + ρ) * (2 - z - α * κ * S) + S * z + T * (L * (1 + ρ) ^ 2) := by
    have h₄ : α * κ = (1 - ρ) / (L * (1 + ρ)) := by
      rw [eq_div_iff (by positivity)]
      exact hκρ
    have h₅ : ⟪e, m⟫_ℝ = 1 - z := by rw [hz]; ring
    rw [hT, hinner, hgr', h₄, h₅]
    field_simp
    ring
  have halg := outer_quotient_algebra (S := S) (H := H) (u := u) (z := z) (b := α * κ * S)
    (E := T * (L * (1 + ρ) ^ 2)) (w := w) (s := 1 + ρ)
    (P := 18 * L * (α * (c * V ^ 2))) hL hC hS (by linarith only [hem₂, hz])
    (by linarith only [hem₁, hz]) ⟨by linarith only [hρ₀], by linarith only [hy₂]⟩ hb
    (by linarith only [hH₁, hbS₂, hαV, hαV₀, hS]) (by linarith only [hH₁, hbS₁, hαV₀, hS]) hw hSu
    huS hLu (by
      have h₁ : T ^ 2 * (L * (1 + ρ) ^ 2) ^ 2 ≤
          2 * z * (‖g‖ ^ 2 - gr ^ 2) * (L * (1 + ρ) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hT₂ (sq_nonneg _)
      have h₂ : 2 * z * (‖g‖ ^ 2 - gr ^ 2) * (L * (1 + ρ) ^ 2) ^ 2 =
          2 * z * (α * (c * V ^ 2)) * L * (1 + ρ) ^ 2 := by
        rw [← htan]
        ring
      have h₃ : (1 + ρ) ^ 2 ≤ 9 := by
        have h := pow_le_pow_left₀ hp.le (show 1 + ρ ≤ 3 by linarith only [hy₂]) 2
        linarith only [h]
      have h₄ : 0 ≤ 2 * z * (α * (c * V ^ 2)) * L :=
        mul_nonneg (mul_nonneg (by linarith only [hem₂, hz]) hαV₀) hL.le
      have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
      calc (T * (L * (1 + ρ) ^ 2)) ^ 2 = T ^ 2 * (L * (1 + ρ) ^ 2) ^ 2 := mul_pow _ _ _
        _ ≤ 2 * z * (α * (c * V ^ 2)) * L * (1 + ρ) ^ 2 := h₁.trans_eq h₂
        _ ≤ 2 * z * (α * (c * V ^ 2)) * L * 9 := h₅
        _ = 18 * L * (α * (c * V ^ 2)) * z := by ring)
    (by
      have h := mul_le_mul_of_nonneg_left hαV hL.le
      linarith only [h])
  have hq : q = w * |L * (1 + ρ) * (2 - z - α * κ * S) + S * z + T * (L * (1 + ρ) ^ 2)| / H := by
    change w * |1 - ⟪g, y⟫_ℝ + ⟪e, g⟫_ℝ| / pathJetRadicand g y = _
    rw [← hnum, abs_mul, abs_of_pos hLρ, hrad, div_div_eq_mul_div, mul_assoc]
  rw [hq]
  exact halg

end NLW
