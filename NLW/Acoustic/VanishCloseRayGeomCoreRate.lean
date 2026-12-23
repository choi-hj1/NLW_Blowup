module

public import NLW.Acoustic.VanishCloseRayGeomCoreLength
public import NLW.Acoustic.VanishCloseSlopeGraph

import NLW.Acoustic.VanishCloseRayGeomCoreForm
import NLW.Acoustic.VanishCloseRayGeomCoreHess
import NLW.Acoustic.VanishCloseSlopeScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The expansion rate over the interior graph of the seed

Section 7.7: the lower bound `𝔢 ≥ -o(1)` for `κ ≥ K`. The interior graph is a radial function of the
hyperbolic radius plus `t` times the correction of Proposition 6.1. The correction enters (7.29)
through its first and second jets in the boosted chart, and the angular gap of the radial graph is
(7.24).

* `core_expansion_ge`: the lower bound, with an explicit loss.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

variable {R : ℝ}

/-- **The expansion rate over the interior graph** (after (7.29)): with the radial speed `u`, `s = 1
- u²` and corrections of size `α x`, the rate is at least `-(2 t σ |r|² + 324 x + 200 α x² / E)`,
where `2 E` is a lower bound of `s coth ξ - u u'`. -/
theorem core_expansion_ge (L : GraphJoinPlateauLimitSymbols R) {p : TorusPhase}
    (hp : p ∈ torusPhaseSet) {y : Space} (hyR : y ∈ closedBall (0 : Space) R) (hy₀ : y ≠ 0)
    (hy : ‖y‖ < 1) {ζ : Space} (hζ : ζ ≠ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {t σ α x E : ℝ}
    {f : Slow → ℝ} {r θ : Angles} (hf : ContDiffAt ℝ 2 f (θ, similarityToHyperboloid y))
    (h₁ : ‖fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y)) 0‖ ≤ σ)
    (h₂ : ‖fderiv ℝ (fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y))) 0‖ ≤ σ)
    (hsymb : SlopeSymbols L p (slopeCoreGraph g t f r θ) y) (ht : 0 ≤ t) (hα : 0 < α) (hα₁ : α ≤ 1)
    (htσ : t * σ ≤ α * x) (htr : t * (σ * ‖r‖) ≤ α * x) (hx₀ : 0 ≤ x) (hx : x ≤ 1 / 16)
    (hE : 0 < E) (hxE : 22 * (α * x) ≤ E) :
    let ξ := vanishCloseHyperbolic ‖y‖
    let u := deriv g ξ
    let u' := deriv (deriv g) ξ
    let s := 1 - u ^ 2
    α ≤ s → 0 ≤ u → 0 ≤ u' → u' ≤ 2 * s → u * ‖y‖⁻¹ ≤ 1 → 2 * E ≤ s * ‖y‖⁻¹ - u * u' →
      -(2 * (t * (σ * ‖r‖ ^ 2)) + 324 * x + 200 * (α * x ^ 2) / E) ≤
        torusRayError L.k L.mom L.Ω (p, y, ζ) := by
  intro ξ u u' s hs hu₀ hu' hu'' huc hgap
  let G := slopeCoreGraph g t f r θ
  let e := pathCoreGradient y
  let c := ‖y‖⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (norm_nonneg y)
  have hG : ContDiffAt ℝ 2 G (0, y) := contDiffAt_slopeCoreGraph hg hy₀ hy t hf
  obtain ⟨hw, hW, -, -⟩ := hsymb.self_of_nhds
  obtain ⟨ζ₀, hnorm, hrate⟩ := torusRayError_core_eq L hp hyR hy hζ hG hsymb
  obtain ⟨sa, sw, sω, sS⟩ := slopeCoreGraph_split (r := r) hg hy₀ hy t hf
  obtain ⟨jw, ja, jω, jH⟩ := slopeOrbit_jets (r := r) hy hf h₁ h₂
  have hwa := abs_fderiv_slopeClock_le (r := r) (g := g) hg hy₀ hy ht hf h₂
  let a := slopeGradient G (0, y)
  let dₜ := slopeMixed G (0, y)
  let S := slopeHessian G (0, y)
  let w := slopeClock G (0, y)
  let W := 1 - kleinPair y a a
  let e₀ := α * x
  change 0 < w at hw
  change 0 < W at hW
  have he₀ : 0 ≤ e₀ := mul_nonneg hα.le hx₀
  have he₁ : e₀ ≤ 1 / 16 := (mul_le_of_le_one_left hx₀ hα₁).trans hx
  have hσ : 0 ≤ σ := (norm_nonneg _).trans h₁
  have hsq (q : Space) : 0 ≤ Real.sqrt (kleinPair y q q) := Real.sqrt_nonneg _
  have hpos (q : Space) : 0 ≤ kleinPair y q q := kleinPair_self_nonneg hy q
  have hee : kleinPair y e e = 1 := kleinPair_pathCoreGradient hy₀ hy
  -- the first jet
  let ρ := t • slopeGradient (slopeOrbit f r θ) (0, y)
  have haρ : a - u • e = ρ := by
    change slopeGradient G (0, y) - _ = _
    rw [sa]
    exact add_sub_cancel_left _ _
  have hρq (q : Space) : |kleinPair y ρ q| ≤ e₀ * Real.sqrt (kleinPair y q q) := by
    change |kleinPair y (t • _) q| ≤ _
    rw [kleinPair_smul_left, abs_mul, abs_of_nonneg ht]
    calc t * |kleinPair y (slopeGradient (slopeOrbit f r θ) (0, y)) q| ≤
          t * (σ * Real.sqrt (kleinPair y q q)) := mul_le_mul_of_nonneg_left (ja q) ht
      _ = t * σ * Real.sqrt (kleinPair y q q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htσ (hsq q)
  have hρρ : kleinPair y ρ ρ ≤ e₀ ^ 2 := by
    have h := (le_abs_self _).trans (hρq ρ)
    have h₃ := Real.sq_sqrt (hpos ρ)
    rw [← h₃] at h ⊢
    rw [Real.sqrt_sq (hsq ρ)] at h
    refine pow_le_pow_left₀ (hsq ρ) ?_ 2
    by_contra! hlt
    have h₄ : 0 < Real.sqrt (kleinPair y ρ ρ) := he₀.trans_lt hlt
    rw [pow_two] at h
    exact (le_of_mul_le_mul_right h h₄).not_gt hlt
  have hωq (q : Space) : |kleinPair y dₜ q| ≤ e₀ * Real.sqrt (kleinPair y q q) := by
    change |kleinPair y (slopeMixed G (0, y)) q| ≤ _
    rw [sω, kleinPair_smul_left, abs_mul, abs_of_nonneg ht]
    calc t * |kleinPair y (slopeMixed (slopeOrbit f r θ) (0, y)) q| ≤
          t * (σ * ‖r‖ * Real.sqrt (kleinPair y q q)) := mul_le_mul_of_nonneg_left (jω q) ht
      _ = t * (σ * ‖r‖) * Real.sqrt (kleinPair y q q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htr (hsq q)
  have hw₁ : |w - 1| ≤ e₀ := by
    have e₁ : w - 1 = t * fderiv ℝ (slopeOrbit f r θ) (0, y) (1, 0) := by
      change slopeClock G (0, y) - 1 = _
      rw [sw]
      ring
    rw [e₁, abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left jw ht).trans htr
  -- the Hessian
  have hHs : ∀ q q', kleinHess S y a q q' = kleinHess S y a q' q :=
    kleinHess_comm (slopeHessian_symm hG) y a
  have hH (q q' : Space) : |kleinHess S y a q q' - (u' * (kleinPair y e q * kleinPair y e q') +
      u * c * (kleinPair y q q' - kleinPair y e q * kleinPair y e q'))| ≤
        e₀ * (Real.sqrt (kleinPair y q q) * Real.sqrt (kleinPair y q' q')) := by
    have e₁ : kleinHess S y a q q' = kleinHess (slopeHessian (slopeRadialGraph g) (0, y)) y
        (slopeGradient (slopeRadialGraph g) (0, y)) q q' +
          t * kleinHess (slopeHessian (slopeOrbit f r θ) (0, y)) y
            (slopeGradient (slopeOrbit f r θ) (0, y)) q q' := by
      change kleinHess (slopeHessian G (0, y)) y (slopeGradient G (0, y)) q q' = _
      rw [sS, sa, ← (slopeRadialGraph_first hg (z := (0, y)) hy₀ hy).1, kleinHess_add,
        kleinHess_smul]
    have e₂ := kleinHess_slopeRadialGraph hg hy₀ hy q q'
    rw [e₁, e₂]
    change |u' * (kleinPair y e q * kleinPair y e q') + u * c * _ + t * _ - _| ≤ _
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht]
    calc t * |kleinHess (slopeHessian (slopeOrbit f r θ) (0, y)) y
          (slopeGradient (slopeOrbit f r θ) (0, y)) q q'| ≤
          t * (σ * (Real.sqrt (kleinPair y q q) * Real.sqrt (kleinPair y q' q'))) :=
        mul_le_mul_of_nonneg_left (jH q q') ht
      _ = t * σ * (Real.sqrt (kleinPair y q q) * Real.sqrt (kleinPair y q' q')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htσ (mul_nonneg (hsq q) (hsq q'))
  -- the dual vector
  let M := kleinPair y a ζ₀ / W
  let U := ζ₀ + M • a
  have hA : kleinPair y a ζ₀ = W * M := by
    change _ = W * (kleinPair y a ζ₀ / W)
    field_simp
  have hB : kleinPair y ζ₀ ζ₀ = W * (1 - M ^ 2) := by
    have h : (W * M) ^ 2 + W * kleinPair y ζ₀ ζ₀ = W ^ 2 := by rw [← hA]; exact hnorm
    refine mul_left_cancel₀ hW.ne' ?_
    linear_combination h
  have haa : kleinPair y a a = 1 - W := (sub_sub_cancel _ _).symm
  let Bf := kleinForm y
  let Hf := kleinHessForm S y a
  have hUU : Bf U U - Bf a U ^ 2 = W := by
    have e₁ : Bf U U = kleinPair y ζ₀ ζ₀ + 2 * M * kleinPair y a ζ₀ + M ^ 2 * kleinPair y a a := by
      simp only [Bf, U, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        kleinForm_apply, kleinPair_comm y ζ₀ a]
      ring
    have e₂ : Bf a U = kleinPair y a ζ₀ + M * kleinPair y a a := by
      simp only [Bf, U, map_add, map_smul, smul_eq_mul, kleinForm_apply]
    rw [e₁, e₂, hA, hB, haa]
    ring
  have hHU : Hf U U - Hf a a = kleinHess S y a ζ₀ ζ₀ + 2 * M * kleinHess S y a a ζ₀ +
      (M ^ 2 - 1) * kleinHess S y a a a := by
    simp only [Hf, U, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      kleinHessForm_apply, hHs ζ₀ a]
    ring
  -- the width
  have hu₁ : u < 1 := by
    have h : u ^ 2 < 1 := by
      have := hα.trans_le hs
      change 0 < 1 - u ^ 2 at this
      linarith only [this]
    exact (sq_lt_one_iff₀ hu₀).mp h
  have haρ' : a = u • e + ρ := by rw [← haρ]; exact (add_sub_cancel _ _).symm
  have hρe : |kleinPair y ρ e| ≤ e₀ := by
    have h := hρq e
    rwa [hee, Real.sqrt_one, mul_one] at h
  have he₂ : e₀ ^ 2 ≤ e₀ / 16 := by
    have := mul_le_mul_of_nonneg_left he₁ he₀
    linarith only [this]
  have hWs : |W - s| ≤ 3 * e₀ := by
    have e₁ : kleinPair y a a = u ^ 2 + 2 * (u * kleinPair y ρ e) + kleinPair y ρ ρ := by
      rw [haρ']
      change kleinForm y (u • e + ρ) (u • e + ρ) = _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        kleinForm_apply, hee, kleinPair_comm y e ρ]
      ring
    have e₂ : W - s = -(2 * (u * kleinPair y ρ e) + kleinPair y ρ ρ) := by
      change 1 - kleinPair y a a - (1 - u ^ 2) = _
      rw [e₁]
      ring
    have h₃ : |u * kleinPair y ρ e| ≤ e₀ := by
      rw [abs_mul, abs_of_nonneg hu₀]
      calc u * |kleinPair y ρ e| ≤ 1 * e₀ := mul_le_mul hu₁.le hρe (abs_nonneg _) zero_le_one
        _ = e₀ := one_mul _
    obtain ⟨h₄, h₅⟩ := abs_le.mp h₃
    have h₆ := hpos ρ
    rw [e₂, abs_neg]
    exact abs_le.mpr ⟨by linarith only [h₄, h₆, he₀], by linarith only [h₅, hρρ, he₂, he₀]⟩
  obtain ⟨hWs₁, hWs₂⟩ := abs_le.mp hWs
  have hWα : α / 2 ≤ W := by
    have h := mul_le_mul_of_nonneg_left hx hα.le
    change α * x ≤ _ at h
    change -(3 * (α * x)) ≤ _ at hWs₁
    linarith only [h, hWs₁, hs, hα]
  have hW₁ : W ≤ 1 := by
    have := hpos a
    linarith only [this, haa]
  obtain ⟨hw₂, hw₃⟩ := abs_le.mp hw₁
  have hw₄ : 1 / 2 ≤ w := by linarith only [hw₂, he₁]
  have hw₅ : w ≤ 2 := by linarith only [hw₃, he₁]
  -- the first two terms of the rate
  let wa := fderiv ℝ (slopeClock G) (0, y) (1, 0)
  have hT₁ : wa / w ≤ 2 * (t * (σ * ‖r‖ ^ 2)) := by
    rw [div_le_iff₀ hw]
    have h₃ := (le_abs_self wa).trans hwa
    have h₄ : 0 ≤ t * (σ * ‖r‖ ^ 2) := by positivity
    have h₅ := mul_le_mul_of_nonneg_left hw₄ h₄
    linarith only [h₃, h₅]
  have hT₂ : 2 * kleinPair y dₜ a / W ≤ 4 * x := by
    rw [div_le_iff₀ hW]
    have h₃ : kleinPair y dₜ a ≤ e₀ := by
      refine (le_abs_self _).trans ((hωq a).trans (mul_le_of_le_one_right he₀ ?_))
      exact Real.sqrt_le_one.mpr (by linarith only [haa, hW])
    have h₄ := mul_le_mul_of_nonneg_left hWα (show 0 ≤ 4 * x by linarith only [hx₀])
    change _ ≤ α * x at h₃
    linarith only [h₃, h₄]
  -- the last term of the rate
  have hBs : ∀ q q', Bf q q' = Bf q' q := kleinPair_comm y
  have hHfs : ∀ q q', Hf q q' = Hf q' q := hHs
  have hρρ' : Bf (a - u • e) (a - u • e) ≤ e₀ ^ 2 := by rw [haρ]; exact hρρ
  have hu'' : u' ≤ 2 := by
    have h : s ≤ 1 := sub_le_self _ (sq_nonneg u)
    linarith only [h, hu'']
  have huc₀ : 0 ≤ u * c := mul_nonneg hu₀ hc
  have hgap' : u * (2 * E) ≤ s * (u * c) - u ^ 2 * u' := by
    have h := mul_le_mul_of_nonneg_left hgap hu₀
    change u * (2 * E) ≤ u * (s * c - u * u') at h
    linarith only [h]
  have hlast : -(320 * x + 200 * (α * x ^ 2) / E) ≤ w / W ^ 2 * (Hf U U - Hf a a) := by
    have hq₀ : 0 ≤ 200 * (α * x ^ 2) / E := by positivity
    rcases le_total u (1 / 2) with hu | hu
    · obtain ⟨h₃, h₄⟩ := core_form_lower_center (B := Bf) (H := Hf) (a := a) (e := e) (U := U)
        (c := c) (W := W) hBs hpos hee hρρ' rfl hW hUU hH he₀ he₁ hu₀ hu hu' hu'' huc₀ huc (by
          have h : 0 ≤ u * (2 * E) := by positivity
          change _ ≤ s * (u * c)
          linarith only [h, hgap'])
      have h₅ : w / W ^ 2 ≤ 8 := by
        rw [div_le_iff₀ (by positivity)]
        have := pow_le_pow_left₀ (by norm_num) h₄ 2
        linarith only [this, hw₅]
      have h₆ : w / W ^ 2 * (40 * e₀) ≤ 8 * (40 * e₀) :=
        mul_le_mul_of_nonneg_right h₅ (by positivity)
      have h₇ : e₀ ≤ x := mul_le_of_le_one_left hx₀ hα₁
      have h₈ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ w / W ^ 2 by positivity)
      linarith only [h₆, h₇, h₈, hq₀]
    · have hg : 0 < E / (2 * W) := by positivity
      have h₃ := core_form_lower_outer (B := Bf) (H := Hf) (a := a) (e := e) (U := U) (c := c)
        (W := W) (g := E / (2 * W)) hBs hpos hHfs hee hρρ' rfl hW hUU hH he₀ he₁ hu hu' hu'' huc₀
        huc hg (by
          have e₁ : E / (2 * W) * W = E / 2 := by field_simp
          have h₄ : E ≤ u * (2 * E) := by
            have := mul_le_mul_of_nonneg_right hu (show 0 ≤ 2 * E by positivity)
            linarith only [this]
          have h₅ : |(W - s) * (u * c + u')| ≤ 3 * e₀ * 3 := by
            rw [abs_mul]
            refine mul_le_mul hWs ?_ (abs_nonneg _) (by positivity)
            rw [abs_of_nonneg (add_nonneg huc₀ hu')]
            linarith only [huc, hu'']
          have h₆ := (abs_le.mp h₅).1
          rw [e₁]
          change 22 * e₀ ≤ E at hxE
          have e₂ : W * (u * c) - (1 - W) * u' =
              s * (u * c) - u ^ 2 * u' + (W - s) * (u * c + u') := by
            change _ = (1 - u ^ 2) * (u * c) - u ^ 2 * u' + (W - (1 - u ^ 2)) * (u * c + u')
            ring
          rw [e₂]
          linarith only [h₄, h₆, hgap', hxE])
      have h₈ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ w / W ^ 2 by positivity)
      have h₉ : w / W ^ 2 * (e₀ * W + 25 * e₀ ^ 2 / (E / (2 * W))) =
          w * (e₀ / W) + w * (50 * e₀ ^ 2 / (E * W)) := by
        field_simp
        ring
      have h₁₀ : e₀ / W ≤ 2 * x := by
        rw [div_le_iff₀ hW]
        have := mul_le_mul_of_nonneg_left hWα (show 0 ≤ 2 * x by linarith only [hx₀])
        change α * x ≤ _
        linarith only [this]
      have h₁₁ : 50 * e₀ ^ 2 / (E * W) ≤ 100 * (α * x ^ 2) / E := by
        rw [div_le_div_iff₀ (by positivity) hE]
        have := mul_le_mul_of_nonneg_left hWα (show 0 ≤ 100 * (α * x ^ 2) * E by positivity)
        change 50 * (α * x) ^ 2 * E ≤ _
        linarith only [this]
      have h₁₂ : w * (e₀ / W) ≤ 2 * (2 * x) :=
        mul_le_mul hw₅ h₁₀ (by positivity) zero_le_two
      have h₁₃ : w * (50 * e₀ ^ 2 / (E * W)) ≤ 2 * (100 * (α * x ^ 2) / E) :=
        mul_le_mul hw₅ h₁₁ (by positivity) zero_le_two
      have e₃ : 200 * (α * x ^ 2) / E = 2 * (100 * (α * x ^ 2) / E) := by ring
      rw [mul_neg, h₉] at h₈
      rw [e₃]
      linarith only [h₈, h₁₂, h₁₃, hx₀]
  rw [hHU] at hlast
  rw [hrate]
  change _ ≤ -(wa / w) - 2 * kleinPair y dₜ a / W + w / W ^ 2 * (kleinHess S y a ζ₀ ζ₀ +
    2 * M * kleinHess S y a a ζ₀ + (M ^ 2 - 1) * kleinHess S y a a a)
  linarith only [hT₁, hT₂, hlast]

end NLW
