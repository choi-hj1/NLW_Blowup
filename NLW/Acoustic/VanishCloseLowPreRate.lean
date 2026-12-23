module

public import NLW.Acoustic.VanishCloseLowPreOrder

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow time derivative of the divided tests

Step 1 of the proof of Lemma 8.11, orthogonality of the low fields. When a pairing of the low fields
is differentiated in time, the slow phase, the scale `H` and the metric inside the test produce an
error of order `-1`. With `λ_t / λ = m`, the derivative of `λ⁻¹ G(p, y, ξ / |ξ|, H λ)` is `λ⁻¹ (-m G
+ G_p [p'] + (m - δ) k G_k)`, and `m` is a smooth function of `λ⁻¹`, of the direction and of `(p,
p')`. So the derivative is a divided test for the parameter `(p, p')`, and its bounds are those of
`exists_vanishCloseLowOrderTest_amplitude_bounds`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The smooth function which is `1 / a` for `a ≥ c`. -/
private def lowRateInv (c a : ℝ) : ℝ := Real.smoothTransition ((a - c / 2) / (c / 2)) / a

private theorem contDiff_lowRateInv {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (lowRateInv c) := by
  refine contDiff_iff_contDiffAt.mpr fun a ↦ ?_
  have hs : ContDiff ℝ ∞ fun a : ℝ ↦ Real.smoothTransition ((a - c / 2) / (c / 2)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  rcases le_or_gt a 0 with ha | ha
  · have hz : lowRateInv c =ᶠ[𝓝 a] fun _ ↦ 0 := by
      filter_upwards [eventually_lt_nhds (ha.trans_lt (half_pos hc))] with b hb
      rw [lowRateInv, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [hb]) (half_pos hc).le), zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · exact hs.contDiffAt.div contDiffAt_id ha.ne'

private theorem lowRateInv_eq {c a : ℝ} (hc : 0 < c) (ha : c ≤ a) : lowRateInv c a = a⁻¹ := by
  rw [lowRateInv, Real.smoothTransition.one_of_one_le, one_div]
  rw [one_le_div (half_pos hc)]
  linarith only [ha]

/-- The logarithmic rate `λ_t / λ` as a function of `(p, p')`, the direction and `λ⁻¹`. -/
def vanishCloseLowRootRate (B : P × Space → Space →L[ℝ] Space) (c : ℝ)
    (x : (P × P) × Space × Space × (ℝ × ℝ)) : ℝ :=
  lowRateInv c ⟪x.2.2.1, B (x.1.1, x.2.1) x.2.2.1⟫_ℝ * (1 - x.2.2.2.2 ^ 2) *
    ⟪x.2.2.1, fderiv ℝ B (x.1.1, x.2.1) (x.1.2, 0) x.2.2.1⟫_ℝ / 2

/-- The symbol of the slow time derivative of a divided test. -/
def vanishCloseLowRate (B : P × Space → Space →L[ℝ] Space) (c δ : ℝ)
    (G : P × Space × Space × ℝ → ℂ) (x : (P × P) × Space × Space × (ℝ × ℝ)) : ℂ :=
  -((vanishCloseLowRootRate B c x : ℝ) : ℂ) * G (x.1.1, x.2.1, x.2.2.1, x.2.2.2.1) +
    fderiv ℝ G (x.1.1, x.2.1, x.2.2.1, x.2.2.2.1)
      (x.1.2, 0, 0, (vanishCloseLowRootRate B c x - δ) * (x.2.2.2.1 * (1 - x.2.2.2.1)))

theorem contDiff_vanishCloseLowRate {B : P × Space → Space →L[ℝ] Space} (hB : ContDiff ℝ ∞ B)
    {c : ℝ} (hc : 0 < c) (δ : ℝ) {G : P × Space × Space × ℝ → ℂ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (vanishCloseLowRate B c δ G) := by
  have h₁ : ContDiff ℝ ∞ fun x : (P × P) × Space × Space × (ℝ × ℝ) ↦ x.1.1 := by fun_prop
  have h₂ : ContDiff ℝ ∞ fun x : (P × P) × Space × Space × (ℝ × ℝ) ↦ x.1.2 := by fun_prop
  have h₃ : ContDiff ℝ ∞ fun x : (P × P) × Space × Space × (ℝ × ℝ) ↦ x.2.1 := by fun_prop
  have h₄ : ContDiff ℝ ∞ fun x : (P × P) × Space × Space × (ℝ × ℝ) ↦ x.2.2.1 := by fun_prop
  have h₅ : ContDiff ℝ ∞ fun x : (P × P) × Space × Space × (ℝ × ℝ) ↦ x.2.2.2.1 := by fun_prop
  have h₆ : ContDiff ℝ ∞ fun x : (P × P) × Space × Space × (ℝ × ℝ) ↦ x.2.2.2.2 := by fun_prop
  have hBx := (hB.comp (h₁.prodMk h₃)).clm_apply h₄
  have hB' := (((hB.fderiv_right (m := ∞) (by simp)).comp (h₁.prodMk h₃)).clm_apply
    (h₂.prodMk (contDiff_const (c := (0 : Space))))).clm_apply h₄
  have hm : ContDiff ℝ ∞ (vanishCloseLowRootRate B c) :=
    ((((contDiff_lowRateInv hc).comp (h₄.inner ℝ hBx)).mul (contDiff_const.sub (h₆.pow 2))).mul
      (h₄.inner ℝ hB')).div_const 2
  have hx := h₁.prodMk (h₃.prodMk (h₄.prodMk h₅))
  exact ((Complex.ofRealCLM.contDiff.comp hm).neg.mul (hG.comp hx)).add
    (((hG.fderiv_right (m := ∞) (by simp)).comp hx).clm_apply (h₂.prodMk (contDiff_const.prodMk
      (contDiff_const.prodMk ((hm.sub contDiff_const).mul (h₅.mul (contDiff_const.sub h₅)))))))

/-- The time derivative of a divided test along a moving parameter and a scale with
`H' = -δ H` is the divided test of `vanishCloseLowRate`. -/
theorem hasDerivAt_vanishCloseLowOrderTest {B : P × Space → Space →L[ℝ] Space}
    (hB : ContDiff ℝ ∞ B) {c δ : ℝ} (hc : 0 < c) {G : P × Space × Space × ℝ → ℂ}
    (hG : ContDiff ℝ ∞ G) (χ ρ : Space → ℂ) (hρ : ρ 0 = 0) {p : ℝ → P} {p' : P} {H : ℝ → ℝ} {t : ℝ}
    (hp : HasDerivAt p p' t) (hH : HasDerivAt H (-δ * H t) t) (hH₀ : 0 < H t)
    (hEll : ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p t, y) v⟫_ℝ) (ξ y : Space) :
    HasDerivAt (fun s ↦ vanishCloseLowOrderTest B χ ρ
        (fun x ↦ G (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) (p s) (H s) ξ y)
      (vanishCloseLowOrderTest (fun w : (P × P) × Space ↦ B (w.1.1, w.2)) χ ρ
        (vanishCloseLowRate B c δ G) (p t, p') (H t) ξ y) t := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [vanishCloseLowOrderTest, hρ, zero_mul]
    exact hasDerivAt_const t 0
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let d := ‖ξ‖⁻¹ • ξ
  have hd : ‖ξ‖ • d = ξ := smul_inv_smul₀ hn.ne' ξ
  have hd₁ : ‖d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hn).le, inv_mul_cancel₀ hn.ne']
  let B' := fderiv ℝ B (p t, y) (p', 0)
  let r (s : ℝ) := vanishCloseLowRoot B (p s) ξ y
  let a := ⟪d, B (p t, y) d⟫_ℝ
  let b := ⟪d, B' d⟫_ℝ
  have ha : c ≤ a := by simpa only [hd₁, one_pow, mul_one] using hEll y d
  have ha₀ : 0 < a := hc.trans_le ha
  have hq (L : Space →L[ℝ] Space) : ⟪ξ, L ξ⟫_ℝ = ‖ξ‖ ^ 2 * ⟪d, L d⟫_ℝ := by
    conv_lhs => rw [← hd]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have hsq : 0 < 1 + ⟪ξ, B (p t, y) ξ⟫_ℝ := by
    rw [hq]
    positivity
  have hr₀ : 0 < r t := Real.sqrt_pos.mpr hsq
  have hr₂ : r t ^ 2 = 1 + ‖ξ‖ ^ 2 * a := by
    rw [show r t = Real.sqrt (1 + ⟪ξ, B (p t, y) ξ⟫_ℝ) from rfl, Real.sq_sqrt hsq.le, hq]
  let m := vanishCloseLowRootRate B c ((p t, p'), y, d, (H t * r t / (1 + H t * r t), (r t)⁻¹))
  have hm : m = ‖ξ‖ ^ 2 * b / (2 * r t ^ 2) := by
    change lowRateInv c a * (1 - (r t)⁻¹ ^ 2) * b / 2 = _
    have h : (1 - (r t)⁻¹ ^ 2) = ‖ξ‖ ^ 2 * a / r t ^ 2 := by
      rw [inv_pow, eq_div_iff (pow_pos hr₀ 2).ne', sub_mul, inv_mul_cancel₀ (pow_pos hr₀ 2).ne',
        one_mul, hr₂]
      ring
    rw [lowRateInv_eq hc ha, h]
    field_simp
  have hBt : HasDerivAt (fun s ↦ B (p s, y)) B' t :=
    ((hB.differentiable (by simp)) (p t, y)).hasFDerivAt.comp_hasDerivAt t
      (hp.prodMk (hasDerivAt_const t y))
  have hin : HasDerivAt (fun s ↦ 1 + ⟪ξ, B (p s, y) ξ⟫_ℝ) ⟪ξ, B' ξ⟫_ℝ t := by
    have h₁ : HasDerivAt (fun s ↦ B (p s, y) ξ) (B' ξ) t := by
      simpa only [map_zero, add_zero] using hBt.clm_apply (hasDerivAt_const t ξ)
    have h₂ := ((hasDerivAt_const t ξ).inner ℝ h₁).const_add 1
    simpa only [inner_zero_left, add_zero] using h₂
  have hr : HasDerivAt r (m * r t) t := by
    have h := hin.sqrt hsq.ne'
    refine h.congr_deriv ?_
    change ⟪ξ, B' ξ⟫_ℝ / (2 * r t) = m * r t
    rw [hm, hq]
    change ‖ξ‖ ^ 2 * b / (2 * r t) = _
    field_simp
  have hk : HasDerivAt (fun s ↦ H s * r s) ((m - δ) * (H t * r t)) t :=
    (hH.mul hr).congr_deriv (by ring)
  have hk₀ : 0 < 1 + H t * r t := add_pos one_pos (mul_pos hH₀ hr₀)
  have hu : HasDerivAt (fun s ↦ H s * r s / (1 + H s * r s))
      ((m - δ) * (H t * r t / (1 + H t * r t) * (1 - H t * r t / (1 + H t * r t)))) t := by
    refine (hk.div (hk.const_add 1) hk₀.ne').congr_deriv ?_
    field_simp
  have hi : HasDerivAt (fun s ↦ (r s)⁻¹) (-m * (r t)⁻¹) t := by
    refine (hr.inv hr₀.ne').congr_deriv ?_
    field_simp
  have hGt : HasDerivAt (fun s ↦ G (p s, y, d, H s * r s / (1 + H s * r s)))
      (fderiv ℝ G (p t, y, d, H t * r t / (1 + H t * r t)) (p', 0, 0,
        (m - δ) * (H t * r t / (1 + H t * r t) * (1 - H t * r t / (1 + H t * r t))))) t :=
    ((hG.differentiable (by simp)) (p t, y, d, H t * r t / (1 + H t * r t))).hasFDerivAt
      |>.comp_hasDerivAt t (hp.prodMk ((hasDerivAt_const t y).prodMk
        ((hasDerivAt_const t d).prodMk hu)))
  have h := ((hi.ofReal_comp.mul hGt).const_mul (χ y)).const_mul (ρ ξ)
  refine h.congr_deriv ?_
  change _ = ρ ξ * (χ y * ((((r t)⁻¹ : ℝ) : ℂ) * (-((m : ℝ) : ℂ) * G (p t, y, d,
    H t * r t / (1 + H t * r t)) + fderiv ℝ G (p t, y, d, H t * r t / (1 + H t * r t)) (p', 0, 0,
      (m - δ) * (H t * r t / (1 + H t * r t) * (1 - H t * r t / (1 + H t * r t)))))))
  push_cast
  ring

end NLW
