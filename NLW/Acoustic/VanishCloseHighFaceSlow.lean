module

public import NLW.Acoustic.VanishCloseHighFaceDerivative
public import NLW.Acoustic.VanishCloseTransportWindow

import all NLW.Acoustic.VanishCloseHighFaceDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow derivative of the signed equation in the compact chart

Section 8.7, (8.13) on the face `k = ∞`: the time derivative of the test, its bracket with the
momentum and the damping add up to the chart function `highChartSlow`. The time derivative of the
scale of the relative magnitude is `h' = -(δ + ν) h`, where `ν` is the logarithmic derivative of the
logarithmic scale `N`.

* `vanishCloseRootSymbol_eq`, `vanishCloseDriftSymbol_eq`: the symbols of the balances.
* `vanishCloseDampingSymbol_eq`: the material rate in the chart.
* `highSlow_test`: the slow symbol.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {b : Fin 3 → Fin 3 → FT → ℝ} {B : FT → Space}

/-- The root symbol of the balances is the root of the metric at a fixed time. -/
theorem vanishCloseRootSymbol_eq (p : PT) : vanishCloseRootSymbol b p = highRootAt b p.1 p.2 := by
  unfold vanishCloseRootSymbol graphMetricRoot graphMetricQuadratic highRootAt HighChart.quad
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := Real.two_pi_pos.ne'
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp

/-- The drift symbol of the balances is the momentum at a fixed time. -/
theorem vanishCloseDriftSymbol_eq (p : PT) :
    vanishCloseDriftSymbol B p = highMomentumAt B p.1 p.2 := rfl

variable {θ : TorusPhase} {h R ν r t : ℝ}

/-- The material rate and the shift in the chart. The metric is symmetric. -/
theorem vanishCloseDampingSymbol_eq (hsym : ∀ i j z, b i j z = b j i z) (hr : 0 < r) (d : ℝ)
    {w : Space × Space} (hw : 0 < 1 + HighChart.quad (fun i j ↦ b i j (t, w.1)) (r • w.2)) :
    vanishCloseDampingSymbol b B d (t, w.1, r • w.2) =
      (highChartAt b B θ h R ν r t w).rate - 2 * d := by
  let g := highChartAt b B θ h R ν r t w
  have hl : highRootAt b t (w.1, r • w.2) = r * g.length := highRootAt_eq hr w
  have hl₀ : 0 < g.length := pos_of_mul_pos_right (hl ▸ Real.sqrt_pos.mpr hw) hr.le
  unfold vanishCloseDampingSymbol graphJoinMaterialRate
  congr 1
  have hroot : graphMetricRoot (fun i j x ↦ b i j (t, x)) w.1 ((2 * Real.pi)⁻¹ • r • w.2) =
      r * g.length := (vanishCloseRootSymbol_eq (b := b) (t, w.1, r • w.2)).trans hl
  change (∑ i, ∑ j, graphJoinMaterialMatrix b B i j (t, w.1) * ((r • w.2) i * (r • w.2) j)) /
    graphMetricRoot (fun i j x ↦ b i j (t, x)) w.1 ((2 * Real.pi)⁻¹ • r • w.2) ^ 2 = g.rate
  rw [hroot]
  let βt (i j : Fin 3) := fderiv ℝ (b i j) (t, w.1) (1, 0)
  let βy (k i j : Fin 3) := fderiv ℝ (b i j) (t, w.1) (0, eb k)
  let dB (k : Fin 3) : Space := fderiv ℝ B (t, w.1) (0, eb k)
  let v := B (t, w.1)
  have hv : ((1 : ℝ), v) = (1, 0) + ∑ k, v k • ((0 : ℝ), eb k) := by
    have hs : v = ∑ k, v k • eb k := by
      refine (((eb).sum_repr' v).symm).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      congr 1
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      simp
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add]
      exact hs
  have hD (i j : Fin 3) : fderiv ℝ (b i j) (t, w.1) (1, v) = βt i j + ∑ k, v k * βy k i j := by
    rw [hv, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  have hfib (k : Fin 3) : g.fiber k = (∑ j, b k j (t, w.1) * w.2 j) / g.length := by
    have h₁ : g.fiber k = (∑ j, (b k j (t, w.1) + b j k (t, w.1)) * w.2 j) / (2 * g.length) :=
      coord_vector _ k
    rw [h₁, div_eq_div_iff (by positivity) hl₀.ne', Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j k]
    ring
  have hmom : ⟪g.momentum, g.fiber⟫_ℝ =
      (∑ k, ⟪dB k, w.2⟫_ℝ * ∑ j, b k j (t, w.1) * w.2 j) / g.length := by
    have h₁ : ⟪g.momentum, g.fiber⟫_ℝ = ∑ k, ⟪dB k, w.2⟫_ℝ * g.fiber k := inner_vector _ _
    rw [h₁, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hfib, mul_div_assoc]
  have hbase : ⟪v, g.base⟫_ℝ = (∑ k, v k * HighChart.quad (βy k) w.2) / (2 * g.length) := by
    have h₁ : ⟪g.base, v⟫_ℝ = ∑ k, HighChart.quad (βy k) w.2 / (2 * g.length) * v k :=
      inner_vector _ _
    rw [real_inner_comm, h₁, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hnum : (∑ i, ∑ j, graphJoinMaterialMatrix b B i j (t, w.1) * ((r • w.2) i * (r • w.2) j)) =
      r ^ 2 * (HighChart.quad βt w.2 / 2 + (∑ k, v k * HighChart.quad (βy k) w.2) / 2 -
        ∑ k, ⟪dB k, w.2⟫_ℝ * ∑ j, b k j (t, w.1) * w.2 j) := by
    have hin (k : Fin 3) : ⟪dB k, w.2⟫_ℝ = ∑ j, dB k j * w.2 j := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hm (i j : Fin 3) : graphJoinMaterialMatrix b B i j (t, w.1) =
        1 / 2 * (βt i j + ∑ k, v k * βy k i j) - ∑ k, b k i (t, w.1) * dB k j := by
      rw [← hD]
      rfl
    simp only [hm, hin, HighChart.quad, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [hnum]
  change _ = (HighChart.quad βt w.2 / (2 * g.length) + ⟪v, g.base⟫_ℝ - ⟪g.momentum, g.fiber⟫_ℝ) /
    g.length
  rw [hmom, hbase]
  field_simp

/-- The time derivative of the root of the metric at a fixed position and covector. -/
theorem hasDerivAt_highRootAt (hb : ∀ i j, Differentiable ℝ (b i j)) (hr : 0 < r)
    {w : Space × Space} (hw : 0 < 1 + HighChart.quad (fun i j ↦ b i j (t, w.1)) (r • w.2)) :
    let g := highChartAt b B θ h R ν r t w
    HasDerivAt (fun s ↦ highRootAt b s (w.1, r • w.2))
      (r * (HighChart.quad g.1.2.2.1 w.2 / (2 * g.length))) t := by
  intro g
  have hβ (i j : Fin 3) : HasDerivAt (fun s ↦ b i j (s, w.1)) (fderiv ℝ (b i j) (t, w.1) (1, 0)) t :=
    ((hb i j) (t, w.1)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w.1))
  have hq : HasDerivAt (fun s ↦ 1 + HighChart.quad (fun i j ↦ b i j (s, w.1)) (r • w.2))
      (HighChart.quad g.1.2.2.1 (r • w.2)) t := by
    refine HasDerivAt.const_add _ ?_
    unfold HighChart.quad
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hβ i j).mul_const _
  refine (hq.sqrt hw.ne').congr_deriv ?_
  change HighChart.quad g.1.2.2.1 (r • w.2) / (2 * highRootAt b t (w.1, r • w.2)) = _
  rw [quad_smul, show highRootAt b t (w.1, r • w.2) = r * g.length from highRootAt_eq hr w,
    show 2 * (r * g.length) = r * (2 * g.length) by ring, pow_two, mul_assoc,
    mul_div_mul_left _ _ hr.ne', mul_div_assoc]

/-- Section 8.7, (8.13) on the face `k = ∞`: the time derivative of the test at a fixed position and
covector, its bracket with the momentum and the damping add up to the chart function
`highChartSlow`. The phases rotate with the rates `Ω`, and the scale `η` of the relative magnitude
has the logarithmic derivative `-(δ + ν)`. -/
theorem highSlow_test {ϑ : ℝ → TorusPhase} {η : ℝ → ℝ} {Ω : ℝ × ℝ} {δ : ℝ}
    (hϑ : HasDerivAt ϑ (torusAngularVelocity Ω (ϑ t)) t) (hη : HasDerivAt η ((-δ - ν) * η t) t)
    (hη₀ : 0 < η t) (hb : ∀ i j, Differentiable ℝ (b i j)) (hB : Differentiable ℝ B)
    (hsym : ∀ i j z, b i j z = b j i z) (hR : 0 < R) (hr : 0 < r) {c : ℝ} (hc : 0 < c)
    {f : RayR → ℝ} (hf : Differentiable ℝ f) (d : ℝ) {w : Space × Space} (hx : w.2 ≠ 0)
    (hw : 0 < 1 + HighChart.quad (fun i j ↦ b i j (t, w.1)) (r • w.2)) :
    let P (s : ℝ) := vanishCloseHighProduct (vanishCloseFrequencyCutoff R) f (ϑ s) (c * η s)
      (highRootAt b s)
    ∃ D, HasDerivAt (fun s ↦ P s (w.1, r • w.2)) D t ∧
      D + vanishCloseHighPoisson (highMomentumAt B t) (P t) (w.1, r • w.2) +
        vanishCloseDampingSymbol b B d (t, w.1, r • w.2) * P t (w.1, r • w.2) =
          highChartSlow c Ω δ d f (highChartAt b B (ϑ t) (η t) R ν r t w) := by
  intro P
  let g := highChartAt b B (ϑ t) (η t) R ν r t w
  have hΛ₀ : 0 < highRootAt b t (w.1, r • w.2) := Real.sqrt_pos.mpr hw
  have hl : highRootAt b t (w.1, r • w.2) = r * g.length := highRootAt_eq hr w
  have hl₀ : 0 < g.length := pos_of_mul_pos_right (hl ▸ hΛ₀) hr.le
  have hΛ := hasDerivAt_highRootAt (B := B) (θ := ϑ t) (h := η t) (R := R) (ν := ν) hb hr hw
  have hd : 0 < 1 + c * η t * highRootAt b t (w.1, r • w.2) := by positivity
  have ha := (hη.const_mul c).mul hΛ
  have hq₁ : HasDerivAt (fun s ↦ c * η s * highRootAt b s (w.1, r • w.2) /
      (1 + c * η s * highRootAt b s (w.1, r • w.2))) (g.radius c * (1 - g.radius c) *
        (-δ - ν + HighChart.quad g.1.2.2.1 w.2 / (2 * g.length) / g.length)) t := by
    refine (ha.div (ha.const_add 1) hd.ne').congr_deriv ?_
    rw [show g.radius c = _ from highChartAt_radius hη₀ hr c w]
    simp only [Pi.mul_apply]
    rw [hl]
    have hd' : 0 < 1 + c * η t * (r * g.length) := hl ▸ hd
    change ((c * ((-δ - ν) * η t) * (r * g.length) + c * η t *
      (r * (HighChart.quad g.1.2.2.1 w.2 / (2 * g.length)))) * (1 + c * η t * (r * g.length)) -
        c * η t * (r * g.length) * (c * ((-δ - ν) * η t) * (r * g.length) + c * η t *
          (r * (HighChart.quad g.1.2.2.1 w.2 / (2 * g.length))))) /
            (1 + c * η t * (r * g.length)) ^ 2 = _
    generalize HighChart.quad g.1.2.2.1 w.2 / (2 * g.length) = u
    field_simp
  have hq : HasDerivAt (fun s ↦ (ϑ s, w.1, c * η s * highRootAt b s (w.1, r • w.2) /
      (1 + c * η s * highRootAt b s (w.1, r • w.2)), ‖r • w.2‖⁻¹ • (r • w.2)))
      (torusAngularVelocity Ω (ϑ t), (0 : Space), g.radius c * (1 - g.radius c) *
        (-δ - ν + HighChart.quad g.1.2.2.1 w.2 / (2 * g.length) / g.length), (0 : Space)) t :=
    hϑ.prodMk ((hasDerivAt_const t w.1).prodMk (hq₁.prodMk (hasDerivAt_const t _)))
  have hp : (ϑ t, w.1, c * η t * highRootAt b t (w.1, r • w.2) /
      (1 + c * η t * highRootAt b t (w.1, r • w.2)), ‖r • w.2‖⁻¹ • (r • w.2)) = g.point c := by
    change _ = (ϑ t, w.1, g.radius c, ‖w.2‖⁻¹ • w.2)
    rw [highChartAt_direction hr, highChartAt_radius hη₀ hr]
  have hF := ((hf (ϑ t, w.1, c * η t * highRootAt b t (w.1, r • w.2) /
    (1 + c * η t * highRootAt b t (w.1, r • w.2)), ‖r • w.2‖⁻¹ • (r • w.2))).hasFDerivAt.comp_hasDerivAt
      t hq).const_mul (vanishCloseFrequencyCutoff R (r • w.2))
  refine ⟨_, hF, ?_⟩
  obtain ⟨-, hBf, hBb⟩ := highMomentumAt_gradients (b := b) (θ := ϑ t) (h := η t) (R := R) (ν := ν)
    (r := r) (t := t) hB w
  have hbr := highPoisson_test (B := B) (θ := ϑ t) (ν := ν) hb hη₀ hR hr hc hf hx hw hBf hBb
  have hPt : P t (w.1, r • w.2) = g.cutoff * f (g.point c) :=
    (highChartAt_test (b := b) (B := B) (ν := ν) (t := t) hη₀ hR hr c f w).symm
  have hcut : vanishCloseFrequencyCutoff R (r • w.2) = g.cutoff :=
    (highChartAt_cutoff hR hr w).symm
  rw [hp, hcut, hPt, show vanishCloseHighPoisson (highMomentumAt B t) (P t) (w.1, r • w.2) = _ from hbr,
    vanishCloseDampingSymbol_eq (θ := ϑ t) (h := η t) (R := R) (ν := ν) hsym hr d hw]
  let A := fderiv ℝ f (g.point c)
  let v := B (t, w.1)
  have hsum : (torusAngularVelocity Ω (ϑ t), (0 : Space), g.radius c * (1 - g.radius c) *
      (-δ - ν + HighChart.quad g.1.2.2.1 w.2 / (2 * g.length) / g.length), (0 : Space)) +
      ((0 : TorusPhase), v, g.radius c * (1 - g.radius c) *
        ((⟪v, g.base⟫_ℝ - ⟪g.momentum, g.fiber⟫_ℝ) / g.length), -g.turn g.momentum) =
      (torusAngularVelocity Ω (ϑ t), v, g.radius c * (1 - g.radius c) * (-δ - ν + g.rate),
        -g.turn g.momentum) := by
    refine Prod.ext (add_zero _) (Prod.ext (zero_add _) (Prod.ext ?_ (zero_add _)))
    change g.radius c * (1 - g.radius c) *
      (-δ - ν + HighChart.quad g.1.2.2.1 w.2 / (2 * g.length) / g.length) +
        g.radius c * (1 - g.radius c) *
          ((⟪v, g.base⟫_ℝ - ⟪g.momentum, g.fiber⟫_ℝ) / g.length) = g.radius c * (1 - g.radius c) *
      (-δ - ν + (HighChart.quad g.1.2.2.1 w.2 / (2 * g.length) + ⟪v, g.base⟫_ℝ -
        ⟪g.momentum, g.fiber⟫_ℝ) / g.length)
    ring
  have hA := congrArg A hsum
  rw [map_add] at hA
  change g.cutoff * A _ + (g.cutoff * A (0, v, g.radius c * (1 - g.radius c) *
    ((⟪v, g.base⟫_ℝ - ⟪g.momentum, g.fiber⟫_ℝ) / g.length), -g.turn g.momentum) -
      f (g.point c) * g.cutoffDeriv g.momentum) + (g.rate - 2 * d) * (g.cutoff * f (g.point c)) =
    g.cutoff * A (torusAngularVelocity Ω (ϑ t), v, g.radius c * (1 - g.radius c) *
      (-δ - ν + g.rate), -g.turn g.momentum) - f (g.point c) * g.cutoffDeriv g.momentum +
        (g.rate - 2 * d) * (g.cutoff * f (g.point c))
  rw [← hA]
  ring

end NLW
