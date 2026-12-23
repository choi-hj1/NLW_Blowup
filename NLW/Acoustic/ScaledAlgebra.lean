module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Scalar algebra for the scaled acoustic phase equation

The scalar wave and pairing formulas use `q = T + r` and chart parameter
`α * L`. The angular coefficient `bJ` is a scalar parameter, and angular
inner products are taken on the reference sphere.
-/

public section

namespace NLW

/-- The scalar formula for `w * ((α * L) * q^2 * □a)`.
The arguments `lapG` and `gradGGa` are the angular Laplacian of `G` and
the angular pairing of the gradients of `G` and `G_a`. -/
@[expose] noncomputable def phaseGraphScalarWave
    (α L κ bJ w R H Gκκ Gaκ Gaa lapG gradGGa : ℝ) : ℝ :=
  let d := 1 - α * L * κ
  4 * (α * L) / d - (4 * α * (α * L) * κ / d) * R +
    α * (4 * κ * Gκκ + (4 * (1 - α * κ * R) / w) * Gaκ +
      bJ * lapG - (2 * α * bJ / w) * gradGGa - (α * H / w ^ 2) * Gaa)

/-- The scalar formula for `(α * L) * q^2 * [a,F]`.
Here `gradGF` is the angular inner product of the gradients of `G` and `F`. -/
@[expose] noncomputable def phaseGraphScalarPair
    (α κ bJ w R H Fa Fκ gradGF : ℝ) : ℝ :=
  (α * H / w ^ 2) * Fa - (2 * (1 - α * κ * R) / w) * Fκ + (α * bJ / w) * gradGF

/-- The time derivative of the metric numerator in phase coordinates.
The coefficient `bJ` is independent of phase time. -/
@[expose] noncomputable def phaseGraphScalarMetricDerivA (α κ bJ R Gaκ gradGGa : ℝ) : ℝ :=
  4 * (1 - α * κ * R) * Gaκ - 2 * α * bJ * gradGGa

/-- The logarithm of the Lorentz square in phase coordinates, with
`S = a + α * G` and `q = exp (-S)`. -/
theorem log_phase_graph_metric {H L w : ℝ} (S : ℝ)
    (hH : H ≠ 0) (hL : L ≠ 0) (hw : w ≠ 0) :
    Real.log (H / (L * Real.exp (-S) ^ 2 * w ^ 2)) =
      Real.log H - Real.log L + 2 * S - 2 * Real.log w := by
  have he := pow_ne_zero 2 (Real.exp_ne_zero (-S))
  have hw₂ := pow_ne_zero 2 hw
  rw [Real.log_div hH (mul_ne_zero (mul_ne_zero hL he) hw₂),
    Real.log_mul (mul_ne_zero hL he) hw₂, Real.log_mul hL he,
    Real.log_pow, Real.log_pow, Real.log_exp]
  ring

/-- The scalar differential of `log H - log L + 2 * S - 2 * log w`,
where `L` is constant and `Hd`, `Sd`, and `wd` are the directional
derivatives of `H`, `S`, and `w`. The direction can also be the angular
gradient of `G`, giving the corresponding angular contraction. -/
@[expose] noncomputable def phaseGraphScalarLogMetricDeriv (H w Hd Sd wd : ℝ) : ℝ :=
  Hd / H + 2 * Sd - 2 * wd / w

/-- The exact scalar identity (3.5) of Section 3.1. The three inputs `gradGG`, `gradGGa`, and
`gradGH` are the angular pairings of the gradient of `G` with the gradients of `G`, `G_a`, and `H`,
respectively, where `H` is the function `Ŵ` of (3.3). `Hκ` is the partial derivative of the metric
numerator at fixed phase time. The definitions of the logarithmic differentials use `w_a = α * Gaa`,
`w_κ = α * Gaκ`, and the angular pairing of the gradient of `G` with the gradient of `w` equal to `α
* gradGGa`. The sole chart divisor here is `1 - α * L * κ`, so the identity includes `κ = 0`. -/
theorem scaled_acoustic_phase_algebra
    {α L κ bJ q δ Ga Gκ Gκκ Gaκ Gaa lapG gradGG gradGGa Hκ gradGH : ℝ}
    (hα : α ≠ 0) (hL : L ≠ 0) (hq : q ≠ 0) (hd : 1 - α * L * κ ≠ 0) :
    let w := 1 + α * Ga
    let R := 2 * Gκ
    let H := 2 * R - α * κ * R ^ 2 - α * bJ * gradGG
    w ≠ 0 → H ≠ 0 →
    let Ha := phaseGraphScalarMetricDerivA α κ bJ R Gaκ gradGGa
    let logMa := phaseGraphScalarLogMetricDeriv H w Ha w (α * Gaa)
    let logMκ := phaseGraphScalarLogMetricDeriv H w Hκ (α * Gκ) (α * Gaκ)
    let gradGLogM := phaseGraphScalarLogMetricDeriv H w gradGH (α * gradGG) (α * gradGGa)
    let M := H / (L * q ^ 2 * w ^ 2)
    let wave := phaseGraphScalarWave α L κ bJ w R H Gκκ Gaκ Gaa lapG gradGGa /
      (w * ((α * L) * q ^ 2))
    let pair := phaseGraphScalarPair α κ bJ w R H logMa logMκ gradGLogM /
      ((α * L) * q ^ 2)
    let Bδ := (wave + α * pair) / M + (1 + 2 * α) * δ
    H * Bδ / (2 * w) =
      κ * (2 * Gκκ) + (bJ / 2) * lapG + 2 * L / (1 - α * L * κ) +
        (α - 2 * α * L * κ / (1 - α * L * κ)) * R -
        (1 - α * κ * R) * (Hκ / H) + (α * bJ / (2 * H)) * gradGH +
        ((1 + 2 * α) / 2) * (Ha / w - H * (α * Gaa) / w ^ 2 + δ * (H / w)) := by
  intro w R H hw hH Ha logMa logMκ gradGLogM M wave pair Bδ
  let W := phaseGraphScalarWave α L κ bJ w R H Gκκ Gaκ Gaa lapG gradGGa
  let P := phaseGraphScalarPair α κ bJ w R H logMa logMκ gradGLogM
  have hscale : H * Bδ / (2 * w) =
      W / (2 * α) + (w / 2) * P + ((1 + 2 * α) / 2) * (δ * (H / w)) := by
    change H * ((W / (w * ((α * L) * q ^ 2)) + α * (P / ((α * L) * q ^ 2))) /
        (H / (L * q ^ 2 * w ^ 2)) + (1 + 2 * α) * δ) / (2 * w) = _
    field_simp [hα, hL, hq, hw, hH]
  have hwave : W / (2 * α) =
      κ * (2 * Gκκ) + (bJ / 2) * lapG + 2 * L / (1 - α * L * κ) -
        (2 * α * L * κ / (1 - α * L * κ)) * R +
        (Ha / w - H * (α * Gaa) / w ^ 2) / 2 := by
    dsimp only [W, phaseGraphScalarWave, Ha, phaseGraphScalarMetricDerivA]
    field_simp [hα, hw, hd]
    ring
  have hmetric : H - (1 - α * κ * R) * R + α * bJ * gradGG = R := by
    dsimp only [H]
    ring
  have hpair : (w / 2) * P =
      α * R - (1 - α * κ * R) * (Hκ / H) + (α * bJ / (2 * H)) * gradGH +
        α * (Ha / w - H * (α * Gaa) / w ^ 2) := by
    calc
      (w / 2) * P =
          α * (H - (1 - α * κ * R) * R + α * bJ * gradGG) -
            (1 - α * κ * R) * (Hκ / H) + (α * bJ / (2 * H)) * gradGH +
            α * (Ha / w - H * (α * Gaa) / w ^ 2) := by
        dsimp only [P, phaseGraphScalarPair, logMa, logMκ, gradGLogM,
          phaseGraphScalarLogMetricDeriv, Ha, phaseGraphScalarMetricDerivA]
        have hR : α * Gκ = α * R / 2 := by
          dsimp only [R]
          ring
        rw [hR]
        field_simp [hw, hH]
        ring
      _ = _ := by rw [hmetric]
  rw [hscale, hwave, hpair]
  ring

end NLW
