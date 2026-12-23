module

public import NLW.Scalar.LevelGapTransportErrorBounds
public import NLW.Scalar.LevelGapPhysicalLowerBound

import all NLW.Scalar.LevelAdjointNormComparison
import all NLW.Scalar.LevelGapStrongDerivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Lower-source cost at a level gap

Proof of Lemma 9.4 (scalar level gap). The absorption theorem
`integral_scheduled_gap_signed_annular_squares_le_of_absorbed` consumes a pointwise bound for the
lower-source error row `W t * (⟪u, Q z⟫ + ⟪z, Q u⟫)`. This module produces it for the actual
physical Hill pair `z` of a compact adjoint test and the actual lower-order source rows `u`, from
`level_gap_physical_weighted_lower_source_pairings`, `exists_level_gap_physical_lower_source_slice`
and `level_gap_density_norms_eq_annular_tail`. The stage budget depends only on the level and the
active count; it is chosen after the drift jets (hence after `h`) and after the moment constants `L₀
L₁ D₀ D₁` of the block and of the potential, before the time and the test. So the budget is not
independent of `h` and the drift data; it is chosen after them. -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

private theorem spacetime_slice_eq_schwartz_toLp {p : 𝓢(ST, ℂ)} {s : Sc} {a : ℝ}
    (hp : ∀ y, p (a, y) = s y) : spacetimeSchwartzSliceL2 p a = s.toLp 2 volume := by
  apply Lp.ext
  have h : (fun y ↦ p (a, y)) =ᵐ[volume] (s : Space → ℂ) := .of_forall hp
  exact (memLp_spacetimeSchwartz_slice p a).coeFn_toLp.trans
    (h.trans (s.coeFn_toLp two_ne_zero volume).symm)

private theorem envelope_norm_moment_le {A : Space → ℝ} (hAm : Measurable A)
    (hA : ∀ z, 0 ≤ A z) {d k : ℕ} (hk : k ≤ d)
    (hi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ d) Σ) :
    Integrable (fun z ↦ ‖z‖ ^ k * A z) Σ ∧
      (∫ z, ‖z‖ ^ k * A z ∂Σ) ≤ ∫ z, A z * (1 + ‖z‖) ^ d ∂Σ := by
  have hle (z : Space) : ‖z‖ ^ k * A z ≤ A z * (1 + ‖z‖) ^ d := by
    have h1 : ‖z‖ ^ k ≤ (1 + ‖z‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg z) (by linarith) k
    have h2 : (1 + ‖z‖) ^ k ≤ (1 + ‖z‖) ^ d :=
      pow_le_pow_right₀ (by linarith [norm_nonneg z]) hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (hA z)
  have hm : Measurable (fun z ↦ ‖z‖ ^ k * A z) :=
    (continuous_norm.measurable.pow_const k).mul hAm
  have hint : Integrable (fun z ↦ ‖z‖ ^ k * A z) Σ :=
    hi.mono' hm.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z) k) (hA z))]
      exact hle z)
  exact ⟨hint, integral_mono hint hi hle⟩

/-- Proof of Lemma 9.4 (scalar level gap), per-time amplitude envelope of the physical Weyl block.
If, at a fixed time `t`, the entries of the physical Hill profile minus their exterior value are
smooth in space, supported in a fixed compact set, with ten uniform spatial derivatives bounded by
`L` and `2 (m + 5)` derivatives bounded by `D * H⁻¹ ^ (m + 5)`, then one envelope `E` bounds all
four actual amplitude entries and has the integral and the order-`2 m + 5` moment consumed by
`exists_level_gap_differentiated_weight_cost`. The constants `C₀` and `C₁` depend only on `L`, `D`,
the compact set and `m`, not on `H`. The hypotheses `helow` and `hehigh` are assumed bounds on the
exterior values (at `y₀`) by `L` and by `D * H⁻¹ ^ (m + 5)`; they are not derived here. -/
theorem exists_level_gap_physical_amplitude_envelope
    {V : ℝ → ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} {j : Fin 3}
    {g : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ} {y₀ : Space} {t : ℝ}
    {Kc : Set Space} (hK : IsCompact Kc) {L D : ℝ} (hHt : 0 < H t)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (m : ℕ)
    (hf : ∀ k l ξ, ContDiff ℝ ∞ (fun y ↦ (levelGapPhysicalProfile V P χ j g H θ t y ξ k l : ℂ) -
      (levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)))
    (hs : ∀ k l ξ, tsupport (fun y ↦ (levelGapPhysicalProfile V P χ j g H θ t y ξ k l : ℂ) -
      (levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)) ⊆ Kc)
    (hlow : ∀ k l, ∀ n ≤ 10, ∀ y ξ, ‖iteratedFDeriv ℝ n
      (fun x ↦ (levelGapPhysicalProfile V P χ j g H θ t x ξ k l : ℂ) -
        (levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)) y‖ ≤ L)
    (hhigh : ∀ k l, ∀ n ≤ 2 * (m + 5), ∀ y ξ, ‖iteratedFDeriv ℝ n
      (fun x ↦ (levelGapPhysicalProfile V P χ j g H θ t x ξ k l : ℂ) -
        (levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)) y‖ ≤ D * (H t)⁻¹ ^ (m + 5))
    (helow : ∀ k l ξ, ‖(levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)‖ ≤ L)
    (hehigh : ∀ k l ξ,
      ‖(levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)‖ ≤ D * (H t)⁻¹ ^ (m + 5)) :
    let I := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
    let C₀ := 2 ^ (5 : ℕ) * compactFourierDecayConstant 5 Kc * L * I + L
    let C₁ := (2 ^ (2 * m + 5) * compactFourierDecayConstant (m + 5) Kc * D) * I + D
    ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
      (∀ k l z ξ, ‖levelGapPhysicalAmplitude V P χ j g H θ y₀ k l t z ξ‖ ≤ E z) ∧
      Integrable E Σ ∧ (∫ z, E z ∂Σ) ≤ C₀ ∧
      Integrable (fun z ↦ ‖z‖ ^ (2 * m + 5) * E z) Σ ∧
      (∫ z, ‖z‖ ^ (2 * m + 5) * E z ∂Σ) ≤ C₁ * (H t)⁻¹ ^ (m + 5) := by
  intro I C₀ C₁
  obtain ⟨A, hAm, hA, hAb, hAi₀, hA₀, hAi₁, hA₁⟩ := exists_level_gap_shift_envelope_low_high
    (ι := Fin 2 × Fin 2)
    (f := fun kl y ν ↦ (levelGapPhysicalProfile V P χ j g H θ t y ν kl.1 kl.2 : ℂ))
    (e := fun kl ν ↦ (levelGapPhysicalProfile V P χ j g H θ t y₀ ν kl.1 kl.2 : ℂ))
    hK hHt hL hD m (fun kl ξ ↦ hf kl.1 kl.2 ξ) (fun kl ξ ↦ hs kl.1 kl.2 ξ)
    (fun kl n hn y ξ ↦ hlow kl.1 kl.2 n hn y ξ) (fun kl n hn y ξ ↦ hhigh kl.1 kl.2 n hn y ξ)
    (fun kl ξ ↦ helow kl.1 kl.2 ξ) (fun kl ξ ↦ hehigh kl.1 kl.2 ξ)
  obtain ⟨hI₀, hle₀⟩ := envelope_norm_moment_le hAm hA (k := 0) (Nat.zero_le 5) hAi₀
  obtain ⟨hI₁, hle₁⟩ := envelope_norm_moment_le hAm hA (k := 2 * m + 5) le_rfl hAi₁
  simp only [pow_zero, one_mul] at hI₀ hle₀
  exact ⟨A, hAm, hA, fun k l z ξ ↦ hAb (k, l) z ξ, hI₀, hle₀.trans hA₀, hI₁, hle₁.trans hA₁⟩

/-- Scalar bookkeeping for the lower-source row: two weighted pairings,
each paid by a quarter-scale and a square-scale cost, give the symmetric
row with the quarter scale only, once `H ≤ 1`. -/
theorem abs_mul_add_le_of_lower_source_costs {W wt x y c₀ c₁ e₀ e₁ H ρ : ℝ}
    (hW : |W| ≤ wt) (hwt : 0 ≤ wt) (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 ≤ ρ)
    (hx : wt * |x| ≤ (c₀ * H ^ (1 / 4 : ℝ) + c₁ * H ^ 2) * ρ)
    (hy : wt * |y| ≤ (c₀ * H ^ (1 / 4 : ℝ) + c₁ * H ^ 2) * ρ)
    (he₀ : c₀ ≤ e₀) (he₁ : c₁ ≤ e₁) (hc₁ : 0 ≤ c₁) :
    |W * (x + y)| ≤ 2 * (e₀ + e₁) * (H ^ (1 / 4 : ℝ) * ρ) := by
  have hq : 0 ≤ H ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.le _
  have h2 : H ^ 2 ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  have hc : (c₀ * H ^ (1 / 4 : ℝ) + c₁ * H ^ 2) * ρ ≤ (e₀ + e₁) * (H ^ (1 / 4 : ℝ) * ρ) := by
    have h₁ : c₁ * H ^ 2 ≤ e₁ * H ^ (1 / 4 : ℝ) :=
      mul_le_mul he₁ h2 (pow_nonneg hH.le 2) (hc₁.trans he₁)
    have h₀ : c₀ * H ^ (1 / 4 : ℝ) ≤ e₀ * H ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right he₀ hq
    calc
      _ ≤ (e₀ * H ^ (1 / 4 : ℝ) + e₁ * H ^ (1 / 4 : ℝ)) * ρ :=
        mul_le_mul_of_nonneg_right (add_le_add h₀ h₁) hρ
      _ = _ := by ring
  calc
    |W * (x + y)| = |W| * |x + y| := abs_mul _ _
    _ ≤ wt * (|x| + |y|) := mul_le_mul hW (abs_add_le _ _) (abs_nonneg _) hwt
    _ = wt * |x| + wt * |y| := by ring
    _ ≤ _ := by linarith

/-- Proof of Lemma 9.4 (scalar level gap), lower-source row. For the actual Hill pair `z` of a
compact adjoint test, the actual lower-order source rows `u` (the Hill evolution residual plus the
full adjoint output, given through their pointwise values) and an order-zero annular Weyl block `Q`
with the stated per-time envelope moments, the lower-source error `W t * (⟪u, Q z⟫ + ⟪z, Q u⟫)` is
bounded by a stage budget times the scheduled source density, with no principal square (`ε = 0`).

Order of constants: the moment constants `L₀ L₁ D₀ D₁` are data of the
statement; the budget `D` is chosen after them and after the drift jets
(which involve `h`), and before the level, the time and the test. -/
theorem exists_level_gap_lower_source_cost
    {t₀ C p h δ : ℝ} {B : Fin 3 → ST → ℝ}
    {Ssupp : Set Space} (hS : IsCompact Ssupp)
    (hExt : ∀ i t y, y ∉ Ssupp → B i (t, y) = 0)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀
      (fun t ↦ sourceScheduleScale h δ t ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hH : ∀ t > t₀, sourceScheduleScale h δ t ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    {K : ℕ → ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p) (hK₀ : 100 * C < K 0)
    (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    {A widths : ℕ → ℝ} (hwid : ∀ j, 0 < widths j) (hA : ∀ j, 0 ≤ A j)
    (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop) (γ β : ℝ)
    {L₀ L₁ : ℝ} {D₀ D₁ : ℕ → ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hD₀ : ∀ n, 0 ≤ D₀ n) (hD₁ : ∀ n, 0 ≤ D₁ n) :
    ∃ D : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ D i n) ∧
      ∀ (i : ℕ) (kernels : ℕ → ST × Space → ℝ)
        {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ},
      (∀ k l, ContDiff ℝ ∞ (g k l)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)) (t : ℝ),
        (∀ y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ)) →
        (∀ y, p₂ (t, y) = (scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
          (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) →
        t₀ < t → 0 ≤ t → 1 ≤ Real.log (sourceScheduleScale h δ t)⁻¹ →
      ∀ (V₀ : ℝ) (g₁ : Fin 3 → Fin 3 → Sc) (W m f₁ f₂ : Sc),
        let H := sourceScheduleScale h δ t
        let N := delayedLevelCount A hs t
        let n := 4 * (N + 3) + 8
        let R := H ^ (-((n : ℝ) + 4) / 2)
        let qc (y : Space) := (annularPhysicalMetricCorrection g₁ y).re
        let m₀ (z : Space) : ℂ := if z = 0 then (-(β ^ 2 : ℝ) : ℂ) else (𝓕 m : Sc) z
        (∀ y, W y = (V (t, y) - H⁻¹ ^ 2 * V₀ : ℝ)) →
        (∀ y, m y = (-(V (t, y) - H⁻¹ ^ 2 * V₀ + qc y) : ℝ)) →
        (∀ y, let Z := (H⁻¹ * w (t, y), scalarTransport (E := ℝ)
            (fun j ↦ B j ∘ levelPhysicalCoordinates) (w ∘ levelPhysicalCoordinates)
            (scalarSliceMap t y))
          let r := annularPhysicalRemainder δ β H (V (t, y) - H⁻¹ ^ 2 * V₀) (qc y) Z +
            (0, physicalLevelOperator B g V β w (t, y))
          f₁ y = (r.1 : ℂ) ∧ f₂ y = (r.2 : ℂ)) →
      ∀ (q : Fin 2 → Fin 2 → Space → Space → ℂ) (E : Fin 2 → Fin 2 → Space → ℝ)
        (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²),
        (∀ k l, Measurable (Function.uncurry (q k l))) → (∀ k l, Measurable (E k l)) →
        (∀ k l z y, ‖q k l z y‖ ≤ E k l z) → (∀ k l, Integrable (E k l) Σ) →
        (∀ k l u, ⇑(Q k l u) =ᵐ[volume] weylFourierOp Σ (q k l) u) →
        (∀ x y : GapL²,
          inner ℝ x (levelGapWeylBlock Q y) = inner ℝ (levelGapWeylBlock Q x) y) →
        (∀ k l z y, q k l z y ≠ 0 → y ∈ annularBand H (K i) (C / 2)) →
        (∀ k l, (∫ z, E k l z ∂Σ) ≤ L₀) → (∫ z, ‖m₀ z‖ ∂Σ) ≤ L₁ →
        (∀ k l, Integrable (fun z ↦ ‖z‖ ^ n * E k l z) Σ) →
        (∀ k l, (∫ z, ‖z‖ ^ n * E k l z ∂Σ) ≤ D₀ N * R) →
        (∫ z, ‖z‖ ^ n * ‖m₀ z‖ ∂Σ) ≤ D₁ N * R →
        let r := levelRamp (A i) (Real.sqrt (A i))
        let F := smoothLevel γ (δ / 32) A widths i
        let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
          spacetimeSchwartzSliceL2 p₂ t)
        let u : GapL² := WithLp.toLp 2 (f₁.toLp 2 volume, f₂.toLp 2 volume)
        let Wt := r t ^ 2 * Real.exp (-2 * F t) * H ^ (1 / 2 : ℝ)
        let pairs := physicalLevelTestPairs (sourceScheduleScale h δ) A kernels w
        let X := lpNorm (levelWeightedOutput (levelDelayLog h δ t)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs widths K γ h δ C⁻¹ (t, ξ)))
          (pairs 0 t)) 2 volume
        let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs widths K γ h δ C (t, ξ))⁻¹ •
          weightedLevelTestFourier (physicalLevelOperator B g V β w) (t, ξ)) 2 volume
        |Wt * (inner ℝ u (levelGapWeylBlock Q z) + inner ℝ z (levelGapWeylBlock Q u))| ≤
          D i N * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  have hC0 : 0 < C := by linarith
  have hKp (j : ℕ) : 0 < K j := by
    induction j with
    | zero => linarith
    | succ j ih =>
      have h0 : 0 < 10 ^ 5 * p * C ^ 4 * K j :=
        mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hC0 4)) ih
      linarith [hgap j]
  obtain ⟨M₀, Jf, hM₀, hJf, hMb⟩ :=
    exists_level_gap_lower_drift_moment_constants hS hExt hH hlow hhigh
  let Lc : ℝ := 2 * ((|δ| + 2 * |β| + 1 + L₁) * L₀)
  let Nc (i N : ℕ) : ℝ := (K i / (2 * C) / 2)⁻¹ ^ (2 * (N + 7)) * Jf (2 * (N + 7))
  let Dc (i N : ℕ) : ℝ := 2 * (K i / (2 * (C / 2)))⁻¹ ^ (4 * (N + 3) + 8) *
    ((|δ| + 2 * |β| + 1) * D₀ N + 2 ^ (4 * (N + 3) + 8) * (D₀ N * L₁ + L₀ * D₁ N))
  let e₀ : ℝ := 192 * Lc * (1 + M₀ ^ 2)
  let e₁ (i N : ℕ) : ℝ := 96 * Lc * Nc i N ^ 2 + 8 * (Dc i N * (2 * (1 + M₀)) ^ 2)
  have hab : 0 ≤ |δ| + 2 * |β| + 1 := by positivity
  have hLc : 0 ≤ Lc := mul_nonneg two_pos.le (mul_nonneg (by linarith) hL₀)
  have hDc (i N : ℕ) : 0 ≤ Dc i N := by
    have hρ : 0 ≤ (K i / (2 * (C / 2)))⁻¹ ^ (4 * (N + 3) + 8) :=
      pow_nonneg (inv_nonneg.mpr (div_pos (hKp i) (by linarith)).le) _
    have h2 : 0 ≤ D₀ N * L₁ + L₀ * D₁ N :=
      add_nonneg (mul_nonneg (hD₀ N) hL₁) (mul_nonneg hL₀ (hD₁ N))
    exact mul_nonneg (mul_nonneg two_pos.le hρ)
      (add_nonneg (mul_nonneg hab (hD₀ N)) (mul_nonneg (by positivity) h2))
  have he₀0 : 0 ≤ e₀ := mul_nonneg (mul_nonneg (by norm_num) hLc) (by positivity)
  have he₁0 (i N : ℕ) : 0 ≤ e₁ i N :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLc) (sq_nonneg _))
      (mul_nonneg (by norm_num) (mul_nonneg (hDc i N) (sq_nonneg _)))
  refine ⟨fun i N ↦ 2 * (e₀ + e₁ i N), fun i N ↦ mul_nonneg two_pos.le
    (add_nonneg he₀0 (he₁0 i N)), ?_⟩
  intro i kernels g V w hg hV hw hwc p₁ p₂ t hp₁ hp₂ ht₀ ht hlog V₀ g₁ W m f₁ f₂ H N n R qc m₀
    hW hm hf q E Q hqm hEm hqa hEi hQ hsym hband hEL hmL hEn hED hmD r F z u Wt pairs X Y
  have hHt := hH t ht₀
  have hHp : 0 < H := hHt.1
  have hBc (j : Fin 3) : HasCompactSupport (fun y ↦ B j (t, y)) :=
    HasCompactSupport.intro hS (fun y hy ↦ hExt j t y hy)
  obtain ⟨hv, b', s', st', U', hb', hs', hst', -, hd'⟩ :=
    exists_projectedTransport_compact_test_data hB hg hV hw hwc β t hBc
  obtain ⟨b, s, st, U, m', hb, hs₁, hst, hU, hm', hsrc⟩ :=
    exists_level_gap_physical_lower_source_slice hB hg hV hw hwc hh δ β t V₀ hBc g₁ W hW
  have hbb : b = b' := funext fun j ↦ SchwartzMap.ext fun y ↦ (hb j y).trans (hb' j y).symm
  have hss : s = s' := SchwartzMap.ext fun y ↦ (hs₁ y).trans (hs' y).symm
  have hstt : st = st' := SchwartzMap.ext fun y ↦ (hst y).trans (hst' y).symm
  have hmm : m' = m := SchwartzMap.ext fun y ↦ (hm' y).trans (hm y).symm
  have hd (y : Space) : (st + adjointSpatialDriftSlice b s) y =
      (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ) := by
    rw [hbb, hss, hstt]
    exact hd' y
  rw [hmm] at hsrc
  have hs₂ (y : Space) : s y = (w (t, y) : ℂ) := hs₁ y
  have hst₂ (y : Space) : st y = (physicalLevelTimeDerivative w (t, y) : ℂ) := by
    rw [hst y]
    exact congrFun (scalarTimeDeriv_levelCoordinateTest hw) (scalarSliceMap t y)
  -- the Hill pair and the source rows
  have hz₁ : spacetimeSchwartzSliceL2 p₁ t = ((((H⁻¹ : ℝ) : ℂ) • s : Sc)).toLp 2 volume :=
    spacetime_slice_eq_schwartz_toLp fun y ↦ by
      rw [hp₁ y, smul_apply, smul_eq_mul, hs₂ y, Complex.ofReal_mul]
  have hz₂ : spacetimeSchwartzSliceL2 p₂ t = (st + adjointSpatialDriftSlice b s).toLp 2 volume :=
    spacetime_slice_eq_schwartz_toLp fun y ↦ (hp₂ y).trans (hd y).symm
  have hz : z = WithLp.toLp 2 (((((H⁻¹ : ℝ) : ℂ) • s : Sc)).toLp 2 volume,
      (st + adjointSpatialDriftSlice b s).toLp 2 volume) := by
    change WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t) = _
    rw [hz₁, hz₂]
  let lf := levelGapLowerSourceSchwartz δ β (-(β ^ 2 : ℝ)) m (((H⁻¹ : ℝ) : ℂ) • s)
    (st + adjointSpatialDriftSlice b s) s U
  have hf₁ : f₁ = lf.1 := SchwartzMap.ext fun y ↦ ((hf y).1).trans ((hsrc y).1).symm
  have hf₂ : f₂ = lf.2 := SchwartzMap.ext fun y ↦ ((hf y).2).trans ((hsrc y).2).symm
  have hu : u = WithLp.toLp 2 (lf.1.toLp 2 volume, lf.2.toLp 2 volume) := by
    change WithLp.toLp 2 (f₁.toLp 2 volume, f₂.toLp 2 volume) = _
    rw [hf₁, hf₂]
  -- the density norms
  obtain ⟨hX, hY⟩ := level_gap_density_norms_eq_annular_tail (K := K) (γ := γ) (C := C)
    (c := β) hs hwid hA hh hh₁ hδ ht hB hg hV hw hwc kernels s st U hs₂ hst₂ hU
  have hXe : X = annularTailX (sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hs t) K
      (fun j ↦ smoothStageIncrement A widths δ j t) (γ * t) C H
      (T (s.toLp 2 volume)) (T (st.toLp 2 volume)) := hX
  have hYe : Y = annularTailY (sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hs t) K
      (fun j ↦ smoothStageIncrement A widths δ j t) (γ * t) C H (T (U.toLp 2 volume)) := hY
  -- the two weighted pairings
  have hMt := hMb t ht₀ b hb
  have hpair := level_gap_physical_weighted_lower_source_pairings hwid hA hs hC hp hK₀ hgap
    hh hh₁ hδ ht hlog γ β i hB hv b s st U m (-(β ^ 2 : ℝ)) hb hs₁ hst q E hqm hEm hqa hEi
    Q hQ hsym (hJf (2 * (N + 7))) (hD₀ N) (hD₁ N) (hMt.2 (2 * (N + 7))) hband hEL hmL hEn
    hED hmD
  -- bookkeeping
  have hM0 : 0 ≤ 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z :=
    mul_nonneg two_pos.le (integral_nonneg fun z ↦ mul_nonneg
      (mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (japaneseBracket_pos z).le)
  have hMle := hMt.1
  have he₀ : 192 * Lc * (1 + (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) ^ 2)
      ≤ e₀ :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ hM0 hMle 2))
      (mul_nonneg (by norm_num) hLc)
  have hM2 : 2 * (1 + 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) ≤
      2 * (1 + M₀) := by linarith
  have hM20 : 0 ≤ 2 * (1 + 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) := by
    linarith
  have he₁ : 96 * Lc * Nc i N ^ 2 + 8 * (Dc i N *
      (2 * (1 + 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z)) ^ 2) ≤ e₁ i N :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hM20 hM2 2) (hDc i N)) (by norm_num))
  have hc₁ : 0 ≤ 96 * Lc * Nc i N ^ 2 + 8 * (Dc i N *
      (2 * (1 + 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z)) ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLc) (sq_nonneg _))
      (mul_nonneg (by norm_num) (mul_nonneg (hDc i N) (sq_nonneg _)))
  obtain ⟨hr0, hr1⟩ := levelRamp_sq_le_one (A i) (Real.sqrt (A i)) t
  have hwt : 0 ≤ Real.exp (-2 * F t) * H ^ (1 / 2 : ℝ) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hHp.le _)
  have hWt : |Wt| ≤ Real.exp (-2 * F t) * H ^ (1 / 2 : ℝ) := by
    have he : Wt = r t ^ 2 * (Real.exp (-2 * F t) * H ^ (1 / 2 : ℝ)) := by
      change r t ^ 2 * Real.exp (-2 * F t) * H ^ (1 / 2 : ℝ) = _
      ring
    rw [he, abs_of_nonneg (mul_nonneg hr0 hwt)]
    exact mul_le_of_le_one_left hwt hr1
  rw [hXe, hYe, hz, hu]
  exact abs_mul_add_le_of_lower_source_costs hWt hwt hHp hHt.2 (by positivity)
    hpair.2 hpair.1 he₀ he₁ hc₁

end NLW
