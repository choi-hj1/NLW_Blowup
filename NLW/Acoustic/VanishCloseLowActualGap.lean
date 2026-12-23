module

public import NLW.Acoustic.VanishCloseLowActualApprox

import all NLW.Acoustic.VanishCloseLowPreMetric
import all NLW.Acoustic.VanishCloseLowPreMetricSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The difference of the signed generators in two metrics

Step 1 of the proof of Lemma 8.11. The actual generators contain the metric root `λ = (1 + ⟨ξ, A
ξ⟩)^{1/2}` at angular frequencies, and the tests contain the root of the frozen metric at cycle
frequencies, which is `λ / 2π` up to an error of order minus one. The test divided by the root is
multiplied by the difference of the two exponents `λ ζ(H λ)`.

The symbol `vanishCloseLowGap` is written as a smooth function on a compact set of parameters.
-/

public section

noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Slot" => WeylPhaseAmbient × Space × Space × ℝ

/-- The exponent `r ζ(H r)` of a signed field at the metric root `r`. -/
@[expose] def vanishCloseLowExponent (ζ : ℝ → ℝ) (H r : ℝ) : ℝ := r * ζ (H * r)

/-- The root of a metric at the angular frequency `ξ`. -/
@[expose] def vanishCloseLowActualRoot (M : Space →L[ℝ] Space) (ξ : Space) : ℝ :=
  √(1 + ⟪ξ, M ξ⟫_ℝ)

/-- The divided test in the metric `M₂` at cycle frequencies, times the difference of the exponents
in the metric `M₁` at angular frequencies and in the metric `M₂` at cycle frequencies. -/
@[expose] def vanishCloseLowGap (χ ρ : Space → ℂ) (g : Slot → ℂ) (ζ : ℝ → ℝ)
    (M₁ M₂ : Space → Space →L[ℝ] Space) (p : WeylPhaseAmbient) (H : ℝ) (ξ y : Space) : ℂ :=
  let r := vanishCloseLowActualRoot (((2 * Real.pi)⁻¹ ^ 2) • M₂ y) ξ
  ρ ξ * (χ y * ((r⁻¹ : ℝ) * g (p, y, ‖ξ‖⁻¹ • ξ, H * r / (1 + H * r)))) *
    ((vanishCloseLowExponent ζ H (vanishCloseLowActualRoot (M₁ y) ξ) -
      vanishCloseLowExponent ζ H (2 * Real.pi * r) : ℝ) : ℂ)

section Model

/-- Slow phase, position, direction, scaled frequency, squared inverse bracket and the two squared
lengths. -/
private abbrev LowGapAmbient := WeylPhaseAmbient × Space × Space × ℝ × ℝ × ℝ × ℝ

private def lowGapFst (x : LowGapAmbient) : ℝ := √(x.2.2.2.2.1 + x.2.2.2.2.2.1)

private def lowGapSnd (x : LowGapAmbient) : ℝ :=
  √(x.2.2.2.2.1 + (2 * Real.pi)⁻¹ ^ 2 * x.2.2.2.2.2.2)

private def lowGapModel (χ : Space → ℂ) (g : Slot → ℂ) (ζ : ℝ → ℝ) (x : LowGapAmbient) : ℂ :=
  χ x.2.1 * (g (x.1, x.2.1, x.2.2.1, x.2.2.2.1 * lowGapSnd x / (1 + x.2.2.2.1 * lowGapSnd x)) *
    (((lowGapSnd x)⁻¹ * (lowGapFst x * ζ (x.2.2.2.1 * lowGapFst x)) -
      2 * Real.pi * ζ (x.2.2.2.1 * (2 * Real.pi * lowGapSnd x)) : ℝ) : ℂ))

private def lowGapPositive : Set LowGapAmbient :=
  {x | 0 < x.2.2.2.2.1 + x.2.2.2.2.2.1 ∧ 0 < x.2.2.2.2.1 + (2 * Real.pi)⁻¹ ^ 2 * x.2.2.2.2.2.2}

private theorem isOpen_lowGapPositive : IsOpen lowGapPositive := by
  have h₁ : Continuous fun x : LowGapAmbient ↦ x.2.2.2.2.1 + x.2.2.2.2.2.1 := by fun_prop
  have h₂ : Continuous fun x : LowGapAmbient ↦
      x.2.2.2.2.1 + (2 * Real.pi)⁻¹ ^ 2 * x.2.2.2.2.2.2 := by fun_prop
  exact (isOpen_lt continuous_const h₁).inter (isOpen_lt continuous_const h₂)

private theorem contDiffAt_lowGap_roots {x : LowGapAmbient} (hx : x ∈ lowGapPositive) :
    ContDiffAt ℝ ∞ lowGapFst x ∧ ContDiffAt ℝ ∞ lowGapSnd x := by
  have h₁ : ContDiffAt ℝ ∞ (fun x : LowGapAmbient ↦ x.2.2.2.2.1 + x.2.2.2.2.2.1) x := by fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun x : LowGapAmbient ↦
      x.2.2.2.2.1 + (2 * Real.pi)⁻¹ ^ 2 * x.2.2.2.2.2.2) x := by fun_prop
  exact ⟨h₁.sqrt hx.1.ne', h₂.sqrt hx.2.ne'⟩

private def lowGapRegion : Set LowGapAmbient :=
  lowGapPositive ∩ (fun x ↦ 1 + x.2.2.2.1 * lowGapSnd x) ⁻¹' Ioi (0 : ℝ)

private theorem isOpen_lowGapRegion : IsOpen lowGapRegion := by
  refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_lowGapPositive isOpen_Ioi
  have h : ContinuousOn lowGapSnd lowGapPositive := fun x hx ↦
    (contDiffAt_lowGap_roots hx).2.continuousAt.continuousWithinAt
  fun_prop

private theorem contDiffAt_lowGapModel {χ : Space → ℂ} {g : Slot → ℂ} {ζ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hg : ContDiff ℝ ∞ g) (hζ : ContDiff ℝ ∞ ζ) {x : LowGapAmbient}
    (hx : x ∈ lowGapRegion) : ContDiffAt ℝ ∞ (lowGapModel χ g ζ) x := by
  obtain ⟨h₁, h₂⟩ := contDiffAt_lowGap_roots hx.1
  have hl : ContDiffAt ℝ ∞ (fun x : LowGapAmbient ↦ x.2.2.2.1) x := by fun_prop
  have hp : ContDiffAt ℝ ∞ (fun x : LowGapAmbient ↦ x.1) x := by fun_prop
  have hy : ContDiffAt ℝ ∞ (fun x : LowGapAmbient ↦ x.2.1) x := by fun_prop
  have hd : ContDiffAt ℝ ∞ (fun x : LowGapAmbient ↦ x.2.2.1) x := by fun_prop
  have hs := (hl.mul h₂).div (contDiffAt_const.add (hl.mul h₂)) (ne_of_gt hx.2)
  have hw : lowGapSnd x ≠ 0 := (Real.sqrt_pos.2 hx.1.2).ne'
  have hr := ((h₂.inv hw).mul (h₁.mul (hζ.contDiffAt.comp x (hl.mul h₁)))).sub
    ((contDiffAt_const (c := 2 * Real.pi)).mul
      (hζ.contDiffAt.comp x (hl.mul ((contDiffAt_const (c := 2 * Real.pi)).mul h₂))))
  exact (hχ.contDiffAt.comp x hy).mul ((hg.contDiffAt.comp x (hp.prodMk (hy.prodMk
    (hd.prodMk hs)))).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hr))

private def lowGapCompact (r Λ lo hi : ℝ) : Set LowGapAmbient :=
  weylPhaseTorus ×ˢ (closedBall (0 : Space) r ×ˢ (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) Λ ×ˢ
    ((Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) hi ×ˢ Icc (0 : ℝ) hi)) ∩
      ({z | lo ≤ z.1 + z.2.1} ∩ {z | lo ≤ z.1 + (2 * Real.pi)⁻¹ ^ 2 * z.2.2})))))

private theorem isCompact_lowGapCompact (r Λ lo hi : ℝ) : IsCompact (lowGapCompact r Λ lo hi) :=
  isCompact_weylPhaseTorus.prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le continuous_const (by fun_prop)))))))

private theorem lowGapCompact_subset {r Λ lo hi : ℝ} (hlo : 0 < lo) :
    lowGapCompact r Λ lo hi ⊆ lowGapRegion := by
  rintro x ⟨-, -, -, hl, -, h₁, h₂⟩
  refine ⟨⟨hlo.trans_le h₁, hlo.trans_le h₂⟩, ?_⟩
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hl.1 (Real.sqrt_nonneg _))

/-- Without the inverse bracket the two exponents agree when the two squared lengths agree. -/
private theorem lowGapModel_eq_zero {χ : Space → ℂ} {g : Slot → ℂ} {ζ : ℝ → ℝ}
    {p : WeylPhaseAmbient} {y d : Space} {l m : ℝ} (hm : 0 < m) :
    lowGapModel χ g ζ (p, y, d, l, 0, m, m) = 0 := by
  have h₂ : lowGapSnd (p, y, d, l, 0, m, m) = (2 * Real.pi)⁻¹ * √m := by
    change √(0 + (2 * Real.pi)⁻¹ ^ 2 * m) = _
    rw [zero_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h₁ : lowGapFst (p, y, d, l, 0, m, m) = √m := by
    change √(0 + m) = _
    rw [zero_add]
  have hs := (Real.sqrt_pos.2 hm).ne'
  have hπ := Real.two_pi_pos.ne'
  have he : 2 * Real.pi * ((2 * Real.pi)⁻¹ * √m) = √m := mul_inv_cancel_left₀ hπ _
  have hz : ((2 * Real.pi)⁻¹ * √m)⁻¹ * (√m * ζ (l * √m)) - 2 * Real.pi * ζ (l * √m) = 0 := by
    field_simp
    ring
  simp only [lowGapModel, h₁, h₂, he, hz, Complex.ofReal_zero, mul_zero]

end Model

section Symbol

variable {χ ρ : Space → ℂ} {g : Slot → ℂ} {ζ : ℝ → ℝ} {c u₁ : ℝ}

private theorem lowGap_root_eq {M : Space →L[ℝ] Space} {ξ : Space} :
    vanishCloseLowActualRoot M ξ =
      J ξ * √(1 - lowPreRatio ξ + lowPreRatio ξ * ⟪‖ξ‖⁻¹ • ξ, M (‖ξ‖⁻¹ • ξ)⟫_ℝ) := by
  rw [vanishCloseLowActualRoot, ← lowPreRatio_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (japaneseBracket_pos ξ).le]

/-- The squared length from below, at every frequency. -/
private theorem lowGap_lower {M : Space →L[ℝ] Space}
    (hM : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ) (ξ : Space) :
    min 1 c ≤ 1 - lowPreRatio ξ + lowPreRatio ξ * ⟪‖ξ‖⁻¹ • ξ, M (‖ξ‖⁻¹ • ξ)⟫_ℝ := by
  have hr := lowPreRatio_mem ξ
  rcases eq_or_ne ξ 0 with h0 | h0
  · have hz : lowPreRatio ξ = 0 := by simp [lowPreRatio, h0]
    rw [hz, zero_mul, sub_zero, add_zero]
    exact min_le_left _ _
  · have hell := hM (‖ξ‖⁻¹ • ξ)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_pow,
      mul_one] at hell
    nlinarith only [mul_le_mul_of_nonneg_left ((min_le_right 1 c).trans hell) hr.1,
      mul_le_mul_of_nonneg_left (min_le_left 1 c) (sub_nonneg.2 hr.2)]

/-- The point of the model at a frequency. -/
private def lowGapPoint (Λ : ℝ) (M₁ M₂ : Space → Space →L[ℝ] Space) (p : WeylPhaseAmbient) (H : ℝ)
    (ξ y : Space) : LowGapAmbient :=
  (p, y, ‖ξ‖⁻¹ • ξ, min (H * J ξ) Λ, 1 - lowPreRatio ξ,
    (lowPreRatio ξ • lowPreEval (‖ξ‖⁻¹ • ξ)) (M₁ y), (lowPreRatio ξ • lowPreEval (‖ξ‖⁻¹ • ξ)) (M₂ y))

private theorem lowGap_radian_length (M : Space →L[ℝ] Space) (ξ : Space) :
    lowPreRatio ξ * ⟪‖ξ‖⁻¹ • ξ, (((2 * Real.pi)⁻¹ ^ 2) • M) (‖ξ‖⁻¹ • ξ)⟫_ℝ =
      (2 * Real.pi)⁻¹ ^ 2 * (lowPreRatio ξ • lowPreEval (‖ξ‖⁻¹ • ξ)) M := by
  change _ * ⟪_, ((2 * Real.pi)⁻¹ ^ 2) • M _⟫_ℝ = _ * (_ * ⟪_, M _⟫_ℝ)
  rw [real_inner_smul_right]
  ring

/-- Beyond a scaled frequency which only depends on the ellipticity the test vanishes, so that the
symbol is the model at a truncated scaled frequency. -/
private theorem vanishCloseLowGap_eq_model (hc : 0 < c) (hu₁ : u₁ < 1)
    (hg₀ : ∀ x : Slot, u₁ ≤ x.2.2.2 → g x = 0) {Λ : ℝ} (hΛ₀ : 0 ≤ Λ)
    (hΛ : u₁ / (1 - u₁) ≤ Λ * √(min 1 ((2 * Real.pi)⁻¹ ^ 2 * c)))
    {M₁ M₂ : Space → Space →L[ℝ] Space} (hM₂ : ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M₂ y v⟫_ℝ)
    {p : WeylPhaseAmbient} {H : ℝ} (hH : 0 < H) (ξ : Space) :
    vanishCloseLowGap χ ρ g ζ M₁ M₂ p H ξ =
      fun y ↦ ρ ξ * lowGapModel χ g ζ (lowGapPoint Λ M₁ M₂ p H ξ y) := by
  funext y
  let x := lowGapPoint Λ M₁ M₂ p H ξ y
  have hj := japaneseBracket_pos ξ
  have hr : vanishCloseLowActualRoot (((2 * Real.pi)⁻¹ ^ 2) • M₂ y) ξ = J ξ * lowGapSnd x := by
    rw [lowGap_root_eq, lowGap_radian_length]
    rfl
  have hl : vanishCloseLowActualRoot (M₁ y) ξ = J ξ * lowGapFst x := by
    rw [lowGap_root_eq]
    rfl
  have hlow : √(min 1 ((2 * Real.pi)⁻¹ ^ 2 * c)) ≤ lowGapSnd x := by
    refine Real.sqrt_le_sqrt ?_
    have h := lowGap_lower (c := (2 * Real.pi)⁻¹ ^ 2 * c)
      (M := ((2 * Real.pi)⁻¹ ^ 2) • M₂ y) (fun v ↦ by
        change _ ≤ ⟪v, ((2 * Real.pi)⁻¹ ^ 2) • M₂ y v⟫_ℝ
        rw [real_inner_smul_right, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hM₂ y v) (by positivity)) ξ
    rw [lowGap_radian_length] at h
    exact h
  have hw : 0 < lowGapSnd x :=
    (Real.sqrt_pos.2 (lt_min one_pos (by positivity))).trans_le hlow
  have hslot : ∀ l, u₁ / (1 - u₁) ≤ l * lowGapSnd x → 0 ≤ l →
      g (p, y, ‖ξ‖⁻¹ • ξ, l * lowGapSnd x / (1 + l * lowGapSnd x)) = 0 := by
    intro l h h₀
    refine hg₀ _ ?_
    change u₁ ≤ l * lowGapSnd x / (1 + l * lowGapSnd x)
    have h₁ : 0 < 1 - u₁ := by linarith only [hu₁]
    have h₂ : 0 < 1 + l * lowGapSnd x := by linarith only [mul_nonneg h₀ hw.le]
    rw [div_le_iff₀ h₁] at h
    rw [le_div_iff₀ h₂]
    linarith only [h]
  have hexp : ((J ξ * lowGapSnd x)⁻¹ * (vanishCloseLowExponent ζ H (J ξ * lowGapFst x) -
      vanishCloseLowExponent ζ H (2 * Real.pi * (J ξ * lowGapSnd x)))) =
      (lowGapSnd x)⁻¹ * (lowGapFst x * ζ (H * J ξ * lowGapFst x)) -
        2 * Real.pi * ζ (H * J ξ * (2 * Real.pi * lowGapSnd x)) := by
    have e₁ : H * (J ξ * lowGapFst x) = H * J ξ * lowGapFst x := by ring
    have e₂ : H * (2 * Real.pi * (J ξ * lowGapSnd x)) = H * J ξ * (2 * Real.pi * lowGapSnd x) := by
      ring
    rw [vanishCloseLowExponent, vanishCloseLowExponent, e₁, e₂]
    field_simp
  have hbase : vanishCloseLowGap χ ρ g ζ M₁ M₂ p H ξ y = ρ ξ * (χ y *
      (g (p, y, ‖ξ‖⁻¹ • ξ, H * J ξ * lowGapSnd x / (1 + H * J ξ * lowGapSnd x)) *
        (((lowGapSnd x)⁻¹ * (lowGapFst x * ζ (H * J ξ * lowGapFst x)) -
          2 * Real.pi * ζ (H * J ξ * (2 * Real.pi * lowGapSnd x)) : ℝ) : ℂ))) := by
    simp only [vanishCloseLowGap]
    rw [hr, hl, ← hexp, ← mul_assoc H, Complex.ofReal_mul]
    ring
  rw [hbase]
  rcases le_total (H * J ξ) Λ with h | h
  · have hx : x.2.2.2.1 = H * J ξ := min_eq_left h
    have he : lowGapModel χ g ζ x = _ := rfl
    rw [show lowGapPoint Λ M₁ M₂ p H ξ y = x from rfl, lowGapModel, hx]
    rfl
  · have hx : x.2.2.2.1 = Λ := min_eq_right h
    have h₁ : u₁ / (1 - u₁) ≤ Λ * lowGapSnd x :=
      hΛ.trans (mul_le_mul_of_nonneg_left hlow hΛ₀)
    have h₂ : u₁ / (1 - u₁) ≤ H * J ξ * lowGapSnd x :=
      h₁.trans (mul_le_mul_of_nonneg_right h hw.le)
    rw [show lowGapPoint Λ M₁ M₂ p H ξ y = x from rfl, lowGapModel, hx,
      hslot _ h₂ (mul_pos hH hj).le]
    have h₃ : g (x.1, x.2.1, x.2.2.1, Λ * lowGapSnd x / (1 + Λ * lowGapSnd x)) = 0 :=
      hslot _ h₁ hΛ₀
    rw [h₃]
    simp only [zero_mul, mul_zero]

end Symbol

end NLW
