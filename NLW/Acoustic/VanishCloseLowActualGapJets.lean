module

public import NLW.Acoustic.VanishCloseLowActualGap

import all NLW.Acoustic.VanishCloseLowPreMetric
import all NLW.Acoustic.VanishCloseLowPreMetricSymbol
import all NLW.Acoustic.VanishCloseLowActualGap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Jets of the difference of the signed generators in two metrics

Step 1 of the proof of Lemma 8.11. The divided test times the difference of the exponents in two
metrics has small spatial jets when the metrics are close and the frequency is large. The jets are
bounded for all frequencies.

* `isLittleO_vanishCloseLowGap`: smallness at large frequencies.
* `isBigO_vanishCloseLowGap`: boundedness.
-/

public section

noncomputable section

open Asymptotics Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Slot" => WeylPhaseAmbient × Space × Space × ℝ

section Symbol

variable {χ ρ : Space → ℂ} {g : Slot → ℂ} {ζ : ℝ → ℝ} {c u₁ : ℝ}

/-- A truncation level for the scaled frequency. -/
private theorem exists_lowGap_level (hc : 0 < c) (u₁ : ℝ) : ∃ Λ : ℝ, 0 ≤ Λ ∧
    u₁ / (1 - u₁) ≤ Λ * √(min 1 ((2 * Real.pi)⁻¹ ^ 2 * c)) := by
  have hs : 0 < √(min 1 ((2 * Real.pi)⁻¹ ^ 2 * c)) :=
    Real.sqrt_pos.2 (lt_min one_pos (by positivity))
  refine ⟨max 0 (u₁ / (1 - u₁) / √(min 1 ((2 * Real.pi)⁻¹ ^ 2 * c))), le_max_left _ _, ?_⟩
  rw [← div_le_iff₀ hs]
  exact le_max_right _ _

private theorem lowGapPoint_mem {Λ r D : ℝ} (hc : 0 < c) (hΛ : 0 ≤ Λ)
    {M₁ M₂ : Space → Space →L[ℝ] Space} (hM₁ : ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M₁ y v⟫_ℝ)
    (hM₂ : ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M₂ y v⟫_ℝ) {p : WeylPhaseAmbient} (hp : p ∈ weylPhaseTorus)
    {H : ℝ} (hH : 0 < H) {ξ y : Space} (hy : y ∈ closedBall (0 : Space) r) (hD₁ : ‖M₁ y‖ ≤ D)
    (hD₂ : ‖M₂ y‖ ≤ D) :
    lowGapPoint Λ M₁ M₂ p H ξ y ∈ lowGapCompact r Λ (min 1 ((2 * Real.pi)⁻¹ ^ 2 * c)) D := by
  have hr := lowPreRatio_mem ξ
  have hπ : (2 * Real.pi)⁻¹ ^ 2 ≤ 1 := by
    refine pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ?_)
    linarith only [Real.two_le_pi]
  have hb {M : Space → Space →L[ℝ] Space} (hM : ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M y v⟫_ℝ)
      (hD : ‖M y‖ ≤ D) : (lowPreRatio ξ • lowPreEval (‖ξ‖⁻¹ • ξ)) (M y) ∈ Icc 0 D := by
    have h₀ : 0 ≤ ⟪‖ξ‖⁻¹ • ξ, M y (‖ξ‖⁻¹ • ξ)⟫_ℝ := (mul_nonneg hc.le (sq_nonneg _)).trans (hM y _)
    exact ⟨mul_nonneg hr.1 h₀, (mul_le_of_le_one_left h₀ hr.2).trans
      ((abs_lowPre_form_le (lowPre_direction_le _) _).trans hD)⟩
  refine ⟨hp, hy, mem_closedBall_zero_iff.2 (lowPre_direction_le ξ),
    ⟨le_min (mul_pos hH (japaneseBracket_pos ξ)).le hΛ, min_le_right _ _⟩,
    ⟨⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩, hb hM₁ hD₁, hb hM₂ hD₂⟩, ?_, ?_⟩
  · refine le_trans ?_ (lowGap_lower (hM₁ y) ξ)
    exact min_le_min le_rfl (mul_le_of_le_one_left hc.le hπ)
  · have h := lowGap_lower (c := (2 * Real.pi)⁻¹ ^ 2 * c)
      (M := ((2 * Real.pi)⁻¹ ^ 2) • M₂ y) (fun v ↦ by
        change _ ≤ ⟪v, ((2 * Real.pi)⁻¹ ^ 2) • M₂ y v⟫_ℝ
        rw [real_inner_smul_right, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hM₂ y v) (by positivity)) ξ
    rw [lowGap_radian_length] at h
    exact h

variable {A : Type*} {L : Filter A} {m : ℕ} {r D : ℝ} {M₁ M₂ : A → Space → Space →L[ℝ] Space}
  {p : A → WeylPhaseAmbient} {H : A → ℝ} {ξ y : A → Space}

private theorem norm_lowGap_coef_le (ξ : Space) :
    ‖lowPreRatio ξ • lowPreEval (‖ξ‖⁻¹ • ξ)‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_of_nonneg (lowPreRatio_mem _).1]
  exact (mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _) (lowPreRatio_mem _).2).trans
    (norm_lowPreEval_le (lowPre_direction_le _))

/-- The jets of the divided test times the difference of the exponents are bounded, uniformly in the
frequency. -/
theorem isBigO_vanishCloseLowGap (hc : 0 < c) (hu₁ : u₁ < 1)
    (hg₀ : ∀ x : Slot, u₁ ≤ x.2.2.2 → g x = 0) (hχ : ContDiff ℝ ∞ χ) (hg : ContDiff ℝ ∞ g)
    (hζ : ContDiff ℝ ∞ ζ) (hρ : ∀ ξ, ‖ρ ξ‖ ≤ 1)
    (hM₁ : ∀ a y v, c * ‖v‖ ^ 2 ≤ ⟪v, M₁ a y v⟫_ℝ) (hM₂ : ∀ a y v, c * ‖v‖ ^ 2 ≤ ⟪v, M₂ a y v⟫_ℝ)
    (hD₁ : ∀ a, ‖M₁ a (y a)‖ ≤ D) (hD₂ : ∀ a, ‖M₂ a (y a)‖ ≤ D)
    (hj₁ : LowPreJetClose L m y M₁ M₁) (hj₂ : LowPreJetClose L m y M₂ M₂)
    (hp : ∀ a, p a ∈ weylPhaseTorus) (hH : ∀ a, 0 < H a)
    (hy : ∀ a, y a ∈ closedBall (0 : Space) r) {j : ℕ} (hj : j ≤ m) :
    (fun a ↦ iteratedFDeriv ℝ j (vanishCloseLowGap χ ρ g ζ (M₁ a) (M₂ a) (p a) (H a) (ξ a)) (y a))
      =O[L] fun _ ↦ (1 : ℝ) := by
  obtain ⟨Λ, hΛ₀, hΛ⟩ := exists_lowGap_level hc u₁
  have hcp := lowPreJetClose_const_self (L := L) (m := m) (e := y) isCompact_weylPhaseTorus hp
  have hcy : LowPreJetClose L m y (fun _ x ↦ x) fun _ (x : Space) ↦ x :=
    lowPreJetClose_fixed contDiff_id (isCompact_closedBall _ _) hy
  have hcd := lowPreJetClose_const_self (L := L) (m := m) (e := y) (b := fun a ↦ ‖ξ a‖⁻¹ • ξ a)
    (isCompact_closedBall (0 : Space) 1) fun a ↦ mem_closedBall_zero_iff.2 (lowPre_direction_le _)
  have hcl := lowPreJetClose_const_self (L := L) (m := m) (e := y)
    (b := fun a ↦ min (H a * J (ξ a)) Λ) (isCompact_Icc (a := (0 : ℝ)) (b := Λ))
    fun a ↦ ⟨le_min (mul_pos (hH a) (japaneseBracket_pos _)).le hΛ₀, min_le_right _ _⟩
  have hcσ := lowPreJetClose_const_self (L := L) (m := m) (e := y)
    (b := fun a ↦ 1 - lowPreRatio (ξ a)) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    fun a ↦ ⟨sub_nonneg.2 (lowPreRatio_mem _).2, sub_le_self _ (lowPreRatio_mem _).1⟩
  have hall := hcp.prodMk (hcy.prodMk (hcd.prodMk (hcl.prodMk (hcσ.prodMk
    ((hj₁.clm_comp fun a ↦ norm_lowGap_coef_le (ξ a)).prodMk
      (hj₂.clm_comp fun a ↦ norm_lowGap_coef_le (ξ a)))))))
  have hmem (a : A) := lowGapPoint_mem (ξ := ξ a) (Λ := Λ) hc hΛ₀ (hM₁ a) (hM₂ a) (hp a) (hH a)
    (hy a) (hD₁ a) (hD₂ a)
  have hsm (a : A) : ContDiffAt ℝ m
      (fun x ↦ lowGapModel χ g ζ (lowGapPoint Λ (M₁ a) (M₂ a) (p a) (H a) (ξ a) x)) (y a) :=
    ((contDiffAt_lowGapModel hχ hg hζ (lowGapCompact_subset
      (lt_min one_pos (by positivity)) (hmem a))).of_le (by simp)).comp _ (hall.left a)
  have h := isBigO_lowPre_family_comp (L := L) (Ω := Unit) (q := fun w : Unit × ℂ ↦ w.2)
    (s := fun _ ↦ ()) (e := y) hj (fun _ ↦ contDiff_id)
    (fun k _ ↦ ((contDiff_id (𝕜 := ℝ) (E := ℂ) (n := k)).continuous_iteratedFDeriv le_rfl).comp
      continuous_snd) isOpen_lowGapRegion
    (isCompact_lowGapCompact r Λ (min 1 ((2 * Real.pi)⁻¹ ^ 2 * c)) D)
    (lowGapCompact_subset (lt_min one_pos (by positivity)))
    (fun x hx ↦ contDiffAt_lowGapModel hχ hg hζ hx) hall.left hmem hall.bounded
  refine (isBigO_of_le L fun a ↦ ?_).trans h
  rw [vanishCloseLowGap_eq_model hc hu₁ hg₀ hΛ₀ hΛ (hM₂ a) (hH a)]
  have he : iteratedFDeriv ℝ j (fun x ↦ ρ (ξ a) *
      lowGapModel χ g ζ (lowGapPoint Λ (M₁ a) (M₂ a) (p a) (H a) (ξ a) x)) (y a) =
      ρ (ξ a) • iteratedFDeriv ℝ j (fun x ↦
        lowGapModel χ g ζ (lowGapPoint Λ (M₁ a) (M₂ a) (p a) (H a) (ξ a) x)) (y a) :=
    iteratedFDeriv_const_smul_apply (a := ρ (ξ a)) ((hsm a).of_le (by exact_mod_cast hj))
  rw [he, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hρ _)

/-- When the two metrics approach each other and the frequency tends to infinity, the jets of the
divided test times the difference of the exponents tend to zero. -/
theorem isLittleO_vanishCloseLowGap (hc : 0 < c) (hu₁ : u₁ < 1)
    (hg₀ : ∀ x : Slot, u₁ ≤ x.2.2.2 → g x = 0) (hχ : ContDiff ℝ ∞ χ) (hg : ContDiff ℝ ∞ g)
    (hζ : ContDiff ℝ ∞ ζ) (hρ : ∀ ξ, ‖ρ ξ‖ ≤ 1)
    (hM₁ : ∀ a y v, c * ‖v‖ ^ 2 ≤ ⟪v, M₁ a y v⟫_ℝ) (hM₂ : ∀ a y v, c * ‖v‖ ^ 2 ≤ ⟪v, M₂ a y v⟫_ℝ)
    (hD₁ : ∀ a, ‖M₁ a (y a)‖ ≤ D) (hD₂ : ∀ a, ‖M₂ a (y a)‖ ≤ D)
    (hclose : LowPreJetClose L m y M₁ M₂) (hξ : ∀ a, 2 ≤ J (ξ a))
    (hξ' : Tendsto (fun a ↦ J (ξ a)) L atTop)
    (hp : ∀ a, p a ∈ weylPhaseTorus) (hH : ∀ a, 0 < H a)
    (hy : ∀ a, y a ∈ closedBall (0 : Space) r) {j : ℕ} (hj : j ≤ m) :
    (fun a ↦ iteratedFDeriv ℝ j (vanishCloseLowGap χ ρ g ζ (M₁ a) (M₂ a) (p a) (H a) (ξ a)) (y a))
      =o[L] fun _ ↦ (1 : ℝ) := by
  obtain ⟨Λ, hΛ₀, hΛ⟩ := exists_lowGap_level hc u₁
  have hself : LowPreJetClose L m y M₂ M₂ := .refl hclose.right hclose.bounded
  have hcp := lowPreJetClose_const_self (L := L) (m := m) (e := y) isCompact_weylPhaseTorus hp
  have hcy : LowPreJetClose L m y (fun _ x ↦ x) fun _ (x : Space) ↦ x :=
    lowPreJetClose_fixed contDiff_id (isCompact_closedBall _ _) hy
  have hcd := lowPreJetClose_const_self (L := L) (m := m) (e := y) (b := fun a ↦ ‖ξ a‖⁻¹ • ξ a)
    (isCompact_closedBall (0 : Space) 1) fun a ↦ mem_closedBall_zero_iff.2 (lowPre_direction_le _)
  have hcl := lowPreJetClose_const_self (L := L) (m := m) (e := y)
    (b := fun a ↦ min (H a * J (ξ a)) Λ) (isCompact_Icc (a := (0 : ℝ)) (b := Λ))
    fun a ↦ ⟨le_min (mul_pos (hH a) (japaneseBracket_pos _)).le hΛ₀, min_le_right _ _⟩
  have hσ : Tendsto (fun a ↦ 1 - lowPreRatio (ξ a)) L (𝓝 0) := by
    simp only [lowPreRatio_eq]
    exact ((tendsto_pow_atTop two_ne_zero).comp hξ').inv_tendsto_atTop
  have hcσ : LowPreJetClose L m y (fun a (_ : Space) ↦ 1 - lowPreRatio (ξ a))
      fun _ _ ↦ (0 : ℝ) := by
    refine lowPreJetClose_const (isBigO_zero _ _) ?_
    rw [isLittleO_one_iff]
    simpa only [sub_zero] using hσ
  have hT (a : A) := norm_lowGap_coef_le (ξ a)
  have hall := hcp.prodMk (hcy.prodMk (hcd.prodMk (hcl.prodMk (hcσ.prodMk
    ((hclose.clm_comp hT).prodMk (hself.clm_comp hT))))))
  let lo := min 1 ((2 * Real.pi)⁻¹ ^ 2 * c) / 2
  have hlo : 0 < lo := half_pos (lt_min one_pos (by positivity))
  have hmem (a : A) : lowGapPoint Λ (M₁ a) (M₂ a) (p a) (H a) (ξ a) (y a) ∈
      lowGapCompact r Λ lo D := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := lowGapPoint_mem (ξ := ξ a) (Λ := Λ) hc hΛ₀ (hM₁ a)
      (hM₂ a) (hp a) (hH a) (hy a) (hD₁ a) (hD₂ a)
    have hh : lo ≤ min 1 ((2 * Real.pi)⁻¹ ^ 2 * c) :=
      half_le_self (lt_min one_pos (by positivity)).le
    exact ⟨h₁, h₂, h₃, h₄, h₅, hh.trans h₆, hh.trans h₇⟩
  let T (a : A) := lowPreRatio (ξ a) • lowPreEval (‖ξ a‖⁻¹ • ξ a)
  let P (a : A) (x : Space) : LowGapAmbient :=
    (p a, x, ‖ξ a‖⁻¹ • ξ a, min (H a * J (ξ a)) Λ, 0, T a (M₂ a x), T a (M₂ a x))
  have hratio (a : A) : 1 / 2 ≤ lowPreRatio (ξ a) := by
    have h := lowPreRatio_eq (ξ a)
    have h₁ : (J (ξ a) ^ 2)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (pow_pos (japaneseBracket_pos _) 2) (by norm_num)]
      nlinarith only [hξ a]
    linarith only [h, h₁]
  have hTl (a : A) (x : Space) : c / 2 ≤ T a (M₂ a x) := by
    have h0 : ξ a ≠ 0 := by
      intro h
      have := hratio a
      rw [h] at this
      norm_num [lowPreRatio] at this
    have hell := hM₂ a x (‖ξ a‖⁻¹ • ξ a)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_pow,
      mul_one] at hell
    change c / 2 ≤ lowPreRatio (ξ a) * ⟪‖ξ a‖⁻¹ • ξ a, M₂ a x (‖ξ a‖⁻¹ • ξ a)⟫_ℝ
    calc c / 2 = 1 / 2 * c := by ring
      _ ≤ _ := mul_le_mul (hratio a) hell hc.le (by linarith only [hratio a])
  have hπ : (2 * Real.pi)⁻¹ ^ 2 ≤ 1 := by
    refine pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ?_)
    linarith only [Real.two_le_pi]
  have hmem' (a : A) : P a (y a) ∈ lowGapCompact r Λ lo D := by
    obtain ⟨h₁, h₂, h₃, h₄, ⟨-, -, h₅⟩, -⟩ := hmem a
    have h₆ : lo ≤ (2 * Real.pi)⁻¹ ^ 2 * T a (M₂ a (y a)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hTl a (y a)) (by positivity))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    refine ⟨h₁, h₂, h₃, h₄, ⟨⟨le_rfl, zero_le_one⟩, h₅, h₅⟩, ?_, ?_⟩
    · change lo ≤ 0 + T a (M₂ a (y a))
      rw [zero_add]
      exact h₆.trans (mul_le_of_le_one_left ((half_pos hc).le.trans (hTl a _)) hπ)
    · change lo ≤ 0 + (2 * Real.pi)⁻¹ ^ 2 * T a (M₂ a (y a))
      rw [zero_add]
      exact h₆
  have hsm (a : A) : ContDiffAt ℝ m
      (fun x ↦ lowGapModel χ g ζ (lowGapPoint Λ (M₁ a) (M₂ a) (p a) (H a) (ξ a) x)) (y a) :=
    ((contDiffAt_lowGapModel hχ hg hζ (lowGapCompact_subset hlo (hmem a))).of_le
      (by simp)).comp _ (hall.left a)
  have h := isLittleO_lowPre_family_comp (L := L) (Ω := Unit) (q := fun w : Unit × ℂ ↦ w.2)
    (s := fun _ ↦ ()) (e := y) hj (fun _ ↦ contDiff_id)
    (fun k _ ↦ ((contDiff_id (𝕜 := ℝ) (E := ℂ) (n := k)).continuous_iteratedFDeriv le_rfl).comp
      continuous_snd) isOpen_lowGapRegion (isCompact_lowGapCompact r Λ lo D)
    (lowGapCompact_subset hlo) (fun x hx ↦ contDiffAt_lowGapModel hχ hg hζ hx) hall.left hall.right
    hmem hmem' hall.bounded hall.close
  refine (isBigO_of_le L fun a ↦ ?_).trans_isLittleO h
  have hz : (fun x ↦ lowGapModel χ g ζ (P a x)) = fun _ ↦ 0 :=
    funext fun x ↦ lowGapModel_eq_zero ((half_pos hc).trans_le (hTl a x))
  rw [vanishCloseLowGap_eq_model hc hu₁ hg₀ hΛ₀ hΛ (hM₂ a) (hH a)]
  have he : iteratedFDeriv ℝ j (fun x ↦ ρ (ξ a) *
      lowGapModel χ g ζ (lowGapPoint Λ (M₁ a) (M₂ a) (p a) (H a) (ξ a) x)) (y a) =
      ρ (ξ a) • iteratedFDeriv ℝ j (fun x ↦
        lowGapModel χ g ζ (lowGapPoint Λ (M₁ a) (M₂ a) (p a) (H a) (ξ a) x)) (y a) :=
    iteratedFDeriv_const_smul_apply (a := ρ (ξ a)) ((hsm a).of_le (by exact_mod_cast hj))
  have hz' : iteratedFDeriv ℝ j (fun x ↦ lowGapModel χ g ζ (P a x)) (y a) = 0 := by
    rw [hz]
    simp only [iteratedFDeriv_fun_zero]
  change _ ≤ ‖iteratedFDeriv ℝ j (fun x ↦
    lowGapModel χ g ζ (lowGapPoint Λ (M₁ a) (M₂ a) (p a) (H a) (ξ a) x)) (y a) -
      iteratedFDeriv ℝ j (fun x ↦ lowGapModel χ g ζ (P a x)) (y a)‖
  rw [hz', sub_zero, he, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hρ _)

end Symbol

end NLW
