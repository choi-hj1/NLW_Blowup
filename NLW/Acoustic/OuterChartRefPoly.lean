module

public import NLW.Acoustic.OuterChartRefHeight
public import NLW.Acoustic.OuterExactJetBound
import all NLW.Acoustic.OuterChartRefHeight
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial bounds of the background

Section 6.3, for the proof of (6.9). If the words of the height along the section are of polynomial
size in `ε⁻¹` at a point, so are the words of the background which it defines in a cap without a
comparison potential. The potential is included in `exists_outerChartRef_capWord_le`. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

private theorem weight_eq (lam : ℝ) (w : List MixedLetter) : ω lam lam w = lam ^ w.length := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    cases j <;> simp only [mixedWordWeight, ih, List.length_cons, pow_succ'] 

/-- The words of the background without a comparison potential are of polynomial size, if those of
the height through two orders more are. -/
theorem exists_outerChartRef_height_word_le {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (Ω : Angles) (M q : ℕ) :
    ∃ q' : ℕ, ∃ ε₀ > (0 : ℝ), ∀ {ε J t : ℝ} {h : Phys → ℝ} {θ : Angles} {y : UnitSphere}, 0 < ε → ε < ε₀ →
      1 ≤ J → ContDiff ℝ ∞ h → (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) →
      let x₀ : Phys := (t, (θ, (ρ (y : Space) : Space)))
      |h x₀| ≤ 4 → 1 / 2 ≤ |dampingAmbientWord J h [none] x₀| → |dampingAmbientWord J h [none] x₀| ≤ 2 →
      (∀ v : List MixedLetter, 0 < v.length → v.length ≤ M + 2 → |dampingAmbientWord J h v x₀| ≤ (ε ^ q)⁻¹) →
      ∀ w, w.length ≤ M → ‖outerExactCapWord .outgoing ε J Ω h (fun _ ↦ 0) pole ρ (t, (θ, (y : Space))) w‖ ≤
        (ε ^ q')⁻¹ := by
  obtain ⟨K₁, hK₁, hdiff⟩ := exists_outerChartRef_flatPart_words hρ hcap Ω M
  obtain ⟨K₂, hK₂, hflat⟩ := exists_outerChartRef_flatWord_le hρ hcap Ω M
  have hK₁₀ := zero_le_one.trans hK₁
  have hK₂₀ := zero_le_one.trans hK₂
  refine ⟨q * (M + 4) + 3, 1 / (4 * K₂ + 193 * K₁ + 1), by positivity, ?_⟩
  intro ε J t h θ y hε hε₀ hJ hh hrate x₀ hh₀ hr₁ hr₂ hw₀ w hw
  have hsum : ε * (4 * K₂ + 193 * K₁ + 1) ≤ 1 := ((lt_div_iff₀ (by positivity)).mp hε₀).le
  have p₁ := mul_nonneg hε.le hK₁₀
  have p₂ := mul_nonneg hε.le hK₂₀
  have hε₁ : ε ≤ 1 := by linarith only [hsum, p₁, p₂]
  set lam := ε ^ q with hlam
  have hl : 0 < lam := pow_pos hε q
  have hl₁ : lam ≤ 1 := pow_le_one₀ hε.le hε₁
  set Λ := lam⁻¹ with hΛ
  have hΛ₁ : 1 ≤ Λ := (one_le_inv₀ hl).mpr hl₁
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ₁
  have hlΛ : lam * Λ = 1 := mul_inv_cancel₀ hl.ne'
  -- Functions with large derivatives in the weighted class.
  have tame {f : Phys → ℝ} {C : ℝ} (hf : ContDiff ℝ ∞ f) (hC : 1 ≤ C) (h₀ : |f x₀| ≤ C)
      (h₁ : ∀ v : List MixedLetter, 0 < v.length → v.length ≤ M → |dampingAmbientWord J f v x₀| ≤ Λ) :
      OuterChartRefTame J lam lam 1 M C f x₀ := by
    refine ⟨Eventually.of_forall fun z ↦ hf.contDiffAt, h₀, fun v hv₀ hv ↦ ?_⟩
    rw [mul_one, weight_eq]
    have h₂ : lam ^ v.length ≤ lam := by
      calc lam ^ v.length ≤ lam ^ 1 := pow_le_pow_of_le_one hl.le hl₁ hv₀
        _ = lam := pow_one lam
    exact ((mul_le_mul h₂ (h₁ v hv₀ hv) (abs_nonneg _) hl.le).trans_eq hlΛ).trans hC
  have happ (u : List MixedLetter) (hu₀ : 0 < u.length) (hu : u.length ≤ 2) (v : List MixedLetter)
      (hv : v.length ≤ M) : |dampingAmbientWord J (dampingAmbientWord J h u) v x₀| ≤ Λ := by
    rw [← outerExactWord_append]
    exact hw₀ _ (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
  have hR : ContDiff ℝ ∞ (outerChartRefRate h) := contDiff_outerChartRefRate hh
  have hrx : outerChartRefRate h x₀ = dampingAmbientWord J h [none] x₀ := rfl
  have h3Λ : 1 ≤ 3 * Λ := by linarith only [hΛ₁]
  have HW : OuterChartRefHeightWords J lam (3 * Λ) M h x₀ := by
    refine ⟨hrx ▸ hr₁, tame hR one_le_two (hrx ▸ hr₂) fun v _ hv ↦ happ [none] (by simp) (by simp) v hv, ?_,
      fun l ↦ ?_, fun l l' ↦ ?_⟩
    · refine tame (hR.add contDiff_const) h3Λ ?_ fun v hv₀ hv ↦ ?_
      · refine (abs_add_le _ _).trans ?_
        rw [abs_one, hrx]
        linarith only [hr₂, hΛ₁]
      · have h₁ := word_shift (J := J) (a := 1) (q := x₀) hR v
        rw [ite_eq_right (List.ne_nil_of_length_pos hv₀), add_zero] at h₁
        rw [h₁]
        exact happ [none] (by simp) (by simp) v hv
    · exact tame (contDiff_outerExactWord hh _) h3Λ
        ((happ [some l] (by simp) (by simp) [] (Nat.zero_le _)).trans (by linarith only [hΛ₁]))
          fun v _ hv ↦ happ [some l] (by simp) (by simp) v hv
    · exact tame (contDiff_outerExactWord hh _) h3Λ
        ((happ [l, l'] (by simp) (by simp) [] (Nat.zero_le _)).trans (by linarith only [hΛ₁]))
          fun v _ hv ↦ happ [l, l'] (by simp) (by simp) v hv
  have hhT : OuterChartRefTame J lam lam 1 M 4 h x₀ := tame hh (by norm_num) hh₀ fun v hv₀ hv ↦
    hw₀ v hv₀ (by omega)
  have h₁ := hdiff hε hε₁ hJ hl hl₁ hh hrate t θ y HW w hw
  have h₂ := hflat hε.ne' hJ hl hl₁ (by norm_num : (1 : ℝ) ≤ 4) hh hrate t θ y hhT w hw
  set b := outerExactCapWord .outgoing ε J Ω h (fun _ ↦ 0) pole ρ (t, (θ, (y : Space)))
  rw [weight_eq] at h₁ h₂
  have hp : 0 < lam ^ w.length := pow_pos hl _
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have hJi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ
  have hΛ4 : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ₁
  have h₃ : lam ^ w.length * ‖b w‖ ≤ ε⁻¹ ^ 3 * Λ ^ 4 := by
    have k₁ := mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' (b w) (outerSlowFlatWord b w)) hp.le
    rw [mul_add] at k₁
    have k₂ : K₁ * (ε⁻¹ ^ 2 * (3 * Λ * (1 + 3 * Λ) ^ 3 + J⁻¹)) ≤ ε⁻¹ ^ 2 * Λ ^ 4 * (193 * K₁) := by
      have k₃ : (1 + 3 * Λ) ^ 3 ≤ (4 * Λ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hΛ₁]) 3
      calc _ ≤ K₁ * (ε⁻¹ ^ 2 * (3 * Λ * (4 * Λ) ^ 3 + Λ ^ 4)) := by
            gcongr
            exact hJi.trans hΛ4
        _ = _ := by ring
    have k₄ : K₂ * 4 ≤ ε⁻¹ ^ 2 * Λ ^ 4 * (4 * K₂) := by
      refine le_trans (le_of_eq (mul_comm _ _)) (le_mul_of_one_le_left (by positivity) ?_)
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hεi) hΛ4
    have k₅ : 4 * K₂ + 193 * K₁ ≤ ε⁻¹ := by
      rw [← one_div, le_div_iff₀ hε]
      linarith only [hsum, hε]
    calc _ ≤ K₂ * 4 + K₁ * (ε⁻¹ ^ 2 * (3 * Λ * (1 + 3 * Λ) ^ 3 + J⁻¹)) := k₁.trans (add_le_add h₂ h₁)
      _ ≤ ε⁻¹ ^ 2 * Λ ^ 4 * (4 * K₂ + 193 * K₁) := by linarith only [k₂, k₄]
      _ ≤ ε⁻¹ ^ 2 * Λ ^ 4 * ε⁻¹ := mul_le_mul_of_nonneg_left k₅ (by positivity)
      _ = _ := by ring
  have h₄ : ‖b w‖ ≤ Λ ^ w.length * (ε⁻¹ ^ 3 * Λ ^ 4) := by
    have k₁ : Λ ^ w.length * lam ^ w.length = 1 := by rw [← mul_pow, mul_comm Λ, hlΛ, one_pow]
    calc ‖b w‖ = Λ ^ w.length * (lam ^ w.length * ‖b w‖) := by rw [← mul_assoc, k₁, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  refine h₄.trans ?_
  calc Λ ^ w.length * (ε⁻¹ ^ 3 * Λ ^ 4) ≤ Λ ^ M * (ε⁻¹ ^ 3 * Λ ^ 4) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ₁ hw) (by positivity)
    _ = (ε ^ (q * (M + 4) + 3))⁻¹ := by
      rw [hΛ, hlam, pow_add, pow_mul, mul_inv, inv_pow, inv_pow, inv_pow, pow_add, mul_inv]
      ring

end NLW
