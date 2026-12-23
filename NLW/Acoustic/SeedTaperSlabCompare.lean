module

public import NLW.Acoustic.SeedTaperSlab
import NLW.Angular.InwardExactCore
import NLW.Angular.InwardHistoryStart
import NLW.Angular.InwardPhysicalExtension
import NLW.Radial.CutScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two residuals on the radial slab

Section 3.1, (3.5) and (3.6), and Section 3.5. For potentials with polynomial jets on the slab and
null velocities at least `ε/8` the scaled residual of one potential and the model residual of a
nearby potential differ by a prescribed power of `ε`, uniformly in all odd exponents of the rounding
window.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

theorem one_le_radius (u : H.Index) : 1 ≤ u.radius :=
  (inward_packet_history_scale_bounds (by norm_num : (1 : ℝ) ≤ 20) (H.scales u).twenty_le
    (H.scales u).packet_le (H.scales u).loss_le).2.2.trans (H.scales u).loss_le

/-- Sections 3.1 and 3.5: comparison of the residuals of two potentials on the slab. The jets of
both potentials are at most `M ε^(-e)`, their null velocities are at least `ε/8`, and the jets of
the difference are at most `M ε^A`, where `A` depends on `e` and on the accuracy. -/
theorem exists_slab_compare (hℓ : 0 < seedTaperEll N Λ aStar) (Ω : Angles) {M : ℝ} (hM : 0 < M)
    (e : ℕ) (accuracy : ℝ) :
    ∃ A : ℕ, ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η →
      ∀ κ ∈ Icc u.start (2 * radialCut u.eps), ∀ (y : UnitSphere) (t : ℝ)
        (V₁ V₂ : InwardSpherePoint → ℝ), ContDiff ℝ ∞ V₁ → ContDiff ℝ ∞ V₂ →
        let z := seedTaperClockPoint Ω u.eps u.radius t κ y
        ‖fderiv ℝ V₁ z‖ ≤ M * u.eps⁻¹ ^ e → ‖fderiv ℝ (fderiv ℝ V₁) z‖ ≤ M * u.eps⁻¹ ^ e →
        ‖fderiv ℝ V₂ z‖ ≤ M * u.eps⁻¹ ^ e → ‖fderiv ℝ (fderiv ℝ V₂) z‖ ≤ M * u.eps⁻¹ ^ e →
        ‖fderiv ℝ (V₁ - V₂) z‖ ≤ M * u.eps ^ A →
        ‖fderiv ℝ (fderiv ℝ (V₁ - V₂)) z‖ ≤ M * u.eps ^ A →
        u.eps / 8 ≤ 2 * fderiv ℝ V₁ z (1, 0) → u.eps / 8 ≤ 2 * fderiv ℝ V₂ z (1, 0) →
        |scaledAcousticGraphRhs u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) 0
            (seedTaperClock Ω u.eps u.radius V₁) t κ y -
          acousticModelGraphRhs u.radius (u.eps ^ 2 * seedTaperEll N Λ aStar) 0
            (seedTaperClock Ω u.eps u.radius V₂) t κ y| ≤ C * u.eps ^ accuracy := by
  obtain ⟨C, b, hC, h⟩ := exists_seedTaper_scaled_sub_model_le
  obtain ⟨q, hq⟩ := exists_nat_ge accuracy
  let M' := 1 + ‖Ω‖ + 8 + seedTaperEll N Λ aStar + M
  have hM' : 1 ≤ M' := by
    have h1 := norm_nonneg Ω
    change 1 ≤ 1 + ‖Ω‖ + 8 + seedTaperEll N Λ aStar + M
    linarith only [h1, hℓ, hM]
  have hM₀ : 0 < M' := zero_lt_one.trans_le hM'
  obtain ⟨η, hη, hα⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((eventually_rounded_radial_scale_mul_inv_pow_le_rpow hℓ ((e + 1) * b) accuracy).and
      ((eventually_rounded_radial_scale_mul_inv_pow_le_rpow hℓ ((e + 1) * b) 1).and
        (nhdsWithin_le_nhds (Iio_mem_nhds
          (show (0 : ℝ) < (C * M' ^ b)⁻¹ by positivity)))))
  refine ⟨q + (e + 1) * b, C * M' ^ b * (1 + M), by positivity, η, hη, ?_⟩
  intro u hu κ hκ y t V₁ V₂ hV₁ hV₂ z d₁ d₁' d₂ d₂' d₃ d₃' r₁ r₂
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hi : 1 ≤ u.eps⁻¹ := (one_le_inv₀ hε).2 hε₁
  obtain ⟨hα₁, hα₂, hα₃⟩ := hα (show u.eps ∈ Ioo 0 η from ⟨hε, hu⟩)
  replace hα₁ := hα₁ u.alpha (H.scales u).alpha_pos (H.scales u).round
  replace hα₂ := hα₂ u.alpha (H.scales u).alpha_pos (H.scales u).round
  rw [Real.rpow_one] at hα₂
  let B := M' * u.eps⁻¹ ^ (e + 1)
  have hpow : 1 ≤ u.eps⁻¹ ^ (e + 1) := one_le_pow₀ hi
  have hpe : u.eps⁻¹ ^ e ≤ u.eps⁻¹ ^ (e + 1) := pow_le_pow_right₀ hi (Nat.le_succ e)
  have hp1 : u.eps⁻¹ ≤ u.eps⁻¹ ^ (e + 1) := le_self_pow₀ hi (Nat.succ_ne_zero e)
  have hMM : M ≤ M' := by
    change M ≤ 1 + ‖Ω‖ + 8 + seedTaperEll N Λ aStar + M
    linarith only [norm_nonneg Ω, hℓ]
  have h8 : 8 ≤ M' := by
    change 8 ≤ 1 + ‖Ω‖ + 8 + seedTaperEll N Λ aStar + M
    linarith only [norm_nonneg Ω, hℓ, hM]
  have hjet {x : ℝ} (hx : x ≤ M * u.eps⁻¹ ^ e) : x ≤ B :=
    hx.trans (mul_le_mul hMM hpe (by positivity) hM₀.le)
  have hBb : B ^ b = M' ^ b * u.eps⁻¹ ^ ((e + 1) * b) := by
    change (M' * u.eps⁻¹ ^ (e + 1)) ^ b = _
    rw [mul_pow, ← pow_mul]
  have hB₀ : 0 < B := by positivity
  have hX : (1 + ‖Ω‖) * u.eps⁻¹ ≤ B := by
    refine mul_le_mul ?_ hp1 (by positivity) hM₀.le
    change 1 + ‖Ω‖ ≤ 1 + ‖Ω‖ + 8 + seedTaperEll N Λ aStar + M
    linarith only [hℓ, hM]
  have hκB : |κ| ≤ B := by
    have h1 : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((H.start_mem u).1.trans hκ.1)
    have h2 : radialCut u.eps ≤ u.eps⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
    rw [abs_of_pos h1]
    calc κ ≤ 2 * u.eps⁻¹ := hκ.2.trans (by linarith only [h2])
      _ ≤ M' * u.eps⁻¹ ^ (e + 1) := mul_le_mul (by linarith only [h8]) hp1 (by positivity) hM₀.le
  have hLB : |u.eps ^ 2 * seedTaperEll N Λ aStar| ≤ B := by
    rw [abs_of_pos (by positivity)]
    calc u.eps ^ 2 * seedTaperEll N Λ aStar ≤ 1 * seedTaperEll N Λ aStar :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hε.le hε₁) hℓ.le
      _ ≤ M' * 1 := by
          rw [one_mul, mul_one]
          change _ ≤ 1 + ‖Ω‖ + 8 + seedTaperEll N Λ aStar + M
          linarith only [norm_nonneg Ω, hM]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hM₀.le
  have hαpos := (H.scales u).alpha_pos
  have hαB : |u.alpha| ≤ (C * B ^ b)⁻¹ := by
    rw [hBb, le_inv_comm₀ (abs_pos.2 hαpos.ne') (by positivity)]
    have h1 : C * M' ^ b * u.eps ≤ 1 := by
      have h2 : u.eps < (C * M' ^ b)⁻¹ := hα₃
      have h3 := (mul_le_mul_of_nonneg_left h2.le (by positivity : 0 ≤ C * M' ^ b))
      rwa [mul_inv_cancel₀ (by positivity)] at h3
    rw [← one_div |u.alpha|, le_div_iff₀ (abs_pos.2 hαpos.ne')]
    calc C * (M' ^ b * u.eps⁻¹ ^ ((e + 1) * b)) * |u.alpha| =
          C * M' ^ b * (|u.alpha| * u.eps⁻¹ ^ ((e + 1) * b)) := by ring
      _ ≤ C * M' ^ b * u.eps := by gcongr
      _ ≤ 1 := h1
  have hinv : B⁻¹ ≤ u.eps / 8 := by
    have h1 : 8 * u.eps⁻¹ ≤ B := mul_le_mul h8 hp1 (by positivity) hM₀.le
    refine (inv_anti₀ (by positivity) h1).trans_eq ?_
    rw [mul_inv, inv_inv]
    ring
  have h1 := h (α := u.alpha) (L := u.eps ^ 2 * seedTaperEll N Λ aStar) (B := B)
    (w := M * u.eps ^ (q + (e + 1) * b)) rfl (H.one_le_radius u) hε hε₁ hV₁ hV₂ hX hκB hLB hαB
    (by positivity) (hjet d₁) (hjet d₁') (hjet d₂) (hjet d₂') d₃ d₃' (hinv.trans r₁)
    (hinv.trans r₂)
  refine h1.trans ?_
  have h2 : u.eps⁻¹ ^ ((e + 1) * b) * (M * u.eps ^ (q + (e + 1) * b)) ≤ M * u.eps ^ accuracy := by
    have h3 : u.eps ^ (q : ℕ) ≤ u.eps ^ accuracy := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ hq
    calc _ = M * u.eps ^ q * (u.eps⁻¹ * u.eps) ^ ((e + 1) * b) := by
          rw [pow_add, mul_pow]
          ring
      _ = M * u.eps ^ q := by rw [inv_mul_cancel₀ hε.ne', one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hM.le
  rw [hBb]
  calc C * (M' ^ b * u.eps⁻¹ ^ ((e + 1) * b)) * (|u.alpha| + M * u.eps ^ (q + (e + 1) * b)) =
        C * M' ^ b * (|u.alpha| * u.eps⁻¹ ^ ((e + 1) * b) +
          u.eps⁻¹ ^ ((e + 1) * b) * (M * u.eps ^ (q + (e + 1) * b))) := by ring
    _ ≤ C * M' ^ b * (u.eps ^ accuracy + M * u.eps ^ accuracy) := by gcongr
    _ = _ := by ring

end SeedTaperHistory

end NLW
