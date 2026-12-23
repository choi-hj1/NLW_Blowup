module

public import NLW.Acoustic.SeedLinearizedLineTheorem
import NLW.Acoustic.JoinedLinearSeedOperator
import NLW.Acoustic.JoinedLinearLineEstimate
import NLW.Acoustic.SeedLinearizedLineCauchy
import NLW.Acoustic.SeedLinearizedLineSmall
import NLW.Acoustic.SeedTrialOpAction
import NLW.Acoustic.SeedTrialOpFamily
import NLW.Radial.PrincipalSmallActualBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The data of the directional joined problem for the seed

Theorem 3(ii). For all small `ε`, for a trial field which is a limit of smooth joined fields with
small localized norms, and whose seed solves the undamped equation above a null height `low ≥ 1
- ε ^ (1/8) / 2`, the linearization at the seed extends to the data `LineExtensionData` of the
directional joined problem, with a small part of size `ε ^ (-c) (α + η)`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Cover" => (ℝ × ℝ) × ℝ × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The values of the coefficients of an operator which is small in the directional sense. -/
private theorem near_of_lineSmall {q : JoinedParams} {E D : JoinedSmallOperator} {Λ : ℝ}
    (h : (E + (-1 : ℝ) • D).LineSmall q 44 Λ) : SeedLinearizedNear E D Λ := by
  have hb {e e' : Ball} (he : ∀ (w : LineBallWord 44) (y : Cell),
      |(w.map q.ballField (e + (-1 : ℝ) • e') : Cell → ℝ) y| ≤ Λ) (y : Cell) :
      |(e : Cell → ℝ) y - (e' : Cell → ℝ) y| ≤ Λ := by
    have h₁ := he ⟨0, Fin.elim0⟩ y
    change |(e : Cell → ℝ) y + -1 * (e' : Cell → ℝ) y| ≤ Λ at h₁
    rwa [neg_one_mul, ← sub_eq_add_neg] at h₁
  have ho {e e' : Smooth} (he : ∀ (w : LineOuterWord 44) (z : Outer), ‖z.2.2‖ = 1 →
      |(w.map q.outerField (e + (-1 : ℝ) • e') : Outer → ℝ) z| ≤ Λ) (z : Outer) (hz : ‖z.2.2‖ = 1) :
      |(e : Outer → ℝ) z - (e' : Outer → ℝ) z| ≤ Λ := by
    have h₁ := he ⟨0, Fin.elim0⟩ z hz
    change |(e : Outer → ℝ) z + -1 * (e' : Outer → ℝ) z| ≤ Λ at h₁
    rwa [neg_one_mul, ← sub_eq_add_neg] at h₁
  exact ⟨fun k n => hb (h.ball_bound.1 k n), fun k => hb (h.ball_bound.2.1 k), hb h.ball_bound.2.2,
    fun k n => ho (h.outer_bound.1 k n), fun k => ho (h.outer_bound.2.1 k), ho h.outer_bound.2.2⟩

/-- Theorem 3(ii): the data `LineExtensionData` for the seed of a trial field. Let `f` be a function
of class `C²` on the ball which is a limit of smooth joined fields with localized norms of order
`57` at most `η`, `0 < η ≤ ε ^ c`, in the sense of `SeedLinearizedApprox`. Let the glued base of `f`
solve the undamped equation along the orbit of the time, for `|y|` less than the radius of the null
height `low`, with positive denominators for `κ > low` (`SeedLinearizedSolution`), where `1
- ε ^ (1/8) / 2 ≤ low < K`. Then for every radius `S ≥ 0` less than that of `low` and every `R ≥ 1`
the linearization at this base extends to data of every size `η' ≥ ε ^ (-c) (α + η)`.

The hypotheses on the approximation are `SeedTrialOpCorrection` for `A`, that `A` vanishes for `κ > 0.9 K`,
`SeedLinearizedRepresents`, `SeedTrialOpWaveBase` for the large coefficient `P₁`, and that `P₁` vanishes for
`κ > K / 2`. Moreover `Ω₁ ≠ 0`. The exponent `c` depends only on the exponent `a ≥ 2` in the conditions on the base. -/
theorem exists_seedLinearized_lineExtensionData (a : ℕ) (ha : 2 ≤ a) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ → q.Ω.1 ≠ 0 →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ A P₁ : Smooth, SeedTrialOpCorrection 52 a q A →
          (∀ w : Outer, 9 / 10 * q.K < 1 + q.ε * w.1 → (A : Outer → ℝ) w = 0) →
          SeedTrialOpWaveBase 51 a q A P₁ →
          (∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0) →
          ∀ (low : ℝ) (P : Cover → ℝ), 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ low → low < q.K →
            SeedLinearizedRepresents q low P A → ∀ (i₀ : Option UnitSphere) (η : ℝ), 0 < η → η ≤ ε ^ c →
            ∀ (z : ℕ → q.fieldSpace) (f : Cell → ℝ), SeedLinearizedApprox q 57 i₀ low η z f → ContDiff ℝ 2 f →
              SeedLinearizedSolution q low g P f → ∀ (e : ℝ × ℝ) (S R : ℝ), 0 ≤ S →
                S < levelRadius (q.α * q.L) low → 1 ≤ R → ∀ η' : ℝ, ε⁻¹ ^ c * (q.α + η) ≤ η' →
                  LineExtensionData q P₁ e q.α S R
                    (fun s : ST => seedTrialBase q.α q.L q.K q.ε g P f (s.1 • q.ε⁻¹ • q.Ω, s.2)) η' := by
  obtain ⟨c₁, h₁⟩ := exists_seedLinearizedOperator_small 49 a (by norm_num) ha
  obtain ⟨c₂, h₂⟩ := exists_seedLinearizedOperator_sub 49 a ha
  obtain ⟨c₃, B, h₃⟩ := exists_seedLinearized_lineSmall 44
  refine ⟨c₁ + c₂ + c₃, fun ℓ Ω₀ hℓ => ?_⟩
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [h₁ ℓ Ω₀ hℓ, h₂ ℓ Ω₀ hℓ, eventually_joinedLinearOrderSmall 50 (2 * Ω₀) hℓ,
    hinv.eventually_ge_atTop B, hinv.eventually_ge_atTop 16]
    with ε h₁ h₂ hsm hB h16 p hp hpε q hε hq hα hΩ hΩ₁ g hg A P₁ hA hA₀ hP hP' low P hlow hlowK hrep i₀ η hη hηε
      z f hz hf hsol e S R hS₀ hS hR η' hη'
  have hΩ' : |q.Ω.1| + |q.Ω.2| ≤ 2 * Ω₀ := by
    have h₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
    have h₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
    linarith
  have hs := hsm p hp hpε q hε hq hα hΩ'
  have h₁ := h₁ p hp hpε q hε hq hα hΩ g hg A P₁ hA hA₀ hP i₀
  have h₂ := h₂ p hp hpε q hε hq hα hΩ g hg A P₁ hA hA₀ hP i₀
  subst hε
  have hε := q.eps_pos
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h16]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h16]
  have hα₀ := q.alpha_pos
  have hS₄ : 4 ≤ q.S := by
    refine hs.range.small_four_le_S ?_
    rw [one_div]
    exact (le_inv_comm₀ hε (by norm_num)).2 h16
  have hline {E : JoinedSmallOperator} {η : ℝ} (hη : 0 ≤ η) (hE : E.Small q 49 η) :
      E.LineSmall q 44 (q.ε⁻¹ ^ c₃ * η) := h₃ hB hS₄ (hs.omega.trans hs.omega_le) hη hE
  have hle {b : ℕ} (hb : b ≤ c₁ + c₂ + c₃) : η ≤ q.ε ^ b :=
    hηε.trans (pow_le_pow_of_le_one hε.le q.eps_lt_one.le hb)
  let E (n : ℕ) := seedLinearizedOperator q g A P₁ 0 0 (z n : Ball × Smooth)
  have h₀ : |(0 : ℝ)| ≤ η := by rw [abs_zero]; exact hη.le
  have h₀₁ : |(0 : ℝ)| ≤ 1 := by rw [abs_zero]; exact zero_le_one
  have hE (n : ℕ) : SeedLinearizedHopData 51 a 49 q g A P₁ 0 0 (z n : Ball × Smooth) ∧
      (E n).LineSmall q 44 η' := by
    obtain ⟨h₄, h₅⟩ := h₁ (z n) 0 0 η hη (hle (by omega)) (hz.le n) h₀ h₀
    refine ⟨h₄, (hline (by positivity) h₅).mono (le_trans ?_ hη')⟩
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (by positivity)
  have hnear : ∀ t > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ n' ≥ N, SeedLinearizedNear (E n) (E n') t := by
    intro t ht
    obtain ⟨D, hD, hslot⟩ := exists_fieldNorm_lower_le q (le_refl 57) i₀
    set C := q.ε⁻¹ ^ c₃ * q.ε⁻¹ ^ c₂ with hC
    have hC₀ : 0 < C := by positivity
    set s := t / C with hs'
    have hs₀ : 0 < s := div_pos ht hC₀
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hz.cauchy (s / (D + 1)) (by positivity)
    refine ⟨N, fun n hn n' hn' => ?_⟩
    have hnorm (y : UnitSphere) : q.fieldNorm (some y) (q.fieldJet 57 i₀ (z n - z n')) ≤ s := by
      refine (hslot (some y) (z n - z n')).trans ?_
      have h₄ := (hN n hn n' hn').le
      rw [dist_eq_norm, ← map_sub, le_div_iff₀ (by positivity)] at h₄
      refine le_trans ?_ h₄
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    obtain ⟨-, h₅, -⟩ := h₂ (z n) (z n') 0 0 0 0 s ⟨fun y => (hz.le n y).trans (hle (by omega)),
      fun y => (hz.le n' y).trans (hle (by omega)), hs₀, hnorm, h₀₁, h₀₁, h₀₁, h₀₁,
      by rw [sub_self, abs_zero]; exact hs₀.le, by rw [sub_self, abs_zero]; exact hs₀.le⟩
    have h₆ := near_of_lineSmall (hline (by positivity) h₅)
    have h₇ : q.ε⁻¹ ^ c₃ * (q.ε⁻¹ ^ c₂ * s) = t := by
      rw [← mul_assoc, ← hC, hs', mul_div_cancel₀ _ hC₀.ne']
    rwa [h₇] at h₆
  exact seedLinearized_lineExtensionData (k := 57) (by norm_num) hz.cauchy hz.tendsto hf (fun n => (hE n).1)
    hA.periodic (fun n => (hE n).2) hnear hΩ₁ hP.periodic hP' hlow hlowK hrep hsol hS₀ hS hR

end NLW
