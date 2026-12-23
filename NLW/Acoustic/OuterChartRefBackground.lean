module

public import NLW.Acoustic.OuterChartRefPoly
import all NLW.Acoustic.OuterExactTwoJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The background of a height and a potential

Section 6.3, for the proof of (6.9). The words of the background of a comparison potential on the
graphs of a height are of polynomial size in `ε⁻¹` at a point, if the words of the height along the
section and those of the potential at fixed height are.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter

/-- Section 6.3, for the proof of (6.9): polynomial bounds of the background of a height `h` and a
potential `G` in a cap, through the order `M`. The bounds of the words of `h` and `G` are needed
through the order `M + 2`. -/
theorem exists_outerChartRef_capWord_le {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (Ω : Angles) (M q : ℕ) :
    ∃ q' : ℕ, ∃ ε₀ > (0 : ℝ), ∀ {ε J t : ℝ} {h G : Phys → ℝ} {θ : Angles} {y : UnitSphere}, 0 < ε → ε < ε₀ →
      1 ≤ J → ContDiff ℝ ∞ h → (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) → ContDiff ℝ ∞ G →
      let x₀ : Phys := (t, (θ, (ρ (y : Space) : Space)))
      |h x₀| ≤ 4 → 1 / 2 ≤ |dampingAmbientWord J h [none] x₀| → |dampingAmbientWord J h [none] x₀| ≤ 2 →
      (∀ v : List MixedLetter, 0 < v.length → v.length ≤ M + 2 → |dampingAmbientWord J h v x₀| ≤ (ε ^ q)⁻¹) →
      (∀ v : List MixedLetter, v.length ≤ M + 2 → |dampingAmbientWord J G v (h x₀, x₀.2)| ≤ (ε ^ q)⁻¹) →
      ∀ w, w.length ≤ M → ‖outerExactCapWord .outgoing ε J Ω h G pole ρ (t, (θ, (y : Space))) w‖ ≤
        (ε ^ q')⁻¹ := by
  obtain ⟨q₁, ε₁, hε₁₀, h₁⟩ := exists_outerChartRef_height_word_le hρ hcap Ω M q
  obtain ⟨K, hK, h₂⟩ := exists_outerExactTwoJet_word_le hρ hcap M
  have hK₀ := zero_le_one.trans hK
  let c := K * (1 + ‖Ω‖) ^ 2
  have hc : 0 ≤ c := by positivity
  refine ⟨q₁ + (2 + q * M + q) + 1, min ε₁ (1 / (c + 1)), by positivity, ?_⟩
  intro ε J t h G θ y hε hεm hJ hh hrate hG x₀ hh₀ hr₁ hr₂ hw hGw w hwM
  have hsum : ε * (c + 1) ≤ 1 := ((lt_div_iff₀ (by positivity)).mp (hεm.trans_le (min_le_right _ _))).le
  have hεc := mul_nonneg hε.le hc
  have hε₁ : ε ≤ 1 := by linarith only [hsum, hεc]
  have h0 : ContDiff ℝ ∞ (fun _ : Phys ↦ (0 : ℝ)) := contDiff_const
  have hT := contDiff_outerExactTwoJet (J := J) (Ω := Ω) hε.ne' hh hrate hρ hcap hG
  let S : OuterExactJetSpace →L[ℝ] FiniteAcousticBackground :=
    outerExactShift.comp (ContinuousLinearMap.snd ℝ ℝ (AcousticOuterFirstJet × AcousticOuterSecondJet))
  have hfun : outerExactCapBackground .outgoing ε J Ω h G pole ρ = fun e ↦
      outerExactCapBackground .outgoing ε J Ω h (fun _ ↦ 0) pole ρ e +
        S (outerExactTwoJet ε J Ω h pole ρ G e) := by
    funext e
    have h₃ := outerExactCapBackground_eq_add (mode := .outgoing) (ε := ε) (J := J) (Ω := Ω)
      (height := h) (p := pole) (ρ := ρ) hG h0 e
    rw [show (fun z : Phys ↦ G z - (fun _ : Phys ↦ (0 : ℝ)) z) = G from funext fun z ↦ sub_zero (G z)] at h₃
    exact h₃
  have heq : outerExactCapWord .outgoing ε J Ω h G pole ρ (t, (θ, (y : Space))) w =
      outerExactCapWord .outgoing ε J Ω h (fun _ ↦ 0) pole ρ (t, (θ, (y : Space))) w +
        S (dampingAmbientWord J (outerExactTwoJet ε J Ω h pole ρ G) w (t, (θ, (y : Space)))) := by
    change dampingAmbientWord J (outerExactCapBackground .outgoing ε J Ω h G pole ρ) w _ = _
    have hST : ContDiff ℝ ∞ (fun e ↦ S (outerExactTwoJet ε J Ω h pole ρ G e)) := S.contDiff.comp hT
    rw [hfun, congrFun (outerExactWord_add (contDiff_outerExactCapBackground hε.ne' hh h0 hrate hρ hcap)
      hST w) (t, (θ, (y : Space)))]
    exact congrArg (_ + ·) (congrFun (outerExactWord_clm (J := J) S hT w) _)
  have hH : 1 ≤ (ε ^ q)⁻¹ := (one_le_inv₀ (pow_pos hε q)).mpr (pow_le_one₀ hε.le hε₁)
  have h₃ := h₁ hε (hεm.trans_le (min_le_left _ _)) hJ hh hrate hh₀ hr₁ hr₂ hw w hwM
  have h₄ := h₂ (Ω := Ω) hε hε₁ hJ hH hh hrate hG t θ y (fun v hv₀ hv ↦ hw v hv₀ (by omega)) hGw w hwM
  have h₅ : ‖S (dampingAmbientWord J (outerExactTwoJet ε J Ω h pole ρ G) w (t, (θ, (y : Space))))‖ ≤
      ‖dampingAmbientWord J (outerExactTwoJet ε J Ω h pole ρ G) w (t, (θ, (y : Space)))‖ := by
    change ‖outerExactShift _‖ ≤ _
    rw [norm_outerExactShift_apply]
    exact norm_snd_le _
  rw [heq]
  have h₆ := (norm_add_le _ _).trans (add_le_add h₃ (h₅.trans h₄))
  refine h₆.trans ?_
  set p₁ := (ε ^ q₁)⁻¹ with hp₁
  set p₂ := (ε ^ (2 + q * M + q))⁻¹ with hp₂
  have i₁ : 1 ≤ p₁ := (one_le_inv₀ (pow_pos hε _)).mpr (pow_le_one₀ hε.le hε₁)
  have i₂ : 1 ≤ p₂ := (one_le_inv₀ (pow_pos hε _)).mpr (pow_le_one₀ hε.le hε₁)
  have e₁ : K * (1 + ‖Ω‖) ^ 2 * (ε ^ 2)⁻¹ * (ε ^ q)⁻¹ ^ M * (ε ^ q)⁻¹ = c * p₂ := by
    rw [hp₂, pow_add, pow_add, pow_mul, mul_inv, mul_inv, inv_pow]
    ring
  have e₂ : (ε ^ (q₁ + (2 + q * M + q) + 1))⁻¹ = p₁ * p₂ * ε⁻¹ := by
    rw [hp₁, hp₂, pow_succ, pow_add, mul_inv, mul_inv]
  have i₃ : c + 1 ≤ ε⁻¹ := by
    rw [← one_div, le_div_iff₀ hε]
    linarith only [hsum]
  rw [e₁, e₂]
  have i₄ : p₁ ≤ p₁ * p₂ := le_mul_of_one_le_right (zero_le_one.trans i₁) i₂
  have i₅ : c * p₂ ≤ c * (p₁ * p₂) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (zero_le_one.trans i₂) i₁) hc
  calc p₁ + c * p₂ ≤ p₁ * p₂ * (c + 1) := by linarith only [i₄, i₅]
    _ ≤ _ := mul_le_mul_of_nonneg_left i₃ (by positivity)

end NLW
