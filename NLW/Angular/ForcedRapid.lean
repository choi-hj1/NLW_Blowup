module

public import NLW.Angular.ForcedWave
public import NLW.Angular.ProfileJets

import NLW.Angular.CharacteristicJets
import NLW.Angular.CharacteristicWeight
import NLW.Angular.InverseLabelJets
import NLW.Angular.LabelRapidIntegral
import Mathlib.Tactic.NormNum

/-! # Rapid within jets of the forced Burgers wave

In characteristic coordinates, the source is multiplied by the angular Jacobian.
Damped integration at fixed labels preserves its weighted jet bounds. Multiplication
by the reciprocal Jacobian and pullback by the inverse labels then give the
Eulerian bounds, including at the initial time.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "E" => ℝ × (ℝ × ℝ) × ℝ
local notation "D(" k ")" => Set.prod (Ici k) (univ : Set ((ℝ × ℝ) × ℝ))

/-- The actual forced Burgers wave is smooth on the closed time half-space, and
all its time, spatial, and angular within jets obey every slow profile weight.
The forcing has these bounds on the same half-space, the amplitude has bounded
jets globally, and the characteristic displacement parameter stays in the
quarter strip. No angular periodicity is needed. -/
theorem profile_rapid_forcedBurgWave {κ₀ b n : ℝ} {v : ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} {F : E → ℝ} {S : Set (ℝ × ℝ)}
    (hb : 0 < b) (ha : ContDiff ℝ ∞ a)
    (haJet : ∀ m : ℕ, ∃ A ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m a y‖ ≤ A)
    (hsmall : ∀ κ ∈ Ici κ₀, ∀ y, |n * a y * burgIntegral b κ| ≤ 1 / 4)
    (hF : ContDiffOn ℝ ∞ F D(κ₀))
    (hFJet : ∀ m j c : ℕ, ∃ C : ℝ, ∀ p ∈ D(κ₀),
      profileSlowWeight S j c (p.1, p.2.1) * ‖iteratedFDerivWithin ℝ m F D(κ₀) p‖ ≤ C) :
    ContDiffOn ℝ ∞ (forcedBurgWave b n κ₀ v a F) D(κ₀) ∧
      ∀ m j c : ℕ, ∃ C : ℝ, ∀ p ∈ D(κ₀),
        profileSlowWeight S j c (p.1, p.2.1) *
          ‖iteratedFDerivWithin ℝ m (forcedBurgWave b n κ₀ v a F) D(κ₀) p‖ ≤ C := by
  let X : E → E := fun p ↦ burgCharacteristic b n (a p.2.1) v p.2.1 p.2.2 p.1
  let J : E → ℝ := fun p ↦ burgJacobian b n (a p.2.1) p.2.2 p.1
  let Q : E → E := fun p ↦ (p.1, burgCharacteristicLabel b n v a p)
  have hstrip : ∀ p ∈ D(κ₀), |n * a p.2.1 * burgIntegral b p.1| ≤ 1 / 4 :=
    fun p hp ↦ hsmall p.1 hp.1 p.2.1
  have hFJet' (m j c : ℕ) : ∃ C ≥ (0 : ℝ), ∀ p ∈ D(κ₀),
      profileSlowWeight S j c (p.1, p.2.1) * ‖iteratedFDerivWithin ℝ m F D(κ₀) p‖ ≤ C := by
    obtain ⟨C, hC⟩ := hFJet m j c
    exact ⟨max 0 C, le_max_left _ _, fun p hp ↦ (hC p hp).trans (le_max_right _ _)⟩
  have hX : ContDiffOn ℝ ∞ X D(κ₀) := (contDiff_burgCharacteristic_labels ha).contDiffOn
  obtain ⟨hFX, hFXJet⟩ := contDiffOn_comp_and_profile_slow_weight_bounds hF hX
    (v := v) (fun _ _ ↦ rfl) (fun _ _ ↦ Or.inl rfl) hFJet'
    (exists_bound_iteratedFDerivWithin_burgCharacteristic hb v ha haJet)
  have hJ : ContDiffOn ℝ ∞ J D(κ₀) := (contDiff_burgJacobian_labels ha).contDiffOn
  obtain ⟨hsource, hsourceJet⟩ := contDiffOn_mul_and_profile_slow_weight_bounds hFX hJ hFXJet
    (exists_bound_iteratedFDerivWithin_burgJacobian hb ha haJet)
  have hsourceEq : forcedBurgCharacteristicSource b n v a F = fun p ↦ (F ∘ X) p * J p := by
    funext p
    exact mul_comm _ _
  let U := labelDampedIntegral b κ₀ (forcedBurgCharacteristicSource b n v a F)
  obtain ⟨hU, hUJet⟩ := profile_rapid_forcedBurgCharacteristic_numerator hb
    (hsourceEq.symm ▸ hsource) (S := S) (by
      rw [hsourceEq]
      intro m j c
      obtain ⟨C, _, hC⟩ := hsourceJet m j c
      exact ⟨C, hC⟩)
  have hUJet' (m j c : ℕ) : ∃ C ≥ (0 : ℝ), ∀ p ∈ D(κ₀),
      profileSlowWeight S j c (p.1, p.2.1) * ‖iteratedFDerivWithin ℝ m U D(κ₀) p‖ ≤ C := by
    obtain ⟨C, hC⟩ := hUJet m j c
    exact ⟨max 0 C, le_max_left _ _, fun p hp ↦ (hC p hp).trans (le_max_right _ _)⟩
  have hInvJ : ContDiffOn ℝ ∞ (fun p ↦ (J p)⁻¹) D(κ₀) :=
    contDiffOn_inv_burgJacobian_labels ha hstrip
  obtain ⟨hquot, hquotJet⟩ := contDiffOn_mul_and_profile_slow_weight_bounds hU hInvJ hUJet'
    (exists_bound_iteratedFDerivWithin_inv_burgJacobian hb ha haJet hstrip)
  have hfootQuarter (p : E) (hp : κ₀ ≤ p.1) :
      |n * a (p.2.1 - (p.1 - 1) • v) * burgIntegral b p.1| ≤ 1 / 4 :=
    hsmall p.1 hp _
  have hQ : ContDiffOn ℝ ∞ Q D(κ₀) := contDiffOn_burgCharacteristicLabel_with_time ha
    (fun p hp ↦ (hfootQuarter p hp).trans_lt (by norm_num))
  obtain ⟨hwave, hwaveJet⟩ := contDiffOn_comp_and_profile_slow_weight_bounds hquot hQ
    (v := v) (fun _ _ ↦ rfl) (fun _ _ ↦ Or.inr rfl) hquotJet
    (exists_bound_iteratedFDerivWithin_burgCharacteristicLabel_with_time hb ha haJet hfootQuarter)
  have hwaveEq : forcedBurgWave b n κ₀ v a F = (fun p ↦ U p * (J p)⁻¹) ∘ Q := by
    funext p
    simp only [forcedBurgWave, forcedBurgCharacteristic_eq_labelDampedIntegral_div,
      Function.comp_apply, Q, U, J, div_eq_mul_inv]
  rw [hwaveEq]
  exact ⟨hwave, fun m j c ↦ by
    obtain ⟨C, _, hC⟩ := hwaveJet m j c
    exact ⟨C, hC⟩⟩

end NLW
