module

public import NLW.Angular.ForcedCharacteristic
public import NLW.Angular.LabelIntegralJets
public import NLW.Angular.ProfileJets

/-! # Weighted jets of the forced characteristic integral

The spatial weight is evaluated at the fixed spatial label. Damped integration
preserves the joint time and label estimates for the Jacobian-weighted source.
-/

public section

open Set
open scoped ContDiff

namespace NLW

/-- Damped integration with fixed spatial and angular labels preserves all joint
within-jet bounds with independent time and spatial weights, including at the initial time. -/
theorem profile_rapid_labelDampedIntegral {a b : ℝ} {S : Set (ℝ × ℝ)}
    {g : ℝ × (ℝ × ℝ) × ℝ → ℝ} (hb : 0 < b)
    (hg : ContDiffOn ℝ ∞ g (Ici a ×ˢ univ))
    (hbound : ∀ n j c : ℕ, ∃ M : ℝ, ∀ p ∈ Ici a ×ˢ univ,
      profileSlowWeight S j c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ n g (Ici a ×ˢ univ) p‖ ≤ M) :
    ContDiffOn ℝ ∞ (labelDampedIntegral b a g) (Ici a ×ˢ univ) ∧
      ∀ n j c : ℕ, ∃ C : ℝ, ∀ p ∈ Ici a ×ˢ univ,
        profileSlowWeight S j c (p.1, p.2.1) *
          ‖iteratedFDerivWithin ℝ n (labelDampedIntegral b a g) (Ici a ×ˢ univ) p‖ ≤ C := by
  refine ⟨contDiffOn_labelDampedIntegral hg, fun n j c ↦ ?_⟩
  let W (z : (ℝ × ℝ) × ℝ) : ℝ := (1 + Metric.infDist z.1 S) ^ c
  have hW (z : (ℝ × ℝ) × ℝ) : 0 ≤ W z :=
    pow_nonneg (add_nonneg zero_le_one Metric.infDist_nonneg) _
  have hweight (p : ℝ × (ℝ × ℝ) × ℝ) (k : ℕ) :
      W p.2 * (1 + |p.1|) ^ k = profileSlowWeight S k c (p.1, p.2.1) := by
    unfold W profileSlowWeight
    exact mul_comm _ _
  have hsource (m k : ℕ) : ∃ M : ℝ, ∀ p ∈ Ici a ×ˢ univ,
      (W p.2 * (1 + |p.1|) ^ k) * ‖iteratedFDerivWithin ℝ m g (Ici a ×ˢ univ) p‖ ≤ M := by
    obtain ⟨M, hM⟩ := hbound m k c
    exact ⟨M, fun p hp ↦ hweight p k ▸ hM p hp⟩
  obtain ⟨C, hC⟩ := (rapid_labelDampedIntegral hb hg hW hsource).2 n j
  exact ⟨C, fun p hp ↦ hweight p j ▸ hC p hp⟩

/-- The source evaluated on the Burgers characteristic and multiplied by its angular
Jacobian. The label coordinates are the initial position and angle. -/
@[expose] noncomputable def forcedBurgCharacteristicSource (b n : ℝ) (v : ℝ × ℝ)
    (A : ℝ × ℝ → ℝ) (F : ℝ × (ℝ × ℝ) × ℝ → ℝ)
    (p : ℝ × (ℝ × ℝ) × ℝ) : ℝ :=
  burgJacobian b n (A p.2.1) p.2.2 p.1 *
    F (burgCharacteristic b n (A p.2.1) v p.2.1 p.2.2 p.1)

/-- The forced characteristic is the fixed-label damped integral of the
Jacobian-weighted source, divided by the angular Jacobian at the evaluation time. -/
theorem forcedBurgCharacteristic_eq_labelDampedIntegral_div (a b n : ℝ) (v y₀ : ℝ × ℝ)
    (A : ℝ × ℝ → ℝ) (F : ℝ × (ℝ × ℝ) × ℝ → ℝ) (θ₀ t : ℝ) :
    forcedBurgCharacteristic b n (A y₀) a v y₀ θ₀ F t =
      labelDampedIntegral b a (forcedBurgCharacteristicSource b n v A F) (t, y₀, θ₀) /
        burgJacobian b n (A y₀) θ₀ t := rfl

/-- Combined weighted jet bounds on the Jacobian-weighted forcing give the same
bounds on the numerator of the forced characteristic. The Jacobian at the
evaluation time remains an external divisor. -/
theorem profile_rapid_forcedBurgCharacteristic_numerator {a b n : ℝ} {v : ℝ × ℝ}
    {A : ℝ × ℝ → ℝ} {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hb : 0 < b)
    (hsource : ContDiffOn ℝ ∞ (forcedBurgCharacteristicSource b n v A F) (Ici a ×ˢ univ))
    (hbound : ∀ m j c : ℕ, ∃ M : ℝ, ∀ p ∈ Ici a ×ˢ univ,
      profileSlowWeight S j c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ m (forcedBurgCharacteristicSource b n v A F) (Ici a ×ˢ univ) p‖ ≤ M) :
    ContDiffOn ℝ ∞ (labelDampedIntegral b a (forcedBurgCharacteristicSource b n v A F))
      (Ici a ×ˢ univ) ∧
      ∀ m j c : ℕ, ∃ C : ℝ, ∀ p ∈ Ici a ×ˢ univ,
        profileSlowWeight S j c (p.1, p.2.1) *
          ‖iteratedFDerivWithin ℝ m (labelDampedIntegral b a
            (forcedBurgCharacteristicSource b n v A F)) (Ici a ×ˢ univ) p‖ ≤ C :=
  profile_rapid_labelDampedIntegral hb hsource hbound

end NLW
