module

public import NLW.Angular.LayerCompactInverse

import NLW.Angular.LayerUniformSource

/-! # Compact source bounds for the normalized departure layer

The positive-radius source estimates close one step of the recursion in Section 4.2. The inward
velocity bounds control the contribution of the negative interval to the left-normalized potential.
-/

public section

open scoped ContDiff

namespace NLW.SlowProfile.LayerCompactBound

variable {ι : Type} {a : ι → ℝ} {Γ : ι → ℝ × ℝ → ℝ} {R : ℝ}
variable (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (P Λ : ℕ)
variable (cTime c₁ c₂ zFull speedCorrection : ∀ i, SlowProfile (a i))
variable (radialTaylor zerothTaylor : ∀ i, ℕ → SlowProfile (a i))
variable {u h : ℕ → ∀ i, SlowProfile (a i)}

local notation "L" => fun i ↦ layerProfileFormalData (hΓ i) P Λ (cTime i) (c₁ i) (c₂ i)
  (zFull i) (speedCorrection i) (radialTaylor i) (zerothTaylor i)
local notation "W" => fun i (x : ProfilePoint) ↦ Real.exp (Prod.fst x / Γ i (Prod.snd x))

/-- At positive degree `j`, the compact bounds on earlier profiles, earlier
Taylor data, and the current centered velocity control the current mean and
velocity on `[0, R]`. The inward graph-speed and velocity bounds also control
the accumulated potential from the left endpoint. These estimates give the
compact bound for the next fast inverse output. -/
theorem layerProfile_normalizedStep {lo hi : ℝ} (hlo : 0 < lo)
    (hbox : ∀ i y, lo ≤ Γ i y ∧ Γ i y ≤ hi) (ha : ∀ i, a i ≤ 0) (hR₀ : 0 ≤ R)
    (hΓjets : ∀ n : ℕ, 1 ≤ n → ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B)
    {j : ℕ} (hj : 0 < j)
    (hcTime : LayerCompactBound a R cTime) (hc₁ : LayerCompactBound a R c₁)
    (hc₂ : LayerCompactBound a R c₂) (hzFull : LayerCompactBound a R zFull)
    (hspeed : LayerCompactBound a R speedCorrection)
    (hR : ∀ k < j, LayerCompactBound a R (fun i ↦ radialTaylor i k))
    (hZ : ∀ k < j, LayerCompactBound a R (fun i ↦ zerothTaylor i k))
    (hu : ∀ k < j, LayerCompactBound a R (u k))
    (hh : ∀ k < j, LayerCompactBound a R (h k))
    (hv : LayerCompactBound a R (fun i ↦ u j i - SlowProfile.angularMean (u j i)))
    (hspeedInward : LayerUniformBound a (fun _ _ ↦ 1) speedCorrection)
    (huInward : ∀ k ≤ j, LayerUniformBound a W (u k)) :
    let b := fun i ↦ SlowProfile.angularMean (u j i)
    let F := fun i ↦ (L i).knownCoeff (fun k ↦ u k i) (fun k ↦ h k i) j (u j i - b i)
    (∀ i, b i = SlowProfile.layerProfileLinearInverseAtZero (hΓ i)
      (fun y ↦ hlo.trans_le (hbox i y).1) (ha i) (-SlowProfile.angularMean (F i))) →
    (∀ i, h j i = SlowProfile.layerRadialPrimitive ((L i).potentialRhsCoeff (fun k ↦ u k i) j)) →
    LayerCompactBound a R b ∧ LayerCompactBound a R (u j) ∧ LayerCompactBound a R (h j) ∧
      LayerCompactBound a R (fun i ↦ SlowProfile.fastTemporalInverse P
        (-(F i - SlowProfile.angularMean (F i)) - 2 * (L i).z * b i +
          algebraMap ℚ (SlowProfile (a i)) (1 / 2 : ℚ) * (L i).angularSquare (h j i))) := by
  intro b F hb hp
  have hΓall (n : ℕ) : ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B := by
    cases n with
    | zero =>
      refine ⟨hi, fun i y ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hlo.le.trans (hbox i y).1)]
      exact (hbox i y).2
    | succ n => exact hΓjets (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have hF : LayerCompactBound a R F :=
    layerProfile_knownCoeff hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor
      hΓall hj hcTime hc₁ hc₂ hzFull hspeed hR hZ hu hh hv
  choose B hB using hΓall
  have hbBound : LayerCompactBound a R b := by
    rw [funext hb]
    exact hF.angularMean.neg.layerProfileLinearInverseAtZero hΓ hlo hbox
      (fun n _ ↦ hB n) ha
  have huBound : LayerCompactBound a R (u j) := by
    change LayerCompactBound a R (fun i ↦ SlowProfile.angularMean (u j i)) at hbBound
    simpa only [sub_add_cancel] using hv.add hbBound
  have hpSource := layerProfile_potentialRhsCoeff hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor j hspeed (fun k hk ↦ (lt_or_eq_of_le hk).elim (hu k)
      (fun he ↦ he ▸ huBound))
  have hpInward := LayerUniformBound.layerProfile_potentialRhsCoeff hΓ P Λ cTime c₁ c₂ zFull
    speedCorrection radialTaylor zerothTaylor j hspeedInward huInward
  have hpBound : LayerCompactBound a R (h j) := by
    rw [funext hp]
    exact hpSource.layerRadialPrimitive hpInward ha hR₀
      (hlo.trans_le (le_max_left lo hi))
      (fun i y ↦ ⟨hlo.trans_le (hbox i y).1, (hbox i y).2.trans (le_max_right lo hi)⟩)
  exact ⟨hbBound, huBound, hpBound,
    layerProfile_nextCentered hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor
      hF hbBound hpBound hzFull⟩

end NLW.SlowProfile.LayerCompactBound
