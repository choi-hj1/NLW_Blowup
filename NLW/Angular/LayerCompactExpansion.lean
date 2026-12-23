module

public import NLW.Angular.LayerUniformExpansion
public import NLW.Angular.LayerCompactAlgebra

import NLW.Angular.LayerCompactSource
import NLW.Angular.LayerCompactDifferential
import NLW.Angular.LayerCompactInverse

/-! # Normalized departure-layer coefficients on both radial intervals

The inward expansion of Section 4.2 also has uniform bounds through every slow jet and Fourier
weight order on the compact nonnegative interval. The inward bounds of the same velocity
coefficients control the left-normalized potential there.
-/

public section

open scoped ContDiff

namespace NLW

open SlowProfile

/-- A single finite normalized expansion solves the coefficient equations
through degree `N`. The leading profiles and all corrections have uniform
exponential-polynomial bounds on the inward interval and uniform bounds on
`[0, R]`, in every slow jet and Fourier weight order. -/
theorem exists_finite_layer_profile_expansion_normalized_uniform_on_intervals
    {ι : Type} (a : ι → ℝ) (Γ : ι → ℝ × ℝ → ℝ)
    (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) {lo hi : ℝ} (hlo : 0 < lo)
    (hbox : ∀ i y, lo ≤ Γ i y ∧ Γ i y ≤ hi) (ha : ∀ i, a i ≤ 0)
    (hΓjets : ∀ n : ℕ, 1 ≤ n → ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B)
    {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    (cTime c₁ c₂ zFull speedCorrection : ∀ i, SlowProfile (a i))
    (radialTaylor zerothTaylor : ∀ i, ℕ → SlowProfile (a i))
    (hcTime : LayerUniformBound a (fun _ _ ↦ 1) cTime)
    (hc₁ : LayerUniformBound a (fun _ _ ↦ 1) c₁)
    (hc₂ : LayerUniformBound a (fun _ _ ↦ 1) c₂)
    (hzFull : LayerUniformBound a (fun _ _ ↦ 1) zFull)
    (hspeed : LayerUniformBound a (fun _ _ ↦ 1) speedCorrection)
    (hR : ∀ k, LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ radialTaylor i k))
    (hZ : ∀ k, LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ zerothTaylor i k))
    (N : ℕ) {R : ℝ} (hR₀ : 0 ≤ R)
    (hcTimeCompact : LayerCompactBound a R cTime)
    (hc₁Compact : LayerCompactBound a R c₁)
    (hc₂Compact : LayerCompactBound a R c₂)
    (hzFullCompact : LayerCompactBound a R zFull)
    (hspeedCompact : LayerCompactBound a R speedCorrection)
    (hRCompact : ∀ k < N, LayerCompactBound a R (fun i ↦ radialTaylor i k))
    (hZCompact : ∀ k < N, LayerCompactBound a R (fun i ↦ zerothTaylor i k)) :
    let L := fun i ↦ layerProfileFormalData (hΓ i) P Λ (cTime i) (c₁ i) (c₂ i)
      (zFull i) (speedCorrection i) (radialTaylor i) (zerothTaylor i)
    let half := fun i ↦ algebraMap ℚ (SlowProfile (a i)) (1 / 2 : ℚ)
    let W := fun i (x : ProfilePoint) ↦ Real.exp (x.1 / Γ i x.2)
    ∃ u h : ℕ → ∀ i, SlowProfile (a i),
      (∀ i,
        u 0 i = layerProfileU₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1) ∧
        h 0 i = layerProfileH₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1) ∧
        fastTemporalDerivation P (u 0 i) = 0 ∧
        fastTemporalDerivation P (u 1 i) = -(2 * (L i).z * u 0 i) ∧
        u 1 i - angularMean (u 1 i) = fastTemporalInverse P (-(2 * (L i).z * u 0 i)) ∧
        angularMean (u (N + 1) i) = 0 ∧
        (∀ j ≤ N,
          (L i).residualCoeff (fun k ↦ u k i) (fun k ↦ h k i) j = 0 ∧
          kappaDerivation (a i) (h j i) = (L i).potentialRhsCoeff (fun k ↦ u k i) j) ∧
        (∀ j, 0 < j → j ≤ N →
          let b := angularMean (u j i)
          let F := (L i).knownCoeff (fun k ↦ u k i) (fun k ↦ h k i) j (u j i - b)
          b = layerProfileLinearInverseAtZero (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)
            (ha i) (-angularMean F) ∧
          h j i = layerRadialPrimitive ((L i).potentialRhsCoeff (fun k ↦ u k i) j) ∧
          u (j + 1) i - angularMean (u (j + 1) i) =
            fastTemporalInverse P (-(F - angularMean F) - 2 * (L i).z * b +
              half i * (L i).angularSquare (h j i)) ∧
          (∀ y q, layerProfileCoefficientTrace 0 (ha i) b y q = 0) ∧
          (∀ y q, layerProfileCoefficientTrace (a i) le_rfl (h j i) y q = 0)) ∧
        (∀ j > N + 1, u j i = 0) ∧ (∀ j > N, h j i = 0)) ∧
      (∀ j ≤ N + 1, LayerUniformBound a W (u j) ∧ LayerUniformBound a W (h j)) ∧
      (∀ j ≤ N + 1, LayerCompactBound a R (u j) ∧ LayerCompactBound a R (h j)) := by
  intro L half W
  obtain ⟨u, h, hspec, hinward⟩ :=
    exists_finite_layer_profile_expansion_normalized_uniform a Γ hΓ hlo hbox ha hΓjets hP Λ
      cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor
      hcTime hc₁ hc₂ hzFull hspeed hR hZ N
  refine ⟨u, h, hspec, hinward, ?_⟩
  let centered (j : ℕ) (i : ι) := u j i - angularMean (u j i)
  let B (n : ℕ) : ℝ := if hn : 1 ≤ n then (hΓjets n hn).choose else 0
  have hB (n : ℕ) (hn : 1 ≤ n) (i : ι) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B n := by
    simpa only [B, dite_eq_left hn] using (hΓjets n hn).choose_spec i y
  have hu₀ : LayerCompactBound a R (u 0) := by
    rw [funext fun i ↦ (hspec i).1]
    exact layerCompactBound_layerProfileU₀ hΓ hlo hbox hB
  have hh₀ : LayerCompactBound a R (h 0) := by
    rw [funext fun i ↦ (hspec i).2.1]
    exact layerCompactBound_layerProfileH₀ hΓ hlo hbox hB
  have hcenter₁ : LayerCompactBound a R (centered 1) := by
    have he : centered 1 = fun i ↦ fastTemporalInverse P (-(2 * (L i).z * u 0 i)) :=
      funext fun i ↦ (hspec i).2.2.2.2.1
    rw [he]
    exact LayerCompactBound.layerProfile_firstCentered hΓ P Λ cTime c₁ c₂ zFull
      speedCorrection radialTaylor zerothTaylor hu₀ hzFullCompact
  have hprefix : ∀ k ≤ N,
      (∀ j ≤ k, LayerCompactBound a R (u j) ∧ LayerCompactBound a R (h j)) ∧
      LayerCompactBound a R (centered (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun j hj ↦ Nat.eq_zero_of_le_zero hj ▸ ⟨hu₀, hh₀⟩, hcenter₁⟩
    | succ k ih =>
      intro hk
      obtain ⟨hearlier, hcenter⟩ := ih (Nat.le_of_succ_le hk)
      have hnorm (i : ι) :=
        (hspec i).2.2.2.2.2.2.2.1 (k + 1) (Nat.zero_lt_succ k) hk
      obtain ⟨_, hu, hh, hnext⟩ :=
        LayerCompactBound.layerProfile_normalizedStep hΓ P Λ cTime c₁ c₂ zFull speedCorrection
          radialTaylor zerothTaylor hlo hbox ha hR₀ hΓjets (Nat.zero_lt_succ k)
          hcTimeCompact hc₁Compact hc₂Compact hzFullCompact hspeedCompact
          (fun j hj ↦ hRCompact j (hj.trans_le hk)) (fun j hj ↦ hZCompact j (hj.trans_le hk))
          (u := u) (h := h)
          (fun j hj ↦ (hearlier j (Nat.le_of_lt_succ hj)).1)
          (fun j hj ↦ (hearlier j (Nat.le_of_lt_succ hj)).2)
          hcenter hspeed (fun j hj ↦ (hinward j (hj.trans (hk.trans (Nat.le_succ N)))).1)
          (fun i ↦ (hnorm i).1) (fun i ↦ (hnorm i).2.1)
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le hj with rfl | hj
        · exact ⟨hu, hh⟩
        · exact hearlier j (Nat.le_of_lt_succ hj)
      · have he : centered (k + 1 + 1) = _ := funext fun i ↦ (hnorm i).2.2.1
        rw [he]
        exact hnext
  obtain ⟨hcoeff, hlast⟩ := hprefix N le_rfl
  intro j hj
  rcases eq_or_lt_of_le hj with rfl | hj
  · have huLast : centered (N + 1) = u (N + 1) := by
      funext i
      change u (N + 1) i - angularMean (u (N + 1) i) = u (N + 1) i
      rw [(hspec i).2.2.2.2.2.1, sub_zero]
    have hhLast : h (N + 1) = fun _ ↦ 0 :=
      funext fun i ↦ (hspec i).2.2.2.2.2.2.2.2.2 (N + 1) (Nat.lt_succ_self N)
    exact ⟨huLast ▸ hlast, hhLast.symm ▸ LayerCompactBound.zero⟩
  · exact hcoeff j (Nat.le_of_lt_succ hj)

end NLW
