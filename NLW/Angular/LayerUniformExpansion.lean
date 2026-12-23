module

public import NLW.Angular.LayerNormalized
public import NLW.Angular.LayerLeadingDecay
public import NLW.Angular.LayerUniformSource

/-! # Uniform normalized departure-layer expansions

The finite coefficient recursion preserves the local inward exponential
weight uniformly over the frozen coefficient families.
-/

public section

open scoped ContDiff

namespace NLW

open SlowProfile

/-- A family of normalized expansions solving the residual and potential
coefficient equations through degree `N`. Every coefficient through degree
`N + 1` has a uniform exponential-polynomial bound on the nonpositive region.
At the last velocity order the centered bound is the full bound, because that
coefficient has zero mean. The potential at that order is zero. -/
theorem exists_finite_layer_profile_expansion_normalized_uniform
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
    (N : ℕ) :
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
      (∀ j ≤ N + 1, LayerUniformBound a W (u j) ∧ LayerUniformBound a W (h j)) := by
  intro L half W
  let expansion (i : ι) := exists_finite_layer_profile_expansion_normalized
    (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1) (ha i) hP Λ
    (cTime i) (c₁ i) (c₂ i) (zFull i) (speedCorrection i) (radialTaylor i) (zerothTaylor i) N
  let u (j : ℕ) (i : ι) := (expansion i).choose j
  let h (j : ℕ) (i : ι) := (expansion i).choose_spec.choose j
  have hspec (i : ι) := (expansion i).choose_spec.choose_spec
  refine ⟨u, h, hspec, ?_⟩
  let centered (j : ℕ) (i : ι) := u j i - angularMean (u j i)
  let B (n : ℕ) : ℝ := if hn : 1 ≤ n then (hΓjets n hn).choose else 0
  have hB (n : ℕ) (hn : 1 ≤ n) (i : ι) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B n := by
    simpa only [B, dite_eq_left hn] using (hΓjets n hn).choose_spec i y
  have hu₀ : LayerUniformBound a W (u 0) := by
    have he : u 0 = fun i ↦
        layerProfileU₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1) :=
      funext fun i ↦ (hspec i).1
    rw [he]
    exact exists_uniform_jetSeminorm_layerProfileU₀_le_exp_poly a Γ hΓ hlo hbox B hB
  have hh₀ : LayerUniformBound a W (h 0) := by
    have he : h 0 = fun i ↦
        layerProfileH₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1) :=
      funext fun i ↦ (hspec i).2.1
    rw [he]
    exact exists_uniform_jetSeminorm_layerProfileH₀_le_exp_poly a Γ hΓ hlo hbox B hB
  have hcenter₁ : LayerUniformBound a W (centered 1) := by
    have hz := LayerUniformBound.layerProfile_z hΓ P Λ cTime c₁ c₂ zFull speedCorrection
      radialTaylor zerothTaylor hzFull
    have hz₂ : LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ 2 * (L i).z) := by
      simpa only [two_mul] using hz.add hz (fun _ _ _ ↦ zero_le_one)
    have hprod := hz₂.mul_of_polynomial hu₀ (fun i x _ ↦ (Real.exp_pos (x.val.1 / Γ i x.val.2)).le)
    have he : centered 1 = fun i ↦ fastTemporalInverse P (-(2 * (L i).z * u 0 i)) :=
      funext fun i ↦ (hspec i).2.2.2.2.1
    rw [he]
    exact hprod.neg.fastTemporalInverse P
  have hprefix : ∀ k ≤ N,
      (∀ j ≤ k, LayerUniformBound a W (u j) ∧ LayerUniformBound a W (h j)) ∧
      LayerUniformBound a W (centered (k + 1)) := by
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
        LayerUniformBound.layerProfile_normalizedStep hΓ P Λ cTime c₁ c₂ zFull speedCorrection
          radialTaylor zerothTaylor hlo hbox ha hΓjets (Nat.zero_lt_succ k)
          hcTime hc₁ hc₂ hzFull hspeed (fun j _ ↦ hR j) (fun j _ ↦ hZ j)
          (u := u) (h := h)
          (fun j hj ↦ (hearlier j (Nat.le_of_lt_succ hj)).1)
          (fun j hj ↦ (hearlier j (Nat.le_of_lt_succ hj)).2)
          hcenter (fun i ↦ (hnorm i).1) (fun i ↦ (hnorm i).2.1)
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
    have hhLast : h (N + 1) = 0 :=
      funext fun i ↦ (hspec i).2.2.2.2.2.2.2.2.2 (N + 1) (Nat.lt_succ_self N)
    exact ⟨huLast ▸ hlast, hhLast.symm ▸ LayerUniformBound.zero⟩
  · exact hcoeff j (Nat.le_of_lt_succ hj)

end NLW
