module

public import NLW.Acoustic.OuterPhaseRegion
public import NLW.Acoustic.OuterPhaseSizes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The regions of the phase geometry

Theorem 2 (Section 6.4). The descriptions `OuterPhaseNear` and `OuterPhaseFar` follow from the
expansion of the profile near a point by a radial function, by the inward or outgoing waves and by a
remainder, under bounds on these terms. The sign of `R_κ` on `𝒪` follows on the inward side if the
waves which reach `𝒪` and the errors are small, and on the transition if the small terms are at most
half of `Γ / (Γ + U)`. There the radial derivative of the layer is a number between zero and one.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {J ε η η' g₁ g₂ κ K c Λ M δ : ℝ} {s : Finset ι}
  {F E : Profile → ℝ} {n : UnitSphere} {g : ℝ → ℝ} {Φ : ι → Profile × ℝ → ℝ} {ϑ : ι → Profile → ℝ}
  {w w' : ι → OuterPhaseWave}

/-- `OuterPhaseNear` from an expansion near the point. The waves have the sizes `OuterPhaseWaveSize` with
`δ = 1`, which `outerPhaseWaveSize_inward` and `outerPhaseWaveSize_outgoing` provide. The radial
function has `1 / c ≤ g' ≤ c` and `|g''| ≤ c`, and the errors of the waves, of size `ε`, and of the
remainder are together at most `1 / (2 c Λ^(7/2))`. -/
theorem outerPhaseNear_of_expansion (hJ : 1 ≤ J) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 0 ≤ K)
    (hg : ContDiffAt ℝ 2 g κ)
    (hΦ : ∀ i ∈ s, OuterPhaseTermBound J ε K (Φ i) (ϑ i) (0, κ, (n : Space)))
    (hE : OuterPhaseLeading J ε η' 0 0 ∅ w' E κ n) (hη' : 0 ≤ η')
    (hF : F =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ g q.2.1 +
      ∑ i ∈ s, ε ^ 2 * outerPhaseProfile (Φ i) (ϑ i) q + E q)
    (hw : OuterPhaseWaveSize c Λ M 1 s fun i ↦ outerPhaseWaveAt J ε (Φ i) (ϑ i) (0, κ, (n : Space)))
    (hg₁ : 1 / c ≤ deriv g κ) (hg₁' : deriv g κ ≤ c) (hg₂ : |deriv (deriv g) κ| ≤ c)
    (hη : s.card * (4 * ε * (K + K ^ 2)) + η' ≤ 1 / (2 * c * Λ ^ (7 / 2 : ℝ))) :
    OuterPhaseNear ι J ε c Λ M F κ n :=
  ⟨s, _, _, _, _, outerPhaseLeading_of_expansion hJ hε hε₁ hK hg hΦ hE hF, hw, hg₁, hg₁', hg₂,
    by positivity, hη⟩

/-- `OuterPhaseFar` from an expansion near a point with `κ ≥ 2`. The waves have the factor `δ = exp
(-c' Λ² (κ - 1))` of (3.28), and `Λ` is large depending on `c` and `c'` only. The radial function is
within `1 / 8` of `(log κ) / 2` in the scaled first two derivatives, and the errors are together at
most `1 / (32 Λ^(7/2) κ²)`. -/
theorem exists_outerPhaseFar_of_expansion {c' : ℝ} (hc : 1 ≤ c) (hc' : 0 < c') : ∃ Λ₀ ≥ (1 : ℝ),
    ∀ {ι : Type*} {J ε η' κ K Λ M : ℝ} {s : Finset ι} {F E : Profile → ℝ} {n : UnitSphere} {g : ℝ → ℝ}
      {Φ : ι → Profile × ℝ → ℝ} {ϑ : ι → Profile → ℝ} {w' : ι → OuterPhaseWave},
      Λ₀ ≤ Λ → 2 ≤ κ → 1 ≤ J → 0 < ε → ε ≤ 1 → 0 ≤ K → ContDiffAt ℝ 2 g κ →
      (∀ i ∈ s, OuterPhaseTermBound J ε K (Φ i) (ϑ i) (0, κ, (n : Space))) →
      OuterPhaseLeading J ε η' 0 0 ∅ w' E κ n → 0 ≤ η' →
      (F =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ g q.2.1 +
        ∑ i ∈ s, ε ^ 2 * outerPhaseProfile (Φ i) (ϑ i) q + E q) →
      OuterPhaseWaveSize c Λ M (Real.exp (-(c' * Λ ^ 2 * (κ - 1)))) s
        (fun i ↦ outerPhaseWaveAt J ε (Φ i) (ϑ i) (0, κ, (n : Space))) →
      |2 * κ * deriv g κ - 1| ≤ 1 / 8 → |2 * κ ^ 2 * deriv (deriv g) κ + 1| ≤ 1 / 8 →
      s.card * (4 * ε * (K + K ^ 2)) + η' ≤ 1 / (32 * Λ ^ (7 / 2 : ℝ) * κ ^ 2) →
      OuterPhaseFar ι J ε c Λ M F κ n := by
  obtain ⟨Λ₀, hΛ₀, h⟩ := exists_outerPhase_damping_small hc hc'
  refine ⟨Λ₀, hΛ₀, ?_⟩
  intro ι J ε η' κ K Λ M s F E n g Φ ϑ w' hΛ hκ hJ hε hε₁ hK hg hΦ hE hη' hF hw hg₁ hg₂ hη
  exact ⟨s, _, _, _, _, _, outerPhaseLeading_of_expansion hJ hε hε₁ hK hg hΦ hE hF, hw,
    (Real.exp_pos _).le, h Λ hΛ κ hκ, hg₁, hg₂, by positivity, hη⟩

/-- The radial derivative of the velocity from above. -/
theorem OuterPhaseLeading.radial_upper (h : OuterPhaseLeading J ε η g₁ g₂ s w F κ n)
    (hw : OuterPhaseWaveSize c Λ M δ s w) (hc : 0 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) : fderiv ℝ (phaseGraphRadial F) (0, κ, (n : Space)) (0, 1, 0) ≤
      2 * g₂ + 8 * (c ^ 2 * δ) + 2 * η := by
  have h₁ := (abs_le.mp (h.radial_le hw hc hΛ hM hδ hη).2.1).2
  linarith only [h₁]

/-- The sign in (2.10) on the inward part of `𝒪`, `1 ≤ κ ≤ 2`. The radial part has `2 κ² g₂ ≤ -1 + 1
/ 8`, the waves which reach the point have a factor `δ ≤ 1 / (128 c²)`, and the error is at most `1
/ 64`. Then `R_κ ≤ -1 / 16`. -/
theorem OuterPhaseLeading.sign_inward (h : OuterPhaseLeading J ε η g₁ g₂ s w F κ n)
    (hw : OuterPhaseWaveSize c Λ M δ s w) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1 / (128 * c ^ 2)) (hη : 0 ≤ η) (hη₁ : η ≤ 1 / 64) (hκ : 1 ≤ κ) (hκ₂ : κ ≤ 2)
    (hg₂ : 2 * κ ^ 2 * g₂ ≤ -(7 / 8)) :
    fderiv ℝ (phaseGraphRadial F) (0, κ, (n : Space)) (0, 1, 0) ≤ -(1 / 16) := by
  have hc₀ : 0 < c := one_pos.trans_le hc
  have h₁ := h.radial_upper hw hc₀.le hΛ hM hδ hη
  have h₂ : 8 * (c ^ 2 * δ) ≤ 1 / 16 := by
    calc 8 * (c ^ 2 * δ) ≤ 8 * (c ^ 2 * (1 / (128 * c ^ 2))) := by gcongr
      _ = _ := by
        field_simp
        norm_num
  have hκ4 : κ ^ 2 ≤ 4 := (pow_le_pow_left₀ (by linarith only [hκ]) hκ₂ 2).trans (by norm_num)
  have h₃ : 2 * g₂ ≤ -(7 / 32) := by
    have hneg : g₂ ≤ 0 := by
      by_contra hcon
      have : 0 ≤ 2 * κ ^ 2 * g₂ := by
        have := (not_le.mp hcon).le
        positivity
      linarith only [this, hg₂]
    have h₄ := mul_le_mul_of_nonpos_right hκ4 hneg
    linarith only [h₄, hg₂]
  linarith only [h₁, h₂, h₃, hη₁]

/-- The radial derivative of the layer, `u / (Γ + u)` for a velocity difference `0 ≤ u ≤ U`, is in
`[0, 1)`, and the sum with the inward value `-1` is at most `-Γ / (Γ + U)`. -/
theorem outerPhase_layer_slope {Γ u U : ℝ} (hΓ : 0 < Γ) (hu : 0 ≤ u) (hU : u ≤ U) :
    0 ≤ u / (Γ + u) ∧ u / (Γ + u) < 1 ∧ -1 + u / (Γ + u) ≤ -(Γ / (Γ + U)) := by
  have h₁ : 0 < Γ + u := by linarith only [hΓ, hu]
  have h₂ : 0 < Γ + U := by linarith only [h₁, hU]
  refine ⟨by positivity, (div_lt_one h₁).mpr (by linarith only [hΓ]), ?_⟩
  have h₃ : -1 + u / (Γ + u) = -(Γ / (Γ + u)) := by
    field_simp
    ring
  rw [h₃]
  exact neg_le_neg (div_le_div_of_nonneg_left hΓ.le h₁ (by linarith only [hU]))

/-- The sign in (2.10) on the part of `𝒪` in the transition. The waves reaching the point have a
factor `δ` and the radial part of the inward profile and of the layer together has `2 g₂ ≤ -1 + u /
(Γ + u) + η₀` with `0 ≤ u ≤ U`. If the small terms are at most half of `Γ / (Γ + U)`, then `R_κ ≤ -Γ
/ (2 (Γ + U))`. -/
theorem OuterPhaseLeading.sign_transition {Γ u U η₀ : ℝ}
    (h : OuterPhaseLeading J ε η g₁ g₂ s w F κ n) (hw : OuterPhaseWaveSize c Λ M δ s w) (hc : 0 ≤ c)
    (hΛ : 1 ≤ Λ) (hM : 0 < M) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hΓ : 0 < Γ) (hu : 0 ≤ u) (hU : u ≤ U)
    (hg₂ : 2 * g₂ ≤ -1 + u / (Γ + u) + η₀)
    (hsmall : η₀ + 8 * (c ^ 2 * δ) + 2 * η ≤ 1 / 2 * (Γ / (Γ + U))) :
    fderiv ℝ (phaseGraphRadial F) (0, κ, (n : Space)) (0, 1, 0) ≤ -(1 / 2 * (Γ / (Γ + U))) := by
  have h₁ := h.radial_upper hw hc hΛ hM hδ hη
  have h₂ := (outerPhase_layer_slope hΓ hu hU).2.2
  linarith only [h₁, h₂, hg₂, hsmall]

end NLW
