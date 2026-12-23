module

public import NLW.Acoustic.SeedLinearizedBase
public import NLW.Acoustic.SeedLinearizedDamping
import Mathlib.Tactic.Linarith

/-! # The operator identities for the actual approximations

Section 6.5, Theorem 3. The two identities for a base which consists of the radial background and of
an inward correction `U`, with the large coefficient `P₁` of `U` in the wave class. The hypotheses
on the base are those which are proved for the stages of the inward histories.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Cell" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

private theorem low_le {ε low : ℝ} (hε : 0 < ε) (h : 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ low) :
    1 - 3 / 4 * ε ^ (1 / 8 : ℝ) ≤ low := by
  have h₁ : 0 ≤ ε ^ (1 / 8 : ℝ) := Real.rpow_nonneg hε.le _
  linarith only [h, h₁]

/-- Section 6.5, (2.12) and Theorem 3(i). Let `U` be an inward correction with the outer
representation `A` (`SeedTrialOpRepresents`, `SeedTrialOpCorrection`), and let `P₁`, in the wave
class of order `M + 1`, be its large coefficient on the unit sphere. For every `Bs` and all small
`ε`, for every trial field `f` of class `C²` which is a limit of smooth joined fields with localized
norms of order `M + 8` at most `ε ^ (Bs + c + 2)`, all dampings `0 < δ ≤ ε ^ (Bs + c + 2) / 200` and
all orders `3 ≤ n ≤ 200`, the shifted operator at the graph of the glued base of `f` satisfies
`ShiftedOperatorIdentity` with the large coefficient `P₁` and small parts of size `ε ^ Bs`, for `κ >
low`, where `1 - ε ^ (1/8) / 2 ≤ low < K`. The exponent `c` depends only on `M ≥ 10` and `a ≥ 2`;
how small `ε` must be depends also on `Bs`, on the wave class, on `ℓ` and on `Ω₀`. -/
theorem exists_seedLinearized_shiftedOperatorIdentity_actual (M a : ℕ) (hM : 10 ≤ M) (ha : 2 ≤ a) : ∃ c : ℕ,
    ∀ (Bs : ℕ) {N : ℕ} (cW : ℝ) (W : JoinedWaveClass N) (ℓ Ω₀ : ℝ), 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ (U : Cover → ℝ) (A P₁ : Smooth),
          SeedTrialOpCorrection (M + 3) a q A → SeedTrialOpRepresents q U A → q.IsWave (M + 1) cW W P₁ →
          (∀ z : Outer, ‖z.2.2‖ = 1 → (P₁ : Outer → ℝ) z =
            waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.K U z) →
          ∀ low : ℝ, 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ low → low < q.K →
            ∀ (i₀ : Option UnitSphere) (z : ℕ → q.fieldSpace) (f : Cell → ℝ),
              SeedLinearizedApprox q (M + 8) i₀ low (ε ^ (Bs + c + 2)) z f → ContDiff ℝ 2 f →
                ∀ δ ∈ Ioc 0 (ε ^ (Bs + c + 2) / 200), ∀ (n : Order) (r : ℕ),
                  q.ShiftedOperatorIdentity P₁ M r (ε ^ Bs) (hyperboloidRadiusOf (levelRadius (q.α * q.L) low)) q.α
                    δ (((n.val - 1 : ℕ) : ℝ) * δ) stdBasis (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g
                      (fun x => U ((2 * Real.pi) • x.1, x.2)) f)) := by
  obtain ⟨c, h⟩ := exists_seedLinearized_shiftedOperatorIdentity_damping M a hM ha
  refine ⟨c, fun Bs N cW W ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h Bs ℓ Ω₀ hℓ, eventually_seedLinearizedCutBase M a ha cW W Ω₀ hℓ, self_mem_nhdsWithin]
    with ε h hbase hε₀ p hp hpε q hε hq hα hΩ g hg U A P₁ hA hU hP hP₁ low hlow hlowK i₀ z f hz hf
  obtain ⟨hcorr, hwave, hrep⟩ := hbase p hp hpε q hε hq hα hΩ U A P₁ hA hU hP hP₁
  exact h p hp hpε q hε hq hα hΩ g hg _ P₁ hcorr (fun w hw => seedLinearizedCutBase_eq_zero hw) hwave low _ hlow
    hlowK (hrep low (low_le hε₀ hlow)) i₀ z f hz hf

/-- Section 6.5, Theorem 3(ii). Let `U`, `A` and `P₁` be as in
`exists_seedLinearized_shiftedOperatorIdentity_actual` with `M = 49`, and let `Ω₁ ≠ 0`. For every
`Bl` and all small `ε`, for every trial field `f` of class `C²` which is a limit of smooth joined
fields with localized norms of order `57` at most `ε ^ (Bl + c + 2)`, and whose glued base solves
the undamped equation with positive denominators for `κ > low` (`SeedLinearizedSolution`), where `1
- ε ^ (1/8) / 2 ≤ low < K`, the data `LineExtensionData` of size `ε ^ Bl / 2` exist for every radius
`S ≥ 0` less than that of the null height `low` and every `R ≥ 1`. -/
theorem exists_seedLinearized_lineExtensionData_actual (a : ℕ) (ha : 2 ≤ a) : ∃ c : ℕ,
    ∀ (Bl : ℕ) {N : ℕ} (cW : ℝ) (W : JoinedWaveClass N) (ℓ Ω₀ : ℝ), 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ → q.Ω.1 ≠ 0 →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ (U : Cover → ℝ) (A P₁ : Smooth),
          SeedTrialOpCorrection 52 a q A → SeedTrialOpRepresents q U A → q.IsWave 50 cW W P₁ →
          (∀ z : Outer, ‖z.2.2‖ = 1 → (P₁ : Outer → ℝ) z =
            waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.K U z) →
          ∀ low : ℝ, 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ low → low < q.K →
            ∀ (i₀ : Option UnitSphere) (z : ℕ → q.fieldSpace) (f : Cell → ℝ),
              SeedLinearizedApprox q 57 i₀ low (ε ^ (Bl + c + 2)) z f → ContDiff ℝ 2 f →
                SeedLinearizedSolution q low g (fun x => U ((2 * Real.pi) • x.1, x.2)) f →
                  ∀ (e : ℝ × ℝ) (S R : ℝ), 0 ≤ S → S < levelRadius (q.α * q.L) low → 1 ≤ R →
                    LineExtensionData q P₁ e q.α S R (fun s : ST => seedTrialBase q.α q.L q.K q.ε g
                      (fun x => U ((2 * Real.pi) • x.1, x.2)) f (s.1 • q.ε⁻¹ • q.Ω, s.2)) (ε ^ Bl / 2) := by
  obtain ⟨c, h⟩ := exists_seedLinearized_lineExtensionData_pow a ha
  refine ⟨c, fun Bl N cW W ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h Bl ℓ Ω₀ hℓ, eventually_seedLinearizedCutBase 49 a ha cW W Ω₀ hℓ, self_mem_nhdsWithin]
    with ε h hbase hε₀ p hp hpε q hε hq hα hΩ hΩ₁ g hg U A P₁ hA hU hP hP₁ low hlow hlowK i₀ z f hz hf hsol
  obtain ⟨hcorr, hwave, hrep⟩ := hbase p hp hpε q hε hq hα hΩ U A P₁ hA hU hP hP₁
  have hsupport : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0 := fun w hw => by
    refine hP.large.support w fun h₁ => ?_
    have h₂ := (le_div_iff₀ q.eps_pos).1 h₁.2
    rw [show radialCut q.ε = q.K from rfl] at h₂
    linarith only [h₂, hw]
  exact h p hp hpε q hε hq hα hΩ hΩ₁ g hg _ P₁ hcorr (fun w hw => seedLinearizedCutBase_eq_zero hw) hwave hsupport
    low _ hlow hlowK (hrep low (low_le hε₀ hlow)) i₀ z f hz hf hsol

end NLW
