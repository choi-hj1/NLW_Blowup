module

public import NLW.Acoustic.SeedChirpSourceSpace
public import NLW.Acoustic.SeedTrialOpFarOperator
public import NLW.Acoustic.SeedTrialOpWaveActual
import NLW.Acoustic.SeedTrialOpHat
import NLW.Radial.JoinedLinearBaseInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The damping source of the seed for small parameters

Proposition 6.1, the part of the source with the damping. The conditions of `exists_seedChirpSource`
hold for all small `ε` if `A` is the outer representation of an inward correction with the bounds
`SeedTrialOpCorrection`: the slope `1 + α ∂_τ G^app` is close to one because `α` is smaller than
every power of `ε`, and the correction vanishes for `κ ≥ K / 2`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "Cover" => Angles × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The slope of the approximation is not zero if `α` is smaller than a power of `ε`. -/
private theorem exists_slope_ne_zero (a : ℕ) : ∃ M : ℕ, ∀ (q : JoinedParams) (A : Smooth) (z : Outer),
    SeedTrialOpFarPlace 0 a q A z → q.α * q.ε⁻¹ ^ M ≤ 1 → 1 + q.α * seedTrialOpFirstAt q A z (some none) ≠ 0 := by
  let P (q : JoinedParams) (A : Smooth) (z : Outer) : Prop := SeedTrialOpFarPlace 0 a q A z
  have hP (q : JoinedParams) (A : Smooth) (z : Outer) (h : P q A z) : SeedTrialOpSpot q z := h.spot
  have hF (q : JoinedParams) (A : Smooth) (z : Outer) (h : P q A z) : SeedTrialOpFarIn (0 + 1) q z.1 :=
    h.far.of_le (Nat.le_succ _)
  have hA : SeedTrialOpMild P (0 + 2) (fun _ _ _ => 1) fun _ A => A :=
    ⟨a, fun q A z h => by
      rw [mul_one]
      exact h.corr⟩
  obtain ⟨c, hc⟩ := seedTrialOpMild_shellFirst hP hF (hA.order_le (Nat.le_succ (0 + 1))) (some none)
  refine ⟨c + 1, fun q A z h hα => ?_⟩
  have hε := q.eps_pos
  have h₀ : 0 < q.ε⁻¹ := inv_pos.2 hε
  have h₁ : |seedTrialOpFirstAt q A z (some none)| ≤ q.ε⁻¹ ^ c := (hc q A z h).trans_eq (mul_one _)
  have h₂ : q.α * q.ε⁻¹ ^ c ≤ q.ε := by
    have h₃ := mul_le_mul_of_nonneg_right hα hε.le
    rwa [pow_succ, ← mul_assoc, inv_mul_cancel_right₀ hε.ne', one_mul] at h₃
  have h₃ : |q.α * seedTrialOpFirstAt q A z (some none)| ≤ q.ε := by
    rw [abs_mul, abs_of_pos q.alpha_pos]
    exact (mul_le_mul_of_nonneg_left h₁ q.alpha_pos.le).trans h₂
  have h₄ := (abs_le.1 h₃).1
  have h₅ := q.eps_lt_one
  intro h₆
  linarith only [h₄, h₅, h₆]

/-- Proposition 6.1: for all small `ε`, every odd exponent in the rounding interval and every outer
representation `A` of an inward correction `U` with the bounds `SeedTrialOpCorrection`, the damping
source is a source `s` of the joined problem, with the values of `exists_seedChirpSource`. How small
`ε` must be depends on the exponent `a`, on `ℓ` and on the bound `Ω₀` of the angular velocity. -/
theorem eventually_exists_seedChirpSource (a : ℕ) (Ω₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ → ∀ (U : Cover → ℝ) (A : Smooth),
        SeedTrialOpCorrection 2 a q A → SeedTrialOpRepresents q U A → ∀ g : ℝ → ℝ, SeedTrialOpProfile q g →
          ∃ s : Ball × Smooth, ∃ _ : s ∈ q.sourceSpace,
            (∀ y : Slow, (s.1 : Slow → ℝ) y = seedEstBallChirp q.α q.ε g stdBasis y) ∧
            ∀ (P : Cover → ℝ) (low : ℝ), SeedResidualFinalBase q P A low → 1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ low →
              ∀ y : Slow, low < q.ballKappa y.2 → q.ballKappa y.2 < q.K →
                ∀ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (sphereNormalize y.2 : Space) →
                  (s.2 : Outer → ℝ) (q.readPoint y) = q.amplitudeAt (hyperbolicRadius y.2) * q.ε *
                    seedEstOuterChirp q.α q.L q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P e y := by
  obtain ⟨M, hM⟩ := exists_slope_ne_zero a
  filter_upwards [eventually_seedTrialOpFar_place 0 a M Ω₀ hℓ] with ε h p hp hpε q hε hq hα hΩ U A hA hU g hg
  obtain ⟨hrange, hed, hαM, hplace⟩ := h p hp hpε q hε hq hα hΩ A hA
  have hK := hrange.four_le_K
  have hall : SeedTrialOpFarAll (0 + 2) q := by
    refine (hplace (0, 0, smallAxis 0) ⟨norm_smallAxis 0, ?_, ?_⟩).far.all
    · change 17 / 20 ≤ 1 + q.ε * 0
      norm_num
    · change 1 + q.ε * 0 ≤ q.K
      rw [mul_zero, add_zero]
      exact q.one_le_K
  have hε₀ : 0 < q.ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos q.eps_pos _
  refine exists_seedChirpSource (M := 1) hall hed hK hg hA.periodic (fun w hw h₁ h₂ => ?_) fun z hy hz => ?_
  · rw [hU w hw (by linarith only [h₁, hK, hε₀]) h₂,
      inwardRadialCutoff_eq_zero ((le_div_iff₀ q.K_pos).2 h₁.le), zero_mul]
  · obtain ⟨h₁, h₂⟩ := mem_seedTrialOpFarSet.1 hz
    exact hM q A z (hplace z ⟨hy, h₁.le, h₂.le⟩) hαM

end NLW
