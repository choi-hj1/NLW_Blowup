module

public import NLW.Acoustic.SeedChirpSourceBase
public import NLW.Acoustic.SeedSourceActualMain
import NLW.Acoustic.SeedTrialOpFarCoeff
import NLW.Radial.WaveActualCoefficientShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The damping source of the seed for the actual histories

Proposition 6.1, the part of the source with the damping. For the approximation `U + Q` of an actual
inward history the damping source is a source of the joined problem, and the formula of its outer
component holds for `1 < κ < K`.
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
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}

/-- Proposition 6.1, the part of the source with the damping, for the actual histories: for all
small `ε` the damping source of the approximation `U + Q` is a source `s` of the joined problem. Its
ball component is `seedEstBallChirp`, and for `1 < κ < K` its outer component is `d_b ε` times
`seedEstOuterChirp`. The regularity `hP` of the approximation is the field `smooth` of
`SeedSourceData`, and the function `A` is the one of `exists_seedSource_representation`, for any
order at least two. -/
theorem exists_seedChirpSource (H : SeedTaperHistory hN hΛ aStar d r) (hℓ : 0 < seedTaperEll N Λ aStar) (a : ℕ) :
    ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ Q : Cover → ℝ,
      (∀ x : Cover, u.start < x.2.1 → x.2.2 ≠ 0 → ContDiffAt ℝ ∞ (seedSourceCover (H.seedSourceSum u Q)) x) →
      ∀ q : JoinedParams, H.SeedSourceMatch u q → ∀ {k : ℕ}, 2 ≤ k → ∀ A : Smooth, SeedTrialOpCorrection k a q A →
        SeedTrialOpRepresents q (H.seedSourceSum u Q) A → ∀ g : ℝ → ℝ, SeedTrialOpProfile q g →
          ∃ s : Ball × Smooth, ∃ _ : s ∈ q.sourceSpace,
            (∀ y : Slow, (s.1 : Slow → ℝ) y = seedEstBallChirp q.α q.ε g stdBasis y) ∧
            ∀ y : Slow, 1 < q.ballKappa y.2 → q.ballKappa y.2 < q.K →
              ∀ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (sphereNormalize y.2 : Space) →
                (s.2 : Outer → ℝ) (q.readPoint y) = q.amplitudeAt (hyperbolicRadius y.2) * q.ε *
                  seedEstOuterChirp q.α q.L q.K q.ε q.Ω (seedRadialPotential q.α q.L g)
                    (seedSourceCover (H.seedSourceSum u Q)) e y := by
  obtain ⟨η, hη, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_exists_seedChirpSource a ‖(2 * Real.pi)⁻¹ • angularTime N‖ hℓ)
  refine ⟨η, hη, fun u hu Q hP q hq k hk A hA hU g hg => ?_⟩
  obtain ⟨s, hs, hball, hout⟩ := h (show u.eps ∈ Ioo 0 η from ⟨u.eps_pos, hu⟩) u.exponent u.odd_exponent
    u.abs_exponent_sub_le q hq.eps hq.ell hq.alpha (by rw [hq.omega]) _ A (hA.of_le hk) hU g hg
  have hε : 0 < q.ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos q.eps_pos _
  refine ⟨s, hs, hball, fun y h₁ h₂ => hout _ 1 ⟨by norm_num, h₁.trans h₂, fun w hw hw' hy => ?_,
    fun θ κ hκ v => ?_⟩ (by linarith only [hε]) y h₁ h₂⟩
  · rw [hU w hy (by linarith only [hw, hε]) hw', waveActual_one_sub_acousticRamp q.K_pos, seedSourceCover,
      coe_sphereNormalize_of_ne_zero (norm_ne_zero_iff.1 (hy.trans_ne one_ne_zero)), hy, inv_one, one_smul]
  · have hv : (v : Space) ≠ 0 :=
      norm_ne_zero_iff.1 ((mem_sphere_zero_iff_norm.1 v.property).trans_ne one_ne_zero)
    exact (hP (θ, κ, (v : Space)) ((H.start_mem u).2.trans hκ.1) hv).of_le (by simp)

end SeedTaperHistory

end NLW
