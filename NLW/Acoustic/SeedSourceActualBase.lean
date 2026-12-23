module

public import NLW.Acoustic.SeedSourceActualField
public import NLW.Acoustic.SeedResidualFinalPull
public import NLW.Acoustic.BaseFamilySeedInputsPointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The source on the outer interval as the residual of the approximation

Section 3.1, (3.5) and Section 6.1. Let `U` be a correction of the radial background with angles of
period `2 π`, and let `A` represent it on the outer interval. The nonradial approximation in the
notation of the seed is `P(θ, κ, y) = U(2 π θ, κ, y / |y|)`. The function `seedSourceAt q A` is the
normalized source of the outer prescription: `ε d_b` times `seedInputsOuterSource` with zero
damping, which is the negative residual of `G_b + (1 - χ) P` in the scaled equation.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Outer" => ℝ × Slow
local notation "Chart" => ℝ × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The nonradial approximation with angles of period one, constant along the rays, for a correction `U`
with angles of period `2 π`. -/
@[expose] noncomputable def seedSourceCover (U : Cover → ℝ) (x : Cover) : ℝ :=
  U ((2 * Real.pi) • x.1, x.2.1, (sphereNormalize x.2.2 : Space))

section Period

variable {U : Cover → ℝ}

/-- The approximation has period one in the angles if `U` has period `2 π` on the unit sphere. -/
theorem seedSourceCover_periodic
    (h₁ : ∀ θ κ (y : UnitSphere), U (θ + (2 * Real.pi, 0), κ, y) = U (θ, κ, y))
    (h₂ : ∀ θ κ (y : UnitSphere), U (θ + (0, 2 * Real.pi), κ, y) = U (θ, κ, y)) (i : Fin 2)
    (x : Cover) :
    seedSourceCover U (x.1 + Fin.cases (1, 0) (fun _ => (0, 1)) i, x.2) = seedSourceCover U x := by
  have key (v : Angles) : seedSourceCover U (x.1 + v, x.2) =
      U ((2 * Real.pi) • x.1 + (2 * Real.pi) • v, x.2.1, (sphereNormalize x.2.2 : Space)) := by
    rw [seedSourceCover, smul_add]
  refine (key _).trans ?_
  fin_cases i
  · have h : (2 * Real.pi) • ((1, 0) : Angles) = (2 * Real.pi, 0) :=
      Prod.ext (mul_one _) (mul_zero _)
    exact (congrArg (fun v => U ((2 * Real.pi) • x.1 + v, x.2.1, (sphereNormalize x.2.2 : Space)))
      h).trans (h₁ _ _ _)
  · have h : (2 * Real.pi) • ((0, 1) : Angles) = (0, 2 * Real.pi) :=
      Prod.ext (mul_zero _) (mul_one _)
    exact (congrArg (fun v => U ((2 * Real.pi) • x.1 + v, x.2.1, (sphereNormalize x.2.2 : Space)))
      h).trans (h₂ _ _ _)

/-- The approximation is smooth where `U` is smooth at the point of the unit sphere on the same ray. -/
theorem contDiffAt_seedSourceCover {x : Cover} (hx : x.2.2 ≠ 0)
    (hU : ContDiffAt ℝ ∞ U ((2 * Real.pi) • x.1, x.2.1, (sphereNormalize x.2.2 : Space))) :
    ContDiffAt ℝ ∞ (seedSourceCover U) x := by
  have h : ContDiffAt ℝ ∞ (fun x : Cover => (((2 * Real.pi) • x.1, x.2.1,
      (sphereNormalize x.2.2 : Space)) : Cover)) x := by
    have h₀ : ContDiffAt ℝ ∞ (fun x : Cover => (sphereNormalize x.2.2 : Space)) x :=
      ContDiffAt.comp (g := fun y : Space => (sphereNormalize y : Space)) (f := fun x : Cover => x.2.2)
        x (contDiffAt_sphereNormalize hx) contDiffAt_snd.snd
    have h₁ : ContDiffAt ℝ ∞ (fun x : Cover => (2 * Real.pi) • x.1) x :=
      contDiffAt_fst.const_smul (2 * Real.pi)
    exact h₁.prodMk (contDiffAt_snd.fst.prodMk h₀)
  exact hU.comp x h

end Period

section Source

variable {q : JoinedParams} {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q)

include hq

/-- Section 6.1: the normalized source of the outer prescription at a point of the ball with `low <
κ < K` is `ε d_b` times the undamped source `seedInputsOuterSource` of the approximation. -/
theorem seedSourceAt_readPoint {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g) {P : Cover → ℝ} {A : Smooth}
    {low : ℝ} (hA : SeedResidualFinalBase q P A low) {z : Slow} (h₁ : low < q.ballKappa z.2)
    (h₂ : q.ballKappa z.2 < q.K) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (he : e 0 = (sphereNormalize z.2 : Space)) :
    seedSourceAt q A (q.readPoint z) = q.ε * q.amplitudeAt (hyperbolicRadius z.2) *
      seedInputsOuterSource q.α q.L q.K q.ε 0 q.Ω (seedRadialPotential q.α q.L g) P e z := by
  have hz : SeedLinearizedHeight q (q.ballKappa z.2) := ⟨hA.low_ge.trans_lt h₁, h₂⟩
  obtain ⟨-, -, -, hξ⟩ := seedResidual_point hz
  obtain ⟨hU, hf, hs⟩ := seedResidual_base_jets hq hg hA h₁ h₂
  have hx : 1 + q.ε * (q.readPoint z).1 = q.ballKappa z.2 := by
    change 1 + q.ε * ((q.ballKappa z.2 - 1) / q.ε) = _
    rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  have hd : seedTrialOpFarDamp q (q.readPoint z).1 = (q.amplitudeAt (hyperbolicRadius z.2))⁻¹ := by
    rw [← hξ]
    exact seedTrialOpFarDamp_eq hq hz.lower h₂.le
  have hr := acousticOuterResidual_eq_seedSourceRhs q.α q.L (J := nullSphereRadius (q.α * q.L)) he hU
  rw [hf, hs] at hr
  let j := scaledAcousticGraphJet (nullSphereRadius (q.α * q.L)) (seedShellBase q.K q.ε q.Ω
    (seedRadialPotential q.α q.L g) P z.1) 0 (q.ballKappa z.2) (sphereNormalize z.2) e
  have hj : seedInputsOuterSource q.α q.L q.K q.ε 0 q.Ω (seedRadialPotential q.α q.L g) P e z =
      -acousticOuterResidual q.α q.L (q.ballKappa z.2) 0 (acousticOuterFirst j) (acousticOuterSecond j) +
        0 * seedChirpSource (outerSeedChirp q.α q.L) 1 1 (q.ballKappa z.2, acousticOuterFirst j) := rfl
  rw [seedSourceAt, hx, hd, inv_inv, ← hr, hj, zero_mul, add_zero]
  ring

/-- The values of the normalized source on the outer interval are at most those of the residual of the
approximation in the scaled equation, if `d_b ≤ ε⁻¹` at the point (`hd`). The residual is taken at the point `(0, κ, y)` on the
orbit through `θ = Θ + phase Ω`. -/
theorem abs_seedSourceAt_le {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g) {P : Cover → ℝ} {A : Smooth}
    {low : ℝ} (hA : SeedResidualFinalBase q P A low) {z : Outer} (hy : ‖z.2.2‖ = 1)
    (h₁ : low < 1 + q.ε * z.1) (h₂ : 1 + q.ε * z.1 < q.K) (hd : q.ε ≤ seedTrialOpFarDamp q z.1)
    {δ : ℝ} (hδ : ∀ (θ : Angles) (y : UnitSphere) (e : OrthonormalBasis (Fin 3) ℝ Space),
      e 0 = (y : Space) → |(scaledAcousticGraphJet (nullSphereRadius (q.α * q.L)) (seedShellBase q.K q.ε q.Ω
        (seedRadialPotential q.α q.L g) P θ) 0 (1 + q.ε * z.1) y e).scaledRhs q.α q.L
          (1 + q.ε * z.1) 0| ≤ δ) :
    |seedSourceAt q A z| ≤ δ := by
  set κ := 1 + q.ε * z.1 with hκ
  have hK := q.K_pos
  have hκ₀ : 0 < κ := by linarith only [hA.low_ge, h₁]
  have hb : q.α * q.L * κ < 1 := q.mul_L_mul_lt (by linarith only [h₂, hK])
  let y : UnitSphere := ⟨z.2.2, mem_sphere_zero_iff_norm.2 hy⟩
  let θ : Angles := z.2.1 + q.phaseAt (radialXi q.α q.L κ) • q.Ω
  let s : Slow := (θ, Real.sinh (radialXi q.α q.L κ) • z.2.2)
  have hx : (κ - 1) / q.ε = z.1 := by
    rw [hκ, add_sub_cancel_left, mul_div_cancel_left₀ _ q.eps_pos.ne']
  have hs : q.readPoint s = z := by
    have h := seedResidual_readPoint_polar (q := q) θ 0 hκ₀ hb hy
    rw [zero_smul, zero_add] at h
    refine h.trans (Prod.ext hx (Prod.ext ?_ rfl))
    change θ + (0 : ℝ) • (q.ε⁻¹ • q.Ω) - q.phaseAt (radialXi q.α q.L κ) • q.Ω = z.2.1
    rw [zero_smul, add_zero]
    exact add_sub_cancel_right _ _
  have hk : q.ballKappa s.2 = κ := seedInputsHeight_sinh_smul q.alpha_pos q.L_pos hκ₀ hb y
  have hz : SeedLinearizedHeight q κ := ⟨hA.low_ge.trans_lt h₁, h₂⟩
  obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial (sphereNormalize s.2)
  obtain ⟨hU, hf, hj⟩ := seedResidual_base_jets hq hg hA (z := s) (by rw [hk]; exact h₁)
    (by rw [hk]; exact h₂)
  have hr := acousticOuterResidual_eq_seedSourceRhs q.α q.L (J := nullSphereRadius (q.α * q.L)) he hU
  rw [hf, hj, hs, hk, acousticOuterResidual, acousticOuterJet_split] at hr
  have h₃ := hδ θ (sphereNormalize s.2) e he
  rw [hr] at h₃
  have hD : 0 < seedTrialOpFarDamp q z.1 := q.eps_pos.trans_le hd
  have h₄ : q.ε * (seedTrialOpFarDamp q z.1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hD).2 hd
  rw [seedSourceAt, abs_neg, ← mul_assoc, abs_mul,
    abs_of_pos (mul_pos q.eps_pos (inv_pos.2 hD))]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₄).trans h₃

end Source

end NLW
