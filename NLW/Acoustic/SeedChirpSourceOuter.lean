module

public import NLW.Acoustic.BaseFamilySeedEstSource
public import NLW.Acoustic.SeedResidualFinalPull
public import NLW.Acoustic.SeedTrialOpFarCut
public import NLW.Acoustic.SeedTrialOpSpread
import NLW.Acoustic.SeedLinearizedOuterSum
import NLW.Acoustic.SeedTrialOpFarPeriodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The damping source of the seed on the outer interval

Proposition 6.1, the part of the source with the damping. On the outer interval the part of the
source proportional to the damping is `-k ℋ / (2 w)`, `k = 1 + 2 α` (see the last term in (3.5)), at
the first derivatives of the approximation `G^app = G_b + A`, times the normalization `d_b ε` of the
outer prescription. This module writes it in the outer variables, shows that it is smooth on `0.85 <
κ < K` where the slope `w` of the approximation is not zero, and identifies its value with
`seedEstOuterChirp`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)
open ScaledAcousticJet

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Cover" => Angles × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))

/-- The damping source of the approximation `G_b + A` at a point of the outer interval, with the normalization `d_b ε`
and without the factor `δ`. -/
@[expose] noncomputable def seedChirpSourceAt (q : JoinedParams) (A : Smooth) (z : Outer) : ℝ :=
  -(q.ε * ((seedTrialOpFarDamp q z.1)⁻¹ * ((1 + 2 * q.α) / 2 *
    ((seedTrialOpInvOf (seedTrialOpFirstAt q A z) 0).numerator q.α q.L (1 + q.ε * z.1) /
      (seedTrialOpInvOf (seedTrialOpFirstAt q A z) 0).slope q.α))))

variable {q : JoinedParams} {A : Smooth}

/-- The damping source has period one in the angles if the approximation has. -/
theorem seedChirpSourceAt_periodic (hA : A ∈ smallPeriodic) (i : Fin 2) (z : Outer) :
    seedChirpSourceAt q A (z + smallTorusUnit i) = seedChirpSourceAt q A z := by
  have h₁ : seedTrialOpFirstAt q A (z + smallTorusUnit i) = seedTrialOpFirstAt q A z :=
    funext fun k => seedTrialOpShellFirst_mem_smallPeriodic q hA k i z
  have h₂ : (z + smallTorusUnit i).1 = z.1 := add_zero z.1
  rw [seedChirpSourceAt, seedChirpSourceAt, h₁, h₂]

variable {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q)

include hq

/-- The damping source is smooth at the points of the unit sphere with `0.85 < κ < K` at which the slope of the
approximation is not zero. -/
private theorem contDiffAt_seedChirpSourceAt {z : Outer} (hy : ‖z.2.2‖ = 1) (hz : z.1 ∈ seedTrialOpFarSet q)
    (hw : (seedTrialOpInvOf (seedTrialOpFirstAt q A z) 0).slope q.α ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => seedChirpSourceAt q A (seedTrialOpProj z)) z := by
  have hproj := contDiffAt_seedTrialOpProj (mem_seedTrialOpPunctured hy)
  have hpz : seedTrialOpProj z = z := seedTrialOpProj_eq hy
  have hp (n : Frame) : ContDiffAt ℝ ∞ (fun z => seedTrialOpFirstAt q A (seedTrialOpProj z) n) z :=
    (joinedSmoothAlgebra_contDiff (seedTrialOpShellFirst q A n)).contDiffAt.comp z hproj
  have hκ : ContDiffAt ℝ ∞ (fun z : Outer => 1 + q.ε * (seedTrialOpProj z).1) z :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)
  have hc : chartDenom q.α q.L (1 + q.ε * (seedTrialOpProj z).1) ≠ 0 := by
    have h₁ : 1 + q.ε * (seedTrialOpProj z).1 ≤ 3 * q.K := by
      have h₂ : 1 + q.ε * z.1 < q.K := (mem_seedTrialOpFarSet.1 hz).2
      have h₃ := q.K_pos
      change 1 + q.ε * z.1 ≤ _
      linarith only [h₂, h₃]
    exact (sub_pos.2 (q.mul_L_mul_lt h₁)).ne'
  have ha : ContDiffAt ℝ ∞ (fun z : Outer => angularCoeff q.α q.L (1 + q.ε * (seedTrialOpProj z).1)) z :=
    (contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_const.mul hκ)) hc).pow 2
  have hR := contDiffAt_const (c := (2 : ℝ)) |>.mul (hp none)
  have hs : ContDiffAt ℝ ∞ (fun z => ∑ i : Fin 3, seedTrialOpFirstAt q A (seedTrialOpProj z) (some (some i)) *
      seedTrialOpFirstAt q A (seedTrialOpProj z) (some (some i))) z :=
    ContDiffAt.sum fun i _ => (hp (some (some i))).mul (hp (some (some i)))
  have hN : ContDiffAt ℝ ∞ (fun z => (seedTrialOpInvOf (seedTrialOpFirstAt q A (seedTrialOpProj z)) 0).numerator
      q.α q.L (1 + q.ε * (seedTrialOpProj z).1)) z :=
    ((contDiffAt_const.mul hR).sub (contDiffAt_const.mul (hκ.mul (hR.mul hR)))).sub
      (contDiffAt_const.mul (ha.mul hs))
  have hS : ContDiffAt ℝ ∞ (fun z => (seedTrialOpInvOf (seedTrialOpFirstAt q A (seedTrialOpProj z)) 0).slope
      q.α) z := contDiffAt_const.add (contDiffAt_const.mul (hp (some none)))
  have hd : ContDiffAt ℝ ∞ (fun z : Outer => (seedTrialOpFarDamp q (seedTrialOpProj z).1)⁻¹) z := by
    have h₁ : ContDiff ℝ ∞ fun x => (seedTrialOpFarDamp q x)⁻¹ :=
      (contDiff_seedTrialOpFarDamp hq).inv fun x => (Real.exp_pos _).ne'
    exact h₁.contDiffAt.comp z (contDiffAt_fst (p := z))
  exact (contDiffAt_const.mul (hd.mul (contDiffAt_const.mul (hN.div hS (by rw [hpz]; exact hw))))).neg

/-- The damping source, multiplied by the cutoff of the outer prescription, is a smooth function. -/
theorem seedChirpSourceAt_spreadable (hed : q.ε ^ (1 / 8 : ℝ) < 3 / 20)
    (hw : ∀ z : Outer, ‖z.2.2‖ = 1 → z.1 ∈ seedTrialOpFarSet q →
      (seedTrialOpInvOf (seedTrialOpFirstAt q A z) 0).slope q.α ≠ 0) :
    SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedChirpSourceAt q A) :=
  ⟨contDiff_seedTrialOpFarWeight q, seedTrialOpFarWeight_support hed, fun z hz hy =>
    contDiffAt_seedChirpSourceAt hq hy hz (hw z hy hz)⟩

/-- Proposition 6.1: at a point of the ball with `low < κ < K` the damping source in the outer
variables is `d_b ε` times the part of the outer source proportional to the damping. -/
theorem seedChirpSourceAt_readPoint {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g) {P : Cover → ℝ} {low : ℝ}
    (hA : SeedResidualFinalBase q P A low) {z : Slow} (h₁ : low < q.ballKappa z.2) (h₂ : q.ballKappa z.2 < q.K)
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (sphereNormalize z.2 : Space)) :
    seedChirpSourceAt q A (q.readPoint z) = q.amplitudeAt (hyperbolicRadius z.2) * q.ε *
      seedEstOuterChirp q.α q.L q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P e z := by
  have hz : SeedLinearizedHeight q (q.ballKappa z.2) := ⟨hA.low_ge.trans_lt h₁, h₂⟩
  obtain ⟨-, -, -, hξ⟩ := seedResidual_point hz
  obtain ⟨hU, hf, -⟩ := seedResidual_base_jets hq hg hA h₁ h₂
  have hx : 1 + q.ε * (q.readPoint z).1 = q.ballKappa z.2 := by
    change 1 + q.ε * ((q.ballKappa z.2 - 1) / q.ε) = _
    rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  have hd : seedTrialOpFarDamp q (q.readPoint z).1 = (q.amplitudeAt (hyperbolicRadius z.2))⁻¹ := by
    rw [← hξ]
    exact seedTrialOpFarDamp_eq hq hz.lower h₂.le
  let U := seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P z.1
  let j := scaledAcousticGraphJet (nullSphereRadius (q.α * q.L)) U 0 (q.ballKappa z.2) (sphereNormalize z.2) e
  have hN : (seedTrialOpInvOf (seedTrialOpFirstAt q A (q.readPoint z)) 0).numerator q.α q.L (q.ballKappa z.2) =
      acousticOuterNumerator q.α q.L (q.ballKappa z.2) (acousticOuterFirst j) := by
    rw [← hf]
    exact seedLinearized_numerator_eq (J := nullSphereRadius (q.α * q.L)) q.α q.L he hU
  have hS : (seedTrialOpInvOf (seedTrialOpFirstAt q A (q.readPoint z)) 0).slope q.α =
      acousticOuterSlope q.α (acousticOuterFirst j) := by
    rw [← hf]
    rfl
  have hj : seedEstOuterChirp q.α q.L q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P e z =
      (1 : ℝ) • (-1 * ((1 + 2 * q.α) / 2 * (acousticOuterNumerator q.α q.L (q.ballKappa z.2) (acousticOuterFirst j) /
        acousticOuterSlope q.α (acousticOuterFirst j)))) := rfl
  rw [seedChirpSourceAt, hx, hd, inv_inv, hN, hS, hj, one_smul]
  ring

end NLW
