module

public import NLW.Acoustic.JoinedLinearLineField
public import NLW.Acoustic.JoinedLinearLinePhysical
public import NLW.Acoustic.JoinedLinearShiftedRead
import NLW.Acoustic.JoinedLinearLineRadius
import NLW.Acoustic.SeedLinearizedLevel
import NLW.Radial.JetBox
import NLW.Radial.JoinedKernelSupports
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical chart with the exact change of variables

Section 4.1, (4.8) and Section 6.5. The phase, the amplitude and the factor of the sources of
Section 5 are smooth functions of `κ > 0`. They are kept for `1/2 ≤ κ ≤ 1.6 K` in a chart of the
physical representation. This module contains these functions and the definition of an exact chart.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Clamp

/-- The cutoff of the null heights: one for `1/2 ≤ κ ≤ 1.6 K`, zero for `κ ≤ 1/4` and for `κ ≥ 1.7 K`. -/
private noncomputable def heightCut (K κ : ℝ) : ℝ :=
  Real.smoothTransition (4 * κ - 1) * (1 - Real.smoothTransition (10 * (κ / K) - 16))

private theorem contDiff_heightCut (K : ℝ) : ContDiff ℝ ∞ (heightCut K) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_id.div_const _)).sub contDiff_const)))

private theorem heightCut_mem (K κ : ℝ) : heightCut K κ ∈ Icc (0 : ℝ) 1 := by
  have h₁ := Real.smoothTransition.nonneg (4 * κ - 1)
  have h₂ := Real.smoothTransition.le_one (4 * κ - 1)
  have h₃ := Real.smoothTransition.nonneg (10 * (κ / K) - 16)
  have h₄ := Real.smoothTransition.le_one (10 * (κ / K) - 16)
  exact ⟨mul_nonneg h₁ (sub_nonneg.2 h₄), (mul_le_mul h₂ (by linarith only [h₃]) (sub_nonneg.2 h₄) zero_le_one).trans_eq (one_mul 1)⟩

private theorem heightCut_eq_one {K κ : ℝ} (hK : 0 < K) (h₁ : 1 / 2 ≤ κ) (h₂ : κ ≤ 8 / 5 * K) :
    heightCut K κ = 1 := by
  have h₃ : κ / K ≤ 8 / 5 := (div_le_iff₀ hK).2 h₂
  rw [heightCut, Real.smoothTransition.one_of_one_le (by linarith only [h₁]),
    Real.smoothTransition.zero_of_nonpos (by linarith only [h₃]), sub_zero, one_mul]

private theorem heightCut_eq_zero {K κ : ℝ} (hK : 0 < K) (h : κ ≤ 1 / 4 ∨ 17 / 10 * K ≤ κ) :
    heightCut K κ = 0 := by
  rcases h with h | h
  · rw [heightCut, Real.smoothTransition.zero_of_nonpos (by linarith only [h]), zero_mul]
  · have h₃ : 17 / 10 ≤ κ / K := (le_div_iff₀ hK).2 h
    have h₄ : Real.smoothTransition (10 * (κ / K) - 16) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith only [h₃])
    rw [heightCut, h₄, sub_self, mul_zero]

/-- The null height, kept for `1/2 ≤ κ ≤ 1.6 K` and positive everywhere. -/
private noncomputable def heightClamp (K κ : ℝ) : ℝ := heightCut K κ * κ + (1 - heightCut K κ)

private theorem contDiff_heightClamp (K : ℝ) : ContDiff ℝ ∞ (heightClamp K) :=
  ((contDiff_heightCut K).mul contDiff_id).add (contDiff_const.sub (contDiff_heightCut K))

private theorem heightClamp_eq {K κ : ℝ} (hK : 0 < K) (h₁ : 1 / 2 ≤ κ) (h₂ : κ ≤ 8 / 5 * K) :
    heightClamp K κ = κ := by
  rw [heightClamp, heightCut_eq_one hK h₁ h₂, one_mul, sub_self, add_zero]

private theorem heightClamp_mem {K : ℝ} (hK : 1 ≤ K) (κ : ℝ) :
    0 < heightClamp K κ ∧ heightClamp K κ ≤ 3 * K := by
  have hK₀ : 0 < K := one_pos.trans_le hK
  obtain ⟨h₀, h₁⟩ := heightCut_mem K κ
  by_cases h : κ ≤ 1 / 4 ∨ 17 / 10 * K ≤ κ
  · rw [heightClamp, heightCut_eq_zero hK₀ h]
    constructor <;> linarith only [hK]
  · obtain ⟨h₂, h₃⟩ := not_or.1 h
    rw [not_le] at h₂ h₃
    constructor <;> rw [heightClamp] <;> nlinarith only [h₀, h₁, h₂, h₃, hK]

end Clamp

section Radial

variable (q : JoinedParams)

/-- The hyperbolic radius as a function of the outer variable. -/
private noncomputable def xiFull (x : ℝ) : ℝ := radialXi q.α q.L (heightClamp q.K (1 + q.ε * x))

private theorem xiFull_pos (x : ℝ) : 0 < xiFull q x := by
  obtain ⟨h₁, h₂⟩ := heightClamp_mem q.one_le_K (1 + q.ε * x)
  exact q.radialXi_pos h₁ h₂

private theorem contDiff_clampOuter : ContDiff ℝ ∞ fun x : ℝ => heightClamp q.K (1 + q.ε * x) :=
  (contDiff_heightClamp q.K).comp (contDiff_const.add (contDiff_const.mul contDiff_id))

private theorem contDiff_xiFull : ContDiff ℝ ∞ (xiFull q) :=
  contDiff_iff_contDiffAt.2 fun x => ContDiffAt.comp (g := radialXi q.α q.L)
    (f := fun x => heightClamp q.K (1 + q.ε * x)) x
      (contDiffAt_joined_radialXi q.alpha_pos q.L_pos (heightClamp_mem q.one_le_K _).1)
        (contDiff_clampOuter q).contDiffAt

private theorem contDiff_comp_xiFull {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiff ℝ ∞ fun x => f (xiFull q x) :=
  contDiff_iff_contDiffAt.2 fun x => ContDiffAt.comp (g := f) (f := xiFull q) x
    (hf.contDiffAt (Ioi_mem_nhds (xiFull_pos q x))) (contDiff_xiFull q).contDiffAt

/-- The factor of the sources. -/
private noncomputable def factorFull (x : ℝ) : ℝ :=
  q.amplitudeAt (xiFull q x) * (q.ε ^ 2 / (4 * heightClamp q.K (1 + q.ε * x)))

private theorem contDiff_factorFull : ContDiff ℝ ∞ (factorFull q) :=
  (contDiff_comp_xiFull q q.contDiffOn_amplitudeAt).mul
    (contDiff_const.div (contDiff_const.mul (contDiff_clampOuter q)) fun _ =>
      (mul_pos four_pos (heightClamp_mem q.one_le_K _).1).ne')

private theorem clamp_overlap {x : ℝ} (hx : x ∈ q.overlap) : heightClamp q.K (1 + q.ε * x) = q.kappa x := by
  obtain ⟨h₁, h₂⟩ := q.mem_overlap.1 hx
  have hK := q.one_le_K
  rw [heightClamp_eq q.K_pos (by linarith only [h₁, hK]) (by linarith only [h₂, hK]),
    q.kappa_eq (by linarith only [h₁, hK]) (by linarith only [h₂, hK])]

private theorem xiFull_overlap {x : ℝ} (hx : x ∈ q.overlap) : xiFull q x = q.xi x := by
  rw [xiFull, clamp_overlap q hx]
  rfl

private theorem xiFull_ballOuter {Y : Space} (h₁ : 1 / 2 ≤ q.ballKappa Y) (h₂ : q.ballKappa Y ≤ 8 / 5 * q.K) :
    heightClamp q.K (1 + q.ε * q.ballOuter Y) = q.ballKappa Y ∧ xiFull q (q.ballOuter Y) = hyperbolicRadius Y := by
  have h : 1 + q.ε * q.ballOuter Y = q.ballKappa Y := q.one_add_eps_ballOuter Y
  have h₃ := heightClamp_eq q.K_pos h₁ h₂
  refine ⟨by rw [h, h₃], ?_⟩
  rw [xiFull, h, h₃]
  exact radialXi_radialKappa q.alpha_pos q.L_pos _

end Radial

/-- A chart of the physical representation is exact for `|y| ≤ a`: at the points `p` with `0 < |p| ≤ a` and
`κ ≤ 1.6 K` the outer variables and the factors of the fields and of the sources are those of the hyperboloidal point
`p / √(1 - |p|²)`. -/
structure LineChart.SeedLinearizedExact {q : JoinedParams} (c : LineChart q) (a : ℝ) : Prop where
  point : ∀ p : Cell, p.2 ≠ 0 → ‖p.2‖ ≤ a → q.ballKappa (lineBallInverse p).2 ≤ 8 / 5 * q.K →
    c.outerInverse p = q.readPoint (lineBallInverse p)
  amplitude : ∀ p : Cell, p.2 ≠ 0 → ‖p.2‖ ≤ a → q.ballKappa (lineBallInverse p).2 ≤ 8 / 5 * q.K →
    c.amplitude (c.inv ‖p.2‖) = q.amplitudeAt (hyperbolicRadius (lineBallInverse p).2)
  source : ∀ p : Cell, p.2 ≠ 0 → ‖p.2‖ ≤ a → q.ballKappa (lineBallInverse p).2 ≤ 8 / 5 * q.K →
    c.sourceFactor (c.inv ‖p.2‖) = q.sourceFactorAt (lineBallInverse p).2

end NLW
