module

public import NLW.Acoustic.JoinedLinearShiftedComp
public import NLW.Acoustic.JoinedLinearShiftedRead
import NLW.Radial.JetBox
import NLW.Radial.RatioExpansion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth function on the ball as a joined source

Section 5.1, (5.2), and Section 6.5. A smooth periodic function `g` of the ball coordinates defines
the joined source `(g, H)` with `H(x, Θ, ω) = (d_b ε² / (4 κ)) g(Θ - Ω H_b / ε, sinh ξ ω)`, where
the radial functions are evaluated at a clamped `κ`, constant for small and for large `κ`. The clamp
does not act for `2 c ≤ κ ≤ 1.6 K`, `0 < c ≤ K`; there the two components represent the same
function, also beyond the interface. The pair is a joined source when `2 c ≤ 0.9 K`. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Clamp

/-- A smooth function of `s` with values in `[c, 1.8 K]` which is `s` for `2 c ≤ s ≤ 1.6 K`. -/
private noncomputable def wideClamp (K c s : ℝ) : ℝ :=
  c + Real.smoothTransition ((s - c) / c) *
    (1 - Real.smoothTransition ((s - 8 / 5 * K) / (K / 5))) * (s - c)

private theorem contDiff_wideClamp (K c : ℝ) : ContDiff ℝ ∞ (wideClamp K c) :=
  contDiff_const.add (((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)))).mul (contDiff_id.sub contDiff_const))

variable {K c s : ℝ}

private theorem wideClamp_eq (hK : 0 < K) (hc : 0 < c) (h₁ : 2 * c ≤ s) (h₂ : s ≤ 8 / 5 * K) :
    wideClamp K c s = s := by
  rw [wideClamp, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]
  · ring
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · exact (one_le_div hc).2 (by linarith)

private theorem wideClamp_mem (hK : 0 < K) (hc : 0 < c) (hcK : c ≤ K) :
    c ≤ wideClamp K c s ∧ wideClamp K c s ≤ max c s ∧ wideClamp K c s ≤ 9 / 5 * K := by
  have h₁ := Real.smoothTransition.nonneg ((s - c) / c)
  have h₂ := Real.smoothTransition.le_one ((s - c) / c)
  have h₃ := Real.smoothTransition.nonneg ((s - 8 / 5 * K) / (K / 5))
  have h₄ := Real.smoothTransition.le_one ((s - 8 / 5 * K) / (K / 5))
  have h₅ : 0 ≤ Real.smoothTransition ((s - c) / c) *
      (1 - Real.smoothTransition ((s - 8 / 5 * K) / (K / 5))) := mul_nonneg h₁ (by linarith)
  have h₆ : Real.smoothTransition ((s - c) / c) *
      (1 - Real.smoothTransition ((s - 8 / 5 * K) / (K / 5))) ≤ 1 :=
    (mul_le_of_le_one_right h₁ (by linarith)).trans h₂
  rcases le_or_gt s c with hs | hs
  · have h : wideClamp K c s = c := by
      rw [wideClamp, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)]
      ring
    exact ⟨h.ge, h.le.trans (le_max_left _ _), by rw [h]; linarith⟩
  · have h₇ : 0 ≤ s - c := by linarith
    have h₈ : wideClamp K c s ≤ s := by
      have := mul_le_mul_of_nonneg_right h₆ h₇
      rw [wideClamp]
      linarith
    refine ⟨by rw [wideClamp]; linarith [mul_nonneg h₅ h₇], h₈.trans (le_max_right _ _), ?_⟩
    rcases le_or_gt s (9 / 5 * K) with h | h
    · exact h₈.trans h
    · rw [wideClamp, Real.smoothTransition.one_of_one_le (x := (s - 8 / 5 * K) / (K / 5))
        ((one_le_div (by positivity)).2 (by linarith))]
      linarith

end Clamp

/-- The letters commute with translations in the torus, hence the smooth functions of period one are
stable under a smooth map which commutes with these translations. -/
theorem pullSmooth_mem_periodic {φ : Outer → Cell} (hφ : ContDiff ℝ ∞ φ)
    (h : ∀ i z, φ (z + smallTorusUnit i) = φ z + joinedLinearTorusUnit i) {g : Ball}
    (hg : g ∈ joinedLinearBallPeriodic) : pullSmooth φ hφ g ∈ smallPeriodic := fun i z => by
  change (g : Cell → ℝ) (φ (z + smallTorusUnit i)) = (g : Cell → ℝ) (φ z)
  rw [h, hg i]

namespace JoinedParams

variable (q : JoinedParams) (c : ℝ)

private noncomputable def wideKappa (x : ℝ) : ℝ := wideClamp q.K c (1 + q.ε * x)

private noncomputable def wideXi (x : ℝ) : ℝ := radialXi q.α q.L (q.wideKappa c x)

/-- The point `(Θ - Ω H_b / ε, sinh ξ(x) ω)`, with the radial functions constant for small `κ`. -/
noncomputable def pushPoint (z : Outer) : Cell :=
  (z.2.1 + q.phaseAt (q.wideXi c z.1) • q.Ω, Real.sinh (q.wideXi c z.1) • z.2.2)

private noncomputable def pushWeight (x : ℝ) : ℝ :=
  q.amplitudeAt (q.wideXi c x) * (q.ε ^ 2 / (4 * q.wideKappa c x))

variable {c} (hc : 0 < c) (hcK : c ≤ q.K)

include hc hcK

private theorem wideKappa_pos (x : ℝ) : 0 < q.wideKappa c x :=
  hc.trans_le (wideClamp_mem q.K_pos hc hcK).1

private theorem wideXi_pos (x : ℝ) : 0 < q.wideXi c x := by
  have h : q.wideKappa c x ≤ 9 / 5 * q.K := (wideClamp_mem q.K_pos hc hcK).2.2
  exact q.radialXi_pos (q.wideKappa_pos hc hcK x) (by linarith [q.K_pos])

private theorem contDiff_wideXi : ContDiff ℝ ∞ (q.wideXi c) := contDiff_iff_contDiffAt.2 fun x =>
  (contDiffAt_radial_xi q.alpha_pos q.L_pos (q.wideKappa_pos hc hcK x)).comp x
    ((contDiff_wideClamp _ _).comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt

private theorem contDiff_comp_wideXi {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiff ℝ ∞ fun x => f (q.wideXi c x) := contDiff_iff_contDiffAt.2 fun x =>
  (hf.contDiffAt (Ioi_mem_nhds (q.wideXi_pos hc hcK x))).comp x
    (q.contDiff_wideXi hc hcK).contDiffAt

theorem contDiff_pushPoint : ContDiff ℝ ∞ (q.pushPoint c) := by
  have h₁ : ContDiff ℝ ∞ fun z : Outer => q.phaseAt (q.wideXi c z.1) :=
    (q.contDiff_comp_wideXi hc hcK q.contDiffOn_phaseAt).comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun z : Outer => Real.sinh (q.wideXi c z.1) :=
    Real.contDiff_sinh.comp ((q.contDiff_wideXi hc hcK).comp contDiff_fst)
  exact (contDiff_snd.fst.add (h₁.smul contDiff_const)).prodMk (h₂.smul contDiff_snd.snd)

private theorem contDiff_pushWeight : ContDiff ℝ ∞ (q.pushWeight c) := by
  have h : ContDiff ℝ ∞ (q.wideKappa c) :=
    (contDiff_wideClamp _ _).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  exact (q.contDiff_comp_wideXi hc hcK q.contDiffOn_amplitudeAt).mul
    (contDiff_const.div (contDiff_const.mul h) fun x =>
      (mul_pos four_pos (q.wideKappa_pos hc hcK x)).ne')

/-- The outer component of the joined source of a function on the ball. -/
noncomputable def push : Ball →ₗ[ℝ] Smooth :=
  LinearMap.mulLeft ℝ
    (joinedSmoothRadialFunction (q.pushWeight c) (q.contDiff_pushWeight hc hcK)) ∘ₗ
    pullSmooth (q.pushPoint c) (q.contDiff_pushPoint hc hcK)

private theorem push_value (g : Ball) (z : Outer) : (q.push hc hcK g : Outer → ℝ) z =
    q.pushWeight c z.1 * (g : Cell → ℝ) (q.pushPoint c z) := rfl

/-- At the point of the outer variables of a point `Y ≠ 0` of the ball with `2 c ≤ κ ≤ 1.6 K`,
the outer component is the source factor times the function. -/
theorem push_readPoint (g : Ball) {y : Cell} (hy : y.2 ≠ 0) (h₁ : 2 * c ≤ q.ballKappa y.2)
    (h₂ : q.ballKappa y.2 ≤ 8 / 5 * q.K) : (q.push hc hcK g : Outer → ℝ) (q.readPoint y) =
      q.sourceFactorAt y.2 * (g : Cell → ℝ) y := by
  have hx : 1 + q.ε * q.ballOuter y.2 = q.ballKappa y.2 := by
    rw [ballOuter, mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  have hκ : q.wideKappa c (q.ballOuter y.2) = q.ballKappa y.2 := by
    rw [wideKappa, hx, wideClamp_eq q.K_pos hc h₁ h₂]
  have hξ : q.wideXi c (q.ballOuter y.2) = hyperbolicRadius y.2 := by
    rw [wideXi, hκ]
    exact radialXi_radialKappa q.alpha_pos q.L_pos _
  have hp : q.pushPoint c (q.readPoint y) = y := by
    refine Prod.ext ?_ ?_
    · change y.1 - q.phaseAt (hyperbolicRadius y.2) • q.Ω +
        q.phaseAt (q.wideXi c (q.ballOuter y.2)) • q.Ω = y.1
      rw [hξ, sub_add_cancel]
    · change Real.sinh (q.wideXi c (q.ballOuter y.2)) • ‖y.2‖⁻¹ • y.2 = y.2
      rw [hξ, hyperbolicRadius, Real.sinh_arsinh, smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]
  rw [push_value, hp]
  change q.amplitudeAt (q.wideXi c (q.ballOuter y.2)) *
    (q.ε ^ 2 / (4 * q.wideKappa c (q.ballOuter y.2))) * _ = _
  rw [hξ, hκ]
  rfl

/-- The outer component vanishes at a point left of the interface which does not correspond to a
point of the ball of radius `b`, if the function vanishes for `|Y| > b` and `κ ≥ 2 c` on the ball.
-/
theorem push_eq_zero {g : Ball} {b : ℝ} (hg : ∀ y : Cell, b < ‖y.2‖ → (g : Cell → ℝ) y = 0)
    (hb : ∀ Y : Space, ‖Y‖ ≤ b → 2 * c ≤ q.ballKappa Y) {z : Outer} (hz : ‖z.2.2‖ = 1)
    (hx : z.1 < q.right) (h : ∀ Y : Space, ‖Y‖ ≤ b → q.ballKappa Y < q.K → q.ballOuter Y ≠ z.1) :
    (q.push hc hcK g : Outer → ℝ) z = 0 := by
  rw [push_value]
  refine mul_eq_zero_of_right _ (hg _ (lt_of_not_ge fun hle => ?_))
  let Y : Space := (q.pushPoint c z).2
  have hξ := q.wideXi_pos hc hcK z.1
  have hY : ‖Y‖ = Real.sinh (q.wideXi c z.1) := by
    change ‖Real.sinh (q.wideXi c z.1) • z.2.2‖ = _
    rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (Real.sinh_pos_iff.2 hξ).le]
  have hκ : q.ballKappa Y = q.wideKappa c z.1 := by
    rw [ballKappa, hY, Real.arsinh_sinh, wideXi]
    exact radialKappa_radialXi q.alpha_pos q.L_pos (q.wideKappa_pos hc hcK z.1)
  have h₁ : 2 * c ≤ q.wideKappa c z.1 := hκ ▸ hb Y hle
  have h₂ : 1 + q.ε * z.1 < q.K := by
    have h₃ := (lt_div_iff₀ q.eps_pos).1 hx
    linarith
  have h₃ : 2 * c ≤ 1 + q.ε * z.1 := by
    have h₄ : q.wideKappa c z.1 ≤ max c (1 + q.ε * z.1) := (wideClamp_mem q.K_pos hc hcK).2.1
    rcases le_max_iff.1 (h₁.trans h₄) with h₅ | h₅
    · linarith
    · exact h₅
  have h₄ : q.wideKappa c z.1 = 1 + q.ε * z.1 :=
    wideClamp_eq q.K_pos hc h₃ (by linarith [q.K_pos])
  refine h Y hle (by rw [hκ, h₄]; exact h₂) ?_
  rw [ballOuter, hκ, h₄, add_sub_cancel_left, mul_div_cancel_left₀ _ q.eps_pos.ne']

theorem push_mem_periodic {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
    q.push hc hcK g ∈ smallPeriodic := by
  refine mul_mem (fun i z => ?_) (pullSmooth_mem_periodic (q.contDiff_pushPoint hc hcK)
    (fun i z => ?_) hg)
  · change q.pushWeight c (z.1 + 0) = q.pushWeight c z.1
    rw [add_zero]
  · refine Prod.ext ?_ ?_
    · change z.2.1 + (smallTorusUnit i).2.1 + q.phaseAt (q.wideXi c (z.1 + 0)) • q.Ω =
        z.2.1 + q.phaseAt (q.wideXi c z.1) • q.Ω + (joinedLinearTorusUnit i).1
      rw [add_zero, add_right_comm]
      rfl
    · change Real.sinh (q.wideXi c (z.1 + 0)) • (z.2.2 + 0) =
        Real.sinh (q.wideXi c z.1) • z.2.2 + 0
      rw [add_zero, add_zero, add_zero]

/-- If `0 < c ≤ K` and `2 c ≤ 0.9 K`, the pair of a smooth periodic function on the ball and of
its outer component is a joined source. -/
theorem pair_mem_sourceSpace (hcK' : 2 * c ≤ 9 / 10 * q.K) {g : Ball}
    (hg : g ∈ joinedLinearBallPeriodic) : (g, q.push hc hcK g) ∈ q.sourceSpace := by
  refine ⟨hg, q.push_mem_periodic hc hcK hg, fun z hz _ => ?_⟩
  obtain ⟨h₁, h₂⟩ := q.mem_overlap.1 hz
  have hK := q.K_pos
  have hκ : q.wideKappa c z.1 = q.kappa z.1 := by
    rw [q.kappa_eq (by linarith) (by linarith)]
    exact wideClamp_eq hK hc (by linarith) (by linarith)
  have hξ : q.wideXi c z.1 = q.xi z.1 := by rw [wideXi, hκ, xi]
  change q.amplitudeAt (q.wideXi c z.1) * (q.ε ^ 2 / (4 * q.wideKappa c z.1)) *
    (g : Cell → ℝ) (z.2.1 + q.phaseAt (q.wideXi c z.1) • q.Ω,
      Real.sinh (q.wideXi c z.1) • z.2.2) = _
  rw [hξ, hκ]
  rfl

/-- The derivatives of order at most `k` of the outer component on a compact set are bounded by the
Cartesian derivatives of the function at the corresponding points. -/
theorem boundAt_push {Q : Set Outer} (hQ : IsCompact Q) (k : ℕ) :
    JoinedLinearBoundAt Q q.outerLetter k
      (fun z g => smallJet (joinedLinearPoint (q.pushPoint c z)) cartesianLetter k g)
        (q.push hc hcK) :=
  (boundAt_pullSmooth q.exists_field_outerLetter (q.contDiff_pushPoint hc hcK) hQ k).mul_left hQ _

end JoinedParams

end NLW
