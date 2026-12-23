module

public import NLW.Acoustic.JoinedLinearSeedLocalFrame
public import NLW.Acoustic.JoinedLinearSeedLocalPull
public import NLW.Radial.BallEllipticWord
import NLW.Radial.JetBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the ball below the interface

Section 5.1. At a point of the ball with `0.85 < κ < K` the words of length at most `N` in the torus
derivatives and the frame of the function of a joined field are bounded by the derivatives of order
at most `N` of its outer function at the corresponding point, with polynomial loss. For `κ ≥ K`, for
a smooth joined field, they are the words of its function on the ball. The bound assumes the
conditions `SeedPullGood N`.
-/

public section

open Filter Finset
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Local

private theorem torusLetter_apply (i : Fin 2) (u : Ball) (y : Cell) :
    (joinedLinearBallLetter (Sum.inl i) u : Cell → ℝ) y =
      fderiv ℝ (u : Cell → ℝ) y (joinedLinearTorusUnit i) := by
  change fderiv ℝ (u : Cell → ℝ) y (joinedLinearTorusUnit i + 0) = _
  rw [add_zero]

private theorem letter_congr {u v : Ball} {y : Cell} (h : (u : Cell → ℝ) =ᶠ[𝓝 y] (v : Cell → ℝ))
    (j : Letters) : (joinedLinearBallLetter j u : Cell → ℝ) y = (joinedLinearBallLetter j v : Cell → ℝ) y := by
  match j with
  | Sum.inl i => rw [torusLetter_apply, torusLetter_apply, h.fderiv_eq]
  | Sum.inr i =>
    change (joinedLinearFrame i u : Cell → ℝ) y = (joinedLinearFrame i v : Cell → ℝ) y
    rw [joinedLinearFrame_eq_fderiv, joinedLinearFrame_eq_fderiv, h.fderiv_eq]

/-- The words at a point depend only on the function near the point. -/
theorem seedBallWord_congr {u v : Ball} {y : Cell} (h : (u : Cell → ℝ) =ᶠ[𝓝 y] (v : Cell → ℝ))
    (b : List Letters) : (ballFieldWord joinedLinearBallLetter b u : Cell → ℝ) =ᶠ[𝓝 y]
      (ballFieldWord joinedLinearBallLetter b v : Cell → ℝ) := by
  induction b with
  | nil => exact h
  | cons j b ih => exact ih.eventually_nhds.mono fun w hw => letter_congr hw j

end Local

namespace JoinedParams

variable {q : JoinedParams}

/-- The points of the ball with `0.85 < κ < K`. -/
@[expose] def seedCollar (q : JoinedParams) : Set Cell :=
  {y | 17 / 20 < q.ballKappa y.2 ∧ q.ballKappa y.2 < q.K}

theorem isOpen_seedCollar : IsOpen q.seedCollar :=
  (isOpen_lt continuous_const (q.continuous_ballKappa.comp continuous_snd)).inter
    (isOpen_lt (q.continuous_ballKappa.comp continuous_snd) continuous_const)

private theorem ne_zero_of_mem {y : Cell} (hy : y ∈ q.seedCollar) : y.2 ≠ 0 := by
  intro h
  have h₁ := q.three_mul_K_lt_ballKappa_zero
  have h₂ := hy.2
  rw [h] at h₂
  linarith only [h₁, h₂, q.K_pos]

private theorem height_eq (Y : Space) : 1 + q.ε * q.ballOuter Y = q.ballKappa Y := by
  rw [ballOuter, mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]

/-- The point of the outer variables satisfies the conditions of the change of variables. -/
theorem seedPullPoint_readPoint {y : Cell} (hy : y ∈ q.seedCollar) : SeedPullPoint q (q.readPoint y) :=
  ⟨norm_smul_inv_norm (𝕜 := ℝ) (ne_zero_of_mem hy), by
    change _ < 1 + q.ε * q.ballOuter y.2
    rw [height_eq]
    exact hy.1, by
    change 1 + q.ε * q.ballOuter y.2 < _
    rw [height_eq]
    exact hy.2⟩

private theorem seedXi_readPoint {y : Cell} : q.seedXi (q.readPoint y).1 = hyperbolicRadius y.2 := by
  change radialXi q.α q.L (1 + q.ε * q.ballOuter y.2) = _
  rw [height_eq]
  exact radialXi_radialKappa q.alpha_pos q.L_pos _

/-- The torus derivatives of the reciprocal of the amplitude vanish. -/
private theorem torus_amplitudeInverse (i : Fin 2) (y : Cell) :
    (joinedLinearBallLetter (Sum.inl i) q.amplitudeInverse : Cell → ℝ) y = 0 := by
  let g : Space → ℝ := fun Y => (q.amplitudeInverse : Cell → ℝ) (0, Y)
  have hg : ContDiff ℝ ∞ g := (joinedSmoothAlgebra_contDiff q.amplitudeInverse).comp
    (contDiff_const.prodMk contDiff_id)
  have h : (q.amplitudeInverse : Cell → ℝ) = g ∘ Prod.snd := funext fun w => by
    change (q.farCutoff : Cell → ℝ) w * (q.amplitudeAt (hyperbolicRadius w.2))⁻¹ =
      (q.farCutoff : Cell → ℝ) (0, w.2) * (q.amplitudeAt (hyperbolicRadius w.2))⁻¹
    rw [q.farCutoff_congr (y := w) (y' := (0, w.2)) rfl]
  rw [torusLetter_apply, h, ((hg.differentiable (by simp) y.2).hasFDerivAt.comp y hasFDerivAt_snd).fderiv]
  exact map_zero (fderiv ℝ g y.2)

/-- Section 5.1: a letter of the ball on the function read from the outer variables. -/
theorem ballLetter_readOuter {N : ℕ} (hq : SeedPullGood N q) (j : Letters) (F : Smooth) {y : Cell}
    (hy : y ∈ q.seedCollar) : (joinedLinearBallLetter j (q.readOuter F) : Cell → ℝ) y =
      (q.readOuter (q.seedPullLetter j F) : Cell → ℝ) y := by
  have hY := ne_zero_of_mem hy
  have hK := q.K_pos
  have hlt : q.ballKappa y.2 < 3 / 2 * q.K := by linarith only [hy.2, hK]
  have hleib : (joinedLinearBallLetter j (q.readOuter F) : Cell → ℝ) y =
      (q.amplitudeInverse : Cell → ℝ) y * (joinedLinearBallLetter j (q.outerPull F) : Cell → ℝ) y +
        (q.outerPull F : Cell → ℝ) y * (joinedLinearBallLetter j q.amplitudeInverse : Cell → ℝ) y :=
    congrArg (fun u : Ball => (u : Cell → ℝ) y)
      ((joinedLinearBallLetter j).leibniz q.amplitudeInverse (q.outerPull F))
  have hamp : (q.amplitudeInverse : Cell → ℝ) y = (q.amplitudeAt (hyperbolicRadius y.2))⁻¹ := by
    change (q.farCutoff : Cell → ℝ) y * _ = _
    rw [q.farCutoff_eq_one hlt.le, one_mul]
  rw [hleib, q.readOuter_eq _ hlt.le, hamp]
  set A := (q.amplitudeAt (hyperbolicRadius y.2))⁻¹
  match j with
  | Sum.inl i =>
    have h₁ : (joinedLinearBallLetter (Sum.inl i) (q.outerPull F) : Cell → ℝ) y =
        (joinedSmoothLetter q.S (Sum.inl i) F : Outer → ℝ) (q.readPoint y) :=
      (congrArg (fun u : Ball => (u : Cell → ℝ) y) (q.outerPull_torus i F)).trans
        (q.outerPull_eq _ hlt.le)
    rw [torus_amplitudeInverse, h₁, mul_zero, add_zero]
    rfl
  | Sum.inr i =>
    have hz := seedPullPoint_readPoint hy
    have h₁ : (joinedLinearBallLetter (Sum.inr i) (q.outerPull F) : Cell → ℝ) y = _ :=
      q.frame_outerPull i F hlt hY
    have h₂ : (joinedLinearBallLetter (Sum.inr i) q.amplitudeInverse : Cell → ℝ) y = _ :=
      q.frame_amplitudeInverse i hlt hY
    have r₁ := coe_seedPullRate (seedStretchRate_poly N (N + 1)) hq hz
    have r₂ := coe_seedPullRate (seedPhaseRate_poly N) hq hz
    have r₃ := coe_seedPullRate (seedGrowthRate_poly N) hq hz
    have r₄ := coe_seedPullRate (seedSpinRate_poly N (N + 1)) hq hz
    have e₁ : seedStretchRate q (q.readPoint y).1 = -(2 * q.ballKappa y.2) * q.ε⁻¹ := by
      change -(2 * (1 + q.ε * q.ballOuter y.2)) * q.ε⁻¹ = _
      rw [height_eq]
    have e₂ : seedPhaseRate q (q.readPoint y).1 = q.seedPhaseAt (hyperbolicRadius y.2) := by
      rw [← seedXi_readPoint]
      rfl
    have e₃ : seedGrowthRate q (q.readPoint y).1 = q.seedGrowthAt (hyperbolicRadius y.2) := by
      rw [← seedXi_readPoint]
      rfl
    have e₄ : seedSpinRate q (q.readPoint y).1 = q.S * ‖y.2‖⁻¹ := by
      rw [seedSpinRate, seedXi_readPoint, hyperbolicRadius, Real.sinh_arsinh, div_eq_mul_inv]
    have h₃ : (q.seedPullLetter (Sum.inr i) F : Outer → ℝ) (q.readPoint y) =
        ‖y.2‖⁻¹ * y.2 i * ((q.seedPullRate seedStretchRate : Outer → ℝ) (q.readPoint y) *
            (joinedSmoothRadial F : Outer → ℝ) (q.readPoint y) +
          (q.seedPullRate seedPhaseRate : Outer → ℝ) (q.readPoint y) *
            (q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) F : Outer → ℝ) (q.readPoint y) +
              q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) F : Outer → ℝ) (q.readPoint y)) -
          (q.seedPullRate seedGrowthRate : Outer → ℝ) (q.readPoint y) *
            (F : Outer → ℝ) (q.readPoint y)) +
        (q.seedPullRate seedSpinRate : Outer → ℝ) (q.readPoint y) * ∑ k, ‖y.2‖⁻¹ * y.2 k *
          (joinedLinearAngular q.S (k, i) F : Outer → ℝ) (q.readPoint y) := by
      have h₄ : ((∑ k, joinedLinearOrderCoordinate k * joinedLinearAngular q.S (k, i) F : Smooth) :
          Outer → ℝ) (q.readPoint y) = ∑ k, ‖y.2‖⁻¹ * y.2 k *
            (joinedLinearAngular q.S (k, i) F : Outer → ℝ) (q.readPoint y) := by
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        rfl
      rw [← h₄]
      rfl
    rw [h₁, h₂, h₃, r₁, r₂, r₃, r₄, e₁, e₂, e₃, e₄, q.outerPull_eq F hlt.le]
    ring

/-- The words on the function read from the outer variables. -/
theorem ballWord_readOuter {N : ℕ} (hq : SeedPullGood N q) (F : Smooth) (b : List Letters) :
    ∀ y ∈ q.seedCollar, (ballFieldWord joinedLinearBallLetter b (q.readOuter F) : Cell → ℝ) y =
      (q.readOuter (q.seedPullWord b F) : Cell → ℝ) y := by
  induction b with
  | nil => exact fun y _ => rfl
  | cons j b ih =>
    intro y hy
    have h : (ballFieldWord joinedLinearBallLetter b (q.readOuter F) : Cell → ℝ) =ᶠ[𝓝 y]
        (q.readOuter (q.seedPullWord b F) : Cell → ℝ) :=
      Filter.eventually_of_mem (isOpen_seedCollar.mem_nhds hy) ih
    exact (letter_congr h j).trans (ballLetter_readOuter hq j _ hy)

/-- Beyond the interface the amplitude is at least one. -/
private theorem one_le_amplitudeAt {s : ℝ} (hs : q.xiCut ≤ s) : 1 ≤ q.amplitudeAt s := by
  refine Real.one_le_exp (intervalIntegral.integral_nonneg hs fun u hu => ?_)
  have hu₀ : 0 < u := q.xiCut_pos.trans_le hu.1
  have hs := Real.sinh_pos_iff.2 hu₀
  have h₁ : 1 ≤ Real.cosh u / Real.sinh u := by
    rw [one_le_div hs]
    exact (Real.sinh_lt_cosh u).le
  have h₂ : radialConjugationB q.α ≤ 1 := by
    have hα := q.alpha_pos
    have hα₁ := q.alpha_lt
    have h₃ : 0 ≤ 1 - q.α := by linarith only [hα₁]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [radialConjugationB, mul_pow, Real.sq_sqrt (by linarith only [hα])]
    nlinarith only [mul_pos hα hα, mul_nonneg (mul_pos hα hα).le h₃, hα₁]
  exact div_nonneg (by linarith only [h₁, h₂]) (q.coefficient_bounds u).2.1.le

/-- The hyperbolic radius beyond the interface. -/
theorem xiCut_le_of_ballKappa_le {Y : Space} (h : q.ballKappa Y ≤ q.K) :
    q.xiCut ≤ Real.arsinh ‖Y‖ := by
  have h₁ : radialKappa q.α q.L (Real.arsinh ‖Y‖) ≤ radialKappa q.α q.L q.xiCut := by
    rw [xiCut, radialKappa_radialXi q.alpha_pos q.L_pos q.K_pos]
    exact h
  rw [radialKappa, radialKappa, div_le_div_iff_of_pos_right (mul_pos q.alpha_pos q.L_pos),
    Real.exp_le_exp] at h₁
  linarith only [h₁]

/-- Section 5.1: below the interface the words of the function of a joined field are bounded by the
derivatives of its outer function, with polynomial loss. -/
theorem exists_word_readBall_le (N : ℕ) : ∃ c : ℕ, ∀ q : JoinedParams, SeedPullGood N q →
    ∀ y ∈ q.seedCollar, ∀ (z : Ball × Smooth) (b : List Letters), b.length ≤ N →
      |(ballFieldWord joinedLinearBallLetter b (q.readBall z) : Cell → ℝ) y| ≤
        q.ε⁻¹ ^ c * q.orderJet (q.readPoint y) N z.2 := by
  obtain ⟨c, hc⟩ := exists_seedPullWord_le N
  refine ⟨c, fun q hq y hy z b hb => ?_⟩
  have hK := q.K_pos
  have h₁ : (q.readBall z : Cell → ℝ) =ᶠ[𝓝 y] (q.readOuter z.2 : Cell → ℝ) := by
    filter_upwards [isOpen_seedCollar.mem_nhds hy] with w hw
    exact q.readBall_eq_outer z (by linarith only [hw.2, hK])
  rw [(seedBallWord_congr h₁ b).self_of_nhds, ballWord_readOuter hq z.2 b y hy,
    q.readOuter_eq _ (by linarith only [hy.2, hK]), abs_mul]
  have h₂ := one_le_amplitudeAt (xiCut_le_of_ballKappa_le hy.2.le)
  have h₃ : |(q.amplitudeAt (hyperbolicRadius y.2))⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.2 (q.amplitudeAt_pos _))]
    exact inv_le_one_of_one_le₀ h₂
  exact (mul_le_of_le_one_left (abs_nonneg _) h₃).trans
    (hc q (q.readPoint y) hq (seedPullPoint_readPoint hy) b hb z.2)

/-- For `κ ≥ K` the words of the function of a joined field are those of its function on the ball.
-/
theorem word_readBall_eq {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) {y : Cell}
    (hy : q.K ≤ q.ballKappa y.2) (b : List Letters) :
    (ballFieldWord joinedLinearBallLetter b (q.readBall z) : Cell → ℝ) y =
      (ballFieldWord joinedLinearBallLetter b z.1 : Cell → ℝ) y := by
  have hlt : 9 / 10 * q.K < q.ballKappa y.2 := by linarith only [hy, q.K_pos]
  exact (seedBallWord_congr (((q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds hlt)).mono fun w hw => q.readBall_eq_ball hz hw) b).self_of_nhds

end JoinedParams

end NLW
