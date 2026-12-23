module

public import NLW.Acoustic.JoinedLinearShiftedRead
import NLW.Acoustic.SeedTrialOpCenter
import NLW.Radial.JoinedLinearDefsSobolevBall
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local convergence of the functions of joined fields with two derivatives

Section 5.1. At fixed parameters the derivatives of order at most `k` of the function on the ball of
a smooth joined field are bounded on every compact set, on which the outer variable is at least `x_L
+ 1`, by the Hilbert norm of the field of order `k + 10`. Hence the functions of a sequence of
smooth fields which converges in the norm of order `12` or more converge with two derivatives,
locally uniformly.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Letters

private theorem cartesianLetter_eq (j : Fin 2 ⊕ Fin 3) (u : Ball) :
    cartesianLetter j u = smallBallField smallCoordinates j u := by
  refine Subtype.ext (funext fun z => ?_)
  rcases j with i | l
  · fin_cases i <;> rfl
  · rfl

/-- The Cartesian derivatives are the constant fields of a chart. -/
theorem seedLinearized_cartesianLetter_eq :
    (cartesianLetter : Fin 2 ⊕ Fin 3 → Derivation ℝ Ball Ball) = smallBallField smallCoordinates :=
  funext fun j => Derivation.ext fun u => cartesianLetter_eq j u

/-- The norm of the derivative of order `n` is bounded by the Cartesian derivatives of order at most `n`. -/
theorem seedLinearized_norm_iteratedFDeriv_le (n : ℕ) (u : Ball) (y : Cell) :
    ‖iteratedFDeriv ℝ n (u : Cell → ℝ) y‖ ≤ smallJet (joinedLinearPoint y) cartesianLetter n u := by
  rw [seedLinearized_cartesianLetter_eq]
  exact norm_iteratedFDeriv_le_smallJet n u y

end Letters

/-- The Cartesian derivatives of order at most `k` of the function on the ball of a joined field, on a compact
set, at fixed parameters. -/
theorem exists_seedLinearized_readBall_le (q : JoinedParams) (i₀ : Option UnitSphere) (k : ℕ) {Q : Set Cell}
    (hQ : IsCompact Q) (hQ' : ∀ y ∈ Q, q.left + 1 ≤ q.ballOuter y.2) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : q.fieldSpace, ∀ y ∈ Q, smallJet (joinedLinearPoint y) cartesianLetter k
        (q.readBall (z : Ball × Smooth)) ≤ C * ‖q.fieldJet (k + 10) i₀ z‖ := by
  have hK := q.K_pos
  have hc : Continuous fun y : Cell => q.ballKappa y.2 := q.continuous_ballKappa.comp continuous_snd
  have hQ₁ : IsCompact (Q ∩ {y | q.K ≤ q.ballKappa y.2}) :=
    hQ.inter_right (isClosed_le continuous_const hc)
  have hQ₂ : IsCompact (Q ∩ {y | q.ballKappa y.2 ≤ q.K}) :=
    hQ.inter_right (isClosed_le hc continuous_const)
  obtain ⟨C₁, hC₁, h₁⟩ := JoinedParams.boundAt_read_inner (q := q) hQ₁ (fun y hy => hy.2) 1 k
  obtain ⟨C₂, hC₂, h₂⟩ := JoinedParams.boundAt_read_outer (q := q) hQ₂ (fun y hy => hy.2) 1 k
  obtain ⟨C₃, hC₃, h₃⟩ := q.exists_field_ball_jet_le i₀ k
  obtain ⟨C₄, hC₄, h₄⟩ := q.exists_field_outer_jet_le i₀ k
  refine ⟨C₁ * C₃ + C₂ * C₄, by positivity, fun z y hy => ?_⟩
  have hn := norm_nonneg (q.fieldJet (k + 10) i₀ z)
  rcases le_total q.K (q.ballKappa y.2) with h | h
  · have h₅ := h₁ y ⟨hy, h⟩ z
    simp only [one_mul] at h₅
    have h₆ := h₃ z y (by linarith only [h, hK])
    refine (h₅.trans (mul_le_mul_of_nonneg_left h₆ hC₁)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn
  · have h₅ := h₂ y ⟨hy, h⟩ z
    simp only [one_mul] at h₅
    have hy₀ : y.2 ≠ 0 := by
      intro h₀
      have h₇ := q.three_mul_K_lt_ballKappa_zero
      rw [← h₀] at h₇
      linarith only [h₇, h, hK]
    have hκ : 1 + q.ε * (q.readPoint y).1 = q.ballKappa y.2 := by
      change 1 + q.ε * ((q.ballKappa y.2 - 1) / q.ε) = _
      rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
    have hnorm : ‖(q.readPoint y).2.2‖ = 1 := by
      change ‖‖y.2‖⁻¹ • y.2‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy₀)]
    have h₆ := h₄ z (q.readPoint y) (hQ' y hy) (by rw [hκ]; linarith only [h, hK]) hnorm
    refine (h₅.trans (mul_le_mul_of_nonneg_left h₆ hC₂)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hn

section Limit

/-- A uniform Cauchy sequence with values in a complete space converges uniformly. -/
private theorem exists_uniform_limit {X V : Type*} [NormedAddCommGroup V] [CompleteSpace V] {g : ℕ → X → V}
    {W : Set X} (h : ∀ η > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ k ≥ N, ∀ x ∈ W, ‖g n x - g k x‖ ≤ η) :
    ∃ G : X → V, TendstoUniformlyOn g G atTop W := by
  have hu : UniformCauchySeqOn g atTop W := by
    refine Metric.uniformCauchySeqOn_iff.2 fun η hη => ?_
    obtain ⟨N, hN⟩ := h (η / 2) (half_pos hη)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rw [dist_eq_norm]
    exact (hN m hm n hn x hx).trans_lt (half_lt_self hη)
  have hp (x : X) : ∃ l : V, x ∈ W → Tendsto (fun n => g n x) atTop (𝓝 l) := by
    by_cases hx : x ∈ W
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hu.cauchySeq hx)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose G hG using hp
  exact ⟨G, hu.tendstoUniformlyOn_of_tendsto fun x hx => hG x hx⟩

/-- Smooth functions whose derivatives of order at most two form uniform Cauchy sequences on an open set and
which converge there pointwise: the limit has two derivatives, which are the limits of the derivatives. -/
theorem seedLinearized_tendsto_fderiv_two {v : ℕ → Ball} {f : Cell → ℝ} {W : Set Cell} (hW : IsOpen W)
    (hC : ∀ η > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ k ≥ N, ∀ y ∈ W,
      smallJet (joinedLinearPoint y) cartesianLetter 2 (v n - v k) ≤ η)
    (hf : ∀ y ∈ W, Tendsto (fun n => (v n : Cell → ℝ) y) atTop (𝓝 (f y))) {y : Cell} (hy : y ∈ W) :
    Tendsto (fun n => fderiv ℝ (v n : Cell → ℝ) y) atTop (𝓝 (fderiv ℝ f y)) ∧
      Tendsto (fun n => fderiv ℝ (fderiv ℝ (v n : Cell → ℝ)) y) atTop (𝓝 (fderiv ℝ (fderiv ℝ f) y)) := by
  have hs (u : Ball) : ContDiff ℝ ∞ (u : Cell → ℝ) := joinedSmoothAlgebra_contDiff u
  have hd (u : Ball) : Differentiable ℝ (u : Cell → ℝ) := (hs u).differentiable (by simp)
  have hd₂ (u : Ball) : Differentiable ℝ (fderiv ℝ (u : Cell → ℝ)) :=
    ((hs u).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e₁ (n k : ℕ) (x : Cell) : fderiv ℝ ((v n - v k : Ball) : Cell → ℝ) x =
      fderiv ℝ (v n : Cell → ℝ) x - fderiv ℝ (v k : Cell → ℝ) x :=
    fderiv_sub (hd _ x) (hd _ x)
  have n₁ (u : Ball) (x : Cell) : ‖fderiv ℝ (u : Cell → ℝ) x‖ ≤
      smallJet (joinedLinearPoint x) cartesianLetter 2 u := by
    rw [← norm_iteratedFDeriv_one]
    exact (seedLinearized_norm_iteratedFDeriv_le 1 u x).trans (smallJet_mono _ _ one_le_two u)
  have n₂ (u : Ball) (x : Cell) : ‖fderiv ℝ (fderiv ℝ (u : Cell → ℝ)) x‖ ≤
      smallJet (joinedLinearPoint x) cartesianLetter 2 u := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact seedLinearized_norm_iteratedFDeriv_le 2 u x
  have e₂ (n k : ℕ) (x : Cell) : fderiv ℝ (fderiv ℝ ((v n - v k : Ball) : Cell → ℝ)) x =
      fderiv ℝ (fderiv ℝ (v n : Cell → ℝ)) x - fderiv ℝ (fderiv ℝ (v k : Cell → ℝ)) x := by
    rw [show fderiv ℝ ((v n - v k : Ball) : Cell → ℝ) = fun x => fderiv ℝ (v n : Cell → ℝ) x -
      fderiv ℝ (v k : Cell → ℝ) x from funext (e₁ n k)]
    exact fderiv_fun_sub (hd₂ _ x) (hd₂ _ x)
  obtain ⟨F₁, hF₁⟩ := exists_uniform_limit (g := fun n x => fderiv ℝ (v n : Cell → ℝ) x) (W := W)
    fun η hη => by
      obtain ⟨N, hN⟩ := hC η hη
      exact ⟨N, fun n hn k hk x hx => by
        rw [← e₁]
        exact (n₁ _ x).trans (hN n hn k hk x hx)⟩
  obtain ⟨F₂, hF₂⟩ := exists_uniform_limit (g := fun n x => fderiv ℝ (fderiv ℝ (v n : Cell → ℝ)) x) (W := W)
    fun η hη => by
      obtain ⟨N, hN⟩ := hC η hη
      exact ⟨N, fun n hn k hk x hx => by
        rw [← e₂]
        exact (n₂ _ x).trans (hN n hn k hk x hx)⟩
  have d₁ (x : Cell) (hx : x ∈ W) : HasFDerivAt f (F₁ x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hW hF₁ (fun n x _ => (hd (v n) x).hasFDerivAt) hf hx
  have hF : ∀ x ∈ W, Tendsto (fun n => fderiv ℝ (v n : Cell → ℝ) x) atTop (𝓝 (fderiv ℝ f x)) := fun x hx => by
    rw [(d₁ x hx).fderiv]
    exact hF₁.tendsto_at hx
  have d₂ (x : Cell) (hx : x ∈ W) : HasFDerivAt (fderiv ℝ f) (F₂ x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hW hF₂ (fun n x _ => (hd₂ (v n) x).hasFDerivAt) hF hx
  refine ⟨hF y hy, ?_⟩
  rw [(d₂ y hy).fderiv]
  exact hF₂.tendsto_at hy

end Limit

/-- The functions of a sequence of smooth joined fields which is a Cauchy sequence in the Hilbert norm of order
`m ≥ 12` and which converges pointwise near a point with `x ≥ x_L + 1`: the first and second derivatives at the
point converge to those of the limit. -/
theorem seedLinearized_tendsto_readBall {q : JoinedParams} {i₀ : Option UnitSphere} {m : ℕ} (hm : 12 ≤ m)
    {z : ℕ → q.fieldSpace} (hz : CauchySeq fun n => q.fieldJet m i₀ (z n)) {f : Cell → ℝ} {y : Cell}
    (hy : q.left + 1 < q.ballOuter y.2)
    (hf : ∀ᶠ y' in 𝓝 y, Tendsto (fun n => (q.readBall (z n : Ball × Smooth) : Cell → ℝ) y') atTop (𝓝 (f y'))) :
    Tendsto (fun n => fderiv ℝ (q.readBall (z n : Ball × Smooth) : Cell → ℝ) y) atTop (𝓝 (fderiv ℝ f y)) ∧
      Tendsto (fun n => fderiv ℝ (fderiv ℝ (q.readBall (z n : Ball × Smooth) : Cell → ℝ)) y) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ f) y)) := by
  have hc : Continuous fun y : Cell => q.ballOuter y.2 :=
    ((q.continuous_ballKappa.sub continuous_const).div_const _).comp continuous_snd
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.and (hc.continuousAt.eventually (lt_mem_nhds hy)))
  have hr₂ : 0 < r / 2 := half_pos hr
  have hsub : Metric.closedBall y (r / 2) ⊆ Metric.ball y r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  obtain ⟨C, hC, h⟩ := exists_seedLinearized_readBall_le q i₀ 2 (isCompact_closedBall y (r / 2))
    fun y' hy' => (hball y' (hsub hy')).2.le
  refine seedLinearized_tendsto_fderiv_two (W := Metric.ball y (r / 2)) Metric.isOpen_ball (fun η hη => ?_)
    (fun y' hy' => (hball y' (hsub (Metric.ball_subset_closedBall hy'))).1) (Metric.mem_ball_self hr₂)
  obtain ⟨C', hC', hlow⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u : q.fieldSpace,
      ‖q.fieldJet (2 + 10) i₀ u‖ ≤ C' * ‖q.fieldJet m i₀ u‖ := by
    refine ⟨‖q.lowerFieldSlots hm i₀‖, norm_nonneg _, fun u => ?_⟩
    rw [show q.fieldJet (2 + 10) i₀ u = q.lowerFieldSlots hm i₀ (q.fieldJet m i₀ u) from
      (q.lowerFieldSlots_jet hm i₀ u).symm]
    exact (q.lowerFieldSlots hm i₀).le_opNorm _
  have hpos : 0 < C * C' + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hz (η / (C * C' + 1)) (div_pos hη hpos)
  refine ⟨N, fun n hn k hk y' hy' => ?_⟩
  have h₁ := h (z n - z k) y' (Metric.ball_subset_closedBall hy')
  have h₂ : q.readBall ((z n - z k : q.fieldSpace) : Ball × Smooth) =
      q.readBall (z n : Ball × Smooth) - q.readBall (z k : Ball × Smooth) := map_sub q.readBall _ _
  rw [h₂] at h₁
  have h₃ := (hN n hn k hk).le
  rw [dist_eq_norm, ← map_sub] at h₃
  refine h₁.trans ((mul_le_mul_of_nonneg_left (hlow _) hC).trans ?_)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ hpos]
  nlinarith [mul_nonneg hC hC']

end NLW
