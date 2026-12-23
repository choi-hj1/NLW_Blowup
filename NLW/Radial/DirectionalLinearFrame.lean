module

public import NLW.Radial.DirectionalLinearNorm
public import NLW.Radial.JoinedLinearOrderElliptic

import all NLW.Radial.JoinedLinearOrderFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Directional derivatives of a source on the collar of the ball

Section 5.5, step 2 of the proof of Proposition 5.8 in the case of Proposition 5.3(ii): the elliptic
estimate uses only `∂_τ` besides the spatial derivatives. Let `9 / 10 < b ≤ 1`. The square integral
over `{κ ≥ b K}` of the words of length at most `N` in `Ω · ∂_Θ` and the frame of a periodic source
on the ball is at most the one over `{κ ≥ K}` plus the square of `C ε ^ (-c)` times the directional
norm of order `N` of its outer representation, with weight one. The tangential words in `Ω · ∂_Θ`
and the rotations of the two representations of a field correspond.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Minkowski

variable {I : Type*} [Fintype I] {μ : Measure Outer} (hμ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 μ)
  (D : I → Derivation ℝ Smooth Smooth)

theorem continuous_smallJet_point (N : ℕ) (G : Smooth) :
    Continuous fun z => smallJet (joinedLinearPoint z) D N G := by
  induction N generalizing G with
  | zero => exact (joinedSmoothAlgebra_contDiff G).continuous.abs
  | succ N ih =>
    exact (joinedSmoothAlgebra_contDiff G).continuous.abs.add
      (continuous_finsetSum _ fun j _ => ih _)

theorem eLpNorm_abs_smooth (G : Smooth) : eLpNorm (fun z => |(G : Outer → ℝ) z|) 2 μ =
    ENNReal.ofReal (joinedWeightedSeminorm hμ G) := by
  rw [joinedWeightedSeminorm_apply, Lp.norm_toLp, ENNReal.ofReal_toReal (hμ G).eLpNorm_ne_top]
  exact eLpNorm_norm (G : Outer → ℝ) (joinedSmoothAlgebra_contDiff G).continuous.aestronglyMeasurable

/-- The recursion for the derivatives at the points, as an identity of functions. -/
private theorem smallJet_split (N : ℕ) (G : Smooth) :
    (fun z => smallJet (joinedLinearPoint z) D (N + 1) G) =
      (fun z => |(G : Outer → ℝ) z|) + ∑ j, fun z => smallJet (joinedLinearPoint z) D N (D j G) :=
  funext fun z => by
    rw [Pi.add_apply, Finset.sum_apply]
    rfl

private theorem ofReal_smallJet_succ {A : Type*} [CommRing A] [Algebra ℝ A]
    (p : Seminorm ℝ A) (D : I → Derivation ℝ A A) (N : ℕ) (G : A) :
    ENNReal.ofReal (smallJet p D (N + 1) G) =
      ENNReal.ofReal (p G) + ∑ j, ENNReal.ofReal (smallJet p D N (D j G)) := by
  rw [smallJet, ENNReal.ofReal_add (apply_nonneg _ _) (Finset.sum_nonneg fun j _ =>
    smallJet_nonneg _ _ _ _), ENNReal.ofReal_sum_of_nonneg fun j _ => smallJet_nonneg _ _ _ _]

private theorem eLpNorm_step {φ : I → Outer → ℝ} {X : I → ℝ≥0∞} {ψ : Outer → ℝ} {Y : ℝ≥0∞}
    (hψ : eLpNorm ψ 2 μ = Y) (hφ : ∀ j, eLpNorm (φ j) 2 μ ≤ X j) :
    eLpNorm (ψ + ∑ j, φ j) 2 μ ≤ Y + ∑ j, X j := by
  have h₁ := eLpNorm_add_le (p := 2) (μ := μ) one_le_two (f := ψ) (g := ∑ j, φ j)
  have h₂ := eLpNorm_sum_le (p := 2) (μ := μ) (s := (Finset.univ : Finset I)) (f := φ) one_le_two
  exact h₁.trans (add_le_add hψ.le (h₂.trans (Finset.sum_le_sum fun j _ => hφ j)))

private theorem eLpNorm_smallJet_le (N : ℕ) (G : Smooth) :
    eLpNorm (fun z => smallJet (joinedLinearPoint z) D N G) 2 μ ≤
      ENNReal.ofReal (smallJet (joinedWeightedSeminorm hμ) D N G) := by
  induction N generalizing G with
  | zero => exact (eLpNorm_abs_smooth hμ G).le
  | succ N ih =>
    rw [smallJet_split, ofReal_smallJet_succ]
    exact eLpNorm_step (eLpNorm_abs_smooth hμ G) fun j => ih (D j G)

/-- Minkowski's inequality for the derivatives at the points along any finite family of fields. -/
theorem lintegral_smallJet_sq_le (N : ℕ) (G : Smooth) :
    ∫⁻ z, ENNReal.ofReal (smallJet (joinedLinearPoint z) D N G ^ 2) ∂μ ≤
      ENNReal.ofReal (smallJet (joinedWeightedSeminorm hμ) D N G ^ 2) := by
  have h := pow_le_pow_left (eLpNorm_smallJet_le hμ D N G) 2
  have hn (z : Outer) : 0 ≤ smallJet (joinedLinearPoint z) D N G := smallJet_nonneg _ _ _ _
  rw [← ENNReal.ofReal_pow (smallJet_nonneg _ _ _ _)] at h
  refine le_trans (le_of_eq ?_) h
  have h₁ := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero
    (continuous_smallJet_point D N G).aestronglyMeasurable
  have h₂ : ((2 : NNReal) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h₂] at h₁
  simp only [ENNReal.rpow_natCast] at h₁
  refine Eq.trans (lintegral_congr fun z => ?_) h₁.symm
  rw [ENNReal.ofReal_pow (hn z), Real.eNorm_of_nonneg (hn z)]

end Minkowski

/-- The fields `∂_τ` and `E_i` preserve the functions of period one. -/
theorem lineBallWord_mem_periodic (q : JoinedParams) (b : List (Option (Fin 3))) {u : Ball}
    (hu : u ∈ joinedLinearBallPeriodic) :
    derivationWord q.ballField b u ∈ joinedLinearBallPeriodic := by
  induction b with
  | nil => exact hu
  | cons j b ih => exact joinedLinearOrder_component_mem q (some j) ih

/-- Section 5.5, with directional derivatives and weight one. For every `N` there are an exponent
`c` and a constant `C` such that, for parameters with the conditions `JoinedLinearOrderSmall (N + 1)
1` and `9 / 10 < b ≤ 1`, the square integral on `{κ ≥ b K}` of the words of length at most `N` in `Ω
· ∂_Θ` and the frame of a periodic `h` is at most the one on `{κ ≥ K}` plus the square of `C ε ^
(-c)` times the directional norm of order `N` of `H` over the outer interval, if `H` agrees with the
outer representation of `h` as a source for `0.9 K < κ < 1.5 K` and `|y| = 1`. -/
theorem exists_line_collar_source (N : ℕ) : ∃ (c : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ {q : JoinedParams},
    JoinedLinearOrderSmall (N + 1) 1 q → ∀ {b : ℝ}, 9 / 10 < b → b ≤ 1 →
      ∀ {h : Ball} {H : Smooth}, h ∈ joinedLinearBallPeriodic →
        (∀ z ∈ joinedLinearOrderLocus q.overlap,
          (H : Outer → ℝ) z = (q.sourceTransition h : Outer → ℝ) z) →
        ballFrameIntegral ballTorusMeasure (q.ballWeight none) (q.orderXi b) (fun _ : Unit => q.Ω) N h ≤
          ballFrameIntegral ballTorusMeasure (q.ballWeight none) q.xiCut (fun _ : Unit => q.Ω) N h +
            ENNReal.ofReal ((C * q.ε⁻¹ ^ c * q.lineOuterNorm N H) ^ 2) := by
  obtain ⟨c, hc⟩ := exists_line_word_le_source N
  set M : ℝ := 1 + Fintype.card (JoinedLinearWord (Unit ⊕ Fin 3) N) with hM
  have hM₁ : 1 ≤ M := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨c, M, hM₁, fun {q} hq {b} hb hb₁ {h H} hh hH => ?_⟩
  have ht₀ : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  have hsum (R : ℝ) : ballFrameIntegral ballTorusMeasure (q.ballWeight none) R (fun _ : Unit => q.Ω) N h =
      ∑ w : JoinedLinearWord (Unit ⊕ Fin 3) N, ballJetIntegral ballTorusMeasure (q.ballWeight none)
        R 0 (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) (List.ofFn w.2) h) := by
    rw [Fintype.sum_sigma, ballFrameIntegral, Finset.sum_range]
    rfl
  have hone (w : JoinedLinearWord (Unit ⊕ Fin 3) N) : ballJetIntegral ballTorusMeasure
      (q.ballWeight none) (q.orderXi b) 0 (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω)
        (List.ofFn w.2) h) ≤ ballJetIntegral ballTorusMeasure (q.ballWeight none) q.xiCut 0
          (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) (List.ofFn w.2) h) +
            ENNReal.ofReal ((q.ε⁻¹ ^ c * q.lineOuterNorm N H) ^ 2) := by
    obtain ⟨s, hs₂, hs₁, hw⟩ := q.lineFrameWord_eq (List.ofFn w.2)
    have hs₀ : 0 ≤ s := (pow_nonneg q.eps_pos.le _).trans hs₂
    refine ballJetIntegral_collar_le (by linarith only [hb]) hb₁ hq.range hq.two_le_xiCut none
      (by
        rw [hw]
        exact joinedLinearBallPeriodic.smul_mem (lineBallWord_mem_periodic q _ hh) s)
      (continuous_smallJet_point q.outerField N H)
      (lintegral_smallJet_sq_le (q.outerMeasure_memLp none) q.outerField N H) fun z hz hy => ?_
    have hmem := JoinedParams.Icc_orderPoint_subset (by linarith only [hb]) hz
    have h₁ := (div_le_iff₀ q.eps_pos).1 hz.1
    have h₂ := (le_div_iff₀ q.eps_pos).1 (show z.1 ≤ (q.K - 1) / q.ε from hz.2)
    have hz' : z.1 ∈ q.overlap := by
      rw [q.mem_overlap]
      constructor <;> nlinarith only [h₁, h₂, q.K_pos, hb]
    have hxi : q.xiCut ≤ q.xi z.1 := by
      refine JoinedLinearOrderRange.radialXi_le (q.kappa_pos _) ?_
      rw [JoinedParams.kappa_eq_of_mem hmem]
      linarith only [h₂, mul_comm z.1 q.ε]
    have h₃ := (hc q isOpen_Ioo q.overlap_subset_clampInterval z ⟨hz', hy⟩ (hq.good _ hmem) hq.omega
      h H hH ((List.ofFn w.2).map JoinedParams.lineBallIndex) (by
        rw [List.length_map, List.length_ofFn]
        exact Nat.lt_succ_iff.1 w.1.2)).2 hxi
    rw [hw]
    change |s * _| ≤ _
    rw [abs_mul, abs_of_nonneg hs₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs₁).trans h₃
  rw [hsum, hsum]
  refine (Finset.sum_le_sum fun w _ => hone w).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc M, mul_pow M]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hM₁ two_ne_zero)

/-- The words in `Ω · ∂_Θ` and the scaled rotations preserve the functions of period one on the ball. -/
theorem lineBallLetter_word_mem_periodic (q : JoinedParams) (b : List (Unit ⊕ Fin 3)) {u : Ball}
    (hu : u ∈ joinedLinearBallPeriodic) :
    derivationWord q.lineBallLetter b u ∈ joinedLinearBallPeriodic := by
  induction b with
  | nil => exact hu
  | cons j b ih =>
    rcases j with - | r
    · exact affine_mem ih _ fun _ => rfl
    · exact joinedBallLetter_mem_periodic q.S (Sum.inr r) ih

/-- The letters `Ω · ∂_Θ` and the rotations correspond under the change of representation. -/
theorem lineLetter_transition (q : JoinedParams) (j : Unit ⊕ Fin 3) (f : Ball) :
    q.lineLetter j (q.transition f) = q.transition (q.lineBallLetter j f) := by
  rcases j with u | r
  · change q.outerField (some none) (q.transition f) = q.transition (smallTorusField q.Ω f)
    rw [q.smallTorusField_eq_time, map_smul, q.transition_time_eq, smul_smul,
      mul_inv_cancel₀ q.eps_pos.ne', one_smul]
  · exact q.letter_transition (Sum.inr r) f

/-- The tangential words of the two representations of a field correspond. -/
theorem lineWord_transition (q : JoinedParams) {f : Ball} {F : Smooth}
    (hF : ∀ z ∈ joinedLinearOrderLocus q.overlap,
      (F : Outer → ℝ) z = (q.transition f : Outer → ℝ) z) (b : List (Unit ⊕ Fin 3)) :
    ∀ z ∈ joinedLinearOrderLocus q.overlap, (derivationWord q.lineLetter b F : Outer → ℝ) z =
      (q.transition (derivationWord q.lineBallLetter b f) : Outer → ℝ) z := by
  induction b with
  | nil => exact hF
  | cons j b ih =>
    intro z hz
    have hletter (i : Fin 2 ⊕ Fin 3) : (joinedSmoothLetter q.S i (derivationWord q.lineLetter b F) :
        Outer → ℝ) z = (joinedSmoothLetter q.S i (q.transition (derivationWord q.lineBallLetter b f)) :
          Outer → ℝ) z := by
      have h := joinedLinearOrder_letter_eq_zero (S := q.S) isOpen_Ioo
        (u := derivationWord q.lineLetter b F - q.transition (derivationWord q.lineBallLetter b f))
        (fun w hw => sub_eq_zero.2 (ih w hw)) (some i) z hz
      rw [map_sub] at h
      exact sub_eq_zero.1 h
    rw [derivationWord_cons, derivationWord_cons, ← lineLetter_transition]
    rcases j with u | r
    · exact congrArg₂ (fun a b : ℝ => q.Ω.1 * a + q.Ω.2 * b) (hletter (Sum.inl 0)) (hletter (Sum.inl 1))
    · exact hletter (Sum.inr r)

end NLW
