module

public import NLW.Radial.JoinedLinearOrderComponent

import all NLW.Radial.JoinedLinearOrderFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The components of a joined field on the collar

Proposition 5.8, step 2 of the proof (the two representations on the overlap). Let `(f, F)` be a
pair which represents one field for `0.9 K < κ < 1.5 K`. The square integrals of `f, ∂_τ f, E_i f`
on `{κ ≥ b K}`, `9 / 10 < b ≤ 1`, are bounded, for periodic `f` and under the conditions
`JoinedLinearOrderSmall 1`, by those on `{κ ≥ K}` and by the components of `F` in the weighted norm
of the outer interval, with a polynomial loss. The tangential words of the two representations
correspond, and the square integrals of the frame words of a difference are bounded by those of the
two terms.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- Minkowski's inequality for the sum of the sizes of a finite family. -/
theorem lintegral_sum_abs_sq_le {μ : Measure Outer} (hμ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 μ)
    {ι : Type*} [Fintype ι] (g : ι → Smooth) :
    ∫⁻ z, ENNReal.ofReal ((∑ k, |(g k : Outer → ℝ) z|) ^ 2) ∂μ ≤
      ENNReal.ofReal ((∑ k, joinedWeightedSeminorm hμ (g k)) ^ 2) := by
  have hc : Continuous fun z => ∑ k, |(g k : Outer → ℝ) z| :=
    continuous_finsetSum _ fun k _ => (joinedSmoothAlgebra_contDiff (g k)).continuous.abs
  have hbase (G : Smooth) : eLpNorm (fun z => |(G : Outer → ℝ) z|) 2 μ =
      ENNReal.ofReal (joinedWeightedSeminorm hμ G) := by
    rw [joinedWeightedSeminorm_apply, Lp.norm_toLp, ENNReal.ofReal_toReal (hμ G).eLpNorm_ne_top]
    exact eLpNorm_norm (G : Outer → ℝ) (joinedSmoothAlgebra_contDiff G).continuous.aestronglyMeasurable
  have hkey : eLpNorm (fun z => ∑ k, |(g k : Outer → ℝ) z|) 2 μ ≤
      ENNReal.ofReal (∑ k, joinedWeightedSeminorm hμ (g k)) := by
    have h := eLpNorm_sum_le (p := 2) (μ := μ) (s := Finset.univ)
      (f := fun k z => |(g k : Outer → ℝ) z|) one_le_two
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => apply_nonneg _ _]
    simp only [hbase] at h
    refine le_trans (le_of_eq (congrArg (fun φ => eLpNorm φ 2 μ) (funext fun z => ?_))) h
    rw [Finset.sum_apply]
  have h := pow_le_pow_left hkey 2
  have hn (z : Outer) : 0 ≤ ∑ k, |(g k : Outer → ℝ) z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← ENNReal.ofReal_pow (Finset.sum_nonneg fun k _ => apply_nonneg _ _)] at h
  refine le_trans (le_of_eq ?_) h
  have h₁ := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero hc.aestronglyMeasurable
  have h₂ : ((2 : NNReal) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h₂] at h₁
  simp only [ENNReal.rpow_natCast] at h₁
  refine Eq.trans (lintegral_congr fun z => ?_) h₁.symm
  rw [ENNReal.ofReal_pow (hn z), Real.eNorm_of_nonneg (hn z)]

/-- The components of a periodic field on the ball are periodic. -/
theorem joinedLinearOrder_component_mem (q : JoinedParams) (a : Option (Option (Fin 3))) {f : Ball}
    (hf : f ∈ joinedLinearBallPeriodic) : q.ballComponent a f ∈ joinedLinearBallPeriodic := by
  rcases a with _ | _ | i
  · exact hf
  · exact affine_mem hf _ fun _ => rfl
  · exact joinedLinearBallLetter_mem_periodic (Sum.inr i) hf

/-- There is an exponent `c` such that, for parameters with the conditions `JoinedLinearOrderSmall
1` and `9 / 10 < b ≤ 1`, the square integral of each component `f, ∂_τ f, E_i f` of a periodic `f`
on `{κ ≥ b K}` is at most the one on `{κ ≥ K}` plus the square of `ε ^ (-c)` times the sum of the
weighted norms of the components of `F` over the outer interval, if `F` is the outer representation
of `f` for `0.9 K < κ < 1.5 K` and `|y| = 1`. -/
theorem exists_component_collar : ∃ c : ℕ, ∀ {q : JoinedParams} {Ω₀ : ℝ},
    JoinedLinearOrderSmall 1 Ω₀ q → ∀ {b : ℝ}, 9 / 10 < b → b ≤ 1 →
      ∀ (i : Option UnitSphere) {f : Ball} {F : Smooth}, f ∈ joinedLinearBallPeriodic →
        (∀ z ∈ joinedLinearOrderLocus q.overlap,
          (F : Outer → ℝ) z = (q.transition f : Outer → ℝ) z) →
        ∀ a, ballJetIntegral ballTorusMeasure (q.ballWeight i) (q.orderXi b) 0 (q.ballComponent a f) ≤
          ballJetIntegral ballTorusMeasure (q.ballWeight i) q.xiCut 0 (q.ballComponent a f) +
            ENNReal.ofReal ((q.ε⁻¹ ^ c * ∑ k, q.orderOuter i (q.outerComponent k F)) ^ 2) := by
  obtain ⟨c, hc⟩ := exists_component_le_transition
  refine ⟨c, fun {q Ω₀} hq {b} hb hb₁ i {f F} hf hF a => ?_⟩
  have hcont : Continuous fun z => q.orderComponents z F :=
    continuous_finsetSum _ fun k _ =>
      (joinedSmoothAlgebra_contDiff (q.outerComponent k F)).continuous.abs
  refine ballJetIntegral_collar_le (by linarith only [hb]) hb₁ hq.range hq.two_le_xiCut i
    (joinedLinearOrder_component_mem q a hf) hcont
    (lintegral_sum_abs_sq_le (q.outerMeasure_memLp i) fun k => q.outerComponent k F) fun z hz hy => ?_
  have hmem := JoinedParams.Icc_orderPoint_subset (by linarith only [hb]) hz
  have h₁ := (div_le_iff₀ q.eps_pos).1 hz.1
  have h₂ := (le_div_iff₀ q.eps_pos).1 (show z.1 ≤ (q.K - 1) / q.ε from hz.2)
  have hz' : z ∈ joinedLinearOrderLocus q.overlap := by
    refine ⟨q.mem_overlap.2 ?_, hy⟩
    constructor <;> nlinarith only [h₁, h₂, q.K_pos, hb]
  have hxi : q.xiCut ≤ q.xi z.1 := by
    refine JoinedLinearOrderRange.radialXi_le (q.kappa_pos _) ?_
    rw [JoinedParams.kappa_eq_of_mem hmem]
    linarith only [h₂, mul_comm z.1 q.ε]
  refine (hc q z (hq.good _ hmem) (hq.omega.trans hq.omega_le) hy hxi f a).trans_eq ?_
  refine congrArg _ (Finset.sum_congr rfl fun k _ => congrArg abs ?_)
  -- the components of the two representations agree on the unit sphere
  have hj (j : Option Letters) : (joinedLinearOrderLetter q.S j (q.transition f) : Outer → ℝ) z =
      (joinedLinearOrderLetter q.S j F : Outer → ℝ) z := by
    have h := joinedLinearOrder_letter_eq_zero (S := q.S) isOpen_Ioo (u := q.transition f - F)
      (fun w hw => sub_eq_zero.2 (hF w hw).symm) j z hz'
    rw [map_sub] at h
    exact sub_eq_zero.1 h
  rcases k with _ | _ | _ | k
  · exact (hF z hz').symm
  · exact hj none
  · change q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) (q.transition f) : Outer → ℝ) z +
      q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) (q.transition f) : Outer → ℝ) z =
        q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) F : Outer → ℝ) z +
          q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) F : Outer → ℝ) z
    exact congrArg₂ (fun a b => q.Ω.1 * a + q.Ω.2 * b) (hj (some (Sum.inl 0)))
      (hj (some (Sum.inl 1)))
  · exact hj (some (Sum.inr k))

section Tangential

theorem joinedBallLetter_mem_periodic (S : ℝ) (j : Letters) {u : Ball}
    (hu : u ∈ joinedLinearBallPeriodic) : joinedBallLetter S j u ∈ joinedLinearBallPeriodic := by
  rcases j with k | k
  · exact affine_mem hu _ fun _ => rfl
  · refine affine_mem hu _ fun i => ?_
    rw [joinedBallRotation_apply]
    change ((0, S⁻¹ • joinedRotation k 0) : Cell) = 0
    rw [map_zero, smul_zero]
    rfl

theorem joinedBallWord_mem_periodic (S : ℝ) (b : List Letters) {u : Ball}
    (hu : u ∈ joinedLinearBallPeriodic) :
    ballFieldWord (joinedBallLetter S) b u ∈ joinedLinearBallPeriodic := by
  induction b with
  | nil => exact hu
  | cons j b ih => exact joinedBallLetter_mem_periodic S j ih

/-- The tangential words of the two representations correspond. -/
theorem joinedLinearOrder_word_transition (q : JoinedParams) {f : Ball} {F : Smooth}
    (hF : ∀ z ∈ joinedLinearOrderLocus q.overlap,
      (F : Outer → ℝ) z = (q.transition f : Outer → ℝ) z) (b : List Letters) :
    ∀ z ∈ joinedLinearOrderLocus q.overlap, (derivationWord (joinedSmoothLetter q.S) b F : Outer → ℝ) z =
      (q.transition (ballFieldWord (joinedBallLetter q.S) b f) : Outer → ℝ) z := by
  induction b with
  | nil => exact hF
  | cons j b ih =>
    intro z hz
    have h := joinedLinearOrder_letter_eq_zero (S := q.S) isOpen_Ioo
      (u := derivationWord (joinedSmoothLetter q.S) b F -
        q.transition (ballFieldWord (joinedBallLetter q.S) b f))
      (fun w hw => sub_eq_zero.2 (ih w hw)) (some j) z hz
    rw [map_sub] at h
    have h₁ := sub_eq_zero.1 h
    refine h₁.trans ?_
    exact congrFun (congrArg (Subtype.val : Smooth → Outer → ℝ) (q.letter_transition j _)) z

end Tangential

/-- The square integral of the frame words of a difference is at most twice the sum of those of
the two terms. -/
theorem ballFrameIntegral_sub_le {T : Type*} [Fintype T] {σ : Measure (ℝ × ℝ)} {w : Space → ℝ}
    (hw : Measurable w) (R : ℝ) (t : T → ℝ × ℝ) (n : ℕ) (h g : Ball) :
    ballFrameIntegral σ w R t n (h - g) ≤
      2 * (ballFrameIntegral σ w R t n h + ballFrameIntegral σ w R t n g) := by
  have h₁ (u u' : Ball) : ballJetIntegral σ w R 0 (u - u') ≤
      2 * (ballJetIntegral σ w R 0 u + ballJetIntegral σ w R 0 u') := by
    have h₂ := ballJetIntegral_sum_smul_le (σ := σ) (R := R) hw (Finset.univ : Finset (Fin 2))
      ![(1 : ℝ), -1] ![u, u'] 0
    have h₃ : ENNReal.ofReal (∑ i, ![(1 : ℝ), -1] i ^ 2) = 2 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [h₃] at h₂
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      neg_smul, ← sub_eq_add_neg] at h₂
    exact h₂
  unfold ballFrameIntegral ballWordSum
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [map_sub]
  exact h₁ _ _

end NLW
