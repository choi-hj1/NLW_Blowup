module

public import NLW.Acoustic.SeedLinearizedLineFactor
public import NLW.Acoustic.JoinedLinearShiftedRead
public import NLW.Acoustic.SeedLinearizedContinuity
import NLW.Acoustic.SeedLinearizedCartesian
import NLW.Acoustic.SeedLinearizedLineCauchy
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The denominators of a convergent sequence of seeds

Section 6.1 and Section 6.5. Let a sequence of smooth joined fields be a Cauchy sequence in the norm
of order at least twelve and converge pointwise to a trial field. If the denominators `W` and `w` of
the seed of the limit are positive on a compact set, then those of the seeds of the sequence are
bounded below there by a positive number, from some index on, and they converge uniformly.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- A sequence of functions is a uniform Cauchy sequence on a set. -/
@[expose] def SeedLinearizedCauchyOn (S : Set Cell) (f : ℕ → Ball) : Prop :=
  ∀ η > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ y ∈ S, |(f n : Cell → ℝ) y - (f m : Cell → ℝ) y| ≤ η

/-- A uniform Cauchy sequence of continuous functions on a compact set with a positive limit is bounded above and
below by positive numbers, from some index on. -/
theorem SeedLinearizedCauchyOn.exists_bounds {S : Set Cell} (hS : IsCompact S) {f : ℕ → Ball}
    (hf : SeedLinearizedCauchyOn S f) {v : Cell → ℝ} (hv : ∀ y ∈ S, Tendsto (fun n => (f n : Cell → ℝ) y) atTop (𝓝 (v y)))
    (hpos : ∀ y ∈ S, 0 < v y) : ∃ d : ℝ, 0 < d ∧ ∃ (D : ℝ) (N : ℕ), ∀ n ≥ N, ∀ y ∈ S,
      d ≤ (f n : Cell → ℝ) y ∧ (f n : Cell → ℝ) y ≤ D := by
  have hu : TendstoUniformlyOn (fun n => (f n : Cell → ℝ)) v atTop S := by
    refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
    obtain ⟨N, hN⟩ := hf (η / 2) (half_pos hη)
    refine (eventually_ge_atTop N).mono fun n hn y hy => ?_
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ?_ (half_lt_self hη)
    refine le_of_tendsto (((hv y hy).sub_const _).abs) ((eventually_ge_atTop N).mono fun m hm => ?_)
    exact hN m hm n hn y hy
  have hvc : ContinuousOn v S := hu.continuousOn
    (Eventually.of_forall fun n => (joinedSmoothAlgebra_contDiff (f n)).continuous.continuousOn).frequently
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 0, 0, fun n _ y hy => absurd hy (Set.notMem_empty y)⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hS.exists_isMinOn hne hvc
  obtain ⟨y₁, hy₁, hmax⟩ := hS.exists_isMaxOn hne hvc
  have h₀ := hpos y₀ hy₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu (v y₀ / 2) (half_pos h₀))
  refine ⟨v y₀ / 2, half_pos h₀, v y₁ + v y₀ / 2, N, fun n hn y hy => ?_⟩
  have h₁ := hN n hn y hy
  rw [Real.dist_eq, abs_lt] at h₁
  have h₂ : v y₀ ≤ v y := hmin hy
  have h₃ : v y ≤ v y₁ := hmax hy
  constructor <;> linarith only [h₁.1, h₁.2, h₂, h₃]

section Fields

variable (q : JoinedParams)

/-- The fields of the ball on a compact set are bounded by the derivatives of first order. -/
private theorem exists_ballField_le {S : Set Cell} (hS : IsCompact S) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k : Option (Fin 3)) (u : Ball), ∀ y ∈ S, |(q.ballField k u : Cell → ℝ) y| ≤
      C * smallJet (joinedLinearPoint y) cartesianLetter 1 u := by
  let V : Option (Fin 3) → Cell → Cell := fun k y =>
    k.elim (q.ε⁻¹ • q.Ω, 0) fun i => (0, interiorHyperbolicFrameMap y.2 (stdBasis i))
  have hV (k : Option (Fin 3)) : Continuous (V k) := by
    rcases k with _ | i
    · exact continuous_const
    · exact continuous_const.prodMk (((contDiff_interiorHyperbolicFrameMap (n := 0)).continuous.comp
        continuous_snd).clm_apply continuous_const)
  have h (k : Option (Fin 3)) := hS.bddAbove_image (hV k).norm.continuousOn
  choose B hB using h
  refine ⟨∑ k, |B k|, sum_nonneg fun k _ => abs_nonneg _, fun k u y hy => ?_⟩
  have h₁ : (q.ballField k u : Cell → ℝ) y = fderiv ℝ (u : Cell → ℝ) y (V k y) := by
    rw [coe_ballField]
    rcases k with _ | i <;> rfl
  have h₂ : ‖V k y‖ ≤ ∑ k, |B k| := ((hB k (mem_image_of_mem _ hy)).trans (le_abs_self _)).trans
    (single_le_sum (fun k _ => abs_nonneg (B k)) (Finset.mem_univ k))
  have h₃ : ‖fderiv ℝ (u : Cell → ℝ) y‖ ≤ smallJet (joinedLinearPoint y) cartesianLetter 1 u := by
    rw [← norm_iteratedFDeriv_one]
    exact seedLinearized_norm_iteratedFDeriv_le 1 u y
  rw [h₁, mul_comm, ← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₃ h₂ (norm_nonneg _)
    ((norm_nonneg _).trans h₃))

/-- The denominators of a sequence of graphs whose first derivatives form a uniform Cauchy sequence. -/
private theorem cauchyOn_denominators {S : Set Cell} (hS : IsCompact S) {G : ℕ → Ball}
    (hG : ∀ η > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ y ∈ S,
      smallJet (joinedLinearPoint y) cartesianLetter 1 (G n - G m) ≤ η) :
    SeedLinearizedCauchyOn S (fun n => seedLinearizedSpacelike q (G n)) ∧
      SeedLinearizedCauchyOn S fun n => seedLinearizedSlope q (G n) := by
  obtain ⟨C, hC, hfield⟩ := exists_ballField_le q hS
  have hdiff (k : Option (Fin 3)) {η : ℝ} {n m : ℕ} {y : Cell} (hy : y ∈ S)
      (h : smallJet (joinedLinearPoint y) cartesianLetter 1 (G n - G m) ≤ η) :
      |(q.ballField k (G n) : Cell → ℝ) y - (q.ballField k (G m) : Cell → ℝ) y| ≤ C * η := by
    have h₁ := hfield k (G n - G m) y hy
    rw [map_sub] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left h hC)
  constructor
  · -- the squares
    obtain ⟨N₀, hN₀⟩ := hG 1 one_pos
    have hb : ∃ D : ℝ, 0 ≤ D ∧ ∀ n ≥ N₀, ∀ (i : Fin 3), ∀ y ∈ S, |(q.ballField (some i) (G n) : Cell → ℝ) y| ≤ D := by
      have h (i : Fin 3) := hS.bddAbove_image
        (joinedSmoothAlgebra_contDiff (q.ballField (some i) (G N₀))).continuous.abs.continuousOn
      choose B hB using h
      refine ⟨∑ i, |B i| + C, add_nonneg (sum_nonneg fun i _ => abs_nonneg _) hC, fun n hn i y hy => ?_⟩
      have h₁ := hdiff (some i) hy (hN₀ n hn N₀ le_rfl y hy)
      have h₂ : |(q.ballField (some i) (G N₀) : Cell → ℝ) y| ≤ ∑ i, |B i| :=
        ((hB i (mem_image_of_mem _ hy)).trans (le_abs_self _)).trans
          (single_le_sum (fun i _ => abs_nonneg (B i)) (Finset.mem_univ i))
      have h₃ := abs_sub_abs_le_abs_sub ((q.ballField (some i) (G n) : Cell → ℝ) y)
        ((q.ballField (some i) (G N₀) : Cell → ℝ) y)
      linarith only [h₁, h₂, h₃]
    obtain ⟨D, hD, hb⟩ := hb
    intro η hη
    have hpos : 0 < 6 * (C * D) + 1 := by positivity
    obtain ⟨N, hN⟩ := hG (η / (6 * (C * D) + 1)) (div_pos hη hpos)
    refine ⟨max N N₀, fun n hn m hm y hy => ?_⟩
    have hterm (i : Fin 3) : |(q.ballField (some i) (G n) : Cell → ℝ) y * (q.ballField (some i) (G n) : Cell → ℝ) y -
        (q.ballField (some i) (G m) : Cell → ℝ) y * (q.ballField (some i) (G m) : Cell → ℝ) y| ≤
          C * (η / (6 * (C * D) + 1)) * (2 * D) := by
      have h₁ := hdiff (some i) hy (hN n (le_of_max_le_left hn) m (le_of_max_le_left hm) y hy)
      have h₂ := hb n (le_of_max_le_right hn) i y hy
      have h₃ := hb m (le_of_max_le_right hm) i y hy
      rw [show (q.ballField (some i) (G n) : Cell → ℝ) y * (q.ballField (some i) (G n) : Cell → ℝ) y -
        (q.ballField (some i) (G m) : Cell → ℝ) y * (q.ballField (some i) (G m) : Cell → ℝ) y =
          ((q.ballField (some i) (G n) : Cell → ℝ) y - (q.ballField (some i) (G m) : Cell → ℝ) y) *
            ((q.ballField (some i) (G n) : Cell → ℝ) y + (q.ballField (some i) (G m) : Cell → ℝ) y) by ring, abs_mul]
      refine mul_le_mul h₁ ((abs_add_le _ _).trans ?_) (abs_nonneg _) ((abs_nonneg _).trans h₁)
      linarith only [h₂, h₃]
    let ev : Ball →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ : Cell => ℝ) y).comp (joinedSmoothAlgebra Cell).val
    have hval (n : ℕ) : (seedLinearizedSpacelike q (G n) : Cell → ℝ) y = 1 + -1 * ∑ i : Fin 3,
        (q.ballField (some i) (G n) : Cell → ℝ) y * (q.ballField (some i) (G n) : Cell → ℝ) y := by
      change ev (1 + (-1 : ℝ) • ∑ i : Fin 3, q.ballField (some i) (G n) * q.ballField (some i) (G n)) = _
      rw [map_add, map_one, map_smul, map_sum, smul_eq_mul]
      exact congrArg (fun x => 1 + -1 * x) (sum_congr rfl fun i _ => map_mul ev _ _)
    rw [hval, hval, show ∀ a b : ℝ, 1 + -1 * a - (1 + -1 * b) = -(a - b) from fun a b => by ring, abs_neg,
      ← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hterm i).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((3 : ℕ) : ℝ) * (C * (η / (6 * (C * D) + 1)) * (2 * D)) = η * (6 * (C * D)) / (6 * (C * D) + 1) by
      push_cast; ring, div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
  · intro η hη
    obtain ⟨N, hN⟩ := hG (η / (C + 1)) (div_pos hη (by positivity))
    refine ⟨N, fun n hn m hm y hy => ?_⟩
    have h₁ := hdiff none hy (hN n hn m hm y hy)
    change |1 + (q.ballField none (G n) : Cell → ℝ) y - (1 + (q.ballField none (G m) : Cell → ℝ) y)| ≤ η
    rw [add_sub_add_left_eq_sub]
    refine h₁.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le

end Fields

/-- The graphs `B + c v_n` of the functions `v_n` of a sequence of smooth joined fields. Let the sequence be a Cauchy
sequence in the Hilbert norm of order `m ≥ 12` and let the functions converge pointwise near every point of a compact
set `S`, where `x ≥ x_L + 1`, to a function `f` of class `C²`. If the denominators of `B + c f` are positive on `S`, then,
from some index on, those of `B + c v_n` are in an interval `[d, D]`, `d > 0`, and they form uniform Cauchy
sequences on `S`. -/
theorem exists_seedLinearized_denominators {q : JoinedParams} {i₀ : Option UnitSphere} {m : ℕ} (hm : 12 ≤ m)
    {z : ℕ → q.fieldSpace} (hz : CauchySeq fun n => q.fieldJet m i₀ (z n)) {S : Set Cell} (hS : IsCompact S)
    (hS' : ∀ y ∈ S, q.left + 1 < q.ballOuter y.2) (B : Ball) (c : ℝ) {f : Cell → ℝ} (hf : ContDiff ℝ 2 f)
    (hlim : ∀ y ∈ S, ∀ᶠ y' in 𝓝 y,
      Tendsto (fun n => (q.readBall (z n : Ball × Smooth) : Cell → ℝ) y') atTop (𝓝 (f y')))
    (hpos : ∀ y ∈ S, 0 < seedSpacelike (seedTrialOpBallFirst q.ε q.Ω stdBasis (fun y => (B : Cell → ℝ) y + c * f y) y) ∧
      0 < seedSlope (seedTrialOpBallFirst q.ε q.Ω stdBasis (fun y => (B : Cell → ℝ) y + c * f y) y)) :
    let G : ℕ → Ball := fun n => B + c • q.readBall (z n : Ball × Smooth)
    SeedLinearizedCauchyOn S (fun n => seedLinearizedSpacelike q (G n)) ∧
      SeedLinearizedCauchyOn S (fun n => seedLinearizedSlope q (G n)) ∧ ∃ d : ℝ, 0 < d ∧ ∃ (D : ℝ) (N : ℕ), d ≤ D ∧
        ∀ n ≥ N, ∀ y ∈ S, (d ≤ (seedLinearizedSpacelike q (G n) : Cell → ℝ) y ∧
          (seedLinearizedSpacelike q (G n) : Cell → ℝ) y ≤ D) ∧
            d ≤ (seedLinearizedSlope q (G n) : Cell → ℝ) y ∧ (seedLinearizedSlope q (G n) : Cell → ℝ) y ≤ D := by
  intro G
  obtain ⟨C, hC, hread⟩ := exists_seedLinearized_readBall_le q i₀ 1 hS fun y hy => (hS' y hy).le
  have hlow (u : q.fieldSpace) : ‖q.fieldJet (1 + 10) i₀ u‖ ≤
      ‖q.lowerFieldSlots (show 1 + 10 ≤ m by omega) i₀‖ * ‖q.fieldJet m i₀ u‖ := by
    rw [show q.fieldJet (1 + 10) i₀ u = q.lowerFieldSlots (show 1 + 10 ≤ m by omega) i₀ (q.fieldJet m i₀ u) from
      (q.lowerFieldSlots_jet _ i₀ u).symm]
    exact (q.lowerFieldSlots _ i₀).le_opNorm _
  set C' := ‖q.lowerFieldSlots (show 1 + 10 ≤ m by omega) i₀‖
  have hC' : 0 ≤ C' := norm_nonneg _
  have hG : ∀ η > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ y ∈ S,
      smallJet (joinedLinearPoint y) cartesianLetter 1 (G n - G m) ≤ η := fun η hη => by
    have hpos : 0 < |c| * (C * C') + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hz (η / (|c| * (C * C') + 1)) (div_pos hη hpos)
    refine ⟨N, fun n hn k hk y hy => ?_⟩
    have h₁ : G n - G k = c • q.readBall ((z n - z k : q.fieldSpace) : Ball × Smooth) := by
      have h₂ : q.readBall ((z n - z k : q.fieldSpace) : Ball × Smooth) =
        q.readBall (z n : Ball × Smooth) - q.readBall (z k : Ball × Smooth) := map_sub q.readBall _ _
      rw [h₂, smul_sub]
      exact add_sub_add_left_eq_sub _ _ _
    have h₃ := (hN n hn k hk).le
    rw [dist_eq_norm, ← map_sub] at h₃
    rw [h₁, smallJet_smul]
    refine (mul_le_mul_of_nonneg_left ((hread _ y hy).trans (mul_le_mul_of_nonneg_left ((hlow _).trans
      (mul_le_mul_of_nonneg_left h₃ hC')) hC)) (abs_nonneg c)).trans ?_
    rw [show |c| * (C * (C' * (η / (|c| * (C * C') + 1)))) = η * (|c| * (C * C')) / (|c| * (C * C') + 1) by ring,
      div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
  obtain ⟨hW, hw⟩ := cauchyOn_denominators q hS hG
  have hfirst (y : Cell) (hy : y ∈ S) : Tendsto (fun n => seedTrialOpBallFirst q.ε q.Ω stdBasis (G n : Cell → ℝ) y) atTop
      (𝓝 (seedTrialOpBallFirst q.ε q.Ω stdBasis (fun y => (B : Cell → ℝ) y + c * f y) y)) :=
    seedLinearized_tendsto_ballFirst q.ε c q.Ω stdBasis ((joinedSmoothAlgebra_contDiff B).of_le (by simp)) hf
      (fun n => (joinedSmoothAlgebra_contDiff _).of_le (by simp))
      (seedLinearized_tendsto_readBall hm hz (hS' y hy) (hlim y hy)).1
  have hcW : Continuous fun p : SeedFirstJet 3 => seedSpacelike p := by
    unfold seedSpacelike
    fun_prop
  have hcw : Continuous fun p : SeedFirstJet 3 => seedSlope p := by
    unfold seedSlope
    fun_prop
  obtain ⟨d₁, hd₁, D₁, N₁, h₁⟩ := hW.exists_bounds hS (fun y hy => by
    simp only [seedLinearizedSpacelike_apply]
    exact (hcW.tendsto _).comp (hfirst y hy)) fun y hy => (hpos y hy).1
  obtain ⟨d₂, hd₂, D₂, N₂, h₂⟩ := hw.exists_bounds hS (fun y hy => by
    simp only [seedLinearizedSlope_apply]
    exact (hcw.tendsto _).comp (hfirst y hy)) fun y hy => (hpos y hy).2
  refine ⟨hW, hw, min d₁ d₂, lt_min hd₁ hd₂, max (min d₁ d₂) (max D₁ D₂), max N₁ N₂, le_max_left _ _,
    fun n hn y hy => ?_⟩
  obtain ⟨a₁, b₁⟩ := h₁ n (le_of_max_le_left hn) y hy
  obtain ⟨a₂, b₂⟩ := h₂ n (le_of_max_le_right hn) y hy
  exact ⟨⟨(min_le_left _ _).trans a₁, b₁.trans ((le_max_left _ _).trans (le_max_right _ _))⟩,
    (min_le_right _ _).trans a₂, b₂.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end NLW
