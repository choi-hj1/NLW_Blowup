module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import NLW.Physical.PowerBound

/-! # Mild fixed points in the supremum norm -/

public section

namespace NLW

open scoped BoundedContinuousFunction NNReal

variable {X : Type*} [TopologicalSpace X]

/-- The pointwise natural power has Lipschitz bound `p * R ^ (p - 1)` on
the supremum-norm ball of radius `R`. -/
theorem norm_pow_sub_pow_le_of_norm_le (p : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {u v : X →ᵇ ℝ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖u ^ p - v ^ p‖ ≤ (p : ℝ) * R ^ (p - 1) * ‖u - v‖ := by
  have hL := mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (pow_nonneg hR (p - 1))
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hL (norm_nonneg _))).2
  intro x
  have hux : |u x| ≤ R :=
    (Real.norm_eq_abs (u x) ▸ u.norm_coe_le_norm x).trans hu
  have hvx : |v x| ≤ R :=
    (Real.norm_eq_abs (v x) ▸ v.norm_coe_le_norm x).trans hv
  have hdiff := (u - v).norm_coe_le_norm x
  simp only [sub_apply, pow_apply, Real.norm_eq_abs] at hdiff ⊢
  exact (abs_pow_sub_pow_le_of_abs_le p hR hux hvx).trans
    (mul_le_mul_of_nonneg_left hdiff hL)

/-- The numerical ball and Lipschitz bounds give a unique mild fixed point in
the closed supremum-norm ball, by Banach's contraction theorem. -/
theorem existsUnique_mild_fixedPoint (p : ℕ)
    (D : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (g : X →ᵇ ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hball : ‖g‖ + ‖D‖ * R ^ p ≤ R)
    (hcontract : ‖D‖ * (p : ℝ) * R ^ (p - 1) < 1) :
    ∃! u : X →ᵇ ℝ, ‖u‖ ≤ R ∧ u = g - D (u ^ p) := by
  let B := Metric.closedBall (0 : X →ᵇ ℝ) R
  have hmem {u : X →ᵇ ℝ} : u ∈ B ↔ ‖u‖ ≤ R := by
    simp only [B, Metric.mem_closedBall, dist_zero_right]
  let _ : CompleteSpace B := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let _ : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self hR⟩⟩
  have hpow {u : X →ᵇ ℝ} (hu : ‖u‖ ≤ R) : ‖u ^ p‖ ≤ R ^ p := by
    apply (BoundedContinuousFunction.norm_le (pow_nonneg hR p)).2
    intro x
    rw [pow_apply, Real.norm_eq_abs, abs_pow]
    have hx : |u x| ≤ ‖u‖ := Real.norm_eq_abs (u x) ▸ u.norm_coe_le_norm x
    exact pow_le_pow_left₀ (abs_nonneg _) (hx.trans hu) _
  let F : B → B := fun u =>
    ⟨g - D ((u : X →ᵇ ℝ) ^ p), hmem.2 <|
      calc
        ‖g - D ((u : X →ᵇ ℝ) ^ p)‖ ≤ ‖g‖ + ‖D ((u : X →ᵇ ℝ) ^ p)‖ :=
          norm_sub_le _ _
        _ ≤ ‖g‖ + ‖D‖ * R ^ p :=
          add_le_add_right (D.le_opNorm_of_le (hpow (hmem.1 u.property))) _
        _ ≤ R := hball⟩
  let K : ℝ≥0 := ⟨‖D‖ * (p : ℝ) * R ^ (p - 1),
    mul_nonneg (mul_nonneg D.opNorm_nonneg (Nat.cast_nonneg _)) (pow_nonneg hR _)⟩
  have hF : ContractingWith K F := by
    refine ⟨hcontract, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    have hu := hmem.1 u.property
    have hv := hmem.1 v.property
    change dist (g - D (u.val ^ p)) (g - D (v.val ^ p)) ≤
      (‖D‖ * (p : ℝ) * R ^ (p - 1)) * dist u.val v.val
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev, ← map_sub]
    calc
      ‖D (u.val ^ p - v.val ^ p)‖ ≤ ‖D‖ * ((p : ℝ) * R ^ (p - 1) * ‖u.val - v.val‖) :=
        D.le_opNorm_of_le (norm_pow_sub_pow_le_of_norm_le p hR hu hv)
      _ = _ := by rw [← mul_assoc, ← mul_assoc ‖D‖]
  let u : B := hF.fixedPoint F
  have hu : F u = u := hF.fixedPoint_isFixedPt
  refine ⟨(u : X →ᵇ ℝ), ⟨hmem.1 u.property, (congrArg Subtype.val hu).symm⟩, ?_⟩
  rintro v ⟨hv, heq⟩
  let w : B := ⟨v, hmem.2 hv⟩
  have hw : F w = w := Subtype.ext heq.symm
  exact congrArg Subtype.val (hF.fixedPoint_unique' hw hu)

/-- A quadratic bound on the family of operators and a uniform bound on the
data give a unique mild fixed point in the ball of radius `M + 1` for every
sufficiently small positive parameter. -/
theorem existsUnique_mild_fixedPoint_of_small_parameter (p : ℕ)
    (D : ℝ → ((X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ))) (g : ℝ → (X →ᵇ ℝ))
    {M b₀ : ℝ} (hb₀ : 0 < b₀)
    (hD : ∀ b, 0 < b → b < b₀ → ‖D b‖ ≤ b ^ 2)
    (hg : ∀ b, 0 < b → b < b₀ → ‖g b‖ ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b, 0 < b → b < δ →
      ∃! u : X →ᵇ ℝ, ‖u‖ ≤ M + 1 ∧ u = g b - D b (u ^ p) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (hg (b₀ / 2) (half_pos hb₀) (half_lt_self hb₀))
  let R := M + 1
  have hR : 0 ≤ R := add_nonneg hM zero_le_one
  have hpower : 0 ≤ R ^ p := pow_nonneg hR _
  have hderiv : 0 ≤ (p : ℝ) * R ^ (p - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR _)
  obtain ⟨ε, hε, hsmall⟩ :=
    exists_pos_mul_lt (a := (1 : ℝ)) zero_lt_one (R ^ p + (p : ℝ) * R ^ (p - 1))
  refine ⟨min b₀ (min 1 ε), lt_min hb₀ (lt_min zero_lt_one hε), fun b hb hδ => ?_⟩
  obtain ⟨hbb₀, hrest⟩ := lt_min_iff.mp hδ
  obtain ⟨hb₁, hbε⟩ := lt_min_iff.mp hrest
  have hop : ‖D b‖ ≤ ε := calc
    ‖D b‖ ≤ b ^ 2 := hD b hb hbb₀
    _ ≤ b := by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hb₁.le hb.le
    _ ≤ ε := hbε.le
  have hbound {c : ℝ} (hc : c ≤ R ^ p + (p : ℝ) * R ^ (p - 1)) :
      ‖D b‖ * c < 1 := by
    calc
      ‖D b‖ * c ≤ ‖D b‖ * (R ^ p + (p : ℝ) * R ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left hc (D b).opNorm_nonneg
      _ ≤ ε * (R ^ p + (p : ℝ) * R ^ (p - 1)) :=
        mul_le_mul_of_nonneg_right hop (add_nonneg hpower hderiv)
      _ < 1 := by rwa [mul_comm]
  apply existsUnique_mild_fixedPoint p (D b) (g b) hR
  · exact add_le_add (hg b hb hbb₀) (hbound (le_add_of_nonneg_right hderiv)).le
  · rw [mul_assoc]
    exact hbound (le_add_of_nonneg_left hpower)

end NLW
