module

public import NLW.Scalar.RiccatiSlab
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Logarithmic derivatives of continuous linear and bilinear evaluations

The Leibniz formula for the vector field `k ∂ₖ` gives product-weight bounds for
varying operator families and for fixed continuous bilinear maps.
-/

public section

open Filter Finset
open scoped BigOperators ContDiff Topology

namespace NLW

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {s : Set ℝ} {L : ℝ → E →L[ℝ] F} {g : ℝ → E} {k : ℝ}

private theorem differentiableAt_productJet {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) (hk : k ∈ s) :
    DifferentiableAt ℝ (iteratedLogDeriv n f) k :=
  ((contDiffOn_iteratedLogDeriv hs hf n k hk).contDiffAt
    (hs.mem_nhds hk)).differentiableAt (by simp)

private theorem sum_choose_smul_succ (n : ℕ) (H : ℕ → ℕ → F) :
    (∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) • H (p.1 + 1) p.2) +
      (∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) • H p.1 (p.2 + 1)) =
      ∑ p ∈ antidiagonal (n + 1), ((n + 1).choose p.1 : ℝ) • H p.1 p.2 := by
  cases n with
  | zero =>
    rw [Finset.Nat.sum_antidiagonal_succ (n := 0)]
    simp only [Finset.Nat.antidiagonal_zero, sum_singleton, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_smul, add_comm]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ' (n := n)
        (f := fun p => ((n + 1).choose p.1 : ℝ) • H (p.1 + 1) p.2),
      Finset.Nat.sum_antidiagonal_succ (n := n)
        (f := fun p => ((n + 1).choose p.1 : ℝ) • H p.1 (p.2 + 1)),
      Finset.Nat.sum_antidiagonal_succ (n := n + 1)
        (f := fun p => ((n + 1 + 1).choose p.1 : ℝ) • H p.1 p.2),
      Finset.Nat.sum_antidiagonal_succ' (n := n)]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_smul,
      Nat.choose_succ_succ' (n + 1), Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ac_rfl

/-- The logarithmic Leibniz formula for evaluating a varying continuous linear map. -/
theorem iteratedLogDeriv_clm_apply (hs : IsOpen s) (hL : ContDiffOn ℝ ∞ L s)
    (hg : ContDiffOn ℝ ∞ g s) (n : ℕ) (hk : k ∈ s) :
    iteratedLogDeriv n (fun q => L q (g q)) k =
      ∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) •
        iteratedLogDeriv p.1 L k (iteratedLogDeriv p.2 g k) := by
  induction n generalizing k with
  | zero =>
    simp only [iteratedLogDeriv_zero, Finset.Nat.antidiagonal_zero, sum_singleton,
      Nat.choose_zero_right, Nat.cast_one, one_smul]
  | succ n ih =>
    have hnear : ∀ᶠ q in 𝓝 k, q ∈ s := hs.mem_nhds hk
    have he : iteratedLogDeriv n (fun q => L q (g q)) =ᶠ[𝓝 k]
        fun q => ∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) •
          iteratedLogDeriv p.1 L q (iteratedLogDeriv p.2 g q) :=
      hnear.mono fun _ hq => ih hq
    have hd (p : ℕ × ℕ) :=
      ((differentiableAt_productJet hs hL p.1 hk).hasDerivAt.clm_apply
        (differentiableAt_productJet hs hg p.2 hk).hasDerivAt).const_smul
          (n.choose p.1 : ℝ)
    rw [iteratedLogDeriv_succ, ((HasDerivAt.fun_sum fun p (_ : p ∈ antidiagonal n) =>
      hd p).congr_of_eventuallyEq he).deriv, Finset.smul_sum]
    rw [← sum_choose_smul_succ n (fun i j => iteratedLogDeriv i L k (iteratedLogDeriv j g k)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_comm k (n.choose p.1 : ℝ), smul_add, smul_add, iteratedLogDeriv_succ,
      iteratedLogDeriv_succ, smul_apply, map_smul]

/-- Pointwise derivative bounds for a varying operator and its input multiply, with
the order-dependent constant given by the binomial convolution of the input constants. -/
theorem norm_iteratedLogDeriv_clm_apply_le (hs : IsOpen s) (hL : ContDiffOn ℝ ∞ L s)
    (hg : ContDiffOn ℝ ∞ g s) {C D : ℕ → ℝ} {w v : ℝ → ℝ}
    (hC : ∀ j, ‖iteratedLogDeriv j L k‖ ≤ C j * w k)
    (hD : ∀ j, ‖iteratedLogDeriv j g k‖ ≤ D j * v k) (n : ℕ) (hk : k ∈ s) :
    ‖iteratedLogDeriv n (fun q => L q (g q)) k‖ ≤
      (∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * C p.1 * D p.2) * (w k * v k) := by
  rw [iteratedLogDeriv_clm_apply hs hL hg n hk, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (n.choose p.1 : ℝ) *
        (‖iteratedLogDeriv p.1 L k‖ * ‖iteratedLogDeriv p.2 g k‖) :=
      mul_le_mul_of_nonneg_left ((iteratedLogDeriv p.1 L k).le_opNorm _) (Nat.cast_nonneg _)
    _ ≤ (n.choose p.1 : ℝ) * ((C p.1 * w k) * (D p.2 * v k)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC _)))
        (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Uniform bounds for all logarithmic derivatives of the operator and input give
uniform bounds for their evaluation with the product weight. -/
theorem exists_norm_iteratedLogDeriv_clm_apply_le (hs : IsOpen s)
    (hL : ContDiffOn ℝ ∞ L s) (hg : ContDiffOn ℝ ∞ g s) {w v : ℝ → ℝ}
    (hC : ∀ j, ∃ C ≥ (0 : ℝ), ∀ q ∈ s, ‖iteratedLogDeriv j L q‖ ≤ C * w q)
    (hD : ∀ j, ∃ D ≥ (0 : ℝ), ∀ q ∈ s, ‖iteratedLogDeriv j g q‖ ≤ D * v q)
    (n : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ q ∈ s,
      ‖iteratedLogDeriv n (fun t => L t (g t)) q‖ ≤ A * (w q * v q) := by
  choose C hC₀ hC₁ using hC
  choose D hD₀ hD₁ using hD
  refine ⟨∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * C p.1 * D p.2, ?_, ?_⟩
  · exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC₀ _)) (hD₀ _)
  · intro q hq
    exact norm_iteratedLogDeriv_clm_apply_le hs hL hg
      (fun j => hC₁ j q hq) (fun j => hD₁ j q hq) n hq

private theorem iteratedLogDeriv_product_comp (A : E →L[ℝ] F)
    (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s) (n : ℕ) (hk : k ∈ s) :
    iteratedLogDeriv n (fun q => A (g q)) k = A (iteratedLogDeriv n g k) := by
  induction n generalizing k with
  | zero => simp only [iteratedLogDeriv_zero]
  | succ n ih =>
    have hnear : ∀ᶠ q in 𝓝 k, q ∈ s := hs.mem_nhds hk
    have he : iteratedLogDeriv n (fun q => A (g q)) =ᶠ[𝓝 k]
        fun q => A (iteratedLogDeriv n g q) :=
      hnear.mono fun _ hq => ih hq
    have hd := A.hasFDerivAt.comp_hasDerivAt k
      (differentiableAt_productJet hs hg n hk).hasDerivAt
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ,
      (hd.congr_of_eventuallyEq he).deriv, map_smul]

/-- The logarithmic Leibniz formula for a fixed continuous bilinear map and two varying inputs. -/
theorem iteratedLogDeriv_bilinear_apply (B : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → F} (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s)
    (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) (hk : k ∈ s) :
    iteratedLogDeriv n (fun q => B (g q) (f q)) k =
      ∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) •
        B (iteratedLogDeriv p.1 g k) (iteratedLogDeriv p.2 f k) := by
  rw [iteratedLogDeriv_clm_apply (L := fun q => B (g q))
    hs (hg.continuousLinearMap_comp B) hf n hk]
  simp only [iteratedLogDeriv_product_comp B hs hg _ hk]

/-- A fixed continuous bilinear map preserves the product of the input weights,
with the binomial convolution of the input constants scaled by its operator norm. -/
theorem norm_iteratedLogDeriv_bilinear_apply_le (B : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → F} (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s)
    (hf : ContDiffOn ℝ ∞ f s) {C D : ℕ → ℝ} {w v : ℝ → ℝ}
    (hC : ∀ j, ‖iteratedLogDeriv j g k‖ ≤ C j * w k)
    (hD : ∀ j, ‖iteratedLogDeriv j f k‖ ≤ D j * v k) (n : ℕ) (hk : k ∈ s) :
    ‖iteratedLogDeriv n (fun q => B (g q) (f q)) k‖ ≤
      (‖B‖ * ∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * C p.1 * D p.2) * (w k * v k) := by
  have hB (j : ℕ) :
      ‖iteratedLogDeriv j (fun q => B (g q)) k‖ ≤ (‖B‖ * C j) * w k := by
    rw [iteratedLogDeriv_product_comp B hs hg j hk, mul_assoc]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC j) (norm_nonneg B))
  refine (norm_iteratedLogDeriv_clm_apply_le hs (hg.continuousLinearMap_comp B)
    hf hB hD n hk).trans_eq ?_
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Uniform logarithmic derivative bounds for two inputs of a fixed continuous
bilinear map give uniform bounds for the output with the product weight. -/
theorem exists_norm_iteratedLogDeriv_bilinear_apply_le (B : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → F} (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s)
    (hf : ContDiffOn ℝ ∞ f s) {w v : ℝ → ℝ}
    (hC : ∀ j, ∃ C ≥ (0 : ℝ), ∀ q ∈ s, ‖iteratedLogDeriv j g q‖ ≤ C * w q)
    (hD : ∀ j, ∃ D ≥ (0 : ℝ), ∀ q ∈ s, ‖iteratedLogDeriv j f q‖ ≤ D * v q)
    (n : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ q ∈ s,
      ‖iteratedLogDeriv n (fun t => B (g t) (f t)) q‖ ≤ A * (w q * v q) := by
  refine exists_norm_iteratedLogDeriv_clm_apply_le
    (L := fun t => B (g t)) hs (hg.continuousLinearMap_comp B) hf ?_ hD n
  intro j
  obtain ⟨C, hC₀, hC₁⟩ := hC j
  refine ⟨‖B‖ * C, mul_nonneg (norm_nonneg B) hC₀, fun q hq => ?_⟩
  rw [iteratedLogDeriv_product_comp B hs hg j hq, mul_assoc]
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC₁ q hq) (norm_nonneg B))

end NLW
