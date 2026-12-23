module

public import NLW.Scalar.RiccatiProductBounds
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates for the Riccati gap

The squared norm has twice the decay of the branch by the logarithmic Leibniz
formula. The identity for the reciprocal isolates its highest derivative with
the same positive gap at every order.
-/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

variable {ι : Type*} {s : Set ℝ}

private theorem three_quarters_le_gap {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (3 / 4 : ℝ) ≤ 1 - ‖z‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg z) hz 2
  norm_num at h
  linarith only [h]

private theorem contDiffOn_gap_norm_sq {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun k => ‖f k‖ ^ 2) s := by
  exact hf.norm_sq ℝ

/-- The reciprocal of the gap is smooth wherever the branch is smooth and bounded by one half. -/
theorem contDiffOn_riccati_gap_inv {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f s)
    (hsmall : ∀ k ∈ s, ‖f k‖ ≤ 1 / 2) :
    ContDiffOn ℝ ∞ (fun k => (1 - ‖f k‖ ^ 2)⁻¹) s := by
  exact (contDiffOn_const.sub (contDiffOn_gap_norm_sq hf)).inv fun k hk =>
    (lt_of_lt_of_le (by norm_num) (three_quarters_le_gap (hsmall k hk))).ne'

/-- Subtracting one from the reciprocal preserves smoothness. -/
theorem contDiffOn_riccati_gap_inv_sub_one {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f s)
    (hsmall : ∀ k ∈ s, ‖f k‖ ≤ 1 / 2) :
    ContDiffOn ℝ ∞ (fun k => (1 - ‖f k‖ ^ 2)⁻¹ - 1) s :=
  (contDiffOn_riccati_gap_inv hf hsmall).sub contDiffOn_const

private theorem iteratedLogDeriv_succ_of_eqOn_const_add (hs : IsOpen s) {f u : ℝ → ℝ}
    {c : ℝ} (hu : ContDiffOn ℝ ∞ u s) (he : EqOn f (fun k => c + u k) s)
    (n : ℕ) {k : ℝ} (hk : k ∈ s) :
    iteratedLogDeriv (n + 1) f k = iteratedLogDeriv (n + 1) u k := by
  induction n generalizing k with
  | zero =>
    have hd := (hu k hk).contDiffAt (hs.mem_nhds hk)
    have hd' := (hasDerivAt_const k c).add (hd.differentiableAt (by simp)).hasDerivAt
    have hnear : ∀ᶠ q in 𝓝 k, q ∈ s := hs.mem_nhds hk
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, iteratedLogDeriv_zero,
      (hd'.congr_of_eventuallyEq (hnear.mono fun q hq => he hq)).deriv, zero_add,
      iteratedLogDeriv_zero]
  | succ n ih =>
    have hsnear : ∀ᶠ q in 𝓝 k, q ∈ s := hs.mem_nhds hk
    have hnear : iteratedLogDeriv (n + 1) f =ᶠ[𝓝 k] iteratedLogDeriv (n + 1) u :=
      hsnear.mono fun _ hq => ih hq
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, hnear.deriv_eq]

private theorem reciprocal_le_four_thirds {a : ℝ} (ha : (3 / 4 : ℝ) ≤ 1 - a) :
    ‖(1 - a)⁻¹‖ ≤ 4 / 3 := by
  have hp : 0 < 1 - a := lt_of_lt_of_le (by norm_num) ha
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  calc
    (1 - a)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := (inv_le_inv₀ hp (by norm_num)).2 ha
    _ = 4 / 3 := by norm_num

private theorem reciprocal_weight_le_one (n : ℕ) {k : ℝ} (hk : 1 < k) :
    (if n = 0 then 1 else 1 / k ^ 4) ≤ (1 : ℝ) := by
  split
  · exact le_rfl
  · exact (div_le_iff₀ (by positivity)).2 (by rw [one_mul]; exact one_le_pow₀ hk.le)

private theorem exists_gap_inv_jet_bound {a : ι → ℝ → ℝ}
    (hs : IsOpen s) (hs₁ : s ⊆ Ioi 1) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) s)
    (hgap : ∀ i k, k ∈ s → (3 / 4 : ℝ) ≤ 1 - a i k)
    (hA : ∀ n, ∃ A ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (a i) k‖ ≤ A * (1 / k ^ 4)) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => (1 - a i q)⁻¹) k‖ ≤
        C * (if n = 0 then 1 else 1 / k ^ 4) := by
  let r (i : ι) (k : ℝ) := (1 - a i k)⁻¹
  have hr (i : ι) : ContDiffOn ℝ ∞ (r i) s :=
    (contDiffOn_const.sub (ha i)).inv fun k hk =>
      (lt_of_lt_of_le (by norm_num) (hgap i k hk)).ne'
  have hfix (i : ι) : EqOn (r i) (fun q => 1 + a i q * r i q) s := by
    intro k hk
    have hne : 1 - a i k ≠ 0 := (lt_of_lt_of_le (by norm_num) (hgap i k hk)).ne'
    change (1 - a i k)⁻¹ = 1 + a i k * (1 - a i k)⁻¹
    field_simp [hne]
    ring
  choose A hA₀ hA₁ using hA
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨4 / 3, by norm_num, fun i k hk => ?_⟩
      rw [iteratedLogDeriv_zero, ite_eq_left (show (0 : ℕ) = 0 from rfl), mul_one]
      exact reciprocal_le_four_thirds (hgap i k hk)
    | succ n =>
      have hD (j : ℕ) : ∃ D ≥ (0 : ℝ), j < n + 1 → ∀ i k, k ∈ s →
          ‖iteratedLogDeriv j (r i) k‖ ≤ D := by
        by_cases hj : j < n + 1
        · obtain ⟨D, hD₀, hD₁⟩ := ih j hj
          refine ⟨D, hD₀, fun _ i k hk => (hD₁ i k hk).trans ?_⟩
          exact mul_le_of_le_one_right hD₀ (reciprocal_weight_le_one j (hs₁ hk))
        · exact ⟨0, le_rfl, fun hj' => (hj hj').elim⟩
      choose D hD₀ hD₁ using hD
      let B := ∑ p ∈ Finset.antidiagonal n,
        ((n + 1).choose (p.1 + 1) : ℝ) * A (p.1 + 1) * D p.2
      have hB : 0 ≤ B := Finset.sum_nonneg fun p _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA₀ _)) (hD₀ p.2)
      refine ⟨(4 / 3) * B, mul_nonneg (by norm_num) hB, fun i k hk => ?_⟩
      have hrec := iteratedLogDeriv_succ_of_eqOn_const_add hs
        ((ha i).mul (hr i)) (hfix i) n hk
      have hmul := iteratedLogDeriv_bilinear_apply (ContinuousLinearMap.mul ℝ ℝ)
        hs (ha i) (hr i) (n + 1) hk
      simp only [ContinuousLinearMap.mul_apply'] at hmul
      rw [hmul] at hrec
      rw [Finset.Nat.sum_antidiagonal_succ] at hrec
      simp only [Nat.choose_zero_right, Nat.cast_one, iteratedLogDeriv_zero, smul_eq_mul,
        one_mul] at hrec
      let S := ∑ p ∈ Finset.antidiagonal n, ((n + 1).choose (p.1 + 1) : ℝ) *
        (iteratedLogDeriv (p.1 + 1) (a i) k * iteratedLogDeriv p.2 (r i) k)
      have hprod : (1 - a i k) * iteratedLogDeriv (n + 1) (r i) k = S := by
        change iteratedLogDeriv (n + 1) (r i) k =
          a i k * iteratedLogDeriv (n + 1) (r i) k + S at hrec
        linarith only [hrec]
      have hS : ‖S‖ ≤ B * (1 / k ^ 4) := by
        dsimp only [S, B]
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        have hp₂ : p.2 < n + 1 := by
          have := Finset.mem_antidiagonal.mp hp
          omega
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul (hA₁ _ i k hk) (hD₁ _ hp₂ i k hk)
            (norm_nonneg _) ((norm_nonneg _).trans (hA₁ _ i k hk)))
          (Nat.cast_nonneg _)).trans_eq ?_
        ring
      have hpos : 0 < 1 - a i k := lt_of_lt_of_le (by norm_num) (hgap i k hk)
      have hscaled : (3 / 4) * ‖iteratedLogDeriv (n + 1) (r i) k‖ ≤ B * (1 / k ^ 4) := by
        calc
          _ ≤ (1 - a i k) * ‖iteratedLogDeriv (n + 1) (r i) k‖ :=
            mul_le_mul_of_nonneg_right (hgap i k hk) (norm_nonneg _)
          _ = ‖S‖ := by rw [← Real.norm_of_nonneg hpos.le, ← norm_mul, hprod]
          _ ≤ _ := hS
      change ‖iteratedLogDeriv (n + 1) (r i) k‖ ≤
        (4 / 3) * B * (if n + 1 = 0 then 1 else 1 / k ^ 4)
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      linarith only [hscaled]

private theorem exists_norm_iteratedLogDeriv_gap_norm_sq_le {g : ι → ℝ → ℂ}
    (hs : IsOpen s) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) s)
    (hdecay : ∀ n, ∃ C ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (g i) k‖ ≤ C / k ^ 2) (n : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => ‖g i q‖ ^ 2) k‖ ≤ A * (1 / k ^ 4) := by
  choose C hC₀ hC₁ using hdecay
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  refine ⟨‖B‖ * ∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : ℝ) * C p.1 * C p.2,
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg B) (Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC₀ _)) (hC₀ _)), fun i k hk => ?_⟩
  have h (j : ℕ) : ‖iteratedLogDeriv j (g i) k‖ ≤ C j * (1 / k ^ 2) := by
    simpa only [div_eq_mul_inv, one_mul] using hC₁ j i k hk
  have hb := norm_iteratedLogDeriv_bilinear_apply_le B hs (hg i) (hg i)
    (C := C) (D := C) (w := fun q => 1 / q ^ 2) (v := fun q => 1 / q ^ 2) h h n hk
  have hw : (1 / k ^ 2) * (1 / k ^ 2) = 1 / k ^ 4 := by
    rw [div_mul_div_comm]
    norm_num [← pow_add]
  rw [hw] at hb
  have he : (fun q => B (g i q) (g i q)) = fun q => ‖g i q‖ ^ 2 := by
    funext q
    exact (innerSL_apply_apply ℝ (g i q) (g i q)).trans (real_inner_self_eq_norm_sq _)
  rwa [he] at hb

/-- All reciprocal logarithmic derivatives are bounded uniformly in the family.
The positive orders have the stronger bound with weight one over the fourth power of k. -/
theorem exists_norm_iteratedLogDeriv_riccati_gap_inv_le {g : ι → ℝ → ℂ}
    (hs : IsOpen s) (hs₁ : s ⊆ Ioi 1) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) s)
    (hsmall : ∀ i k, k ∈ s → ‖g i k‖ ≤ 1 / 2)
    (hdecay : ∀ n, ∃ C ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (g i) k‖ ≤ C / k ^ 2) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => (1 - ‖g i q‖ ^ 2)⁻¹) k‖ ≤
        C * (if n = 0 then 1 else 1 / k ^ 4) :=
  exists_gap_inv_jet_bound hs hs₁ (fun i => contDiffOn_gap_norm_sq (hg i))
    (fun i k hk => three_quarters_le_gap (hsmall i k hk))
    (exists_norm_iteratedLogDeriv_gap_norm_sq_le hs hg hdecay) n

/-- At each logarithmic derivative order the reciprocal has a common constant
bound over the family and the whole domain. -/
theorem exists_norm_iteratedLogDeriv_riccati_gap_inv_le_const {g : ι → ℝ → ℂ}
    (hs : IsOpen s) (hs₁ : s ⊆ Ioi 1) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) s)
    (hsmall : ∀ i k, k ∈ s → ‖g i k‖ ≤ 1 / 2)
    (hdecay : ∀ n, ∃ C ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (g i) k‖ ≤ C / k ^ 2) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => (1 - ‖g i q‖ ^ 2)⁻¹) k‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ :=
    exists_norm_iteratedLogDeriv_riccati_gap_inv_le hs hs₁ hg hsmall hdecay n
  exact ⟨C, hC, fun i k hk =>
    (hb i k hk).trans (mul_le_of_le_one_right hC (reciprocal_weight_le_one n (hs₁ hk)))⟩

/-- The reciprocal gap minus one has logarithmic derivatives of size at most
a constant over the fourth power of k, uniformly over the family. -/
theorem exists_norm_iteratedLogDeriv_riccati_gap_inv_sub_one_le {g : ι → ℝ → ℂ}
    (hs : IsOpen s) (hs₁ : s ⊆ Ioi 1) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) s)
    (hsmall : ∀ i k, k ∈ s → ‖g i k‖ ≤ 1 / 2)
    (hdecay : ∀ n, ∃ C ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (g i) k‖ ≤ C / k ^ 2) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => (1 - ‖g i q‖ ^ 2)⁻¹ - 1) k‖ ≤ C / k ^ 4 := by
  cases n with
  | zero =>
    obtain ⟨C, hC, hb⟩ := exists_norm_iteratedLogDeriv_gap_norm_sq_le hs hg hdecay 0
    refine ⟨(4 / 3) * C, mul_nonneg (by norm_num) hC, fun i k hk => ?_⟩
    rw [iteratedLogDeriv_zero]
    have hgap := three_quarters_le_gap (hsmall i k hk)
    have hne : 1 - ‖g i k‖ ^ 2 ≠ 0 := (lt_of_lt_of_le (by norm_num) hgap).ne'
    have he : (1 - ‖g i k‖ ^ 2)⁻¹ - 1 = (1 - ‖g i k‖ ^ 2)⁻¹ * ‖g i k‖ ^ 2 := by
      field_simp [hne]
      ring
    rw [he, norm_mul]
    exact (mul_le_mul (reciprocal_le_four_thirds hgap) (hb i k hk)
      (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  | succ n =>
    obtain ⟨C, hC, hb⟩ :=
      exists_norm_iteratedLogDeriv_riccati_gap_inv_le hs hs₁ hg hsmall hdecay (n + 1)
    refine ⟨C, hC, fun i k hk => ?_⟩
    have he := iteratedLogDeriv_succ_of_eqOn_const_add hs
      (contDiffOn_riccati_gap_inv_sub_one (hg i) (hsmall i)) (c := 1)
      (f := fun q => (1 - ‖g i q‖ ^ 2)⁻¹) (fun q _ => by ring) n hk
    rw [← he]
    simpa only [ite_eq_right (Nat.succ_ne_zero n), div_eq_mul_inv, one_mul] using hb i k hk

end NLW
