module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Summing localized pairings on the cube lattice

Summable decay in the difference of the cube indices gives an absolute double-series
bound in terms of the square sums of the two sequences of local norms.
-/

public section

namespace NLW

/-- The order-four decay kernel on cube indices with the supremum norm. -/
@[expose] noncomputable def cubeDecayKernel (m : Fin 3 → ℤ) : ℝ :=
  ((1 + ‖m‖) ^ (4 : ℕ))⁻¹

/-- The cube decay kernel is nonnegative. -/
theorem cube_decay_kernel_nonneg (m : Fin 3 → ℤ) : 0 ≤ cubeDecayKernel m := by
  unfold cubeDecayKernel
  positivity

/-- Order-four decay is summable on the three-dimensional cube lattice. -/
theorem summable_cube_decay_kernel : Summable cubeDecayKernel := by
  let w (z : ℤ) : ℝ := (1 + ‖z‖) ^ (-(4 / 3 : ℝ))
  have hw_nonneg (z : ℤ) : 0 ≤ w z := by
    dsimp [w]
    positivity
  have hw : Summable w := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (4 / 3)).2 (by norm_num)
    have hnat : Summable (fun n : ℕ ↦ w (n : ℤ)) := by
      refine h.congr (fun n ↦ ?_)
      dsimp [w]
      rw [Int.norm_natCast, Real.rpow_neg (by positivity), one_div,
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), add_comm (n : ℝ) 1]
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨hnat, by simpa only [w, norm_neg] using hnat⟩
  let e : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) :=
    { toFun := fun m ↦ (m 0, m 1, m 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := by
        intro m
        funext i
        fin_cases i <;> rfl
      right_inv := by intro p; rfl }
  have hprod : Summable (fun m : Fin 3 → ℤ ↦ w (m 0) * (w (m 1) * w (m 2))) :=
    e.summable_iff.mpr (hw.mul_of_nonneg (hw.mul_of_nonneg hw hw_nonneg hw_nonneg)
      hw_nonneg (fun p ↦ mul_nonneg (hw_nonneg p.1) (hw_nonneg p.2)))
  refine Summable.of_nonneg_of_le cube_decay_kernel_nonneg (fun m ↦ ?_) hprod
  have hcoord (i : Fin 3) : (1 + ‖m‖) ^ (-(4 / 3 : ℝ)) ≤ w (m i) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add le_rfl (norm_le_pi_norm m i)) (by norm_num)
  have hbase : 0 < 1 + ‖m‖ := by positivity
  have hsplit : cubeDecayKernel m =
      (1 + ‖m‖) ^ (-(4 / 3 : ℝ)) *
        ((1 + ‖m‖) ^ (-(4 / 3 : ℝ)) * (1 + ‖m‖) ^ (-(4 / 3 : ℝ))) := by
    rw [← Real.rpow_add hbase, ← Real.rpow_add hbase,
      show -(4 / 3 : ℝ) + (-(4 / 3 : ℝ) + -(4 / 3 : ℝ)) = -(4 : ℝ) by norm_num,
      Real.rpow_neg hbase.le]
    simp only [cubeDecayKernel, ← Real.rpow_natCast, Nat.cast_ofNat]
  rw [hsplit]
  exact mul_le_mul (hcoord 0)
    (mul_le_mul (hcoord 1) (hcoord 2) (by positivity) (hw_nonneg _))
    (mul_nonneg (by positivity) (by positivity)) (hw_nonneg _)

private theorem summable_abs_mul_and_tsum_le {ι : Type*} {a b : ι → ℝ}
    (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2) :
    Summable (fun i ↦ |a i| * |b i|) ∧
      (∑' i, |a i| * |b i|) ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hnonneg (i : ι) : 0 ≤ |a i| * |b i| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsum (s : Finset ι) :
      (∑ i ∈ s, |a i| * |b i|) ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
    calc
      _ ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
        simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt s (fun i ↦ |a i|) (fun i ↦ |b i|)
      _ ≤ _ := mul_le_mul
        (Real.sqrt_le_sqrt (ha.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)))
        (Real.sqrt_le_sqrt (hb.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs := summable_of_sum_le hnonneg hsum
  exact ⟨hs, hs.tsum_le_of_sum_le hsum⟩

/-- A nonnegative summable difference kernel bounds an absolute pairing of two
square-summable real sequences. The series is indexed by the product of the two index sets. -/
theorem summable_kernel_pairing_and_tsum_le {G : Type*} [AddGroup G]
    {k a b : G → ℝ} (hk₀ : ∀ g, 0 ≤ k g) (hk : Summable k)
    (ha : Summable fun m ↦ a m ^ 2) (hb : Summable fun n ↦ b n ^ 2) :
    Summable (fun p : G × G ↦ k (p.1 - p.2) * |a p.1| * |b p.2|) ∧
      (∑' p : G × G, k (p.1 - p.2) * |a p.1| * |b p.2|) ≤
        (∑' g, k g) * (Real.sqrt (∑' m, a m ^ 2) * Real.sqrt (∑' n, b n ^ 2)) := by
  let f (p : G × G) := k (p.1 - p.2) * |a p.1| * |b p.2|
  let e : G × G ≃ G × G :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun p ↦ (p.1 - p.2, p.2)
      left_inv := by intro p; simp only [add_sub_cancel_right]
      right_inv := by intro p; simp only [sub_add_cancel] }
  let g (p : G × G) := k p.1 * (|a (p.1 + p.2)| * |b p.2|)
  have he (p : G × G) : f (e p) = g p := by
    simp only [f, e, Equiv.coe_fn_mk, add_sub_cancel_right, g, mul_assoc]
  have hg₀ (p : G × G) : 0 ≤ g p :=
    mul_nonneg (hk₀ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hfiber (d : G) :
      Summable (fun n ↦ g (d, n)) ∧
      (∑' n, g (d, n)) ≤ k d * (Real.sqrt (∑' m, a m ^ 2) * Real.sqrt (∑' n, b n ^ 2)) := by
    have hshift : Summable (fun n ↦ a (d + n) ^ 2) := (Equiv.addLeft d).summable_iff.mpr ha
    obtain ⟨hs, hbound⟩ := summable_abs_mul_and_tsum_le hshift hb
    have hsum : (∑' n, a (d + n) ^ 2) = ∑' m, a m ^ 2 :=
      (Equiv.addLeft d).tsum_eq (fun m ↦ a m ^ 2)
    rw [hsum] at hbound
    refine ⟨hs.mul_left (k d), ?_⟩
    change (∑' n, k d * (|a (d + n)| * |b n|)) ≤ _
    rw [hs.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hbound (hk₀ d)
  have hmajor := hk.mul_right (Real.sqrt (∑' m, a m ^ 2) * Real.sqrt (∑' n, b n ^ 2))
  have houter : Summable (fun d ↦ ∑' n, g (d, n)) :=
    Summable.of_nonneg_of_le (fun d ↦ tsum_nonneg (fun n ↦ hg₀ (d, n)))
      (fun d ↦ (hfiber d).2) hmajor
  have hg : Summable g :=
    (summable_prod_of_nonneg hg₀).2 ⟨fun d ↦ (hfiber d).1, houter⟩
  have hf : Summable f := e.summable_iff.mp (hg.congr fun p ↦ (he p).symm)
  refine ⟨hf, ?_⟩
  change (∑' p, f p) ≤ _
  calc
    (∑' p, f p) = ∑' p, g p := by rw [← e.tsum_eq f]; exact tsum_congr he
    _ = ∑' d, ∑' n, g (d, n) := hg.tsum_prod
    _ ≤ ∑' d, k d * (Real.sqrt (∑' m, a m ^ 2) * Real.sqrt (∑' n, b n ^ 2)) :=
      houter.tsum_le_tsum (fun d ↦ (hfiber d).2) hmajor
    _ = _ := hk.tsum_mul_right _

/-- The absolute cube-pairing series is summable and bounded by the product of the
two square-sum norms times the mass of the order-four kernel. -/
theorem summable_cube_pairing_and_tsum_le {a b : (Fin 3 → ℤ) → ℝ}
    (ha : Summable fun m ↦ a m ^ 2) (hb : Summable fun n ↦ b n ^ 2) :
    Summable (fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      cubeDecayKernel (p.1 - p.2) * |a p.1| * |b p.2|) ∧
      (∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ), cubeDecayKernel (p.1 - p.2) * |a p.1| * |b p.2|) ≤
        (∑' d, cubeDecayKernel d) * (Real.sqrt (∑' m, a m ^ 2) * Real.sqrt (∑' n, b n ^ 2)) :=
  summable_kernel_pairing_and_tsum_le cube_decay_kernel_nonneg summable_cube_decay_kernel ha hb

private theorem summable_norm_and_tsum_bounds {ι : Type*} {F : ι → ℂ} {g : ι → ℝ} {C : ℝ}
    (hg : Summable g) (hFg : ∀ i, ‖F i‖ ≤ g i) (hgC : (∑' i, g i) ≤ C) :
    Summable (fun i ↦ ‖F i‖) ∧ (∑' i, ‖F i‖) ≤ C ∧ ‖∑' i, F i‖ ≤ C := by
  have hF := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg (F i)) hFg hg
  have hbound := (hF.tsum_le_tsum hFg hg).trans hgC
  exact ⟨hF, hbound, (norm_tsum_le_tsum_norm hF).trans hbound⟩

/-- A complex array dominated by the localized cube bounds is absolutely summable.
Both the sum of its norms and the norm of its sum obey the cube-pairing estimate. -/
theorem summable_norm_cube_array_and_tsum_le {a b : (Fin 3 → ℤ) → ℝ}
    (ha : Summable fun m ↦ a m ^ 2) (hb : Summable fun n ↦ b n ^ 2)
    (B : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℂ)
    (hB : ∀ m n : Fin 3 → ℤ, ‖B m n‖ ≤ cubeDecayKernel (m - n) * |a m| * |b n|) :
    let C : ℝ :=
      (∑' d, cubeDecayKernel d) * (Real.sqrt (∑' m, a m ^ 2) * Real.sqrt (∑' n, b n ^ 2))
    Summable (fun p ↦ ‖Function.uncurry B p‖) ∧
      (∑' p, ‖Function.uncurry B p‖) ≤ C ∧ ‖∑' p, Function.uncurry B p‖ ≤ C := by
  intro C
  have hpair := summable_cube_pairing_and_tsum_le (a := a) (b := b) ha hb
  exact summable_norm_and_tsum_bounds (ι := (Fin 3 → ℤ) × (Fin 3 → ℤ))
    (F := Function.uncurry B) (g := fun p ↦ cubeDecayKernel (p.1 - p.2) * |a p.1| * |b p.2|)
    (C := C) hpair.1 (fun p ↦ hB p.1 p.2) hpair.2

end NLW
