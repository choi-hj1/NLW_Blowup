module

public import NLW.Angular.Directions
public import NLW.Angular.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Normalized angular vectors

Dividing the integer labels by `10 * N` puts the three progressions in the
bands with heights `1`, `3`, and `4`.
-/

public section

namespace NLW

/-- The angular label viewed as a real vector and divided by the common scale. -/
@[expose] noncomputable def angularVector (N : ℕ) (i : AngularIndex N) : ℝ × ℝ :=
  (((angularLabel N i).1 : ℝ) / (10 * (N : ℝ)),
    ((angularLabel N i).2 : ℝ) / (10 * (N : ℝ)))

private theorem angular_scale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < 10 * (N : ℝ) :=
  mul_pos (by norm_num) (Nat.cast_pos.mpr hN)

/-- The first progression lies at height `1`. -/
theorem angular_vector_inl {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    angularVector N (.inl i) = (1 + (i.val : ℝ) / (10 * (N : ℝ)), 1) := by
  simp only [angularVector, angular_label_inl, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, add_div, div_self (angular_scale_pos hN).ne']

/-- The second progression lies at height `3`. -/
theorem angular_vector_inr_inl {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    angularVector N (.inr (.inl j)) = ((j.val : ℝ) / (10 * (N : ℝ)), 3) := by
  simp only [angularVector, angular_label_inr_inl, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, mul_div_cancel_right₀ _ (angular_scale_pos hN).ne']

/-- The sum progression lies at height `4`. -/
theorem angular_vector_inr_inr {N : ℕ} (hN : 1 ≤ N) (k : Fin (2 * N - 1)) :
    angularVector N (.inr (.inr k)) = (1 + (k.val : ℝ) / (10 * (N : ℝ)), 4) := by
  simp only [angularVector, angular_label_inr_inr, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, add_div, div_self (angular_scale_pos hN).ne',
    mul_div_cancel_right₀ _ (angular_scale_pos hN).ne']

private theorem angular_offset_bounds {N k m : ℕ} (hN : 1 ≤ N) (hk : k ≤ m * N) :
    0 ≤ (k : ℝ) / (10 * (N : ℝ)) ∧ (k : ℝ) / (10 * (N : ℝ)) ≤ (m : ℝ) / 10 := by
  have hscale := angular_scale_pos hN
  have hkReal : (k : ℝ) ≤ (m : ℝ) * (N : ℝ) := by exact_mod_cast hk
  refine ⟨div_nonneg (Nat.cast_nonneg k) hscale.le, (div_le_iff₀ hscale).2 ?_⟩
  linarith only [hkReal]

private theorem angular_input_offset_bounds {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    0 ≤ (i.val : ℝ) / (10 * (N : ℝ)) ∧ (i.val : ℝ) / (10 * (N : ℝ)) ≤ 1 / 10 := by
  simpa only [Nat.cast_one] using angular_offset_bounds (m := 1) hN
    (show i.val ≤ 1 * N by simpa only [one_mul] using i.isLt.le)

/-- Every normalized angular vector has projection in `[1, 8]` and squared length in `[1, 20]`. -/
theorem angular_vector_bounds {N : ℕ} (hN : 1 ≤ N) (i : AngularIndex N) :
    let z := angularVector N i
    (1 ≤ z.1 + Real.sqrt 2 * z.2 ∧ z.1 + Real.sqrt 2 * z.2 ≤ 8) ∧
      (1 ≤ planarNormSq z ∧ planarNormSq z ≤ 20) := by
  dsimp only
  rcases i with i | (j | k)
  · rw [angular_vector_inl hN]
    obtain ⟨hi₀, hi₁⟩ := angular_input_offset_bounds hN i
    exact normalized_band_a_bounds hi₀ hi₁
  · rw [angular_vector_inr_inl hN]
    obtain ⟨hj₀, hj₁⟩ := angular_input_offset_bounds hN j
    exact normalized_band_b_bounds hj₀ hj₁
  · rw [angular_vector_inr_inr hN]
    have hk : k.val ≤ 2 * N := k.isLt.le.trans (Nat.sub_le _ _)
    obtain ⟨hk₀, hk₁⟩ := angular_offset_bounds hN hk
    apply normalized_band_c_bounds hk₀
    norm_num only [Nat.cast_ofNat] at hk₁
    linarith only [hk₁]

/-- The oriented determinant from the first normalized progression to the second lies in `[2, 4]`. -/
theorem angular_vector_det_bounds {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    2 ≤ planarDet (angularVector N (.inl i)) (angularVector N (.inr (.inl j))) ∧
      planarDet (angularVector N (.inl i)) (angularVector N (.inr (.inl j))) ≤ 4 := by
  rw [angular_vector_inl hN, angular_vector_inr_inl hN]
  obtain ⟨hi₀, hi₁⟩ := angular_input_offset_bounds hN i
  obtain ⟨hj₀, hj₁⟩ := angular_input_offset_bounds hN j
  exact normalized_band_a_b_det_bounds hi₀ hi₁ hj₀ hj₁

end NLW
