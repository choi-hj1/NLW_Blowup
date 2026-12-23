module

public import NLW.Angular.LatticeVelocity
public import NLW.Angular.SpatialTransport
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short-time spatial tails of damped lattice transport -/

public section

namespace NLW

/-- The transported value vanishes if the maximum Euclidean displacement is strictly less
than the distance from the observation point to every point of the source support. -/
theorem dampedTransport_eq_zero_of_lt_separation
    {b κ₀ κ r : ℝ} {v y : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    {f : ℝ × (ℝ × ℝ) → ℝ} (hκ : κ₀ ≤ κ)
    (hsupport : ∀ t ∈ Set.Icc κ₀ κ, ∀ z ∉ S, f (t, z) = 0)
    (hsep : ∀ z ∈ S, r ≤ Real.sqrt (planarNormSq (y - z)))
    (hshort : (κ - κ₀) * Real.sqrt (planarNormSq v) < r) :
    dampedTransport b κ₀ v f (κ, y) = 0 := by
  unfold dampedTransport dampedIntegral
  calc
    _ = ∫ _ in κ₀..κ, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hκ] at ht
      have hnot : y - (κ - t) • v ∉ S := by
        intro hz
        have h := hsep _ hz
        rw [sub_sub_cancel, planar_norm_sq_smul, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
        exact (not_le_of_gt hshort)
          (h.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ht.1 κ) (Real.sqrt_nonneg _)))
      change Real.exp (-b * (κ - t)) * f (t, y - (κ - t) • v) = 0
      rw [hsupport t ht _ hnot, mul_zero]
    _ = 0 := intervalIntegral.integral_zero

/-- For a time interval of length at most `T`, the weighted absolute sum at Euclidean
distance at least one from the common source support is bounded by `T * (Λ * T / 2)^n`
times the source bound at weight `j + 2 * n + 8` and the reciprocal-weight sum. -/
theorem summable_and_tsum_weighted_abs_dampedTransport_le_of_separation
    (Λ j n : ℕ) {κ₀ κ T M : ℝ} {S : Set (ℝ × ℝ)} {y : ℝ × ℝ}
    {b : WaveLattice → ℝ} {f : WaveLattice → ℝ × (ℝ × ℝ) → ℝ}
    (hκ : κ₀ ≤ κ) (hT : κ - κ₀ ≤ T) (hM : 0 ≤ M) (hb : ∀ m, 0 ≤ b m)
    (hsupport : ∀ m, ∀ t ∈ Set.Icc κ₀ κ, ∀ z ∉ S, f m (t, z) = 0)
    (hsep : ∀ z ∈ S, 1 ≤ Real.sqrt (planarNormSq (y - z)))
    (hf : ∀ m, ∀ t ∈ Set.Icc κ₀ κ, ∀ z,
      latticeWeight m ^ (j + 2 * n + 8) * |f m (t, z)| ≤ M) :
    Summable (fun m ↦ latticeWeight m ^ j *
      |dampedTransport (b m) κ₀ (latticeVelocity Λ m.1) (f m) (κ, y)|) ∧
    (∑' m, latticeWeight m ^ j *
      |dampedTransport (b m) κ₀ (latticeVelocity Λ m.1) (f m) (κ, y)|) ≤
      T * ((Λ : ℝ) * T / 2) ^ n * M * (∑' m : WaveLattice, (latticeWeight m)⁻¹ ^ 8) := by
  let c : ℝ := (Λ : ℝ) * T / 2
  have hT₀ : 0 ≤ T := (sub_nonneg.mpr hκ).trans hT
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let a (m : WaveLattice) : ℝ := latticeWeight m ^ j *
    |dampedTransport (b m) κ₀ (latticeVelocity Λ m.1) (f m) (κ, y)|
  have ha (m : WaveLattice) : 0 ≤ a m := by
    dsimp only [a]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight m)) _) (abs_nonneg _)
  have hmajor (m : WaveLattice) : a m ≤ (T * c ^ n * M) * (latticeWeight m)⁻¹ ^ 8 := by
    let w := latticeWeight m
    let v := latticeVelocity Λ m.1
    have hw : 0 < w := zero_lt_one.trans_le (one_le_lattice_weight m)
    by_cases hzero : dampedTransport (b m) κ₀ v (f m) (κ, y) = 0
    · change w ^ j * |dampedTransport (b m) κ₀ v (f m) (κ, y)| ≤ _
      rw [hzero, abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hT₀ (pow_nonneg hc _)) hM)
        (pow_nonneg (inv_nonneg.mpr hw.le) _)
    have htravel : 1 ≤ c * w ^ 2 := by
      have hreach : 1 ≤ (κ - κ₀) * Real.sqrt (planarNormSq v) :=
        le_of_not_gt (fun h ↦ hzero
          (dampedTransport_eq_zero_of_lt_separation hκ (hsupport m) hsep h))
      calc
        1 ≤ (κ - κ₀) * Real.sqrt (planarNormSq v) := hreach
        _ ≤ T * ((Λ : ℝ) / 2 * w ^ 2) :=
          mul_le_mul hT (sqrt_planar_norm_sq_lattice_velocity_le Λ m.1 m.2)
            (Real.sqrt_nonneg _) hT₀
        _ = c * w ^ 2 := by dsimp only [c]; ring
    have hpow : 1 ≤ (c * w ^ 2) ^ n := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one htravel n
    have htransport :
        |dampedTransport (b m) κ₀ v (f m) (κ, y)| ≤ M / w ^ (j + 2 * n + 8) * T := by
      rw [dampedTransport, dampedIntegral, ← Real.norm_eq_abs]
      apply (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M / w ^ (j + 2 * n + 8)) ?_).trans
      · rw [abs_of_nonneg (sub_nonneg.mpr hκ)]
        exact mul_le_mul_of_nonneg_left hT (div_nonneg hM (pow_nonneg hw.le _))
      · intro t ht
        rw [Set.uIoc_of_le hκ] at ht
        have hsource : |f m (t, y - (κ - t) • v)| ≤ M / w ^ (j + 2 * n + 8) := by
          apply (le_div_iff₀ (pow_pos hw _)).mpr
          rw [mul_comm]
          exact hf m t ⟨ht.1.le, ht.2⟩ _
        have hexp : Real.exp (-b m * (κ - t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (hb m)) (sub_nonneg.mpr ht.2))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) hexp).trans hsource
    change w ^ j * |dampedTransport (b m) κ₀ v (f m) (κ, y)| ≤
      (T * c ^ n * M) * w⁻¹ ^ 8
    calc
      _ ≤ w ^ j * (M / w ^ (j + 2 * n + 8) * T) :=
        mul_le_mul_of_nonneg_left htransport (pow_nonneg hw.le _)
      _ ≤ (c * w ^ 2) ^ n * (w ^ j * (M / w ^ (j + 2 * n + 8) * T)) :=
        le_mul_of_one_le_left (by positivity) hpow
      _ = _ := by
        rw [mul_pow, pow_add, pow_add, pow_mul, inv_pow]
        field_simp [hw.ne']
  have hsum := summable_inv_lattice_weight_pow_eight.mul_left (T * c ^ n * M)
  have hs : Summable a := hsum.of_nonneg_of_le ha hmajor
  refine ⟨hs, ?_⟩
  change (∑' m, a m) ≤ (T * c ^ n * M) * _
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum hmajor hsum

/-- Uniform bounds at natural frequency weights imply every prescribed power of `ε` for the
absolute sum at any fixed real frequency weight on the short forward slab. The constant is
uniform in the initial time, observation point and nonnegative mode damping. -/
theorem exists_summable_and_tsum_weighted_abs_dampedTransport_le_rpow
    (Λ : ℕ) (j A : ℝ) (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ε κ₀ κ : ℝ} {S : Set (ℝ × ℝ)} {y : ℝ × ℝ}
        {b : WaveLattice → ℝ} {f : WaveLattice → ℝ × (ℝ × ℝ) → ℝ},
        0 < ε → ε ≤ 1 → κ₀ ≤ κ → κ ≤ κ₀ + 2 * ε ^ (1 / 8 : ℝ) →
        (∀ m, 0 ≤ b m) →
        (∀ m, ∀ t ∈ Set.Icc κ₀ κ, ∀ z ∉ S, f m (t, z) = 0) →
        (∀ z ∈ S, 1 ≤ Real.sqrt (planarNormSq (y - z))) →
        (∀ k m, ∀ t ∈ Set.Icc κ₀ κ, ∀ z, latticeWeight m ^ k * |f m (t, z)| ≤ M k) →
        Summable (fun m ↦ latticeWeight m ^ j *
          |dampedTransport (b m) κ₀ (latticeVelocity Λ m.1) (f m) (κ, y)|) ∧
        (∑' m, latticeWeight m ^ j *
          |dampedTransport (b m) κ₀ (latticeVelocity Λ m.1) (f m) (κ, y)|) ≤ C * ε ^ A := by
  obtain ⟨k, hk⟩ := exists_nat_ge j
  obtain ⟨n, hn⟩ := exists_nat_ge (8 * A)
  let K := M (k + 2 * n + 8)
  let Q := ∑' m : WaveLattice, (latticeWeight m)⁻¹ ^ 8
  have hK : 0 ≤ K := hM _
  have hQ : 0 ≤ Q := tsum_nonneg (fun _ ↦ pow_nonneg
    (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight _))) _)
  refine ⟨2 * (Λ : ℝ) ^ n * K * Q, by positivity, ?_⟩
  intro ε κ₀ κ S y b f hε hε₁ hκ hshort hb hsupport hsep hf
  have hT : κ - κ₀ ≤ 2 * ε ^ (1 / 8 : ℝ) := sub_le_iff_le_add'.mpr hshort
  obtain ⟨hs, hsum⟩ := summable_and_tsum_weighted_abs_dampedTransport_le_of_separation
    Λ k n hκ hT hK hb hsupport hsep (hf (k + 2 * n + 8))
  have hweight (m : WaveLattice) : latticeWeight m ^ j ≤ latticeWeight m ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_lattice_weight m) hk
  have hpoint (m : WaveLattice) := mul_le_mul_of_nonneg_right (hweight m)
    (abs_nonneg (dampedTransport (b m) κ₀ (latticeVelocity Λ m.1) (f m) (κ, y)))
  have hs' := hs.of_nonneg_of_le (fun m ↦ mul_nonneg
    (Real.rpow_nonneg (zero_le_one.trans (one_le_lattice_weight m)) j) (abs_nonneg _)) hpoint
  refine ⟨hs', (hs'.tsum_le_tsum hpoint hs).trans (hsum.trans ?_)⟩
  change 2 * ε ^ (1 / 8 : ℝ) * ((Λ : ℝ) * (2 * ε ^ (1 / 8 : ℝ)) / 2) ^ n * K * Q ≤ _
  have hbase : ε ^ (1 / 8 : ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hε.le hε₁ (by norm_num : 0 ≤ (1 / 8 : ℝ))
  have hpower : (ε ^ (1 / 8 : ℝ)) ^ n ≤ ε ^ A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith only [hn])
  rw [show (Λ : ℝ) * (2 * ε ^ (1 / 8 : ℝ)) / 2 = (Λ : ℝ) * ε ^ (1 / 8 : ℝ) by ring,
    mul_pow]
  calc
    _ = (2 * (Λ : ℝ) ^ n * K * Q) * (ε ^ (1 / 8 : ℝ) * (ε ^ (1 / 8 : ℝ)) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (pow_nonneg (Real.rpow_nonneg hε.le _) _) hbase).trans hpower)
      (by positivity)

end NLW
