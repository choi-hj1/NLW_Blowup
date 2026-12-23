module

public import NLW.Angular.SpatialTransport
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import NLW.Angular.TransportDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial weights for damped transport -/

public section

namespace NLW

/-- A 1-Lipschitz function can increase along a characteristic by at most the
distance traveled. -/
theorem le_add_norm_mul_of_lipschitzWith_one {ρ : (ℝ × ℝ) → ℝ}
    (hρ : LipschitzWith 1 ρ) (y v : ℝ × ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ρ y ≤ ρ (y - u • v) + ‖v‖ * u := by
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_cancel, norm_smul,
    Real.norm_of_nonneg hu, mul_comm u] using hρ.le_add_mul y (y - u • v)

/-- Damped transport preserves polynomial time and spatial weights. The spatial
weight costs a factor `(1 + ‖v‖)^h`, uniformly on forward slabs for damping at least `B`. -/
theorem exists_nonneg_abs_dampedTransport_mul_weights_le
    {B j h : ℝ} (hB : 0 < B) (hj : 0 ≤ j) (hh : 0 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b κ₀ κ M : ℝ} (v : ℝ × ℝ) {ρ : (ℝ × ℝ) → ℝ}
        {f : ℝ × (ℝ × ℝ) → ℝ},
        B ≤ b → 0 ≤ κ₀ → κ₀ ≤ κ → Continuous f →
        LipschitzWith 1 ρ → (∀ y, 0 ≤ ρ y) →
        (∀ t ∈ Set.Icc κ₀ κ, ∀ y, |f (t, y)| * (1 + t) ^ j * (1 + ρ y) ^ h ≤ M) →
        ∀ y, |dampedTransport b κ₀ v f (κ, y)| * (1 + κ) ^ j * (1 + ρ y) ^ h ≤
          C * M * (1 + ‖v‖) ^ h := by
  obtain ⟨n, hn⟩ := exists_nat_ge (j + h)
  obtain ⟨K, hK, hmoment⟩ := exists_nonneg_exp_neg_half_mul_add_pow_le hB n
  refine ⟨K / (B / 2), div_nonneg hK (half_pos hB).le, ?_⟩
  intro b κ₀ κ M v ρ f hb hκ₀ hκ hf hρ hρ₀ hsource y
  let z (t : ℝ) := y - (κ - t) • v
  let W := (1 + κ) ^ j * (1 + ρ y) ^ h
  let V := (1 + ‖v‖) ^ h
  have hκ' : 0 ≤ κ := hκ₀.trans hκ
  have hρy := hρ₀ y
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hM : 0 ≤ M :=
    (show 0 ≤ |f (κ₀, y)| * (1 + κ₀) ^ j * (1 + ρ y) ^ h by positivity).trans
      (hsource κ₀ ⟨le_rfl, hκ⟩ y)
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc κ₀ κ) :
      |Real.exp (-b * (κ - t)) * f (t, z t)| * W ≤
        (K * M * V) * Real.exp (-(b / 2) * (κ - t)) := by
    let u := κ - t
    have hu : 0 ≤ u := sub_nonneg.mpr ht.2
    have ht₀ : 0 ≤ t := hκ₀.trans ht.1
    have hρz := hρ₀ (z t)
    have hu₁ : 0 ≤ 1 + u := by positivity
    have ht₁ : 0 ≤ 1 + t := by positivity
    have hρ₁ : 0 ≤ 1 + ρ (z t) := by positivity
    have hv₁ : 0 ≤ 1 + ‖v‖ := by positivity
    have htime : (1 + κ) ^ j ≤ (1 + t) ^ j * (1 + u) ^ j := by
      rw [← Real.mul_rpow ht₁ hu₁]
      apply Real.rpow_le_rpow (by positivity) _ hj
      dsimp only [u] at hu ⊢
      nlinarith only [mul_nonneg ht₀ hu]
    have hshift : ρ y ≤ ρ (z t) + ‖v‖ * u :=
      le_add_norm_mul_of_lipschitzWith_one hρ y v hu
    have hspace : (1 + ρ y) ^ h ≤ (1 + ρ (z t)) ^ h * V * (1 + u) ^ h := by
      dsimp only [V]
      rw [← Real.mul_rpow hρ₁ hv₁, ← Real.mul_rpow (mul_nonneg hρ₁ hv₁) hu₁]
      apply Real.rpow_le_rpow (by positivity) _ hh
      calc
        1 + ρ y ≤ (1 + ρ (z t)) * (1 + ‖v‖ * u) := by
          nlinarith only [hshift, mul_nonneg hρz (mul_nonneg (norm_nonneg v) hu)]
        _ ≤ (1 + ρ (z t)) * (1 + ‖v‖) * (1 + u) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith only [norm_nonneg v, hu]) hρ₁
    have hlag : Real.exp (-(b / 2) * u) * (1 + u) ^ (j + h) ≤ K := by
      apply le_trans _ (hmoment hb hu)
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hu) hn
    change |Real.exp (-b * u) * f (t, z t)| * W ≤
      (K * M * V) * Real.exp (-(b / 2) * u)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (Real.exp (-b * u) * |f (t, z t)|) *
          (((1 + t) ^ j * (1 + u) ^ j) * ((1 + ρ (z t)) ^ h * V * (1 + u) ^ h)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul htime hspace (Real.rpow_nonneg (by positivity) _)
            (mul_nonneg (Real.rpow_nonneg ht₁ _) (Real.rpow_nonneg hu₁ _)))
          (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      _ = ((Real.exp (-(b / 2) * u) * (1 + u) ^ (j + h)) *
          (|f (t, z t)| * (1 + t) ^ j * (1 + ρ (z t)) ^ h)) *
          (V * Real.exp (-(b / 2) * u)) := by
        rw [show -b * u = -(b / 2) * u + -(b / 2) * u by ring, Real.exp_add,
          Real.rpow_add (show 0 < 1 + u by positivity)]
        ring
      _ ≤ _ := by
        rw [mul_assoc (K * M)]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hV (Real.exp_pos _).le)
        exact mul_le_mul hlag (hsource t ht (z t)) (by positivity) hK
  have hkernel (d : ℝ) : Continuous (fun t : ℝ => Real.exp (-d * (κ - t))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hchar : Continuous (fun t => f (t, z t)) := by
    dsimp only [z]
    fun_prop
  have hmass : dampedIntegral (b / 2) κ₀ (fun _ => 1) κ ≤ 1 / (b / 2) :=
    (le_abs_self _).trans (abs_dampedIntegral_le (half_pos (hB.trans_le hb)) hκ
      (fun _ _ => abs_one.le))
  rw [mul_assoc]
  change |dampedIntegral b κ₀ (fun t => f (t, z t)) κ| * W ≤
    (K / (B / 2)) * M * V
  calc
    _ ≤ (∫ t in κ₀..κ, |Real.exp (-b * (κ - t)) * f (t, z t)|) * W :=
      mul_le_mul_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs hκ) hW
    _ ≤ ∫ t in κ₀..κ, (K * M * V) * Real.exp (-(b / 2) * (κ - t)) := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_on hκ
        ((((hkernel b).mul hchar).abs.mul continuous_const).intervalIntegrable _ _)
        ((continuous_const.mul (hkernel (b / 2))).intervalIntegrable _ _) hpoint
    _ = (K * M * V) * dampedIntegral (b / 2) κ₀ (fun _ => 1) κ := by
      rw [intervalIntegral.integral_const_mul, dampedIntegral]
      simp only [mul_one]
    _ ≤ (K * M * V) * (1 / (b / 2)) :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg (mul_nonneg hK hM) hV)
    _ ≤ (K * M * V) * (1 / (B / 2)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left zero_le_one (half_pos hB) (by linarith only [hb]))
        (mul_nonneg (mul_nonneg hK hM) hV)
    _ = (K / (B / 2)) * M * V := by ring

/-- A source with time decay of order `j + h` and spatial decay of order `h`
gives a transported solution with time decay of order `j` and the same spatial
decay, with a constant depending only on `B`, `j`, and `h`. -/
theorem exists_nonneg_abs_dampedTransport_mul_weights_le_of_decay
    {B j h : ℝ} (hB : 0 < B) (hj : 0 ≤ j) (hh : 0 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b κ₀ κ M : ℝ} (v : ℝ × ℝ) {ρ : (ℝ × ℝ) → ℝ}
        {f : ℝ × (ℝ × ℝ) → ℝ},
        B ≤ b → 0 ≤ κ₀ → κ₀ ≤ κ → Continuous f →
        LipschitzWith 1 ρ → (∀ y, 0 ≤ ρ y) →
        (∀ t ∈ Set.Icc κ₀ κ, ∀ y, |f (t, y)| ≤ M * (1 + t) ^ (-(j + h)) * (1 + ρ y) ^ (-h)) →
        ∀ y, |dampedTransport b κ₀ v f (κ, y)| * (1 + κ) ^ j * (1 + ρ y) ^ h ≤
          C * M * (1 + ‖v‖) ^ h := by
  obtain ⟨C, hC, hweight⟩ := exists_nonneg_abs_dampedTransport_mul_weights_le hB hj hh
  refine ⟨C, hC, ?_⟩
  intro b κ₀ κ M v ρ f hb hκ₀ hκ hf hρ hρ₀ hsource
  apply hweight v hb hκ₀ hκ hf hρ hρ₀
  intro t ht y
  have ht₀ : 0 ≤ t := hκ₀.trans ht.1
  have ht₁ : 0 < 1 + t := by positivity
  have hρy := hρ₀ y
  have hρ₁ : 0 < 1 + ρ y := by positivity
  calc
    |f (t, y)| * (1 + t) ^ j * (1 + ρ y) ^ h ≤
        |f (t, y)| * (1 + t) ^ (j + h) * (1 + ρ y) ^ h :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right ht₀)
            (le_add_of_nonneg_right hh)) (abs_nonneg _))
        (Real.rpow_nonneg hρ₁.le _)
    _ ≤ M := by
      rw [mul_assoc]
      apply (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos ht₁ _) (Real.rpow_pos_of_pos hρ₁ _))).mp
      rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← Real.rpow_neg ht₁.le, ← Real.rpow_neg hρ₁.le]
      exact hsource t ht y

end NLW
