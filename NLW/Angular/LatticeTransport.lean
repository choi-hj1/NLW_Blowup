module

public import NLW.Angular.LatticeVelocity
public import NLW.Angular.SpatialDecay
public import NLW.Angular.TransportWeight

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Weighted bounds for damped transport on the angular wave lattice -/

public section

open scoped ContDiff
open Set

namespace NLW

/-- Damped transport with zero initial data and with the velocity and damping of each mode. -/
@[expose] noncomputable def latticeDampedTransport (Λ : ℕ) (κ₀ : ℝ)
    (f : WaveLattice → ℝ × (ℝ × ℝ) → ℝ) (m : WaveLattice) :
    ℝ × (ℝ × ℝ) → ℝ :=
  dampedTransport (planarNormSq (latticeVelocity Λ m.1)) κ₀ (latticeVelocity Λ m.1) (f m)

private theorem one_add_norm_lattice_velocity_pow_le (Λ : ℕ) (m : WaveLattice) (h : ℕ) :
    (1 + ‖latticeVelocity Λ m.1‖) ^ h ≤
      (1 + (Λ : ℝ) / 2) ^ h * latticeWeight m ^ (2 * h) := by
  have hw : 1 ≤ latticeWeight m := one_le_lattice_weight m
  have hw₂ : 1 ≤ latticeWeight m ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hw 2
  rw [pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ h
  calc
    1 + ‖latticeVelocity Λ m.1‖ ≤ 1 + (Λ : ℝ) / 2 * latticeWeight m ^ 2 :=
      add_le_add_right (norm_lattice_velocity_le Λ m.1 m.2) _
    _ ≤ latticeWeight m ^ 2 + (Λ : ℝ) / 2 * latticeWeight m ^ 2 :=
      add_le_add_left hw₂ _
    _ = _ := by rw [add_mul, one_mul]

/-- A joint weighted source bound at lattice exponent `q + 2 * h` gives the same time
and spatial weights on the transported family at lattice exponent `q`. The constant
depends only on `j` and `h`, with the scale dependence displayed explicitly. -/
theorem exists_nonneg_abs_latticeDampedTransport_mul_weights_le (j h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Λ : ℕ} {κ₀ κ₁ M : ℝ} {ρ : (ℝ × ℝ) → ℝ}
        {f : WaveLattice → ℝ × (ℝ × ℝ) → ℝ} {q : ℤ},
        0 < Λ → 0 ≤ κ₀ → 0 ≤ M → LipschitzWith 1 ρ → (∀ y, 0 ≤ ρ y) →
        (∀ m : WaveLattice, m.1 ≠ 0 → Continuous (f m)) →
        (∀ m : WaveLattice, m.1 ≠ 0 → ∀ t ∈ Icc κ₀ κ₁, ∀ y,
          |f m (t, y)| * (1 + t) ^ j * (1 + ρ y) ^ h *
            latticeWeight m ^ (q + 2 * (h : ℤ)) ≤ M) →
        ∀ m : WaveLattice, m.1 ≠ 0 → ∀ κ ∈ Icc κ₀ κ₁, ∀ y,
          |latticeDampedTransport Λ κ₀ f m (κ, y)| * (1 + κ) ^ j * (1 + ρ y) ^ h *
            latticeWeight m ^ q ≤ C * M * (1 + (Λ : ℝ) / 2) ^ h := by
  obtain ⟨C, hC, htransport⟩ :=
    exists_nonneg_abs_dampedTransport_mul_weights_le (B := 1 / 12)
      (j := (j : ℝ)) (h := (h : ℝ)) (by norm_num) (Nat.cast_nonneg j) (Nat.cast_nonneg h)
  refine ⟨C, hC, ?_⟩
  intro Λ κ₀ κ₁ M ρ f q hΛ hκ₀ hM hρ hρ₀ hf hsource m hm κ hκ y
  let W := latticeWeight m
  let p := q + 2 * (h : ℤ)
  have hW : 0 < W := zero_lt_one.trans_le (one_le_lattice_weight m)
  have hWp : 0 < W ^ p := zpow_pos hW _
  have hΛ₁ : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hb : 1 / 12 ≤ planarNormSq (latticeVelocity Λ m.1) :=
    (div_le_div_of_nonneg_right
      (show (1 : ℝ) ≤ (Λ : ℝ) ^ 2 by
        simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hΛ₁ 2)
      (by norm_num)).trans (le_planar_norm_sq_lattice_velocity Λ hm)
  have hmode (t : ℝ) (ht : t ∈ Icc κ₀ κ) (z : ℝ × ℝ) :
      |f m (t, z)| * (1 + t) ^ (j : ℝ) * (1 + ρ z) ^ (h : ℝ) ≤ M / W ^ p := by
    rw [Real.rpow_natCast, Real.rpow_natCast, le_div_iff₀ hWp]
    exact hsource m hm t ⟨ht.1, ht.2.trans hκ.2⟩ z
  have hscalar :=
    htransport (latticeVelocity Λ m.1) hb hκ₀ hκ.1 (hf m hm) hρ hρ₀ hmode y
  rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at hscalar
  have hcancel : W ^ (2 * h) * W ^ q = W ^ p := by
    have hexp : ((2 * h : ℕ) : ℤ) + q = p := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, p, add_comm]
    rw [← zpow_natCast W (2 * h), ← zpow_add₀ hW.ne', hexp]
  change |dampedTransport (planarNormSq (latticeVelocity Λ m.1)) κ₀
      (latticeVelocity Λ m.1) (f m) (κ, y)| * (1 + κ) ^ j * (1 + ρ y) ^ h *
        W ^ q ≤ _
  calc
    _ ≤ (C * (M / W ^ p) * (1 + ‖latticeVelocity Λ m.1‖) ^ h) * W ^ q :=
      mul_le_mul_of_nonneg_right hscalar (zpow_nonneg hW.le _)
    _ ≤ (C * (M / W ^ p) * ((1 + (Λ : ℝ) / 2) ^ h * W ^ (2 * h))) * W ^ q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_add_norm_lattice_velocity_pow_le Λ m h)
          (mul_nonneg hC (div_nonneg hM hWp.le))) (zpow_nonneg hW.le _)
    _ = C * ((M / W ^ p) * (W ^ (2 * h) * W ^ q)) * (1 + (Λ : ℝ) / 2) ^ h := by
      ac_rfl
    _ = _ := by rw [hcancel, div_mul_cancel₀ _ hWp.ne']

/-- A word of constant spatial derivatives of the transported family obeys the same estimate,
using the bound for that word on the source. The loss is independent of the word length. -/
theorem exists_nonneg_abs_iteratedSpatialDirectionalDeriv_latticeDampedTransport_mul_weights_le
    (j h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Λ : ℕ} {κ₀ κ₁ M : ℝ} {ρ : (ℝ × ℝ) → ℝ}
        {f : WaveLattice → ℝ × (ℝ × ℝ) → ℝ} {q : ℤ}
        (directions : List (ℝ × ℝ)),
        0 < Λ → 0 ≤ κ₀ → 0 ≤ M → LipschitzWith 1 ρ → (∀ y, 0 ≤ ρ y) →
        (∀ m : WaveLattice, m.1 ≠ 0 → ContDiff ℝ ∞ (f m)) →
        (∀ m : WaveLattice, m.1 ≠ 0 → ∀ t ∈ Icc κ₀ κ₁, ∀ y,
          |iteratedSpatialDirectionalDeriv directions (f m) (t, y)| *
            (1 + t) ^ j * (1 + ρ y) ^ h * latticeWeight m ^ (q + 2 * (h : ℤ)) ≤ M) →
        ∀ m : WaveLattice, m.1 ≠ 0 → ∀ κ ∈ Icc κ₀ κ₁, ∀ y,
          |iteratedSpatialDirectionalDeriv directions (latticeDampedTransport Λ κ₀ f m) (κ, y)| *
            (1 + κ) ^ j * (1 + ρ y) ^ h * latticeWeight m ^ q ≤
              C * M * (1 + (Λ : ℝ) / 2) ^ h := by
  obtain ⟨C, hC, htransport⟩ := exists_nonneg_abs_latticeDampedTransport_mul_weights_le j h
  refine ⟨C, hC, ?_⟩
  intro Λ κ₀ κ₁ M ρ f q directions hΛ hκ₀ hM hρ hρ₀ hf hsource m hm κ hκ y
  have hcont (n : WaveLattice) (hn : n.1 ≠ 0) :
      Continuous (iteratedSpatialDirectionalDeriv directions (f n)) :=
    (contDiff_iteratedSpatialDirectionalDeriv directions (hf n hn)).continuous
  simpa only [latticeDampedTransport,
    iteratedSpatialDirectionalDeriv_dampedTransport _ _ _ directions (hf m hm)] using
    htransport hΛ hκ₀ hM hρ hρ₀ hcont hsource m hm κ hκ y

/-- At fixed time and spatial weights, uniform bounds at all integer lattice exponents
are preserved by lattice damped transport of a continuous source. -/
theorem rapid_lattice_latticeDampedTransport
    {Λ : ℕ} {κ₀ κ₁ : ℝ} {ρ : (ℝ × ℝ) → ℝ}
    {f : WaveLattice → ℝ × (ℝ × ℝ) → ℝ} (j h : ℕ)
    (hΛ : 0 < Λ) (hκ₀ : 0 ≤ κ₀) (hρ : LipschitzWith 1 ρ) (hρ₀ : ∀ y, 0 ≤ ρ y)
    (hf : ∀ m : WaveLattice, m.1 ≠ 0 → Continuous (f m))
    (hsource : ∀ q : ℤ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ m : WaveLattice, m.1 ≠ 0 → ∀ t ∈ Icc κ₀ κ₁, ∀ y,
        |f m (t, y)| * (1 + t) ^ j * (1 + ρ y) ^ h * latticeWeight m ^ q ≤ M)
    (q : ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : WaveLattice, m.1 ≠ 0 → ∀ κ ∈ Icc κ₀ κ₁, ∀ y,
      |latticeDampedTransport Λ κ₀ f m (κ, y)| *
        (1 + κ) ^ j * (1 + ρ y) ^ h * latticeWeight m ^ q ≤ M := by
  obtain ⟨C, hC, htransport⟩ := exists_nonneg_abs_latticeDampedTransport_mul_weights_le j h
  obtain ⟨M, hM, hbound⟩ := hsource (q + 2 * (h : ℤ))
  exact ⟨C * M * (1 + (Λ : ℝ) / 2) ^ h, by positivity,
    htransport hΛ hκ₀ hM hρ hρ₀ hf hbound⟩

/-- Joint rapid decay in the lattice, time, and space weights is preserved for every fixed
word of spatial derivatives, including the empty word. -/
theorem rapid_lattice_iteratedSpatialDirectionalDeriv_latticeDampedTransport
    {Λ : ℕ} {κ₀ κ₁ : ℝ} {ρ : (ℝ × ℝ) → ℝ}
    {f : WaveLattice → ℝ × (ℝ × ℝ) → ℝ} (directions : List (ℝ × ℝ)) (j h : ℕ)
    (hΛ : 0 < Λ) (hκ₀ : 0 ≤ κ₀) (hρ : LipschitzWith 1 ρ) (hρ₀ : ∀ y, 0 ≤ ρ y)
    (hf : ∀ m : WaveLattice, m.1 ≠ 0 → ContDiff ℝ ∞ (f m))
    (hsource : ∀ q : ℤ,
      ∃ M : ℝ, 0 ≤ M ∧ ∀ m : WaveLattice, m.1 ≠ 0 → ∀ t ∈ Icc κ₀ κ₁, ∀ y,
        |iteratedSpatialDirectionalDeriv directions (f m) (t, y)| *
          (1 + t) ^ j * (1 + ρ y) ^ h * latticeWeight m ^ q ≤ M)
    (q : ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : WaveLattice, m.1 ≠ 0 → ∀ κ ∈ Icc κ₀ κ₁, ∀ y,
      |iteratedSpatialDirectionalDeriv directions (latticeDampedTransport Λ κ₀ f m) (κ, y)| *
        (1 + κ) ^ j * (1 + ρ y) ^ h * latticeWeight m ^ q ≤ M := by
  obtain ⟨C, hC, htransport⟩ :=
    exists_nonneg_abs_iteratedSpatialDirectionalDeriv_latticeDampedTransport_mul_weights_le j h
  obtain ⟨M, hM, hbound⟩ := hsource (q + 2 * (h : ℤ))
  exact ⟨C * M * (1 + (Λ : ℝ) / 2) ^ h, by positivity,
    htransport directions hΛ hκ₀ hM hρ hρ₀ hf hbound⟩

end NLW
