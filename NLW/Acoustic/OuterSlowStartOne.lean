module

public import NLW.Acoustic.OuterSlowStartGap
import all NLW.Acoustic.OuterSlowStartGap
import all NLW.Acoustic.SeedTaperInwardWave
import NLW.Acoustic.OuterExactQuietFast
import NLW.Acoustic.SeedTaperExpansion
import NLW.Angular.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward potential at `κ = 1` between the packets

Section 3.4, (3.31) and Lemma 4.7(i). On the quiet window, where the fast coefficients are smaller
than all powers of `ε`, the angular mean of the inward potential of a history at `κ = 1` is `ε²
Ḡ₀(1)` up to `ε ^ (5 / 2)` times a family of the class of the window. Here `Ḡ₀` is the first slow
coefficient. The constants of this class depend on the length of the history.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SeedTaperPacketFamily

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r}

/-- The slow coefficients of positive order without the factor `ε ^ (1 / 2)`. -/
@[expose] def outerSlowStartHalf (H : SeedTaperHistory hN hΛ aStar d r) (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  ∑ m ∈ Finset.range r, k.1.eps ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) * H.slowPart (m + 1) k q

theorem outerSlowStartHalf_good (H : SeedTaperHistory hN hΛ aStar d r) :
    H.family.atlas.Good H.outerSlowStartHalf :=
  SeedTaperAtlas.Good.sum _ fun m hm ↦ H.slowPart_good (m := m + 1) (by omega) (Finset.mem_range.mp hm)

theorem outerSlowStart_slowSum (H : SeedTaperHistory hN hΛ aStar d r) (k : H.family.ChartIndex) (q : Lift) :
    H.slowSum k q = H.slowPart 0 k q + k.1.eps ^ (1 / 2 : ℝ) * H.outerSlowStartHalf k q := by
  unfold slowSum outerSlowStartHalf
  rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ H.rpow_split m _)

theorem outerSlowStart_radialPotential_one (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index) :
    H.radialPotential u 1 = 0 := by
  unfold radialPotential inwardRadialPotential
  rw [intervalIntegral.integral_same, zero_div]

/-- The fast part of the inward potential at `κ = 1`, divided by `ε²`. -/
private def fastOne {δ : ℝ} (H : SeedTaperHistory hN hΛ aStar d r) (k : H.family.OuterExactQuietIndex δ) (q : Lift) : ℝ :=
  seedTaperZero (fun k : H.family.OuterExactQuietIndex δ ↦ H.fastFirst k.1.1) k q +
    H.family.outerExactQuietEps δ k * seedTaperZero (fun k : H.family.OuterExactQuietIndex δ ↦ H.fastNext k.1.1) k q

private theorem fastOne_quiet {δ : ℝ} (hq : ∀ m ≤ r + 2,
    H.family.OuterExactQuiet δ fun k ↦ H.family.onPackets (H.fastPart m) k.1.1) :
    H.family.OuterExactQuiet δ (fastOne (δ := δ) H) := by
  have hτ : SeedTaperClass (H.family.outerExactQuietWindow δ) fun k ↦ H.family.taper k.1.1 :=
    (H.family.taper_class H.family_wide).outerExactQuiet_restrict
  have he (m : ℕ) (k : H.family.OuterExactQuietIndex δ) : |k.1.1.1.eps ^ m| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg k.1.1.1.eps_pos.le _)]
    exact pow_le_one₀ k.1.1.1.eps_pos.le (H.scales k.1.1.1).eps_le_one
  have h₁ : H.family.OuterExactQuiet δ fun k ↦ H.fastFirst k.1.1 :=
    ((hq 0 (Nat.zero_le _)).class_mul hτ).congr fun k q _ ↦
      congrArg (H.family.taper k.1.1 q * ·) (H.axialEval_first k.1.1 q)
  have h₂ : H.family.OuterExactQuiet δ fun k ↦ H.family.onPackets H.fastRest k.1.1 := by
    refine (OuterExactQuiet.sum (Finset.range (r + 2)) (F := fun m k q ↦ k.1.1.1.eps ^ m *
      H.family.onPackets (H.fastPart (m + 1)) k.1.1 q) fun m hm ↦
        (hq (m + 1) (by have := Finset.mem_range.mp hm; omega)).const_mul (he m)).congr fun k q _ ↦ ?_
    obtain ⟨⟨⟨u, k | e⟩, c⟩, hc⟩ := k
    · rfl
    · change (0 : ℝ) = ∑ m ∈ Finset.range (r + 2), u.eps ^ m * 0
      simp only [mul_zero, Finset.sum_const_zero]
  have h₃ : H.family.OuterExactQuiet δ fun k ↦ H.fastNext k.1.1 := h₂.class_mul hτ
  exact h₁.slice.add (h₃.slice.const_mul (c := H.family.outerExactQuietEps δ) (C := 1) fun k ↦ by
    have h := he 1 k
    rw [pow_one] at h
    exact h)

/-- Section 3.4, (3.31), and Lemma 4.7(i): the angular mean of the inward potential at `κ = 1` on
the quiet window. The bound `δ` for `ε` and the family `Φ` depend on the history. -/
theorem exists_outerSlowStart_one (H : SeedTaperHistory hN hΛ aStar d r) (hd : 0 < d) : ∃ δ > (0 : ℝ),
    ∃ Φ : H.family.OuterExactQuietIndex δ → Lift → ℝ, SeedTaperClass (H.family.outerExactQuietWindow δ) Φ ∧
      ∀ k, ∀ q ∈ (H.family.outerExactQuietWindow δ).dom k,
        angularMean (fun α ↦ H.potential k.1.1 ((1, q.1.2), α)) = k.1.1.1.eps ^ 2 *
          (H.slowPart 0 k.1.1 ((0, q.1.2), q.2) + k.1.1.1.eps ^ (1 / 2 : ℝ) * Φ k q) := by
  obtain ⟨δ, hδ, hfast⟩ := H.exists_outerExactQuiet_fastPart hd
  have hf := fastOne_quiet (H := H) (δ := δ) hfast
  let W := H.family.outerExactQuietWindow δ
  let s (k : H.family.OuterExactQuietIndex δ) : ℝ := k.1.1.1.eps ^ (1 / 2 : ℝ)
  have hs₀ (k) : 0 < s k := Real.rpow_pos_of_pos k.1.1.1.eps_pos _
  have hs₁ (k) : s k ≤ 1 := Real.rpow_le_one k.1.1.1.eps_pos.le (H.scales k.1.1.1).eps_le_one (by norm_num)
  have hss (k) : s k * s k = k.1.1.1.eps := by
    change k.1.1.1.eps ^ (1 / 2 : ℝ) * k.1.1.1.eps ^ (1 / 2 : ℝ) = _
    rw [← Real.rpow_add k.1.1.1.eps_pos, add_halves, Real.rpow_one]
  let mf := seedTaperMean (fastOne (δ := δ) H)
  have hmf : SeedTaperClass W fun k q ↦ (H.family.outerExactQuietEps δ k ^ 1)⁻¹ * mf k q := quiet_mean hf 1
  let Φ : H.family.OuterExactQuietIndex δ → Lift → ℝ := fun k q ↦
    seedTaperZero (fun k : H.family.OuterExactQuietIndex δ ↦ H.outerSlowStartHalf k.1.1) k q +
      s k * ((H.family.outerExactQuietEps δ k ^ 1)⁻¹ * mf k q)
  have hΦ : SeedTaperClass W Φ :=
    (((H.outerSlowStartHalf_good.1).outerExactQuiet_restrict (δ := δ)).outerExactQuiet_zero).add
      (hmf.const_mul (C := 1) fun k ↦ by rw [abs_of_pos (hs₀ k)]; exact hs₁ k)
  refine ⟨δ, hδ, Φ, hΦ, fun k q hq ↦ ?_⟩
  have hε := k.1.1.1.eps_pos
  have hy : q.1.2 ∈ H.family.atlas.disk k.1.1 := (k.2.2.2 q.1.2 hq.1.2).1
  have hpot (α : Angles) : H.potential k.1.1 ((1, q.1.2), α) = k.1.1.1.eps ^ 2 * H.slowSum k.1.1 ((0, q.1.2), q.2) +
      k.1.1.1.eps ^ 2 * fastOne H k (q.1, α) + 0 * (0 : ℝ) := by
    have h₁ := H.potential_eq (k := k.1.1) (q := ((0, q.1.2), α)) hy
    simp only [mul_zero, add_zero] at h₁
    rw [h₁, H.outerSlowStart_radialPotential_one, H.correction_eq, zero_mul, add_zero, zero_add, mul_add]
    rfl
  rw [funext hpot, outerSlowStart_mean_affine (hf.toClass.reg.continuous_angles hq) (g := fun _ ↦ (0 : ℝ))
    continuous_const, zero_mul, add_zero, H.outerSlowStart_slowSum]
  have h₁ : k.1.1.1.eps * (k.1.1.1.eps ^ 1)⁻¹ = 1 := by
    rw [pow_one]
    exact mul_inv_cancel₀ hε.ne'
  change k.1.1.1.eps ^ 2 * (H.slowPart 0 k.1.1 ((0, q.1.2), q.2) + s k * H.outerSlowStartHalf k.1.1 ((0, q.1.2), q.2)) +
    k.1.1.1.eps ^ 2 * mf k q = k.1.1.1.eps ^ 2 * (H.slowPart 0 k.1.1 ((0, q.1.2), q.2) + s k *
      (H.outerSlowStartHalf k.1.1 ((0, q.1.2), q.2) + s k * ((k.1.1.1.eps ^ 1)⁻¹ * mf k q)))
  linear_combination (-k.1.1.1.eps ^ 2 * mf k q) * h₁ - k.1.1.1.eps ^ 2 * ((k.1.1.1.eps ^ 1)⁻¹ * mf k q) * hss k

end SeedTaperHistory

end NLW
