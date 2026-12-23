module

public import NLW.Acoustic.SeedTrialOpFarPair
public import NLW.Acoustic.SeedTrialOpSpread
public import NLW.Radial.WaveActualCoefficientRadial
import NLW.Radial.JoinedHighOrderActualJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cutoff of the coefficients on the outer interval

Proof of Lemma 6.2 on the outer interval. The coefficients of the outer prescription are multiplied
by the left cutoff `χ` of `P₁`, which is zero for `κ ≤ 1 - (3/4) ε^(1/8)`, and by the partition
function which is zero for `κ ≥ 0.94 K`. The product with a coefficient which is bounded with
polynomial loss on `0.85 ≤ κ ≤ K` is a smooth function on the outer interval with the same bound
(`SeedTrialOpMild.spread` in `SeedTrialOpFarHat`).
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The cutoff of the outer prescription. -/
@[expose] noncomputable def seedTrialOpFarWeight (q : JoinedParams) (x : ℝ) : ℝ :=
  waveActualLeft q.ε (1 + q.ε * x) * (1 - seedTrialOpBlend q.K (1 + q.ε * x))

theorem contDiff_seedTrialOpFarWeight (q : JoinedParams) : ContDiff ℝ ∞ (seedTrialOpFarWeight q) := by
  have h : ContDiff ℝ ∞ fun x : ℝ => 1 + q.ε * x := contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ContDiff.mul ?_ (contDiff_const.sub ((contDiff_seedTrialOpBlend q.K).comp h))
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (h.sub contDiff_const)).div_const _).sub contDiff_const)

theorem seedTrialOpFarWeight_eq_zero {q : JoinedParams} {x : ℝ}
    (h : 1 + q.ε * x ≤ 1 - 3 / 4 * q.ε ^ (1 / 8 : ℝ) ∨ 94 / 100 * q.K ≤ 1 + q.ε * x) :
    seedTrialOpFarWeight q x = 0 := by
  rcases h with h | h
  · rw [seedTrialOpFarWeight, waveActualLeft_eq_zero q.eps_pos h, zero_mul]
  · rw [seedTrialOpFarWeight, seedTrialOpBlend_eq_one q.K_pos h, sub_self, mul_zero]

theorem seedTrialOpFarWeight_eq_one {q : JoinedParams} {x : ℝ}
    (h₁ : 1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ 1 + q.ε * x) (h₂ : 1 + q.ε * x ≤ 91 / 100 * q.K) :
    seedTrialOpFarWeight q x = 1 := by
  rw [seedTrialOpFarWeight, waveActualLeft_eq_one q.eps_pos h₁,
    seedTrialOpBlend_eq_zero q.K_pos h₂, sub_zero, one_mul]

theorem seedTrialOpFarWeight_mem (q : JoinedParams) (x : ℝ) : seedTrialOpFarWeight q x ∈ Icc (0 : ℝ) 1 := by
  have h₁ : waveActualLeft q.ε (1 + q.ε * x) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h₂ : seedTrialOpBlend q.K (1 + q.ε * x) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  exact ⟨mul_nonneg h₁.1 (sub_nonneg.2 h₂.2),
    (mul_le_of_le_one_left (sub_nonneg.2 h₂.2) h₁.2).trans (sub_le_self _ h₂.1)⟩

/-- The open interval over which the coefficients of the outer prescription are defined. -/
@[expose] noncomputable def seedTrialOpFarSet (q : JoinedParams) : Set ℝ :=
  Ioo (-(3 / 20) / q.ε) ((q.K - 1) / q.ε)

theorem mem_seedTrialOpFarSet {q : JoinedParams} {x : ℝ} :
    x ∈ seedTrialOpFarSet q ↔ 17 / 20 < 1 + q.ε * x ∧ 1 + q.ε * x < q.K := by
  rw [seedTrialOpFarSet, Set.mem_Ioo, div_lt_iff₀ q.eps_pos, lt_div_iff₀ q.eps_pos, mul_comm x]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The cutoff vanishes near every point outside the interval. -/
theorem seedTrialOpFarWeight_support {q : JoinedParams} (hq : q.ε ^ (1 / 8 : ℝ) < 3 / 20) (x : ℝ) :
    x ∈ seedTrialOpFarSet q ∨ seedTrialOpFarWeight q =ᶠ[𝓝 x] 0 := by
  have hc : ContinuousAt (fun x : ℝ => 1 + q.ε * x) x := by fun_prop
  have hK := q.K_pos
  by_cases h₁ : 1 + q.ε * x ≤ 17 / 20
  · refine Or.inr ?_
    filter_upwards [hc.eventually (gt_mem_nhds
      (show 1 + q.ε * x < 1 - 3 / 4 * q.ε ^ (1 / 8 : ℝ) by linarith))] with y hy
    exact seedTrialOpFarWeight_eq_zero (Or.inl hy.le)
  by_cases h₂ : q.K ≤ 1 + q.ε * x
  · refine Or.inr ?_
    filter_upwards [hc.eventually (lt_mem_nhds
      (show 94 / 100 * q.K < 1 + q.ε * x by linarith))] with y hy
    exact seedTrialOpFarWeight_eq_zero (Or.inr (le_of_lt hy))
  · exact Or.inl (mem_seedTrialOpFarSet.2 ⟨not_le.1 h₁, not_le.1 h₂⟩)

/-- The derivatives of the cutoff are polynomially bounded. -/
theorem seedTrialOpFarPoly_weight (n k : ℕ) :
    JoinedLinearOrderPoly n (SeedTrialOpFar k) seedTrialOpFarWeight := by
  have two_le : ∀ q x, SeedTrialOpFar k q x → 2 ≤ q.ε⁻¹ := fun _ _ h => h.two_le_inv
  obtain ⟨D, -, hD⟩ := exists_smoothTransition_affine_jetLe n
  obtain ⟨N, hN⟩ := exists_nat_ge (40 ^ n * D)
  have hle (q : JoinedParams) (x : ℝ) (h : SeedTrialOpFar k q x) : 40 ^ n * D ≤ q.ε⁻¹ ^ N := by
    have h₁ : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    exact hN.trans (h₁.trans (pow_le_pow_left₀ zero_le_two h.two_le_inv N))
  have h₁ : JoinedLinearOrderPoly n (SeedTrialOpFar k) fun q x =>
      Real.smoothTransition (4 * (q.ε / q.ε ^ (1 / 8 : ℝ)) * x + 3) := ⟨N, fun q x h => (hD _ _ x 40 (by
    have h₂ : 0 < q.ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos q.eps_pos _
    have h₃ : q.ε ≤ q.ε ^ (1 / 8 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge q.eps_pos q.eps_lt_one.le
        (show (1 / 8 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h₄ : q.ε / q.ε ^ (1 / 8 : ℝ) ≤ 1 := (div_le_one h₂).2 h₃
    rw [abs_of_pos (mul_pos four_pos (div_pos q.eps_pos h₂))]
    linarith only [h₄]) (by norm_num)).mono (hle q x h)⟩
  have h₂ : JoinedLinearOrderPoly n (SeedTrialOpFar k) fun q x =>
      Real.smoothTransition (40 * (q.ε / q.K) * x + 40 * (1 / q.K - 91 / 100)) :=
    ⟨N, fun q x h => (hD _ _ x 40 (by
      have h₃ := h.range.four_le_K
      rw [abs_of_pos (mul_pos (by norm_num) (div_pos q.eps_pos q.K_pos)), ← mul_div_assoc,
        div_le_iff₀ q.K_pos]
      linarith only [h₃, q.eps_lt_one]) (by norm_num)).mono (hle q x h)⟩
  have h₃ : JoinedLinearOrderPoly n (SeedTrialOpFar k) fun _ _ => 1 :=
    .const (c := fun _ => 1) (a := 0) fun q x _ => by simp
  refine (h₁.mul two_le (h₃.sub two_le h₂)).congr fun q x _ => Eventually.of_forall fun y => ?_
  have h₄ : q.ε ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos q.eps_pos _).ne'
  change Real.smoothTransition _ * (1 - Real.smoothTransition _) = _
  congr 2
  · field_simp
    ring
  · congr 1
    ring

end NLW
