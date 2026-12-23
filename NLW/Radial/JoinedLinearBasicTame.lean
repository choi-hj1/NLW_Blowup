module

public import NLW.Radial.JoinedLinearBasicWave
public import NLW.Radial.JoinedHighOrderActualJets

import NLW.Radial.JoinedLinearBridgeMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coefficients with bounded derivatives in the basic estimate

Proposition 5.7, step 4 of the proof. The derivatives of order at most `20` of a radial coefficient
are the ordinary derivatives of its profile. The product of a coefficient with a radial cutoff whose
derivatives are bounded by `D` is bounded by `2 ^ 20 D` times the bound of the coefficient. The jets
of the cutoffs in `κ / K` are bounded by a numerical constant.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The jets of the cutoffs in `κ / K` are bounded by a numerical constant. -/
theorem exists_joinedLinearBand_jetLe : ∃ D : ℝ, 1 ≤ D ∧ ∀ (a b ε K x : ℝ), 0 ≤ ε → ε ≤ K →
    JoinedJetLe 20 (fun x => joinedLinearBand a b ((1 + ε * x) / K)) x D := by
  obtain ⟨D, hD₁, hD⟩ := exists_smoothTransition_affine_jetLe 20
  have hDK : (1 : ℝ) ≤ 10 ^ 20 * D := one_le_mul_of_one_le_of_one_le (by norm_num) hD₁
  refine ⟨2 ^ 20 * ((10 ^ 20 * D) * (10 ^ 20 * D)), one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le hDK hDK), fun a b ε K x hε hK => ?_⟩
  have hs : |10 * (ε / K)| ≤ 10 := by
    have h₁ : 0 ≤ ε / K := div_nonneg hε (hε.trans hK)
    have h₂ : ε / K ≤ 1 := div_le_one_of_le₀ hK (hε.trans hK)
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h₁ := hD (10 * (ε / K)) (10 * (1 / K - a)) x 10 hs (by norm_num)
  have h₂ := hD (-(10 * (ε / K))) (10 * (b - 1 / K)) x 10 (by rwa [abs_neg]) (by norm_num)
  refine (h₁.mul h₂).congr (Eventually.of_forall fun t => ?_)
  change Real.smoothTransition (10 * ((1 + ε * t) / K - a)) *
    Real.smoothTransition (10 * (b - (1 + ε * t) / K)) = _
  congr 2 <;> ring

/-- The jets of the cutoff of the small operator are bounded by a numerical constant. -/
theorem exists_joinedShellErrorCutoff_jetLe : ∃ D : ℝ, 1 ≤ D ∧ ∀ (ε K x : ℝ), 0 ≤ ε → ε ≤ K →
    JoinedJetLe 20 (fun x => joinedShellErrorCutoff K (1 + ε * x)) x D := by
  obtain ⟨D, hD₁, hD⟩ := exists_smoothTransition_affine_jetLe 20
  have hDK : (1 : ℝ) ≤ 5 ^ 20 * D := one_le_mul_of_one_le_of_one_le (by norm_num) hD₁
  refine ⟨1 + 5 ^ 20 * D, by linarith, fun ε K x hε hK => ?_⟩
  have hs : |5 * (ε / K)| ≤ 5 := by
    have h₁ : 0 ≤ ε / K := div_nonneg hε (hε.trans hK)
    have h₂ : ε / K ≤ 1 := div_le_one_of_le₀ hK (hε.trans hK)
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h₁ := hD (5 * (ε / K)) (5 * ((1 - 11 * K / 10) / K)) x 5 hs (by norm_num)
  refine ((JoinedJetLe.const (c := 1) (A := 1) (by norm_num)).sub h₁).congr
    (Eventually.of_forall fun t => ?_)
  change 1 - Real.smoothTransition ((1 + ε * t - 11 * K / 10) / (K / 5)) = _
  congr 2
  ring

theorem derivationWord_radialFunction (S : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {a : List (Fin 2 ⊕ Fin 3)} (ha : a ≠ []) :
    derivationWord (joinedSmoothLetter S) a (joinedSmoothRadialFunction g hg) = 0 := by
  induction a with
  | nil => exact absurd rfl ha
  | cons j b ih =>
    rw [derivationWord_cons]
    rcases b with _ | ⟨k, b⟩
    · exact joinedSmoothLetter_radialFunction S j g hg
    · rw [ih (List.cons_ne_nil k b), map_zero]

theorem derivationWord_mem_smallPeriodic (S : ℝ) (a : List (Fin 2 ⊕ Fin 3)) {g : Smooth}
    (hg : g ∈ smallPeriodic) : derivationWord (joinedSmoothLetter S) a g ∈ smallPeriodic := by
  induction a with
  | nil => exact hg
  | cons j b ih => exact letter_mem_smallPeriodic S j ih

theorem derivationPower_mem_smallPeriodic (n : ℕ) {g : Smooth} (hg : g ∈ smallPeriodic) :
    derivationPower joinedSmoothRadial n g ∈ smallPeriodic := by
  induction n with
  | zero => exact hg
  | succ n ih => exact radial_mem_smallPeriodic ih

namespace JoinedParams

variable {q : JoinedParams} {c : Smooth} {b D : ℝ}

/-- A radial coefficient with bounded jets. -/
theorem basicTame_radialFunction {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ x, ∀ i ≤ 20, |iteratedDeriv i g x| ≤ b) :
    q.BasicTame (joinedSmoothRadialFunction g hg) b := by
  refine ⟨radialFunction_mem_smallPeriodic hg, fun a n hn z _ => ?_⟩
  by_cases ha : a = []
  · subst ha
    rw [derivationWord_nil, derivationPower_radialFunction_apply]
    exact h _ n (by simpa using hn)
  · rw [derivationWord_radialFunction q.S hg ha, map_zero]
    change |(0 : ℝ)| ≤ b
    rw [abs_zero]
    exact (abs_nonneg _).trans (h 0 0 (Nat.zero_le _))

/-- The product with a radial coefficient. -/
theorem BasicTame.radial_mul (h : q.BasicTame c b) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hD : ∀ x, ∀ i ≤ 20, |iteratedDeriv i g x| ≤ D) :
    q.BasicTame (joinedSmoothRadialFunction g hg * c) (2 ^ 20 * (D * b)) := by
  have hb := h.nonneg
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0 0 (Nat.zero_le _))
  refine ⟨mul_mem (radialFunction_mem_smallPeriodic hg) h.1, fun a n hn z hz => ?_⟩
  rw [derivationWord_const_mul (fun j => joinedSmoothLetter_radialFunction q.S j g hg),
    derivationPower_mul]
  have hsum (s : Finset (ℕ × ℕ)) (u : ℕ × ℕ → Smooth) :
      ((∑ i ∈ s, u i : Smooth) : Outer → ℝ) z = ∑ i ∈ s, (u i : Outer → ℝ) z := by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rw [hsum]
  have hterm : ∀ i ∈ Finset.antidiagonal n, |((n.choose i.1 • (derivationPower joinedSmoothRadial i.1
      (joinedSmoothRadialFunction g hg) * derivationPower joinedSmoothRadial i.2
        (derivationWord (joinedSmoothLetter q.S) a c)) : Smooth) : Outer → ℝ) z| ≤
          n.choose i.1 * (D * b) := fun i hi => by
    have hin := Finset.mem_antidiagonal.1 hi
    rw [AddSubmonoidClass.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    change |(derivationPower joinedSmoothRadial i.1 (joinedSmoothRadialFunction g hg) : Outer → ℝ) z *
      _| ≤ _
    rw [abs_mul, derivationPower_radialFunction_apply]
    exact mul_le_mul (hD _ _ (by omega)) (h.2 a i.2 (by omega) z hz) (abs_nonneg _) hD₀
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h₁ : ∑ k ∈ Finset.range n.succ, ((n.choose k : ℕ) : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [h₁]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (mul_nonneg hD₀ hb)

theorem BasicTame.mono {b' : ℝ} (h : q.BasicTame c b) (hb : b ≤ b') : q.BasicTame c b' :=
  ⟨h.1, fun a n hn z hz => (h.2 a n hn z hz).trans hb⟩

theorem BasicTame.smul (h : q.BasicTame c b) {r : ℝ} (hr : |r| ≤ 1) : q.BasicTame (r • c) b := by
  refine ⟨smallPeriodic.smul_mem h.1 r, fun a n hn z hz => ?_⟩
  rw [map_smul, map_smul]
  change |r * _| ≤ b
  rw [abs_mul]
  exact (mul_le_mul hr (h.2 a n hn z hz) (abs_nonneg _) zero_le_one).trans_eq (one_mul b)

end JoinedParams

end NLW
