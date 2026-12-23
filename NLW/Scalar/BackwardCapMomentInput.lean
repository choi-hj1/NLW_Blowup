module

public import NLW.Scalar.BackwardCapSecond
public import NLW.Scalar.BackwardGrowingMoments

import all NLW.Scalar.BackwardPhysicalMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Time-dependent moments in the capped wave equations

The leading commutator uses only uniform low moments. At the preceding cap,
the growing moments of the drift and metric are controlled by a common
power of the reciprocal time scale.
-/

public section

open MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "ST" => ℝ × Space

/-- The reciprocal-scale exponent that pays for the degree-(k+4) drift
moment and the degree-(k+3) metric moment at cap step k. -/
@[expose] noncomputable def backwardCapMomentExponent (k : ℕ) : ℝ :=
  ((k + 7 : ℕ) : ℝ) / 2

/-- The preceding-cap exponent is nonnegative. -/
theorem backwardCapMomentExponent_nonneg (k : ℕ) : 0 ≤ backwardCapMomentExponent k := by
  unfold backwardCapMomentExponent
  positivity

/-- The preceding-cap time weight is continuous for a positive continuous scale. -/
theorem continuous_backwardCapMomentWeight {H : ℝ → ℝ}
    (hc : Continuous H) (hp : ∀ t, 0 < H t) (k : ℕ) :
    Continuous (fun t ↦ H t ^ (-backwardCapMomentExponent k)) :=
  hc.rpow_const fun t ↦ Or.inl (hp t).ne'

private theorem cap_moment_weight_compare {H : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (k : ℕ) :
    H ^ (-((k + 6 : ℕ) : ℝ) / 2) ≤ H ^ (-backwardCapMomentExponent k) := by
  apply Real.rpow_le_rpow_of_exponent_ge hH hH₁
  have h : ((k + 6 : ℕ) : ℝ) ≤ ((k + 7 : ℕ) : ℝ) := by exact_mod_cast (show k + 6 ≤ k + 7 by omega)
  unfold backwardCapMomentExponent
  linarith only [h]

/-- Uniform low moments and growing higher moments give the two separated
coefficient commutator bounds for every cap radius and every cap step. -/
theorem exists_backwardCapMomentInput
    (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {T : Set ℝ} {H : ℝ → ℝ} (hH : ∀ t ∈ T, 0 < H t ∧ H t ≤ 1)
    {Mβ Mg : ℝ} (hMβ : 0 ≤ Mβ) (hMg : 0 ≤ Mg)
    (hβlo : ∀ t ∈ T, ∀ i, backwardBesselMoment 3 ((β i).profile t) ≤ Mβ)
    (hglo : ∀ t ∈ T, ∀ i j, backwardBesselMoment 2 ((g i j).profile t) ≤ Mg)
    (hβhi : ∀ i s, ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ T,
      backwardBesselMoment s ((β i).profile t) ≤ D * H t ^ (-((s.natAbs + 3 : ℕ) : ℝ) / 2))
    (hghi : ∀ i j s, ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ T,
      backwardBesselMoment s ((g i j).profile t) ≤ D * H t ^ (-((s.natAbs + 3 : ℕ) : ℝ) / 2)) :
    ∃ Lβ Hβ Lg Hg : ℕ → ℝ,
      (∀ k, 0 ≤ Lβ k ∧ 0 ≤ Hβ k ∧ 0 ≤ Lg k ∧ 0 ≤ Hg k) ∧
      ∀ (k : ℕ) (ρ : ℝ), 1 ≤ ρ → ∀ t ∈ T,
      let P := backwardCapMap ρ (k + 1)
      let Q := backwardCapMap ρ k
      let q := H t ^ (-backwardCapMomentExponent k)
      (∀ s : ℤ, 0 ≤ s → s ≤ 2 → ∀ i (u : L²),
        ‖backwardCapCommutator P (backwardBesselCoefficient s 0 ((β i).profile t)) u‖ ≤
          backwardCapInputBound P Q (Lβ k) (Hβ k * q) u) ∧
      (∀ i j (u : L²),
        ‖backwardCapCommutator P (backwardBesselCoefficient 1 0 ((g i j).profile t)) u‖ ≤
          backwardCapInputBound P Q (Lg k) (Hg k * q) u) := by
  choose Dβ hDβ hβ using fun (k : ℕ) (i : Fin 3) ↦ hβhi i ((k + 4 : ℕ) : ℤ)
  choose Dg hDg hg using fun (k : ℕ) (i j : Fin 3) ↦ hghi i j ((k + 3 : ℕ) : ℤ)
  let Lβ (k : ℕ) := backwardCapCoefficientFactor 2 k * Mβ
  let Lg (k : ℕ) := backwardCapCoefficientFactor 1 k * Mg
  let Hβ (k : ℕ) := backwardCapCoefficientFactor 2 k * (∑ i, Dβ k i)
  let Hg (k : ℕ) := backwardCapCoefficientFactor 1 k * (∑ i, ∑ j, Dg k i j)
  have hβsum (k : ℕ) : 0 ≤ ∑ i, Dβ k i := Finset.sum_nonneg fun i _ ↦ hDβ k i
  have hgsum (k : ℕ) : 0 ≤ ∑ i, ∑ j, Dg k i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hDg k i j
  refine ⟨Lβ, Hβ, Lg, Hg, fun k ↦ ?_, ?_⟩
  · have hnonneg (s : ℕ) : 0 ≤ backwardCapCoefficientFactor s k := by
      unfold backwardCapCoefficientFactor
      positivity
    exact ⟨mul_nonneg (hnonneg 2) hMβ, mul_nonneg (hnonneg 2) (hβsum k),
      mul_nonneg (hnonneg 1) hMg, mul_nonneg (hnonneg 1) (hgsum k)⟩
  · intro k ρ hρ t ht
    obtain ⟨hHp, hHle⟩ := hH t ht
    let q := H t ^ (-backwardCapMomentExponent k)
    have hqEq : H t ^ (-((k + 7 : ℕ) : ℝ) / 2) = q := by
      rw [show q = H t ^ (-backwardCapMomentExponent k) from rfl, backwardCapMomentExponent, neg_div]
    have hβ' (i : Fin 3) :
        backwardBesselMoment ((k + 4 : ℕ) : ℤ) ((β i).profile t) ≤ (∑ j, Dβ k j) * q := by
      have h := hβ k i t ht
      simp only [Int.natAbs_natCast, Nat.add_assoc, show 4 + 3 = 7 by decide, hqEq] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ hDβ k j) (Finset.mem_univ i))
        (Real.rpow_nonneg hHp.le _))
    have hg' (i j : Fin 3) :
        backwardBesselMoment ((k + 3 : ℕ) : ℤ) ((g i j).profile t) ≤ (∑ i, ∑ j, Dg k i j) * q := by
      have h := hg k i j t ht
      simp only [Int.natAbs_natCast, Nat.add_assoc, show 3 + 3 = 6 by decide] at h
      have hsum : Dg k i j ≤ ∑ i, ∑ j, Dg k i j :=
        (Finset.single_le_sum (fun k' _ ↦ hDg k i k') (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hDg k i' j')
            (Finset.mem_univ i))
      have hq := cap_moment_weight_compare hHp hHle k
      exact h.trans (mul_le_mul hsum hq (Real.rpow_nonneg hHp.le _) (hgsum k))
    have hinputs := backwardCapCoefficient_commutator_inputs hρ k
      (fun i ↦ (β i).profile t) (fun i j ↦ (g i j).profile t)
      (hβlo t ht) hβ' (hglo t ht) hg'
    simpa only [Lβ, Lg, Hβ, Hg, ← mul_assoc, q] using hinputs

/-- For an existing Fourier realization of a real compact remainder, growing
spatial jets of the physical coefficient imply growing moments of that same
profile. The time-derivative profile needs no higher jet bounds for this use. -/
theorem backwardBesselMoment_grows_of_physical_match
    {C : ST → ℝ} {c : ℝ → ℝ} {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ}
    {J : ℕ → ℝ} (hC : ContDiff ℝ ∞ C) (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → C (t, x) = c t)
    (f : BackwardBesselCoefficientFamily)
    (hf : ∀ t x, backwardBesselPhysicalCoefficient (f.constant t) (f.profile t) x = (C (t, x) : ℂ))
    (hH : ∀ t ∈ T, 0 < H t ∧ H t ≤ 1) (hJ : ∀ n, 0 ≤ J n)
    (hjet : ∀ t ∈ T, ∀ n : ℕ, ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ C (t, y) - c t) x‖ ≤ J n * H t ^ (-(n : ℝ) / 2))
    (s : ℤ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ T,
      backwardBesselMoment s (f.profile t) ≤
        D * H t ^ (-((s.natAbs + 3 : ℕ) : ℝ) / 2) := by
  have hc (t : ℝ) : f.constant t = (c t : ℂ) :=
    physical_constant_of_match hK (fun x hx ↦ by rw [hf, hs t x hx])
  have hprof (t : ℝ) : (f.profile t : Space → ℂ) = 𝓕 (fun x ↦ (↑(C (t, x) - c t) : ℂ)) := by
    have he : (⇑(𝓕⁻ (f.profile t) : S)) = (fun x ↦ (↑(C (t, x) - c t) : ℂ)) := by
      funext x
      have hx := hf t x
      rw [backwardBesselPhysicalCoefficient, hc, add_comm] at hx
      rw [Complex.ofReal_sub, eq_sub_iff_add_eq]
      exact hx
    rw [← he, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  let j := s.natAbs + 1
  let M := max (J 0) (J (j + 2))
  have hM : 0 ≤ M := (hJ 0).trans (le_max_left _ _)
  have hD : 0 ≤ backwardPhysicalMomentConstant j K * M :=
    mul_nonneg (physical_moment_constant_nonneg j K) hM
  refine ⟨backwardPhysicalMomentConstant j K * M, hD, fun t ht ↦ ?_⟩
  let q := H t ^ (-((j + 2 : ℕ) : ℝ) / 2)
  have hq : 0 ≤ q := Real.rpow_nonneg (hH t ht).1.le _
  have h0q : H t ^ (-(0 : ℝ) / 2) ≤ q := by
    apply Real.rpow_le_rpow_of_exponent_ge (hH t ht).1 (hH t ht).2
    have hj : 0 ≤ ((j + 2 : ℕ) : ℝ) := by positivity
    linarith only [hj]
  have hz (x : Space) : ‖iteratedFDeriv ℝ 0 (fun y ↦ C (t, y) - c t) x‖ ≤ M * q := by
    have h := hjet t ht 0 x
    simp only [Nat.cast_zero] at h
    exact h.trans (mul_le_mul (le_max_left _ _) h0q (Real.rpow_nonneg (hH t ht).1.le _) hM)
  have hJq (x : Space) : ‖iteratedFDeriv ℝ (j + 2) (fun y ↦ C (t, y) - c t) x‖ ≤ M * q :=
    (hjet t ht (j + 2) x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)
  have hfsp : ContDiff ℝ ∞ (fun x : Space ↦ C (t, x) - c t) :=
    (hC.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const
  have hm := (backwardBesselMoment_and_derivative_le_of_real_compact_remainder j hK
    (mul_nonneg hM hq) hfsp (fun x hx ↦ sub_eq_zero.mpr (hs t x hx)) (hprof t) hz hJq s le_rfl).1
  simpa only [j, q, mul_assoc] using hm

end NLW
