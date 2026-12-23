module

public import NLW.Scalar.LevelGapSignedSpacetime

import all NLW.Scalar.LevelGapSignedSpacetime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Absorbing the five physical error rows of the scalar level gap

Proof of Lemma 9.4 (scalar level gap). The signed error density of the weighted physical Hill energy
splits into five parts: the ordered Hill defects, the transport commutator, the slow Hill
derivative, the lower-order sources and the differentiated weight. This module integrates these five
parts on the common neighboring time tail when each part is bounded by a small multiple of the
principal Hill square plus a stage budget times the source density. The result is a conditional
absorption for the given constants and budgets: the signed-energy inequality and the five row
estimates are hypotheses, and the budgets may depend on `h`. Uniformity in `h` is not asserted here.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)

/-- Pointwise sum of five absorbable costs: if the small constants sum to at
most one half, minus the error is at most half the principal square plus the
stage budget times the density. -/
theorem neg_le_of_five_absorbed_costs {e sq ρ b : ℝ} {parts ε c : Fin 5 → ℝ}
    (he : e = ∑ k, parts k) (hεsum : ∑ k, ε k ≤ 1 / 2) (hsq : 0 ≤ sq) (hρ : 0 ≤ ρ)
    (hcost : ∀ k, |parts k| ≤ ε k * sq + c k * ρ) (hb : ∑ k, c k ≤ b) :
    -e ≤ 1 / 2 * sq + b * ρ := by
  rw [he, ← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ k, (ε k * sq + c k * ρ) :=
      Finset.sum_le_sum fun k _ ↦ (neg_le_abs _).trans (hcost k)
    _ = (∑ k, ε k) * sq + (∑ k, c k) * ρ := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hεsum hsq)
      (mul_le_mul_of_nonneg_right hb hρ)

/-- Proof of Lemma 9.4, scalar level gap: integrated absorption of the five physical error rows.
Each of the five error parts of the signed density is bounded by `ε k` times the principal Hill
square at the lower neighboring exponent plus the stage budget `D k` times the scheduled source
density, with `∑ k, ε k ≤ 1 / 2`. Then both neighboring principal squares are bounded on the common
active tail by twice the integrated stage budget. The constants `ε` and `D` are parameters of the
statement, bound after `h`; the signed-energy inequality and all five row estimates are hypotheses.
The absorption is conditional for the given budgets, and uniformity in `h` is not asserted. -/
theorem integral_scheduled_gap_signed_annular_squares_le_of_absorbed
    {A widths K : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (ht : ∀ i, 0 < widths i)
    {h δ γ a b C bphys : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 ≤ δ)
    {B : Fin 3 → ST → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    {V : ST → ℝ} (hV : ContDiff ℝ ∞ V)
    {Ω : Set ST} (w : weightedLevelCompactTests Ω)
    (hb : ∀ t > b, ∀ y, (t, y) ∉ tsupport (w : ST → ℝ))
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * (w : ST → ℝ) (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      ((w : ST → ℝ) ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (Az AstarQz Bz BQz u : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²)
    (Q Qslow Chi R : ℝ → GapL² →L[ℝ] GapL²)
    (kernels : ℕ → ST × Space → ℝ) (i j : ℕ) (hnear : j = i ∨ j = i + 1)
    (D : Fin 5 → ℕ → ℕ → ℝ) (hD : ∀ k i n, 0 ≤ D k i n)
    (ε : Fin 5 → ℝ) (hεsum : ∑ k, ε k ≤ 1 / 2) :
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let z : ℝ → GapL² := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
      spacetimeSchwartzSliceL2 p₂ t)
    let r := levelRamp (A i) (Real.sqrt (A i))
    let F := smoothLevel γ (δ / 32) A widths i
    let G := smoothLevel γ (δ / 32) A widths (i + 1)
    let W (t : ℝ) := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
    let W' (t : ℝ) := (2 * r t * deriv r t - r t ^ 2 * (2 * deriv F t + δ / 2)) *
      (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ))
    let e := physicalGapSignedError H r F δ z Az AstarQz Bz BQz u p Q Qslow Chi R
    let parts (t : ℝ) : Fin 5 → ℝ := ![
      W t * (H t)⁻¹ * (inner ℝ (z t) (AstarQz t - p 0 t) +
        inner ℝ (z t) (Q t (Az t) - p 1 t) -
        inner ℝ (z t) ((Chi t).adjoint (Chi t (z t)) - p 2 t) -
        inner ℝ (z t) ((R t).adjoint (R t (z t)) - p 3 t)),
      W t * inner ℝ (z t) (BQz t - Q t (Bz t)),
      W t * inner ℝ (z t) (Qslow t (z t)),
      W t * (inner ℝ (u t) (Q t (z t)) + inner ℝ (z t) (Q t (u t))),
      W' t * inner ℝ (z t) (Q t (z t))]
    let q := physicalLevelTestPairs H A kernels w
    let Wplus := weightedLevelFrequencyWeight hs widths K γ h δ C⁻¹
    let Wminus := weightedLevelFrequencyWeight hs widths K γ h δ C
    let X := fun x : ST ↦ levelWeightedOutput (levelDelayLog h δ x.1)
      (fun ξ ↦ Real.log (Wplus (x.1, ξ))) (q 0 x.1) x.2
    let Y := fun x : ST ↦ (Wminus x)⁻¹ •
      weightedLevelTestFourier (physicalLevelOperator B g V bphys w) x
    let density (t : ℝ) := H t ^ (1 / 4 : ℝ) *
      (lpNorm (fun ξ ↦ X (t, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (t, ξ)) 2 volume ^ 2)
    let S := {t | max j 1 ≤ N t}
    let μ := (volume : Measure ℝ).restrict (Ioi a)
    let square (J : ℝ → ℝ) (t : ℝ) := r t ^ 2 * Real.exp (-J t) ^ 2 *
      H t ^ (1 / 2 : ℝ) * (H t)⁻¹ * ‖Chi t (z t)‖ ^ 2
    IntervalIntegrable e volume a b →
    Continuous Chi →
    (∀ J ∈ ({F, G} : Set (ℝ → ℝ)), (∫ t in a..b, square J t) ≤ -(∫ t in a..b, e t)) →
    (∀ t > a, i < N t → ∀ k, |parts t k| ≤ ε k * square F t + D k i (N t) * density t) →
    ∀ J ∈ ({F, G} : Set (ℝ → ℝ)), Integrable (square J) (μ.restrict S) ∧
      (∫ t in S, square J t ∂μ) ≤
        2 * ∫ t in S, levelGapSignedStageBudget D (N t - 1) * density t ∂μ := by
  intro H N z r F G W W' e parts q Wplus Wminus X Y density S μ square he hChi henergy hcost
  have hnear' : j ≤ i + 1 := hnear.elim (fun h ↦ h ▸ Nat.le_succ i) le_of_eq
  obtain ⟨heTail, heEq⟩ := physical_gap_signed_error_integral_eq_neighbor_tail hs hmono hA hab
    w.property.1 hB hb p₁ p₂ hp₁ hp₂ Az AstarQz Bz BQz u p Q Qslow Chi R i j hnear' he
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hsq0 (J : ℝ → ℝ) (t : ℝ) : 0 ≤ square J t := by
    have hp := hHp t
    dsimp only [square]
    positivity
  have hsqTail (J : ℝ → ℝ) (hJ : J ∈ ({F, G} : Set (ℝ → ℝ))) :
      Integrable (square J) (μ.restrict S) ∧
        (∫ t in a..b, square J t) = ∫ t in S, square J t ∂μ := by
    have hsqInactive (t : ℝ) (_ht : t ∈ Ioi a) (ht : t ∉ S) : square J t = 0 := by
      have hN : N t ≤ i := by
        apply Nat.lt_succ_iff.mp
        exact (lt_of_not_ge ht).trans_le (max_le hnear' (Nat.succ_le_succ (Nat.zero_le i)))
      have hinactive : i ∉ sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs t := by
        rw [sourceActiveLevels_eq_range hs hmono, Finset.mem_range]
        exact not_lt_of_ge hN
      have hbefore : t ≤ A i - Real.sqrt (A i) :=
        le_of_not_gt fun h ↦ hinactive (mem_sourceActiveLevels.mpr h.le)
      have hr₀ : r t = 0 := levelRamp_eq_zero (Real.sqrt_pos.mpr (hA i)) hbefore
      simp only [square, hr₀, zero_pow (by decide : 2 ≠ 0), zero_mul]
    have hsqEnd (t : ℝ) (ht : b < t) : square J t = 0 := by
      have hz : z t = 0 := physical_gap_rows_eq_zero_of_time w.property.1 h δ t p₁ p₂ hp₁ hp₂
        hB (hb t ht)
      simp only [square, hz, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    have hJc : Continuous J := by
      rcases hJ with hJF | hJG
      · rw [hJF]
        exact (contDiff_smoothLevel _ _ _ _ _).continuous
      · rw [Set.mem_singleton_iff] at hJG
        rw [hJG]
        exact (contDiff_smoothLevel _ _ _ _ _).continuous
    have hsq := intervalIntegrable_scheduled_physical_gap_square (a := a) (b := b)
      (δ := δ) (r := r) hh (contDiff_levelRamp (A i) (Real.sqrt (A i))).continuous hJc
      p₁ p₂ Chi hChi
    exact level_gap_integral_eq_active_tail_of_support hab hsq hsqInactive hsqEnd
  have hi := integrable_scheduled_gap_source_density (K := K) (C := C) (γ := γ) (b := bphys)
    hs ht (fun k ↦ (hA k).le) hh hh₁ hδ ha hB hg hV w kernels
      (fun n ↦ levelGapSignedStageBudget D (n - 1))
  have hi' : Integrable (fun t ↦ levelGapSignedStageBudget D (N t - 1) * density t) μ := by
    convert hi using 1
    funext t
    dsimp only [density, H, N, q, Wplus, Wminus, X, Y]
    ring
  have hρ (t : ℝ) : 0 ≤ density t :=
    mul_nonneg (Real.rpow_nonneg (hHp t).le _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hpoint (t : ℝ) (hta : a < t) :
      -e t ≤ 1 / 2 * square F t + levelGapSignedStageBudget D (N t - 1) * density t := by
    by_cases ht : i < N t
    · have heParts : e t = ∑ k, parts t k := by
        simp only [e, physicalGapSignedError, parts, W, W', Fin.sum_univ_succ,
          Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
        ring
      have hstage : (∑ k, D k i (N t)) ≤ levelGapSignedStageBudget D (N t - 1) := by
        unfold levelGapSignedStageBudget
        rw [Nat.sub_add_cancel ((Nat.zero_le i).trans_lt ht)]
        exact Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hD k l (N t))
          (Finset.mem_range.mpr ht)
      exact neg_le_of_five_absorbed_costs heParts hεsum (hsq0 F t) (hρ t)
        (hcost t hta ht) hstage
    · have hinactive : i ∉ sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs t := by
        rw [sourceActiveLevels_eq_range hs hmono, Finset.mem_range]
        exact ht
      have hbefore : t ≤ A i - Real.sqrt (A i) :=
        le_of_not_gt fun h ↦ hinactive (mem_sourceActiveLevels.mpr h.le)
      have he0 : e t = 0 :=
        physical_gap_signed_error_eq_zero_before_start H F δ z Az AstarQz Bz BQz u p Q
          Qslow Chi R (Real.sqrt_pos.mpr (hA i)) hbefore
      rw [he0, neg_zero]
      exact add_nonneg (mul_nonneg (by norm_num) (hsq0 F t))
        (mul_nonneg (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hD k l _) (hρ t))
  have hFS := hsqTail F (Or.inl rfl)
  have hint (J : ℝ → ℝ) (hJ : J ∈ ({F, G} : Set (ℝ → ℝ))) :
      (∫ t in S, square J t ∂μ) ≤ 1 / 2 * (∫ t in S, square F t ∂μ) +
        ∫ t in S, levelGapSignedStageBudget D (N t - 1) * density t ∂μ := by
    have h₁ := henergy J hJ
    rw [(hsqTail J hJ).2, heEq, ← integral_neg] at h₁
    refine h₁.trans ?_
    rw [← integral_const_mul, ← integral_add (hFS.1.const_mul _) hi'.restrict]
    refine integral_mono_ae heTail.neg ((hFS.1.const_mul _).add hi'.restrict) ?_
    filter_upwards [ae_restrict_of_ae (s := S)
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)] with t hta
    exact hpoint t hta
  have hF := hint F (Or.inl rfl)
  intro J hJ
  refine ⟨(hsqTail J hJ).1, ?_⟩
  have hJ' := hint J hJ
  linarith

end NLW
