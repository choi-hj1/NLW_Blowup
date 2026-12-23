module

public import NLW.Scalar.NarrowPositivity
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Quantized narrow tests and transition estimates

The pointwise Hill comparison enters through a tested Gårding lower bound.
The two product estimates then control the squared localization norm and the
norm of a transition term factored through that localization.
-/

public section

open Set WithLp
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

section Operators

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positive pointwise difference, a tested Gårding bound, and operator-norm
product bounds yield the narrow localization and transition rates. The
operator for the scalar weight is symmetric in the real Hilbert pairing. -/
theorem narrow_quantized_norm_bounds
    (Op : (X → Mat) →ₗ[ℝ] (E →L[ℝ] E)) (G R T : X → Mat) (Q : X → ℝ) (Z : E)
    {H h c A Cg Cs Ct B M : ℝ}
    (hH : 0 < H) (hHh : H ≤ h) (hh : h ≤ 1) (hc : 0 < c)
    (hA : 0 ≤ A) (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs) (hCt : 0 ≤ Ct)
    (hZ : ‖Z‖ ≤ M) (hfactor : T = fun x => Q x • R x) :
    let Qm : X → Mat := fun x => Q x • (1 : Mat)
    let Qsq : X → Mat := fun x => Q x ^ 2 • (1 : Mat)
    let D := G - c • Qsq
    (∀ x, (D x).PosSemidef) →
    (LinearMap.IsSymmetric (Op Qm).toLinearMap) →
    |⟪Op G Z, Z⟫_ℝ| ≤ A * h ^ (1 / 2 : ℝ) →
    ((∀ x, (D x).PosSemidef) →
      -(Cg * H ^ (1 - 1 / 100 : ℝ) * ‖Z‖ ^ 2) ≤ ⟪Op D Z, Z⟫_ℝ) →
    ‖Op Qsq - (Op Qm).comp (Op Qm)‖ ≤ Cs * H ^ (1 - 2 / 100 : ℝ) →
    ‖Op R‖ ≤ B →
    ‖Op (fun x => Q x • R x) - (Op R).comp (Op Qm)‖ ≤ Ct * H ^ (1 - 2 / 100 : ℝ) →
    let K := (A + (Cg + c * Cs) * M ^ 2) / c
    ‖Op Qm Z‖ ^ 2 ≤ K * h ^ (1 / 2 : ℝ) ∧
      ‖Op T Z‖ ≤ (B * Real.sqrt K + Ct * M) * h ^ (1 / 4 : ℝ) := by
  intro Qm Qsq D hpos hsym htest hgard hsq hR hprod K
  have hh0 := hH.trans_le hHh
  have hM := (norm_nonneg Z).trans hZ
  have hB := (norm_nonneg (Op R)).trans hR
  have loss {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) : H ^ a ≤ h ^ b :=
    (Real.rpow_le_rpow_of_exponent_ge hH (hHh.trans hh) hab).trans
      (Real.rpow_le_rpow hH.le hHh hb)
  have hg := loss (a := 1 - 1 / 100) (b := 1 / 2) (by norm_num) (by norm_num)
  have hs := loss (a := 1 - 2 / 100) (b := 1 / 2) (by norm_num) (by norm_num)
  have ht := loss (a := 1 - 2 / 100) (b := 1 / 4) (by norm_num) (by norm_num)
  have hZsq := (sq_le_sq₀ (norm_nonneg Z) hM).2 hZ
  have hD : ⟪Op D Z, Z⟫_ℝ = ⟪Op G Z, Z⟫_ℝ - c * ⟪Op Qsq Z, Z⟫_ℝ := by
    rw [show D = G - c • Qsq from rfl, map_sub, map_smul]
    change ⟪Op G Z - c • Op Qsq Z, Z⟫_ℝ = _
    rw [inner_sub_left, real_inner_smul_left]
  have hcompare : c * ⟪Op Qsq Z, Z⟫_ℝ ≤ A * h ^ (1 / 2 : ℝ) +
      Cg * h ^ (1 / 2 : ℝ) * M ^ 2 := by
    have hgarding := hgard hpos
    rw [hD] at hgarding
    have herror := mul_le_mul (mul_le_mul_of_nonneg_left hg hCg) hZsq (sq_nonneg _)
      (mul_nonneg hCg (Real.rpow_nonneg hh0.le _))
    linarith only [hgarding, herror, (le_abs_self _).trans htest]
  let L := Op Qsq - (Op Qm).comp (Op Qm)
  have hL : -⟪L Z, Z⟫_ℝ ≤ Cs * h ^ (1 / 2 : ℝ) * M ^ 2 := by
    calc
      -⟪L Z, Z⟫_ℝ ≤ |⟪L Z, Z⟫_ℝ| := neg_le_abs _
      _ ≤ ‖L Z‖ * ‖Z‖ := by
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (L Z) Z
      _ ≤ ‖L‖ * ‖Z‖ ^ 2 := by
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (L.le_opNorm Z) (norm_nonneg Z)
      _ ≤ Cs * h ^ (1 / 2 : ℝ) * M ^ 2 :=
        mul_le_mul (hsq.trans (mul_le_mul_of_nonneg_left hs hCs)) hZsq (sq_nonneg _)
          (mul_nonneg hCs (Real.rpow_nonneg hh0.le _))
  have hL_eq : ⟪L Z, Z⟫_ℝ = ⟪Op Qsq Z, Z⟫_ℝ - ‖Op Qm Z‖ ^ 2 := by
    change ⟪Op Qsq Z - Op Qm (Op Qm Z), Z⟫_ℝ = _
    rw [inner_sub_left]
    have hsym' := hsym (Op Qm Z) Z
    change ⟪Op Qm (Op Qm Z), Z⟫_ℝ = ⟪Op Qm Z, Op Qm Z⟫_ℝ at hsym'
    rw [hsym', real_inner_self_eq_norm_sq]
  have hlocal : ‖Op Qm Z‖ ^ 2 ≤ K * h ^ (1 / 2 : ℝ) := by
    dsimp only [K]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    rw [hL_eq] at hL
    have hscaled := mul_le_mul_of_nonneg_left hL hc.le
    linarith only [hscaled, hcompare]
  have hK : 0 ≤ K := div_nonneg
    (add_nonneg hA (mul_nonneg (add_nonneg hCg (mul_nonneg hc.le hCs)) (sq_nonneg _))) hc.le
  have hpower : (h ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = h ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hh0.le]
    norm_num
  have hlocal' : ‖Op Qm Z‖ ≤ Real.sqrt K * h ^ (1 / 4 : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg hh0.le _))).1
    rwa [mul_pow, Real.sq_sqrt hK, hpower]
  refine ⟨hlocal, ?_⟩
  rw [hfactor]
  let L := Op (fun x => Q x • R x) - (Op R).comp (Op Qm)
  have hsum : Op (fun x => Q x • R x) Z = Op R (Op Qm Z) + L Z := by
    change _ = Op R (Op Qm Z) + (Op (fun x => Q x • R x) Z - Op R (Op Qm Z))
    rw [add_comm, sub_add_cancel]
  have hLZ : ‖L Z‖ ≤ Ct * h ^ (1 / 4 : ℝ) * M :=
    (L.le_opNorm Z).trans
      (mul_le_mul (hprod.trans (mul_le_mul_of_nonneg_left ht hCt)) hZ (norm_nonneg _)
        (mul_nonneg hCt (Real.rpow_nonneg hh0.le _)))
  rw [hsum]
  calc
    _ ≤ ‖Op R (Op Qm Z)‖ + ‖L Z‖ := norm_add_le _ _
    _ ≤ B * (Real.sqrt K * h ^ (1 / 4 : ℝ)) + Ct * h ^ (1 / 4 : ℝ) * M :=
      add_le_add ((Op R).le_opNorm (Op Qm Z) |>.trans
        (mul_le_mul hR hlocal' (norm_nonneg _) hB)) hLZ
    _ = _ := by ring

/-- The simultaneous Hill symbol gives the pointwise hypothesis for the tested
Gårding bound in `narrow_quantized_norm_bounds`. The frequencies and angles
may vary over any phase space on which the symbols are defined. -/
theorem narrow_hill_quantized_norm_bounds
    {ι : Type*} (s : Finset ι) (Op : (X → Mat) →ₗ[ℝ] (E →L[ℝ] E))
    (k θ : X → ℝ) {V : ℝ → ℝ} {S : ι → ℝ → ℝ → Mat} {n w : ι → ℝ}
    (χ : ℝ → ℝ) (ψ : ι → ℝ) (hχ : ∀ r, 3 ≤ |r| → χ r = 0)
    (hw : ∀ j ∈ s, 0 < w j)
    (hdisj : (↑s : Set ι).Pairwise fun i j =>
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    (R T : X → Mat) (Z : E) {H h c A Cg Cs Ct B M : ℝ}
    (hgap : ∀ x j, j ∈ s → k x ∈ Icc (n j - 4 * w j) (n j + 4 * w j) →
      DifferentiableAt ℝ (S j (k x)) (θ x) ∧ (∀ t, (S j (k x) t).IsSymm) ∧
      ∀ v : Fin 2 → ℝ, c * w j * ‖toLp 2 v‖ ^ 2 ≤
        v ⬝ᵥ (hillFormCovariantDerivative V (S j (k x)) (k x) (θ x) *ᵥ v))
    (hH : 0 < H) (hHh : H ≤ h) (hh : h ≤ 1) (hc : 0 < c)
    (hA : 0 ≤ A) (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs) (hCt : 0 ≤ Ct)
    (hZ : ‖Z‖ ≤ M) :
    let χj := fun x j => χ ((k x - n j) / w j)
    let Q := fun x => ∑ j ∈ s, ψ j / w j ^ 2 * χj x j
    let G := fun x => ∑ j ∈ s, (ψ j ^ 2 / w j ^ 5 * χj x j ^ 2) •
      hillFormCovariantDerivative V (S j (k x)) (k x) (θ x)
    let Qm := fun x => Q x • (1 : Mat)
    let Qsq := fun x => Q x ^ 2 • (1 : Mat)
    let D := G - c • Qsq
    T = (fun x => Q x • R x) →
    (LinearMap.IsSymmetric (Op Qm).toLinearMap) →
    |⟪Op G Z, Z⟫_ℝ| ≤ A * h ^ (1 / 2 : ℝ) →
    ((∀ x, (D x).PosSemidef) →
      -(Cg * H ^ (1 - 1 / 100 : ℝ) * ‖Z‖ ^ 2) ≤ ⟪Op D Z, Z⟫_ℝ) →
    ‖Op Qsq - (Op Qm).comp (Op Qm)‖ ≤ Cs * H ^ (1 - 2 / 100 : ℝ) →
    ‖Op R‖ ≤ B →
    ‖Op (fun x => Q x • R x) - (Op R).comp (Op Qm)‖ ≤ Ct * H ^ (1 - 2 / 100 : ℝ) →
    let K := (A + (Cg + c * Cs) * M ^ 2) / c
    ‖Op Qm Z‖ ^ 2 ≤ K * h ^ (1 / 2 : ℝ) ∧
      ‖Op T Z‖ ≤ (B * Real.sqrt K + Ct * M) * h ^ (1 / 4 : ℝ) := by
  intro χj Q G Qm Qsq D hfactor
  apply narrow_quantized_norm_bounds Op G R T Q Z hH hHh hh hc hA hCg hCs hCt hZ hfactor
  intro x
  simpa only [D, Pi.sub_apply, Pi.smul_apply, G, Qsq, Q, χj, smul_smul, smul_eq_mul] using
    narrow_hill_sum_posSemidef s χ ψ hχ hw hdisj (hgap x)

end Operators

/-- On disjoint narrow strips, the sum of the transition terms factors through
the simultaneous weight. The quotient is obtained by multiplying each term
by the square of its width, and its bound is independent of the number of
active gaps. The terms can be scalar or vector valued. -/
theorem narrow_transition_sum_factor_and_bound {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {n w ψ : ι → ℝ} (χ : ℝ → ℝ) (T : ι → F) {k C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hχ : ∀ r, 3 ≤ |r| → χ r = 0) (hχ_one : ∀ r, |r| ≤ 2 → χ r = 1)
    (hw : ∀ j ∈ s, 0 < n j ∧ 0 < w j ∧ w j ≤ 1 ∧ w j ≤ C / n j)
    (hdisj : (↑s : Set ι).Pairwise fun i j =>
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    (hT : ∀ j ∈ s, T j ≠ 0 →
      |k - n j| ≤ w j ∧ ψ j = 1 ∧ ‖T j‖ ≤ D * (k / w j)) :
    let Q := ∑ j ∈ s, ψ j / w j ^ 2 * χ ((k - n j) / w j)
    let R := ∑ j ∈ s, w j ^ 2 • T j
    (∑ j ∈ s, T j) = Q • R ∧ ‖R‖ ≤ D * (C + 1) := by
  classical
  intro Q R
  have hmem (j : ι) (hj : j ∈ s) (hnear : |k - n j| ≤ 3 * w j) :
      k ∈ Icc (n j - 4 * w j) (n j + 4 * w j) := by
    obtain ⟨hl, hr⟩ := abs_le.mp hnear
    exact ⟨by linarith only [hl, (hw j hj).2.1], by linarith only [hr, (hw j hj).2.1]⟩
  by_cases hactive : ∃ j ∈ s, T j ≠ 0
  · obtain ⟨j, hj, hjT⟩ := hactive
    obtain ⟨hn, hwj, hw₁, hwC⟩ := hw j hj
    obtain ⟨hstrip, hψ, hbound⟩ := hT j hj hjT
    have hjk := hmem j hj (by linarith only [hstrip, hwj])
    have hχj : χ ((k - n j) / w j) = 1 := by
      apply hχ_one
      rw [abs_div, abs_of_pos hwj, div_le_iff₀ hwj]
      linarith only [hstrip, hwj]
    have hTzero (i : ι) (hi : i ∈ s) (hij : i ≠ j) : T i = 0 := by
      by_contra hne
      have histrip := (hT i hi hne).1
      exact Set.disjoint_left.mp (hdisj hi hj hij)
        (hmem i hi (by linarith only [histrip, (hw i hi).2.1])) hjk
    have hχzero (i : ι) (hi : i ∈ s) (hij : i ≠ j) : χ ((k - n i) / w i) = 0 := by
      apply hχ
      rw [abs_div, abs_of_pos (hw i hi).2.1, le_div_iff₀ (hw i hi).2.1]
      by_contra! hnear
      exact Set.disjoint_left.mp (hdisj hi hj hij) (hmem i hi hnear.le) hjk
    have hQ : Q = (w j ^ 2)⁻¹ := by
      dsimp only [Q]
      rw [Finset.sum_eq_single_of_mem j hj (fun i hi hij => by rw [hχzero i hi hij, mul_zero]),
        hψ, hχj, mul_one, one_div]
    have hR : R = w j ^ 2 • T j := by
      exact Finset.sum_eq_single_of_mem j hj (fun i hi hij => by rw [hTzero i hi hij, smul_zero])
    constructor
    · rw [Finset.sum_eq_single_of_mem j hj hTzero, hQ, hR, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero _ hwj.ne'), one_smul]
    · rw [hR, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm]
      simpa only [div_inv_eq_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))] using
        (narrow_transition_quotient_le (T := ‖T j‖) hn hwj hw₁ hwC hstrip hD
          (by rwa [abs_of_nonneg (norm_nonneg _)]))
  · have hz (j : ι) (hj : j ∈ s) : T j = 0 :=
      not_ne_iff.mp (fun hne => hactive ⟨j, hj, hne⟩)
    have hR : R = 0 := Finset.sum_eq_zero fun j hj => by rw [hz j hj, smul_zero]
    rw [Finset.sum_eq_zero hz, hR, smul_zero, norm_zero]
    exact ⟨rfl, mul_nonneg hD (add_nonneg hC zero_le_one)⟩

end NLW
