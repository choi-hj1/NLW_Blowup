module

public import NLW.Angular.ConeCutoff
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Derivative bounds for exterior homogeneous symbols

Positive dilation preserves the exterior scaling law after differentiation, with the
degree lowered by the number of derivatives. Compactness gives global symbol bounds.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Homogeneity of degree `d` under positive dilations with both endpoints outside
the closed ball of radius `R`. -/
@[expose] def ExteriorHomogeneous (f : E → F) (R d : ℝ) : Prop :=
  ∀ (x : E) (t : ℝ), 0 < t → R < ‖x‖ → R < ‖t • x‖ → f (t • x) = t ^ d • f x

/-- The (n)-th Fréchet derivative has exterior homogeneity of degree `d - n`. -/
theorem ExteriorHomogeneous.iteratedFDeriv_homogeneous {f : E → F} {R d : ℝ}
    (h : ExteriorHomogeneous f R d) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ExteriorHomogeneous (iteratedFDeriv ℝ n f) R (d - n) := by
  intro x t ht hx htx
  have hs : Continuous (fun y : E ↦ t • y) := continuous_const.smul continuous_id
  have h₁ : ∀ᶠ y : E in 𝓝 x, R < ‖y‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  have h₂ : ∀ᶠ y : E in 𝓝 x, R < ‖t • y‖ :=
    (isOpen_lt continuous_const hs.norm).mem_nhds htx
  have heq : (fun y ↦ f (t • y)) =ᶠ[𝓝 x] (fun y ↦ t ^ d • f y) := by
    filter_upwards [h₁, h₂] with y hy hty
    exact h y t ht hy hty
  have hfn : ContDiff ℝ n f := hf.of_le (by simp)
  have hd := (heq.iteratedFDeriv ℝ n).eq_of_nhds
  rw [iteratedFDeriv_comp_const_smul t hfn,
    iteratedFDeriv_const_smul_apply' hfn.contDiffAt] at hd
  change t ^ n • iteratedFDeriv ℝ n f (t • x) = t ^ d • iteratedFDeriv ℝ n f x at hd
  change iteratedFDeriv ℝ n f (t • x) = t ^ (d - (n : ℝ)) • iteratedFDeriv ℝ n f x
  rw [Real.rpow_sub ht, Real.rpow_natCast, div_eq_inv_mul, ← smul_smul, ← hd, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero n ht.ne'), one_smul]

/-- On a finite-dimensional domain, exterior homogeneity gives the global all-orders
symbol bounds with weight `1 + ‖x‖`. -/
theorem ExteriorHomogeneous.norm_iteratedFDeriv_le [FiniteDimensional ℝ E]
    {f : E → F} {R d : ℝ} (h : ExteriorHomogeneous f R d) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * (1 + ‖x‖) ^ (d - (n : ℝ)) := by
  let S := max 1 (R + 1)
  let p := d - (n : ℝ)
  let g := iteratedFDeriv ℝ n f
  have hS : 1 ≤ S := le_max_left _ _
  have hRS : R < S := (lt_add_one R).trans_le (le_max_right _ _)
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hg : Continuous g := hf.continuous_iteratedFDeriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) S).exists_bound_of_continuousOn hg.continuousOn
  let B := max 1 M
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hball (y : E) (hy : ‖y‖ ≤ S) : ‖g y‖ ≤ B :=
    (hM y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)).trans
      (le_max_right _ _)
  have hS2 : 0 < 2 * S := mul_pos (by norm_num) hS0
  let K := max 1 (max ((1 + S) ^ (-p)) ((2 * S) ^ (-p)))
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B * K, mul_pos hB hK, fun x ↦ ?_⟩
  have hw : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hw0 := zero_lt_one.trans_le hw
  change ‖g x‖ ≤ B * K * (1 + ‖x‖) ^ p
  rw [mul_assoc]
  by_cases hx : ‖x‖ ≤ S
  · refine (hball x hx).trans (le_mul_of_one_le_right hB.le ?_)
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hw0 p), one_div,
      ← Real.rpow_neg hw0.le]
    by_cases hp : 0 ≤ p
    · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hw (neg_nonpos.mpr hp)).trans
        (by rw [Real.one_rpow]; exact le_max_left _ _)
    · exact (Real.rpow_le_rpow hw0.le (add_le_add_right hx 1) (neg_nonneg.mpr (le_of_not_ge hp))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · have hxS : S < ‖x‖ := lt_of_not_ge hx
    have hx0 := hS0.trans hxS
    let t := ‖x‖ / S
    let y := (S / ‖x‖) • x
    have ht : 0 < t := div_pos hx0 hS0
    have hy : ‖y‖ = S := by
      dsimp [y]
      rw [norm_smul_of_nonneg (div_nonneg hS0.le hx0.le), div_mul_cancel₀ _ hx0.ne']
    have hty : t • y = x := by
      dsimp [t, y]
      rw [smul_smul, show ‖x‖ / S * (S / ‖x‖) = 1 by field_simp, one_smul]
    have hd := h.iteratedFDeriv_homogeneous hf n y t ht (hy.symm ▸ hRS) (hty.symm ▸ hRS.trans hxS)
    change g (t • y) = t ^ p • g y at hd
    rw [hty] at hd
    rw [hd, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le p), mul_comm (t ^ p)]
    apply mul_le_mul (hball y hy.le) _ (Real.rpow_nonneg ht.le p) hB.le
    by_cases hp : 0 ≤ p
    · have ht' : t ≤ 1 + ‖x‖ := (div_le_self (norm_nonneg _) hS).trans (le_add_of_nonneg_left zero_le_one)
      exact (Real.rpow_le_rpow ht.le ht' hp).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hw0.le _) (le_max_left _ _))
    · have ht' : (1 + ‖x‖) / (2 * S) ≤ t := by
        rw [show t = (2 * ‖x‖) / (2 * S) by dsimp [t]; field_simp]
        exact div_le_div_of_nonneg_right (by linarith only [hS, hxS]) hS2.le
      calc
        t ^ p ≤ ((1 + ‖x‖) / (2 * S)) ^ p :=
          Real.rpow_le_rpow_of_nonpos (div_pos hw0 hS2) ht' (le_of_not_ge hp)
        _ = (2 * S) ^ (-p) * (1 + ‖x‖) ^ p := by
          rw [Real.div_rpow hw0.le hS2.le, Real.rpow_neg hS2.le, div_eq_inv_mul]
        _ ≤ K * (1 + ‖x‖) ^ p :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (Real.rpow_nonneg hw0.le _)

/-- Smooth exterior homogeneous symbols satisfy Mathlib's temperate growth condition. -/
theorem ExteriorHomogeneous.hasTemperateGrowth [FiniteDimensional ℝ E]
    {f : E → F} {R d : ℝ} (h : ExteriorHomogeneous f R d) (hf : ContDiff ℝ ∞ f) :
    f.HasTemperateGrowth := by
  obtain ⟨k, hk⟩ := exists_nat_ge d
  refine ⟨hf, fun n ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := h.norm_iteratedFDeriv_le hf n
  refine ⟨k, C, fun x ↦ (hbound x).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _))
    ((sub_le_self d (Nat.cast_nonneg n)).trans hk)

/-- Exterior dilation invariance is degree-zero exterior homogeneity. -/
theorem exteriorHomogeneous_zero_of_dilation_invariant {J : E → F} {R : ℝ}
    (hJ : ∀ x (t : ℝ), 0 < t → R ≤ ‖x‖ → R ≤ ‖t • x‖ → J (t • x) = J x) :
    ExteriorHomogeneous J R 0 := by
  intro x t ht hx htx
  rw [Real.rpow_zero, one_smul]
  exact hJ x t ht hx.le htx.le

section InverseSquare

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The symbol `(1 - J) / ‖P ·‖²`, with value zero on the kernel of the transverse map. -/
@[expose] noncomputable def coneInverseSquare (P : E →L[ℝ] G) (J : E → ℝ) (x : E) : ℝ :=
  (1 - J x) / ‖P x‖ ^ 2

/-- If the cutoff is locally one along the kernel, the quotient is smooth everywhere. -/
theorem contDiff_coneInverseSquare {P : E →L[ℝ] G} {J : E → ℝ}
    (hJ : ContDiff ℝ ∞ J)
    (hker : ∀ x, P x = 0 → ∀ᶠ y in 𝓝 x, J y = 1) :
    ContDiff ℝ ∞ (coneInverseSquare P J) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : P x = 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hker x hx] with y hy
    simp only [coneInverseSquare, hy, sub_self, zero_div]
  · exact (contDiffAt_const.sub hJ.contDiffAt).div
      (P.contDiff.norm_sq ℝ).contDiffAt (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

/-- The inverse-square cutoff quotient has exterior degree minus two. -/
theorem exteriorHomogeneous_coneInverseSquare {P : E →L[ℝ] G} {J : E → ℝ} {R : ℝ}
    (hJ : ExteriorHomogeneous J R 0) :
    ExteriorHomogeneous (coneInverseSquare P J) R (-2) := by
  intro x t ht hx htx
  have heq : J (t • x) = J x := by
    simpa only [Real.rpow_zero, one_smul] using hJ x t ht hx htx
  simp only [coneInverseSquare, heq, map_smul, norm_smul, Real.norm_of_nonneg ht.le,
    mul_pow, Real.rpow_neg ht.le, Real.rpow_two, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  rw [mul_comm ((‖P x‖ ^ (2 : ℕ))⁻¹) ((t ^ (2 : ℕ))⁻¹), mul_left_comm (1 - J x)]

end InverseSquare

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- A cutoff from the cone construction and its inverse-square quotient satisfy the
order zero and order minus two estimates at every derivative order. Their real and
complex versions have temperate growth. -/
theorem axis_cone_cutoff_symbol_bounds
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {P : V →L[ℝ] G} {J : V → ℝ} {u : V} {R a : ℝ}
    (hker : ∀ x, P x = 0 → ∃ t : ℝ, x = t • u)
    (hR : 0 < R) (hJ : ContDiff ℝ ∞ J)
    (hball : ∀ x, ‖x‖ ≤ R / 4 → J x = 1)
    (hcone : ∀ x ∈ axisCone u a, J x = 1)
    (hline : ∀ t : ℝ, t ≠ 0 → t • u ∈ axisCone u a)
    (hdil : ∀ x (t : ℝ), 0 < t → R ≤ ‖x‖ → R ≤ ‖t • x‖ → J (t • x) = J x) :
    (∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x,
      ‖iteratedFDeriv ℝ n J x‖ ≤ C * (1 + ‖x‖) ^ (-(n : ℝ))) ∧
    (∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x,
      ‖iteratedFDeriv ℝ n (coneInverseSquare P J) x‖ ≤ C * (1 + ‖x‖) ^ (-2 - (n : ℝ))) ∧
    J.HasTemperateGrowth ∧ (coneInverseSquare P J).HasTemperateGrowth ∧
    (Complex.ofReal ∘ J).HasTemperateGrowth ∧
    (Complex.ofReal ∘ coneInverseSquare P J).HasTemperateGrowth := by
  have hflat (x : V) (hx : P x = 0) : ∀ᶠ y in 𝓝 x, J y = 1 := by
    obtain ⟨t, rfl⟩ := hker x hx
    by_cases ht : t = 0
    · rw [ht, zero_smul]
      have hnear : ∀ᶠ y : V in 𝓝 0, ‖y‖ < R / 4 :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by
          change ‖(0 : V)‖ < R / 4
          rw [norm_zero]
          linarith only [hR])
      exact hnear.mono (fun y hy ↦ hball y hy.le)
    · have hnear : ∀ᶠ y in 𝓝 (t • u), y ∈ axisCone u a :=
        (isOpen_axisCone u a).mem_nhds (hline t ht)
      exact hnear.mono (fun y hy ↦ hcone y hy)
  have h0 := exteriorHomogeneous_zero_of_dilation_invariant hdil
  have h2 := exteriorHomogeneous_coneInverseSquare (P := P) h0
  have hL := contDiff_coneInverseSquare hJ hflat
  have hJt := h0.hasTemperateGrowth hJ
  have hLt := h2.hasTemperateGrowth hL
  refine ⟨?_, h2.norm_iteratedFDeriv_le hL, hJt, hLt,
    Complex.hasTemperateGrowth_ofReal.comp hJt, Complex.hasTemperateGrowth_ofReal.comp hLt⟩
  intro n
  simpa only [zero_sub] using h0.norm_iteratedFDeriv_le hJ n

/-- The cone cutoffs and their inverse-square symbols can be chosen together with
all-order bounds and complex temperate growth, preserving the cutoff geometry. -/
theorem exists_smooth_axis_cone_cutoffs_with_symbol_bounds {ι G : Type*}
    [Fintype ι] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (u : ι → V) (P : ι → V →L[ℝ] G)
    (hu : ∀ i, ‖u i‖ = 1) (hsep : Pairwise fun i j ↦ u i ≠ u j ∧ u i ≠ -u j)
    (hker : ∀ i x, P i x = 0 → ∃ t : ℝ, x = t • u i)
    {R : ℝ} (hR : 0 < R) :
    ∃ (a : ℝ) (J : ι → V → ℝ), 0 < a ∧
      (∀ i, ContDiff ℝ ∞ (J i) ∧ Function.Even (J i) ∧
        (∀ x, J i x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, ‖x‖ ≤ R / 4 → J i x = 1) ∧
        (∀ x ∈ axisCone (u i) (a / 2), J i x = 1) ∧
        (∀ t : ℝ, t ≠ 0 → t • u i ∈ axisCone (u i) (a / 2)) ∧
        tsupport (J i) ∩ {x | R ≤ ‖x‖} ⊆ axisCone (u i) (2 * a)) ∧
      (Pairwise fun i j ↦ Disjoint (axisCone (u i) (2 * a)) (axisCone (u j) (2 * a))) ∧
      (∀ i (x : V) (t : ℝ), 0 < t → R ≤ ‖x‖ → R ≤ ‖t • x‖ → J i (t • x) = J i x) ∧
      ∀ i,
        (∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x,
          ‖iteratedFDeriv ℝ n (J i) x‖ ≤ C * (1 + ‖x‖) ^ (-(n : ℝ))) ∧
        (∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x,
          ‖iteratedFDeriv ℝ n (coneInverseSquare (P i) (J i)) x‖ ≤
            C * (1 + ‖x‖) ^ (-2 - (n : ℝ))) ∧
        (Complex.ofReal ∘ J i).HasTemperateGrowth ∧
        (Complex.ofReal ∘ coneInverseSquare (P i) (J i)).HasTemperateGrowth := by
  obtain ⟨a, J, ha, hJ, hdisj, hdil⟩ := exists_smooth_axis_cone_cutoffs u hu hsep hR
  refine ⟨a, J, ha, hJ, hdisj, hdil, fun i ↦ ?_⟩
  obtain ⟨hsmooth, _, _, hball, hcone, hline, _⟩ := hJ i
  obtain ⟨h0, h2, _, _, hJt, hLt⟩ :=
    axis_cone_cutoff_symbol_bounds (hker i) hR hsmooth hball hcone hline (hdil i)
  exact ⟨h0, h2, hJt, hLt⟩

local notation "V₂" => EuclideanSpace ℝ (Fin 2)

/-- The transverse map `(ξ', q) ↦ q + ξ' b`, with the Euclidean norm on the two transverse
coordinates. In Section 5.3 this is the map `(λ', η) ↦ η + λ' ηᵢ / λᵢ`, and the parameter is `b = ηᵢ
/ λᵢ`. -/
@[expose] noncomputable def coneTransverseMap (b : V₂) : V →L[ℝ] V₂ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j.succ +
      b j • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0)

/-- The coordinates of the transverse map. -/
theorem coneTransverseMap_apply (b : V₂) (x : V) (j : Fin 2) :
    coneTransverseMap b x j = x j.succ + x 0 * b j := by
  change x j.succ + b j * x 0 = _
  rw [mul_comm (b j)]

/-- The vector `(1, -b)` spans the line where the transverse frequency vanishes. -/
@[expose] def coneAxisVector (b : V₂) : V :=
  WithLp.toLp 2 (Fin.cons 1 (fun j ↦ -b j))

/-- The transverse map vanishes exactly on the line through `(1, -b)`. -/
theorem coneTransverseMap_eq_zero_iff (b : V₂) (x : V) :
    coneTransverseMap b x = 0 ↔ ∃ t : ℝ, x = t • coneAxisVector b := by
  constructor
  · intro hx
    refine ⟨x 0, PiLp.ext fun j ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · change x 0 = x 0 * 1
      rw [mul_one]
    · change x j.succ = x 0 * (-b j)
      have hj : x j.succ + x 0 * b j = 0 := by
        rw [← coneTransverseMap_apply, hx]
        rfl
      rw [mul_neg]
      linarith only [hj]
  · rintro ⟨t, rfl⟩
    apply PiLp.ext
    intro j
    rw [coneTransverseMap_apply]
    change t * (-b j) + (t * 1) * b j = 0
    rw [mul_one, mul_neg, neg_add_cancel]

private theorem coneAxisVector_ne_zero (b : V₂) : coneAxisVector b ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun x : V ↦ x 0) h)

/-- The unit vector along the line on which the transverse map vanishes, oriented with positive
first coordinate. -/
@[expose] noncomputable def coneUnitAxis (b : V₂) : V :=
  ‖coneAxisVector b‖⁻¹ • coneAxisVector b

/-- The normalized cone axis is a unit vector. -/
theorem norm_coneUnitAxis (b : V₂) : ‖coneUnitAxis b‖ = 1 := by
  rw [coneUnitAxis, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (coneAxisVector_ne_zero b))]

/-- Every zero of the transverse map lies on the normalized axis. -/
theorem exists_smul_coneUnitAxis_of_transverse_eq_zero {b : V₂} {x : V}
    (hx : coneTransverseMap b x = 0) : ∃ t : ℝ, x = t • coneUnitAxis b := by
  obtain ⟨t, rfl⟩ := (coneTransverseMap_eq_zero_iff b x).mp hx
  refine ⟨t * ‖coneAxisVector b‖, ?_⟩
  rw [coneUnitAxis, smul_smul, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (coneAxisVector_ne_zero b)), mul_one]

private theorem coneUnitAxis_apply_zero (b : V₂) :
    coneUnitAxis b 0 = ‖coneAxisVector b‖⁻¹ := by
  change ‖coneAxisVector b‖⁻¹ * 1 = _
  rw [mul_one]

private theorem coneUnitAxis_apply_succ (b : V₂) (j : Fin 2) :
    coneUnitAxis b j.succ = ‖coneAxisVector b‖⁻¹ * (-b j) := rfl

/-- Distinct transverse slopes give distinct unoriented unit axes, as required by
the cutoff construction. -/
theorem pairwise_coneUnitAxis {ι : Type*} {b : ι → V₂} (hb : Function.Injective b) :
    Pairwise fun i j ↦ coneUnitAxis (b i) ≠ coneUnitAxis (b j) ∧
      coneUnitAxis (b i) ≠ -coneUnitAxis (b j) := by
  intro i j hij
  have hi : 0 < ‖coneAxisVector (b i)‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (coneAxisVector_ne_zero (b i)))
  have hj : 0 < ‖coneAxisVector (b j)‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (coneAxisVector_ne_zero (b j)))
  constructor
  · intro h
    have hzero := congrArg (fun x : V ↦ x 0) h
    change coneUnitAxis (b i) 0 = coneUnitAxis (b j) 0 at hzero
    rw [coneUnitAxis_apply_zero, coneUnitAxis_apply_zero] at hzero
    apply hij (hb (PiLp.ext fun k ↦ ?_))
    have hcoord := congrArg (fun x : V ↦ x k.succ) h
    change coneUnitAxis (b i) k.succ = coneUnitAxis (b j) k.succ at hcoord
    rw [coneUnitAxis_apply_succ, coneUnitAxis_apply_succ, ← hzero] at hcoord
    exact neg_injective (mul_left_cancel₀ hi.ne' hcoord)
  · intro h
    have hzero := congrArg (fun x : V ↦ x 0) h
    change coneUnitAxis (b i) 0 = -(coneUnitAxis (b j) 0) at hzero
    rw [coneUnitAxis_apply_zero, coneUnitAxis_apply_zero] at hzero
    linarith only [hi, hj, hzero]

end NLW
