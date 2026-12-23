module

public import NLW.Angular.ConeDerivatives
public import NLW.Angular.ShiftFourier

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cone cutoffs for the chart Fourier shifts

The cones depend on the slopes of the shift lines. The transverse map is scaled
by `2π` because the denominator uses angular frequency and the cutoff is
evaluated at a Mathlib Fourier frequency.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "V₂" => EuclideanSpace ℝ (Fin 2)

/-- Transverse slope of the chart wave with angular frequency `(-s, k₁, k₂)`. -/
@[expose] noncomputable def waveShiftSlope (s k₁ k₂ : ℝ) : V₂ :=
  WithLp.toLp 2 ![k₁ / s, k₂ / s]

/-- The angular transverse frequency as a linear map on Mathlib Fourier frequencies. -/
@[expose] noncomputable def waveShiftTransverseMap (s k₁ k₂ : ℝ) : Space →L[ℝ] V₂ :=
  (2 * Real.pi) • coneTransverseMap (waveShiftSlope s k₁ k₂)

private theorem waveShiftTransverseMap_apply (s k₁ k₂ : ℝ) (η : Space) :
    waveShiftTransverseMap s k₁ k₂ η = (2 * Real.pi) • coneTransverseMap (waveShiftSlope s k₁ k₂) η := rfl

/-- The exact squared-norm representation of the denominator used in Fourier cancellation. -/
theorem waveShiftDenominator_eq_norm_sq (s k₁ k₂ : ℝ) (η : Space) :
    waveShiftDenominator s k₁ k₂ η = ‖waveShiftTransverseMap s k₁ k₂ η‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [waveShiftTransverseMap_apply, PiLp.smul_apply,
    smul_eq_mul, coneTransverseMap_apply, waveShiftSlope, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (0 : Fin 2).succ = (1 : Fin 3) by rfl,
    show (1 : Fin 2).succ = (2 : Fin 3) by rfl,
    waveShiftDenominator, shiftTransverseSq, Real.norm_eq_abs, sq_abs]
  ring

/-- The cancellation denominator vanishes only on the unoriented cone axis. -/
theorem exists_smul_coneUnitAxis_of_waveShiftDenominator_eq_zero {s k₁ k₂ : ℝ}
    {η : Space} (hη : waveShiftDenominator s k₁ k₂ η = 0) :
    ∃ t : ℝ, η = t • coneUnitAxis (waveShiftSlope s k₁ k₂) := by
  rw [waveShiftDenominator_eq_norm_sq, pow_eq_zero_iff two_ne_zero, norm_eq_zero,
    waveShiftTransverseMap_apply] at hη
  exact exists_smul_coneUnitAxis_of_transverse_eq_zero
    ((smul_eq_zero.mp hη).resolve_left Real.two_pi_pos.ne')

/-- Finite families with distinct transverse slopes have smooth cutoffs with a common
exterior radius. Each cutoff satisfies the measurable, bounded and line conditions
used in Fourier cancellation. The exterior supports are pairwise disjoint, and the
cutoffs and the exact normalized quotients have symbol bounds of orders `0` and `-2`. -/
theorem exists_wave_shift_cutoffs {ι : Type*} [Fintype ι]
    (s k₁ k₂ : ι → ℝ)
    (hsep : Function.Injective (fun i ↦ (k₁ i / s i, k₂ i / s i)))
    {R : ℝ} (hR : 0 < R) :
    ∃ (a : ℝ) (J : ι → Space → ℝ), 0 < a ∧
      (∀ i, ContDiff ℝ ∞ (J i) ∧ Function.Even (J i) ∧ Measurable (J i) ∧
        (∀ x, J i x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, |J i x| ≤ 1) ∧
        (∀ x, ‖x‖ ≤ R / 4 → J i x = 1) ∧
        (∀ x ∈ axisCone (coneUnitAxis (waveShiftSlope (s i) (k₁ i) (k₂ i))) (a / 2),
          J i x = 1) ∧
        (∀ x, waveShiftDenominator (s i) (k₁ i) (k₂ i) x = 0 →
          ∀ᶠ y in 𝓝 x, J i y = 1) ∧
        (∀ x, waveShiftDenominator (s i) (k₁ i) (k₂ i) x = 0 → J i x = 1) ∧
        tsupport (J i) ∩ {x | R ≤ ‖x‖} ⊆
          axisCone (coneUnitAxis (waveShiftSlope (s i) (k₁ i) (k₂ i))) (2 * a)) ∧
      (Pairwise fun i j ↦
        Disjoint (axisCone (coneUnitAxis (waveShiftSlope (s i) (k₁ i) (k₂ i))) (2 * a))
          (axisCone (coneUnitAxis (waveShiftSlope (s j) (k₁ j) (k₂ j))) (2 * a))) ∧
      (Pairwise fun i j ↦
        Disjoint (tsupport (J i) ∩ {x | R ≤ ‖x‖}) (tsupport (J j) ∩ {x | R ≤ ‖x‖})) ∧
      (∀ i (x : Space) (t : ℝ), 0 < t → R ≤ ‖x‖ → R ≤ ‖t • x‖ → J i (t • x) = J i x) ∧
      ∀ i,
        let L := fun x ↦ (1 - J i x) / waveShiftDenominator (s i) (k₁ i) (k₂ i) x
        ContDiff ℝ ∞ L ∧
        (∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x,
          ‖iteratedFDeriv ℝ n (J i) x‖ ≤ C * (1 + ‖x‖) ^ (-(n : ℝ))) ∧
        (∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x,
          ‖iteratedFDeriv ℝ n L x‖ ≤ C * (1 + ‖x‖) ^ (-2 - (n : ℝ))) ∧
        (Complex.ofReal ∘ J i).HasTemperateGrowth ∧ (Complex.ofReal ∘ L).HasTemperateGrowth := by
  let b := fun i ↦ waveShiftSlope (s i) (k₁ i) (k₂ i)
  let P := fun i ↦ waveShiftTransverseMap (s i) (k₁ i) (k₂ i)
  have hb : Function.Injective b := by
    intro i j hij
    exact hsep (Prod.ext (congrArg (fun z : V₂ ↦ z 0) hij) (congrArg (fun z : V₂ ↦ z 1) hij))
  have hker (i : ι) (x : Space) (hx : P i x = 0) :
      ∃ t : ℝ, x = t • coneUnitAxis (b i) := by
    apply exists_smul_coneUnitAxis_of_waveShiftDenominator_eq_zero
    rw [waveShiftDenominator_eq_norm_sq]
    change ‖P i x‖ ^ 2 = 0
    rw [hx, norm_zero, zero_pow two_ne_zero]
  obtain ⟨a, J, ha, hJ, hdisj, hdil, hsym⟩ :=
    exists_smooth_axis_cone_cutoffs_with_symbol_bounds (fun i ↦ coneUnitAxis (b i)) P
      (fun i ↦ norm_coneUnitAxis (b i)) (pairwise_coneUnitAxis hb) hker hR
  have hflat (i : ι) (x : Space) (hx : P i x = 0) : ∀ᶠ y in 𝓝 x, J i y = 1 := by
    obtain ⟨t, rfl⟩ := hker i x hx
    obtain ⟨_, _, _, hball, hcone, haxis, _⟩ := hJ i
    by_cases ht : t = 0
    · rw [ht, zero_smul]
      have hnear : ∀ᶠ y : Space in 𝓝 0, ‖y‖ < R / 4 :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by
          change ‖(0 : Space)‖ < R / 4
          rw [norm_zero]
          linarith only [hR])
      exact hnear.mono fun y hy ↦ hball y hy.le
    · have hnear : ∀ᶠ y in 𝓝 (t • coneUnitAxis (b i)),
          y ∈ axisCone (coneUnitAxis (b i)) (a / 2) :=
        (isOpen_axisCone _ _).mem_nhds (haxis t ht)
      exact hnear.mono hcone
  refine ⟨a, J, ha, ?_, hdisj, ?_, hdil, ?_⟩
  · intro i
    obtain ⟨hsm, heven, hrange, hball, hcone, _, hsupp⟩ := hJ i
    have hlocal (x : Space) (hx : waveShiftDenominator (s i) (k₁ i) (k₂ i) x = 0) :
        ∀ᶠ y in 𝓝 x, J i y = 1 := by
      apply hflat
      rw [waveShiftDenominator_eq_norm_sq] at hx
      exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hx)
    exact ⟨hsm, heven, hsm.continuous.measurable, hrange,
      fun x ↦ (abs_of_nonneg (hrange x).1).trans_le (hrange x).2,
      hball, hcone, hlocal, fun x hx ↦ mem_of_mem_nhds (hlocal x hx), hsupp⟩
  · intro i j hij
    exact (hdisj hij).mono (hJ i).2.2.2.2.2.2 (hJ j).2.2.2.2.2.2
  · intro i
    obtain ⟨h0, h2, hJt, hLt⟩ := hsym i
    have hL : (fun x ↦ (1 - J i x) / waveShiftDenominator (s i) (k₁ i) (k₂ i) x) =
        coneInverseSquare (P i) (J i) :=
      funext fun x ↦ by rw [waveShiftDenominator_eq_norm_sq]; rfl
    dsimp only
    rw [hL]
    exact ⟨contDiff_coneInverseSquare (hJ i).1 (hflat i), h0, h2, hJt, hLt⟩

/-- The length of the transverse wave vector is bounded by that of the spatial wave vector. -/
theorem norm_transverse_le_norm_waveShiftVector (s k₁ k₂ : ℝ) :
    ‖(WithLp.toLp 2 ![k₁, k₂] : V₂)‖ ≤ ‖waveShiftVector s k₁ k₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [waveShiftVector, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
  linarith only [sq_nonneg (-s)]

/-- A nonzero harmonic moves a frequency in the common ball beyond the doubled ball
when the quarter-length bound is expressed in Mathlib Fourier coordinates. -/
theorem two_mul_lt_norm_sub_waveShiftFrequency {l : ℤ} {s k₁ k₂ R : ℝ} {η : Space}
    (hl : l ≠ 0) (hη : ‖η‖ ≤ R)
    (hR : 4 * R < (2 * Real.pi)⁻¹ * ‖(WithLp.toLp 2 ![k₁, k₂] : V₂)‖) :
    2 * R < ‖η - waveShiftFrequency l s k₁ k₂‖ := by
  have hlabs : (1 : ℝ) ≤ |(l : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hl
  have hnorm :
      (2 * Real.pi)⁻¹ * ‖(WithLp.toLp 2 ![k₁, k₂] : V₂)‖ ≤
        ‖waveShiftFrequency l s k₁ k₂‖ := by
    rw [waveShiftFrequency, norm_smul_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_transverse_le_norm_waveShiftVector s k₁ k₂).trans
        (le_mul_of_one_le_left (norm_nonneg _) hlabs)) (inv_nonneg.mpr Real.two_pi_pos.le)
  have htriangle := norm_sub_norm_le (waveShiftFrequency l s k₁ k₂) η
  rw [norm_sub_rev] at htriangle
  linarith only [hη, hR, hnorm, htriangle, norm_nonneg η]

/-- For finitely many nonzero transverse wave vectors one can choose a positive
common ball radius satisfying the quarter-length bound for every wave. -/
theorem exists_wave_shift_ball_radius {ι : Type*} [Fintype ι]
    (k₁ k₂ : ι → ℝ) (hk : ∀ i, k₁ i ≠ 0 ∨ k₂ i ≠ 0) :
    ∃ R : ℝ, 0 < R ∧
      ∀ i, 4 * R < (2 * Real.pi)⁻¹ * ‖(WithLp.toLp 2 ![k₁ i, k₂ i] : V₂)‖ := by
  let B := fun i ↦ (2 * Real.pi)⁻¹ * ‖(WithLp.toLp 2 ![k₁ i, k₂ i] : V₂)‖
  have hB (i : ι) : 0 < B i := by
    apply mul_pos (inv_pos.mpr Real.two_pi_pos)
    apply norm_pos_iff.mpr
    intro h
    rcases hk i with h₁ | h₂
    · exact h₁ (congrArg (fun x : V₂ ↦ x 0) h)
    · exact h₂ (congrArg (fun x : V₂ ↦ x 1) h)
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ B ⟨i₀, Finset.mem_univ i₀⟩
    refine ⟨B i / 8, by linarith only [hB i], fun j ↦ ?_⟩
    change 4 * (B i / 8) < B j
    have hij := hmin j (Finset.mem_univ j)
    linarith only [hB i, hij]
  · exact ⟨1, zero_lt_one, fun i ↦ (hι ⟨i⟩).elim⟩

end NLW
