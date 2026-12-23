module

public import NLW.Angular.ProfileJets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fast derivatives and mode projections of rapid profiles -/

public section

open Set
open scoped ComplexConjugate ContDiff

namespace NLW

variable {a : ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}

private theorem abs_quad_value_le_height (p : ℤ × ℤ) : |quadValue p| ≤ quadHeight p := by
  have hsqrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  unfold quadValue quadHeight
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _)) _)

private theorem abs_frequency_le {p : ℤ × ℤ} {w : ℝ} (h : quadHeight p ≤ w) (P : ℕ) :
    |quadValue p / (P : ℝ)| ≤ |(P : ℝ)⁻¹| * w := by
  rw [div_eq_mul_inv, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((abs_quad_value_le_height p).trans h) (abs_nonneg _)

/-- The temporal frequency grows at most linearly in the lattice weight. -/
theorem abs_lattice_temporal_frequency_le (P : ℕ) (q : WaveLattice) :
    |quadValue q.1 / (P : ℝ)| ≤ |(P : ℝ)⁻¹| * latticeWeight q := by
  apply abs_frequency_le
  unfold latticeWeight quadHeight
  linarith only [abs_nonneg (q.2.1 : ℝ), abs_nonneg (q.2.2 : ℝ)]

/-- The inward principal symbol grows at most quadratically in the lattice weight. -/
theorem abs_lattice_inward_symbol_le (P d Λ : ℕ) (q : WaveLattice) :
    |latticeInwardSymbol P d Λ q| ≤
      (2 * |(P : ℝ)⁻¹| * |(d : ℝ)⁻¹| + |(Λ : ℝ) / (P : ℝ)| ^ 2) *
        latticeWeight q ^ 2 := by
  let w := latticeWeight q
  let c := (Λ : ℝ) / (P : ℝ)
  have hcoord₁ : |(q.1.1 : ℝ)| ≤ w := by
    dsimp only [w, latticeWeight, quadHeight]
    linarith only [abs_nonneg (q.1.2 : ℝ), abs_nonneg (q.2.1 : ℝ), abs_nonneg (q.2.2 : ℝ)]
  have hcoord₂ : |(q.1.2 : ℝ)| ≤ w := by
    dsimp only [w, latticeWeight, quadHeight]
    linarith only [abs_nonneg (q.1.1 : ℝ), abs_nonneg (q.1.2 : ℝ), abs_nonneg (q.2.1 : ℝ),
      abs_nonneg (q.2.2 : ℝ)]
  have hrad : quadHeight q.2 ≤ w := by
    dsimp only [w, latticeWeight, quadHeight]
    linarith only [abs_nonneg (q.1.1 : ℝ), abs_nonneg (q.1.2 : ℝ)]
  have hsq (t : ℝ) (ht : |t| ≤ w) : (c * t) ^ 2 ≤ (|c| * w) ^ 2 := by
    rw [← sq_abs (c * t), abs_mul]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) _
  have hK : 0 ≤ ((c * (q.1.1 : ℝ)) ^ 2 + (c * (q.1.2 : ℝ)) ^ 2) / 2 :=
    div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two
  have hns := mul_le_mul (abs_lattice_temporal_frequency_le P q) (abs_frequency_le hrad d)
    (abs_nonneg _) (mul_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_lattice_weight q)))
  simp only [latticeInwardSymbol, planarNormSq]
  rw [mul_div_right_comm (Λ : ℝ) (q.1.1 : ℝ), mul_div_right_comm (Λ : ℝ) (q.1.2 : ℝ)]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  change _ + |((c * (q.1.1 : ℝ)) ^ 2 + (c * (q.1.2 : ℝ)) ^ 2) / 2| ≤ _
  rw [abs_of_nonneg hK]
  calc
    _ ≤ 2 * ((|(P : ℝ)⁻¹| * w) * (|(d : ℝ)⁻¹| * w)) + (|c| * w) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two), mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hns zero_le_two)
        (by linarith only [hsq _ hcoord₁, hsq _ hcoord₂])
    _ = _ := by
      change _ = (2 * |(P : ℝ)⁻¹| * |(d : ℝ)⁻¹| + |c| ^ 2) * w ^ 2
      ring

/-- The temporal derivative has multiplier `i n_m`. -/
theorem lattice_char_derivative_multiplier_temporal (P d : ℕ) (q : WaveLattice) :
    latticeCharDerivativeMultiplier d (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0 q =
      Complex.I * ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ) := by
  simp only [latticeCharDerivativeMultiplier, quadValue, mul_zero, sub_zero]
  congr 2
  simp only [div_eq_mul_inv]
  ring

namespace RapidProfile

/-- Fast differentiation in any angular and axial direction preserves rapid profiles. -/
theorem fast_directional_derivative (hf : RapidProfile a S f) (d : ℕ)
    (u : ℝ × ℝ) (v : ℝ) :
    RapidProfile a S (fun z q ↦ latticeCharDerivativeMultiplier d u v q * f z q) :=
  hf.mul_multiplier (k := 1) (fun q ↦ by
    simpa only [pow_one] using norm_lattice_char_derivative_multiplier_le d u v q)

/-- The first fast angular partial derivative has rapid profile coefficients. -/
theorem fast_angular_fst (hf : RapidProfile a S f) (d : ℕ) :
    RapidProfile a S (fun z q ↦ latticeCharDerivativeMultiplier d (1, 0) 0 q * f z q) :=
  hf.fast_directional_derivative d (1, 0) 0

/-- The second fast angular partial derivative has rapid profile coefficients. -/
theorem fast_angular_snd (hf : RapidProfile a S f) (d : ℕ) :
    RapidProfile a S (fun z q ↦ latticeCharDerivativeMultiplier d (0, 1) 0 q * f z q) :=
  hf.fast_directional_derivative d (0, 1) 0

/-- The fast axial partial derivative has rapid profile coefficients. -/
theorem fast_axial (hf : RapidProfile a S f) (d : ℕ) :
    RapidProfile a S (fun z q ↦ latticeCharDerivativeMultiplier d 0 1 q * f z q) :=
  hf.fast_directional_derivative d 0 1

/-- The inward principal operator has rapid profile coefficients. -/
theorem mul_inward_symbol (hf : RapidProfile a S f) (P d Λ : ℕ) :
    RapidProfile a S (fun z q ↦ (latticeInwardSymbol P d Λ q : ℂ) * f z q) :=
  hf.mul_multiplier (k := 2) (fun q ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_lattice_inward_symbol_le P d Λ q)

/-- Multiplication by real temporal frequency preserves rapid profiles. -/
theorem mul_temporal_frequency (hf : RapidProfile a S f) (P : ℕ) :
    RapidProfile a S (fun z q ↦ ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ) * f z q) :=
  hf.mul_multiplier (k := 1) (fun q ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs, pow_one] using
      abs_lattice_temporal_frequency_le P q)

/-- The actual temporal directional derivative preserves rapid profiles. -/
theorem fast_temporal (hf : RapidProfile a S f) (P : ℕ) :
    RapidProfile a S (fun z q ↦ (Complex.I * ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ)) * f z q) := by
  simpa only [lattice_char_derivative_multiplier_temporal] using
    hf.fast_directional_derivative 0 (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0

/-- On every slow slice in the domain, the fast derivative is the reconstruction of the
multiplied coefficients. Unit coordinate directions give the angular and axial partials. -/
theorem fast_directional_deriv_reconstruct (hf : RapidProfile a S f)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (d : ℕ) (u : ℝ × ℝ) (v : ℝ) :
    latticeDirectionalDeriv u v (latticeReconstruct d (f z)) =
      latticeReconstruct d (fun q ↦ latticeCharDerivativeMultiplier d u v q * f z q) :=
  lattice_directional_deriv_reconstruct (hf.slice hz) u v

/-- On every slow slice in the domain, the principal operator reconstructs the symbol times
the input coefficients. -/
theorem principal_operator_reconstruct (hf : RapidProfile a S f)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (P d Λ : ℕ) :
    latticePrincipalOperator P Λ (latticeReconstruct d (f z)) =
      latticeReconstruct d (fun q ↦ (latticeInwardSymbol P d Λ q : ℂ) * f z q) :=
  lattice_principal_operator_reconstruct (hf.slice hz) P d Λ

/-- Every slow within-jet commutes with a fixed coefficient multiplier. -/
theorem iteratedFDerivWithin_multiplier (hf : RapidProfile a S f) (m : WaveLattice → ℂ)
    (n : ℕ) (q : WaveLattice) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    iteratedFDerivWithin ℝ n (fun y ↦ m q * f y q) (profileDomain a) z =
      m q • iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z := by
  change iteratedFDerivWithin ℝ n (m q • fun y ↦ f y q) (profileDomain a) z = _
  exact iteratedFDerivWithin_const_smul_apply
    ((hf.1 q).contDiffWithinAt hz |>.of_le (by simp)) (uniqueDiffOn_profile_domain a) hz

/-- The first slow directional derivative commutes with fixed mode multipliers. -/
theorem fderivWithin_multiplier_apply (hf : RapidProfile a S f) (m : WaveLattice → ℂ)
    (q : WaveLattice) {z : ProfilePoint} (hz : z ∈ profileDomain a) (v : ProfilePoint) :
    fderivWithin ℝ (fun y ↦ m q * f y q) (profileDomain a) z v =
      m q * fderivWithin ℝ (fun y ↦ f y q) (profileDomain a) z v := by
  change fderivWithin ℝ (m q • fun y ↦ f y q) (profileDomain a) z v = _
  rw [fderivWithin_const_smul (uniqueDiffOn_profile_domain a z hz)
    ((hf.1 q).differentiableOn (by simp) z hz)]
  rfl

/-- The slow derivative of a reconstruction equals reconstruction of the slow derivative
coefficients. The identity holds on the closed domain and in each real direction. -/
theorem fderivWithin_reconstruct_apply (hf : RapidProfile a S f) (d : ℕ) (θ : ℝ × ℝ)
    (x : ℝ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (w : ProfilePoint) :
    fderivWithin ℝ (fun y ↦ latticeReconstruct d (f y) θ x) (profileDomain a) z w =
      latticeReconstruct d
        (fun q ↦ fderivWithin ℝ (fun y ↦ f y q) (profileDomain a) z w) θ x := by
  rw [(hasFDerivWithinAt_reconstruct_slow hf d θ x hz).fderivWithin
    (uniqueDiffOn_profile_domain a z hz)]
  have hsum : Summable (fun q ↦ latticeChar d θ x q •
      fderivWithin ℝ (fun y ↦ f y q) (profileDomain a) z) := by
    apply Summable.of_norm
    have h := hf.summable_weighted_jet 1 0 0 0 hz
    simpa only [norm_smul, norm_lattice_char, profileSlowWeight, pow_zero, one_mul, mul_one,
      norm_iteratedFDerivWithin_one _ (uniqueDiffOn_profile_domain a z hz)] using h
  have heval := (ContinuousLinearMap.apply ℝ ℂ w).map_tsum hsum
  change (ContinuousLinearMap.apply ℝ ℂ w) (∑' q, latticeChar d θ x q •
    fderivWithin ℝ (fun y ↦ f y q) (profileDomain a) z) = _
  rw [heval]
  exact tsum_congr fun q ↦ mul_comm _ _

/-- Fast directional differentiation commutes with slow directional differentiation on
the actual reconstruction. Both sides are taken with independent slow and fast variables. -/
theorem fderivWithin_fast_directional_deriv_reconstruct (hf : RapidProfile a S f)
    (d : ℕ) (θ u : ℝ × ℝ) (x v : ℝ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (w : ProfilePoint) :
    fderivWithin ℝ (fun y ↦ latticeDirectionalDeriv u v (latticeReconstruct d (f y)) θ x)
      (profileDomain a) z w =
      latticeDirectionalDeriv u v
        (fun θ' x' ↦ fderivWithin ℝ (fun y ↦ latticeReconstruct d (f y) θ' x')
          (profileDomain a) z w) θ x := by
  let m := latticeCharDerivativeMultiplier d u v
  have hslow : (fun θ' x' ↦ fderivWithin ℝ (fun y ↦ latticeReconstruct d (f y) θ' x')
      (profileDomain a) z w) =
      latticeReconstruct d (fun q ↦ fderivWithin ℝ (fun y ↦ f y q) (profileDomain a) z w) :=
    funext fun θ' ↦ funext fun x' ↦ hf.fderivWithin_reconstruct_apply d θ' x' hz w
  have hfast : EqOn
      (fun y ↦ latticeDirectionalDeriv u v (latticeReconstruct d (f y)) θ x)
      (fun y ↦ latticeReconstruct d (fun q ↦ m q * f y q) θ x) (profileDomain a) :=
    fun y hy ↦ congrFun (congrFun (hf.fast_directional_deriv_reconstruct hy d u v) θ) x
  rw [hslow, fderivWithin_congr' hfast hz, (hf.fast_directional_derivative d u v)
    |>.fderivWithin_reconstruct_apply d θ x hz w,
    (hf.directional_derivative w).fast_directional_deriv_reconstruct hz d u v]
  exact congrArg (fun g ↦ latticeReconstruct d g θ x)
    (funext fun q ↦ hf.fderivWithin_multiplier_apply m q hz w)

/-- The inward principal operator also commutes with a real slow directional derivative
on the reconstructed field. -/
theorem fderivWithin_principal_operator_reconstruct (hf : RapidProfile a S f)
    (P d Λ : ℕ) (θ : ℝ × ℝ) (x : ℝ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (w : ProfilePoint) :
    fderivWithin ℝ (fun y ↦ latticePrincipalOperator P Λ (latticeReconstruct d (f y)) θ x)
      (profileDomain a) z w =
      latticePrincipalOperator P Λ
        (fun θ' x' ↦ fderivWithin ℝ (fun y ↦ latticeReconstruct d (f y) θ' x')
          (profileDomain a) z w) θ x := by
  let m (q : WaveLattice) := (latticeInwardSymbol P d Λ q : ℂ)
  have hslow : (fun θ' x' ↦ fderivWithin ℝ (fun y ↦ latticeReconstruct d (f y) θ' x')
      (profileDomain a) z w) =
      latticeReconstruct d (fun q ↦ fderivWithin ℝ (fun y ↦ f y q) (profileDomain a) z w) :=
    funext fun θ' ↦ funext fun x' ↦ hf.fderivWithin_reconstruct_apply d θ' x' hz w
  have hfast : EqOn
      (fun y ↦ latticePrincipalOperator P Λ (latticeReconstruct d (f y)) θ x)
      (fun y ↦ latticeReconstruct d (fun q ↦ m q * f y q) θ x) (profileDomain a) :=
    fun y hy ↦ congrFun (congrFun (hf.principal_operator_reconstruct hy P d Λ) θ) x
  rw [hslow, fderivWithin_congr' hfast hz, (hf.mul_inward_symbol P d Λ)
    |>.fderivWithin_reconstruct_apply d θ x hz w,
    (hf.directional_derivative w).principal_operator_reconstruct hz P d Λ]
  exact congrArg (fun g ↦ latticeReconstruct d g θ x)
    (funext fun q ↦ hf.fderivWithin_multiplier_apply m q hz w)

/-- The complementary mode projection preserves rapid profiles. -/
theorem indicator_compl (hf : RapidProfile a S f) (T : Set WaveLattice) :
    RapidProfile a S (fun z ↦ Tᶜ.indicator (f z)) :=
  hf.indicator Tᶜ

/-- The torus mean keeps exactly the modes with zero angular label. -/
theorem angular_mean (hf : RapidProfile a S f) :
    RapidProfile a S (fun z q ↦ if q.1 = 0 then f z q else 0) :=
  hf.mask {q : WaveLattice | q.1 = 0}

/-- Removing the angular mean preserves rapid profiles. -/
theorem remove_angular_mean (hf : RapidProfile a S f) :
    RapidProfile a S (fun z q ↦ if q.1 = 0 then 0 else f z q) := by
  simpa only [mem_ofPred_eq, ite_not] using hf.mask {q : WaveLattice | q.1 ≠ 0}

/-- Projecting onto zero axial labels preserves rapid profiles. -/
theorem zero_axial_modes (hf : RapidProfile a S f) :
    RapidProfile a S (fun z q ↦ if q.2 = 0 then f z q else 0) :=
  hf.mask {q : WaveLattice | q.2 = 0}

/-- Removing the zero axial labels preserves rapid profiles. -/
theorem nonzero_axial_modes (hf : RapidProfile a S f) :
    RapidProfile a S (fun z q ↦ if q.2 = 0 then 0 else f z q) := by
  simpa only [mem_ofPred_eq, ite_not] using hf.mask {q : WaveLattice | q.2 ≠ 0}

/-- Projecting onto the joint constant preserves rapid profiles. -/
theorem joint_constant (hf : RapidProfile a S f) :
    RapidProfile a S (fun z q ↦ if q = 0 then f z q else 0) :=
  hf.mask {q : WaveLattice | q = 0}

/-- Removing the joint constant preserves rapid profiles. -/
theorem remove_joint_constant (hf : RapidProfile a S f) :
    RapidProfile a S (fun z q ↦ if q = 0 then 0 else f z q) := by
  simpa only [mem_ofPred_eq, ite_not] using hf.mask {q : WaveLattice | q ≠ 0}

/-- Projecting onto inward resonances preserves rapid profiles. -/
theorem resonant_modes (hf : RapidProfile a S f) (P d Λ : ℕ) :
    RapidProfile a S (fun z ↦ {q : WaveLattice | latticeInwardSymbol P d Λ q = 0}.indicator (f z)) :=
  hf.indicator _

/-- Projecting onto nonresonant modes preserves rapid profiles. -/
theorem nonresonant_modes (hf : RapidProfile a S f) (P d Λ : ℕ) :
    RapidProfile a S (fun z ↦ {q : WaveLattice | latticeInwardSymbol P d Λ q ≠ 0}.indicator (f z)) :=
  hf.indicator _

end RapidProfile

/-- The two complementary projections recover the input coefficient. -/
theorem profile_indicator_add_compl (T : Set WaveLattice)
    (f : ProfilePoint → WaveLattice → ℂ) (z : ProfilePoint) (q : WaveLattice) :
    T.indicator (f z) q + Tᶜ.indicator (f z) q = f z q := by
  by_cases hq : q ∈ T
  · rw [indicator_of_mem hq, indicator_of_notMem (not_not_intro hq), add_zero]
  · rw [indicator_of_notMem hq, indicator_of_mem hq, zero_add]

/-- Every slow within-jet commutes with a mode projection. -/
theorem iteratedFDerivWithin_profile_indicator (T : Set WaveLattice) (n : ℕ) (q : WaveLattice)
    {z : ProfilePoint} :
    iteratedFDerivWithin ℝ n (fun y ↦ T.indicator (f y) q) (profileDomain a) z =
      T.indicator (fun r ↦ iteratedFDerivWithin ℝ n (fun y ↦ f y r) (profileDomain a) z) q := by
  by_cases hq : q ∈ T
  · simp only [indicator_of_mem hq]
  · simp only [indicator_of_notMem hq, iteratedFDerivWithin_fun_zero]

/-- The first real slow derivative commutes with any mode projection. -/
theorem fderivWithin_profile_indicator_apply (T : Set WaveLattice) (q : WaveLattice)
    (z w : ProfilePoint) :
    fderivWithin ℝ (fun y ↦ T.indicator (f y) q) (profileDomain a) z w =
      T.indicator (fun r ↦ fderivWithin ℝ (fun y ↦ f y r) (profileDomain a) z w) q := by
  by_cases hq : q ∈ T
  · simp only [indicator_of_mem hq]
  · simp only [indicator_of_notMem hq, fderivWithin_const_apply]
    rfl

/-- A mode projection preserves conjugate symmetry if membership is invariant under negation. -/
theorem LatticeConjSymmetric.indicator {g : WaveLattice → ℂ} (hg : LatticeConjSymmetric g)
    (T : Set WaveLattice) (hT : ∀ q : WaveLattice, -q ∈ T ↔ q ∈ T) :
    LatticeConjSymmetric (T.indicator g) := by
  intro q
  by_cases hq : q ∈ T
  · rw [indicator_of_mem ((hT q).2 hq), indicator_of_mem hq, hg q]
  · rw [indicator_of_notMem (fun hn ↦ hq ((hT q).1 hn)), indicator_of_notMem hq, map_zero]

/-- Multiplication by the real inward symbol preserves conjugate symmetry. -/
theorem LatticeConjSymmetric.mul_inward_symbol {g : WaveLattice → ℂ}
    (hg : LatticeConjSymmetric g) (P d Λ : ℕ) :
    LatticeConjSymmetric (fun q ↦ (latticeInwardSymbol P d Λ q : ℂ) * g q) :=
  (show LatticeConjSymmetric (fun q ↦ (latticeInwardSymbol P d Λ q : ℂ)) from
    fun q ↦ by
      change (latticeInwardSymbol P d Λ (-q) : ℂ) = conj (latticeInwardSymbol P d Λ q : ℂ)
      rw [lattice_inward_symbol_neg, Complex.conj_ofReal]).mul hg

/-- The temporal derivative multiplier `i n_m` preserves conjugate symmetry. -/
theorem LatticeConjSymmetric.fast_temporal {g : WaveLattice → ℂ}
    (hg : LatticeConjSymmetric g) (P : ℕ) :
    LatticeConjSymmetric (fun q ↦ (Complex.I * ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ)) * g q) := by
  simpa only [lattice_char_derivative_multiplier_temporal] using
    hg.mul_char_derivative_multiplier 0 (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0

/-- The real temporal frequency is odd and sends symmetric inputs to antisymmetric outputs. -/
theorem LatticeConjSymmetric.mul_temporal_frequency_neg {g : WaveLattice → ℂ}
    (hg : LatticeConjSymmetric g) (P : ℕ) (q : WaveLattice) :
    ((quadValue (-q).1 / (P : ℝ) : ℝ) : ℂ) * g (-q) =
      -conj (((quadValue q.1 / (P : ℝ) : ℝ) : ℂ) * g q) := by
  rw [Prod.fst_neg, quad_value_neg, neg_div, Complex.ofReal_neg, hg q, map_mul,
    Complex.conj_ofReal, neg_mul]

/-- A real slow within-jet applied to fixed directions preserves coefficient conjugate symmetry,
including at the initial slow time. -/
theorem RapidProfile.iteratedFDerivWithin_conj_symmetric (hf : RapidProfile a S f)
    (hreal : ∀ z ∈ profileDomain a, LatticeConjSymmetric (f z)) (n : ℕ)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (v : Fin n → ProfilePoint) :
    LatticeConjSymmetric
      (fun q ↦ iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z v) := by
  intro q
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hEq : EqOn (fun y ↦ f y (-q)) (L ∘ fun y ↦ f y q) (profileDomain a) :=
    fun y hy ↦ hreal y hy q
  change iteratedFDerivWithin ℝ n (fun y ↦ f y (-q)) (profileDomain a) z v =
    conj (iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z v)
  rw [iteratedFDerivWithin_congr hEq hz n,
    L.iteratedFDerivWithin_comp_left ((hf.1 q).contDiffWithinAt hz)
      (uniqueDiffOn_profile_domain a) hz (by simp)]
  rfl

/-- Project onto the axial-independent extension of the trace at fast axial coordinate zero.
The coefficient on a zero axial label is the sum over that angular label's axial fiber. -/
@[expose] noncomputable def profileAxialTrace (f : ProfilePoint → WaveLattice → ℂ)
    (z : ProfilePoint) (q : WaveLattice) : ℂ :=
  ∑' r : WaveLattice, if r.1 = q.1 ∧ q.2 = 0 then f z r else 0

/-- The complementary projection subtracts the axial-independent extension of the trace. -/
@[expose] noncomputable def profileZeroAxialTrace (f : ProfilePoint → WaveLattice → ℂ)
    (z : ProfilePoint) (q : WaveLattice) : ℂ :=
  f z q - profileAxialTrace f z q

private theorem hasFTaylorSeriesUpToOn_profileAxialTrace (hf : RapidProfile a S f)
    (q : WaveLattice) :
    HasFTaylorSeriesUpToOn ∞ (fun z ↦ profileAxialTrace f z q)
      (fun z n ↦ ∑' r : WaveLattice, if r.1 = q.1 ∧ q.2 = 0 then
        iteratedFDerivWithin ℝ n (fun y ↦ f y r) (profileDomain a) z else 0)
      (profileDomain a) := by
  have h := hasFTaylorSeriesUpToOn_reconstruct_slow
    (hf.mask {r : WaveLattice | r.1 = q.1 ∧ q.2 = 0}) 0 0 0
  have hchar (r : WaveLattice) : latticeChar 0 0 0 r = 1 := by
    simp only [latticeChar, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  simp only [latticeReconstruct, latticeSeries, hchar, mul_one, mem_ofPred_eq] at h
  have hjet (z : ProfilePoint) (n : ℕ) (r : WaveLattice) :
      iteratedFDerivWithin ℝ n (fun y ↦ if r.1 = q.1 ∧ q.2 = 0 then f y r else 0)
        (profileDomain a) z =
      if r.1 = q.1 ∧ q.2 = 0 then
        iteratedFDerivWithin ℝ n (fun y ↦ f y r) (profileDomain a) z else 0 := by
    by_cases hr : r.1 = q.1 ∧ q.2 = 0
    · simp only [ite_eq_left hr]
    · simp only [ite_eq_right hr, iteratedFDerivWithin_fun_zero]
  simp_rw [hjet] at h
  exact h

/-- Every real slow within-jet of the trace projection is the same projection of the jets. -/
theorem RapidProfile.iteratedFDerivWithin_axial_trace (hf : RapidProfile a S f)
    (n : ℕ) (q : WaveLattice) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    iteratedFDerivWithin ℝ n (fun y ↦ profileAxialTrace f y q) (profileDomain a) z =
      ∑' r : WaveLattice, if r.1 = q.1 ∧ q.2 = 0 then
        iteratedFDerivWithin ℝ n (fun y ↦ f y r) (profileDomain a) z else 0 :=
  ((hasFTaylorSeriesUpToOn_profileAxialTrace hf q).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (by simp) (uniqueDiffOn_profile_domain a) hz).symm

/-- The zero-axial-coordinate trace projection preserves all the slow and frequency weights. -/
theorem RapidProfile.axial_trace (hf : RapidProfile a S f) :
    RapidProfile a S (profileAxialTrace f) := by
  refine ⟨fun q ↦ (hasFTaylorSeriesUpToOn_profileAxialTrace hf q).contDiffOn, ?_⟩
  intro n j b c
  obtain ⟨C, hC⟩ := hf.bounded_weighted_jet_sum n j b c
  refine ⟨C, fun z hz q ↦ ?_⟩
  rw [hf.iteratedFDerivWithin_axial_trace n q hz]
  let p (r : WaveLattice) := iteratedFDerivWithin ℝ n
    (fun y ↦ f y r) (profileDomain a) z
  let W (r : WaveLattice) := latticeWeight r ^ j * profileSlowWeight S b c z
  have hW (r : WaveLattice) : 0 ≤ W r :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight r)) _)
      (zero_le_one.trans (one_le_profile_slow_weight S b c z))
  let g (r : WaveLattice) := if r.1 = q.1 ∧ q.2 = 0 then p r else 0
  have hg : Summable (fun r ↦ ‖g r‖) := by
    have hp := hf.summable_weighted_jet n 0 0 0 hz
    have hp' : Summable (fun r ↦ ‖p r‖) := by
      simpa only [p, profileSlowWeight, pow_zero, one_mul, mul_one] using hp
    apply hp'.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro r
    by_cases hr : r.1 = q.1 ∧ q.2 = 0
    · rw [show g r = p r from ite_eq_left hr]
    · rw [show g r = 0 from ite_eq_right hr, norm_zero]
      exact norm_nonneg _
  change W q * ‖∑' r, g r‖ ≤ C
  calc
    _ ≤ W q * ∑' r, ‖g r‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hg) (hW q)
    _ = ∑' r, W q * ‖g r‖ := (hg.tsum_mul_left _).symm
    _ ≤ ∑' r, W r * ‖p r‖ := by
      apply (hg.mul_left _).tsum_le_tsum _ (hf.summable_weighted_jet n j b c hz)
      intro r
      by_cases hr : r.1 = q.1 ∧ q.2 = 0
      · have hw : latticeWeight q ≤ latticeWeight r := by
          rw [latticeWeight, latticeWeight, ← hr.1, hr.2, quad_height_zero, add_zero]
          exact le_add_of_nonneg_right
            (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _)))
        rw [show g r = p r from ite_eq_left hr]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (zero_le_one.trans (one_le_lattice_weight q)) hw _)
            (zero_le_one.trans (one_le_profile_slow_weight S b c z))) (norm_nonneg _)
      · rw [show g r = 0 from ite_eq_right hr, norm_zero, mul_zero]
        exact mul_nonneg (hW r) (norm_nonneg _)
    _ ≤ C := hC z hz

/-- Subtracting the axial-independent extension of the zero-coordinate trace preserves rapidity. -/
theorem RapidProfile.zero_axial_trace (hf : RapidProfile a S f) :
    RapidProfile a S (profileZeroAxialTrace f) :=
  hf.sub hf.axial_trace

/-- The trace projection commutes with evaluation of the first slow derivative in a real direction. -/
theorem RapidProfile.fderivWithin_axial_trace_apply (hf : RapidProfile a S f)
    (q : WaveLattice) {z : ProfilePoint} (hz : z ∈ profileDomain a) (w : ProfilePoint) :
    fderivWithin ℝ (fun y ↦ profileAxialTrace f y q) (profileDomain a) z w =
      profileAxialTrace
        (fun y r ↦ fderivWithin ℝ (fun y' ↦ f y' r) (profileDomain a) y w) z q := by
  have h (r : WaveLattice) : latticeChar 0 0 0 r = 1 := by
    simp only [latticeChar, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  let T := {r : WaveLattice | r.1 = q.1 ∧ q.2 = 0}
  have hm := (hf.indicator T).fderivWithin_reconstruct_apply 0 0 0 hz w
  simp only [latticeReconstruct, latticeSeries, h, mul_one] at hm
  change fderivWithin ℝ (fun y ↦ ∑' r, T.indicator (f y) r) (profileDomain a) z w = _ at hm
  simp_rw [fderivWithin_profile_indicator_apply] at hm
  simpa only [T, Set.indicator_apply, mem_ofPred_eq, profileAxialTrace] using hm

/-- The complementary zero-trace projection commutes with the first slow directional derivative. -/
theorem RapidProfile.fderivWithin_zero_axial_trace_apply (hf : RapidProfile a S f)
    (q : WaveLattice) {z : ProfilePoint} (hz : z ∈ profileDomain a) (w : ProfilePoint) :
    fderivWithin ℝ (fun y ↦ profileZeroAxialTrace f y q) (profileDomain a) z w =
      profileZeroAxialTrace
        (fun y r ↦ fderivWithin ℝ (fun y' ↦ f y' r) (profileDomain a) y w) z q := by
  change fderivWithin ℝ ((fun y ↦ f y q) - fun y ↦ profileAxialTrace f y q)
    (profileDomain a) z w = _
  rw [fderivWithin_sub (uniqueDiffOn_profile_domain a z hz)
    ((hf.1 q).differentiableOn (by simp) z hz)
    ((hf.axial_trace.1 q).differentiableOn (by simp) z hz)]
  change fderivWithin ℝ (fun y ↦ f y q) (profileDomain a) z w -
    fderivWithin ℝ (fun y ↦ profileAxialTrace f y q) (profileDomain a) z w = _
  rw [hf.fderivWithin_axial_trace_apply q hz w]
  rfl

/-- On a zero axial label the trace projection sums precisely its axial fiber. -/
theorem RapidProfile.axial_trace_apply (hf : RapidProfile a S f)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (m : ℤ × ℤ) (s : ℤ × ℤ) :
    profileAxialTrace f z (m, s) = if s = 0 then (∑' t : ℤ × ℤ, f z (m, t)) else 0 := by
  by_cases hs : s = 0
  · simp only [profileAxialTrace, hs, and_true, ite_true]
    have h : Summable (fun r : WaveLattice ↦ if r.1 = m then f z r else 0) :=
      ((hf.mask {r : WaveLattice | r.1 = m}).slice hz).summable_norm.of_norm
    rw [h.tsum_prod, tsum_eq_single m]
    · simp only [ite_true]
    · intro m' hm'
      simp only [ite_eq_right hm', tsum_zero]
  · simp only [profileAxialTrace, hs, and_false, ite_false, tsum_zero]

/-- Applying the axial trace projection twice gives the same projected coefficients. -/
theorem RapidProfile.axial_trace_idempotent (hf : RapidProfile a S f)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    profileAxialTrace (profileAxialTrace f) z = profileAxialTrace f z := by
  funext q
  obtain ⟨m, s⟩ := q
  rw [hf.axial_trace.axial_trace_apply hz, hf.axial_trace_apply hz]
  by_cases hs : s = 0
  · simp only [ite_eq_left hs]
    simp_rw [hf.axial_trace_apply hz]
    rw [tsum_eq_single (0 : ℤ × ℤ)]
    · simp only [ite_true]
    · intro t ht
      simp only [ite_eq_right ht]
  · simp only [ite_eq_right hs]

/-- The axial trace projection and its complement recover the original profile. -/
theorem profile_axial_trace_add_zero_axial_trace (f : ProfilePoint → WaveLattice → ℂ)
    (z : ProfilePoint) (q : WaveLattice) :
    profileAxialTrace f z q + profileZeroAxialTrace f z q = f z q := by
  rw [profileZeroAxialTrace, add_comm, sub_add_cancel]

/-- The trace projection reconstructs the original axial-zero slice at every axial coordinate. -/
theorem RapidProfile.reconstruct_axial_trace (hf : RapidProfile a S f)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) :
    latticeReconstruct d (profileAxialTrace f z) θ x = latticeReconstruct d (f z) θ 0 := by
  have h₁ := summable_lattice_series (hf.axial_trace.slice hz) (norm_lattice_char d θ x)
  have h₂ := summable_lattice_series (hf.slice hz) (norm_lattice_char d θ 0)
  unfold latticeReconstruct latticeSeries
  rw [h₁.tsum_prod, h₂.tsum_prod]
  apply tsum_congr
  intro m
  simp_rw [hf.axial_trace_apply hz]
  rw [tsum_eq_single (0 : ℤ × ℤ)]
  · simp only [ite_true, ← tsum_mul_right]
    apply tsum_congr
    intro t
    simp only [latticeChar, quadValue, Prod.fst_zero, Prod.snd_zero, Int.cast_zero,
      mul_zero, add_zero, zero_div, zero_mul, sub_zero]
  · intro t ht
    simp only [ite_eq_right ht, zero_mul]

/-- The complementary projection has zero reconstructed trace at fast axial coordinate zero. -/
theorem RapidProfile.reconstruct_zero_axial_trace (hf : RapidProfile a S f)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (d : ℕ) (θ : ℝ × ℝ) :
    latticeReconstruct d (profileZeroAxialTrace f z) θ 0 = 0 := by
  change latticeSeries (f z - profileAxialTrace f z) (latticeChar d θ 0) = 0
  rw [lattice_series_sub (hf.slice hz) (hf.axial_trace.slice hz) (norm_lattice_char d θ 0)]
  exact sub_eq_zero.mpr (hf.reconstruct_axial_trace hz d θ 0).symm

/-- The trace projection preserves coefficient conjugate symmetry. -/
theorem RapidProfile.axial_trace_conj_symmetric (hf : RapidProfile a S f)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (hreal : LatticeConjSymmetric (f z)) :
    LatticeConjSymmetric (profileAxialTrace f z) := by
  intro q
  change profileAxialTrace f z (-q.1, -q.2) = conj (profileAxialTrace f z (q.1, q.2))
  rw [hf.axial_trace_apply hz, hf.axial_trace_apply hz]
  by_cases hq : q.2 = 0
  · rw [ite_eq_left hq, ite_eq_left (neg_eq_zero.mpr hq), Complex.conj_tsum]
    calc
      _ = ∑' t : ℤ × ℤ, f z (-q.1, -t) :=
        ((Equiv.neg (ℤ × ℤ)).tsum_eq (fun t ↦ f z (-q.1, t))).symm
      _ = _ := tsum_congr fun t ↦ hreal (q.1, t)
  · rw [ite_eq_right hq, ite_eq_right (fun h ↦ hq (neg_eq_zero.mp h)), map_zero]

/-- The complementary trace projection preserves coefficient conjugate symmetry. -/
theorem RapidProfile.zero_axial_trace_conj_symmetric (hf : RapidProfile a S f)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (hreal : LatticeConjSymmetric (f z)) :
    LatticeConjSymmetric (profileZeroAxialTrace f z) := by
  intro q
  change f z (-q) - profileAxialTrace f z (-q) = conj (f z q - profileAxialTrace f z q)
  rw [hreal q, hf.axial_trace_conj_symmetric hz hreal q, map_sub]

end NLW
