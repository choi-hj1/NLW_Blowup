module

public import NLW.Oscillator.SmallBloch
public import NLW.Oscillator.SmallTransferComparison
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import NLW.Oscillator.SmallExtension
import NLW.Oscillator.SmallInitial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The regular small-frequency Hill frame

The reduced transfer evolves the initial Bloch vector in regular coordinates.
Removing the Bloch phase and normalizing the energy-weighted current gives the
positive column. Its conjugate gives the negative column.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ContDiff

namespace NLW

section Regular

variable {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g) (α E : ℝ)

/-- The positive reduced Hill column with its Bloch phase removed and its
energy-weighted current normalized. -/
@[expose] noncomputable def regularHillColumn (k β : ℝ) (z : Fin 2 → ℂ) (t : ℝ) :
    Fin 2 → ℂ :=
  (Complex.exp ((↑(-β * t) : ℂ) * Complex.I) /
    (↑(Real.sqrt (E * (conj (z 0) * z 1).im)) : ℂ)) •
    (Complex.ofRealHom.mapMatrix (smallHillTransfer hP hg α E k t) *ᵥ z)

/-- The reduced Hill frame with the positive column first and its conjugate second. -/
@[expose] noncomputable def regularHillFrame (k β : ℝ) (z : Fin 2 → ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i => ![regularHillColumn hP hg α E k β z t i,
    conj (regularHillColumn hP hg α E k β z t i)]

variable {α E} {k β : ℝ}

local notation "M" => smallHillTransfer hP hg α E k
local notation "A" => smallHillGenerator P g α E k
local notation "U" => regularHillColumn hP hg α E k β
local notation "R" => regularHillFrame hP hg α E k β

/-- The normalized initial column is the prescribed vector divided by the
square root of its energy-weighted current. -/
theorem regularHillColumn_initial (z : Fin 2 → ℂ) :
    U z 0 = (↑(Real.sqrt (E * (conj (z 0) * z 1).im)) : ℂ)⁻¹ • z := by
  simp [regularHillColumn, div_eq_mul_inv]

/-- At zero frequency and zero Bloch phase the column is constant in the angle. -/
theorem regularHillColumn_zero (z : Fin 2 → ℂ) (t : ℝ) :
    regularHillColumn hP hg α E 0 0 z t =
      (↑(Real.sqrt (E * (conj (z 0) * z 1).im)) : ℂ)⁻¹ • z := by
  simp [regularHillColumn, div_eq_mul_inv]

/-- A periodic generator gives the transfer shift identity by uniqueness. -/
theorem smallHillTransfer_add_period {T : ℝ} (hper : Function.Periodic A T) (t : ℝ) :
    M (t + T) = M t * M T := by
  have hshift (s : ℝ) (i j : Fin 2) :
      HasDerivAt (fun u => M (u + T) i j) ((A s * M (s + T)) i j) s := by
    have hd := hasDerivAt_pi.mp (hasDerivAt_pi.mp
      (hasDerivAt_smallHillTransfer hP hg α E k (s + T)) i) j
    simpa only [hper s, mul_one, Function.comp_def] using
      hd.comp s
        ((hasDerivAt_id' s).add_const T)
  have hunit : IsUnit (M T).det := by rw [det_smallHillTransfer]; exact isUnit_one
  have heq : Set.EqOn (fun u => M (u + T) * (M T)⁻¹) M (Set.Icc (min 0 t) (max 0 t)) := by
    apply eqOn_smallHillTransfer hP hg α E ⟨min_le_left _ _, le_max_left _ _⟩
    · rw [zero_add, Matrix.mul_nonsing_inv _ hunit]
    · intro s _
      apply HasDerivAt.hasDerivWithinAt
      apply hasDerivAt_pi.mpr
      intro i
      apply hasDerivAt_pi.mpr
      intro j
      rw [← Matrix.mul_assoc]
      simpa only [Matrix.mul_apply, Fin.sum_univ_two] using
        ((hshift s i 0).mul_const ((M T)⁻¹ 0 j)).fun_add
          ((hshift s i 1).mul_const ((M T)⁻¹ 1 j))
  have ht := heq (show t ∈ Set.Icc (min 0 t) (max 0 t) from
    ⟨min_le_right _ _, le_max_right _ _⟩)
  exact (Matrix.nonsing_inv_mul_cancel_right _ _ hunit).symm.trans
    (congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B * M T) ht)

/-- Antiperiodic oscillator position and velocity give a π-periodic generator. -/
theorem periodic_smallHillGenerator (hPa : Function.Antiperiodic P Real.pi)
    (hga : Function.Antiperiodic g Real.pi) :
    Function.Periodic A Real.pi := by
  intro t
  simp only [smallHillGenerator, smallHillReducedGenerator, hPa t, hga t, mul_neg,
    neg_mul, neg_neg, neg_sq]

/-- A monodromy eigenpair gives a periodic reduced column. -/
theorem periodic_regularHillColumn {T : ℝ} (hper : Function.Periodic A T)
    (z : Fin 2 → ℂ) (heig : Complex.ofRealHom.mapMatrix (M T) *ᵥ z =
      Complex.exp ((↑(β * T) : ℂ) * Complex.I) • z) :
    Function.Periodic (U z) T := by
  intro t
  have hphase :
      Complex.exp ((↑(-β * (t + T)) : ℂ) * Complex.I) *
        Complex.exp ((↑(β * T) : ℂ) * Complex.I) =
      Complex.exp ((↑(-β * t) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold regularHillColumn
  rw [smallHillTransfer_add_period hP hg hper, RingHom.mapMatrix_apply,
    Matrix.map_mul (f := Complex.ofRealHom), ← Matrix.mulVec_mulVec]
  rw [RingHom.mapMatrix_apply] at heig
  rw [heig, Matrix.mulVec_smul, smul_smul]
  congr 1
  rw [div_mul_eq_mul_div, hphase]

/-- Both columns of the reduced frame have the monodromy period. -/
theorem periodic_regularHillFrame {T : ℝ} (hper : Function.Periodic A T)
    (z : Fin 2 → ℂ) (heig : Complex.ofRealHom.mapMatrix (M T) *ᵥ z =
      Complex.exp ((↑(β * T) : ℂ) * Complex.I) • z) :
    Function.Periodic (R z) T := by
  intro t
  unfold regularHillFrame
  rw [periodic_regularHillColumn hP hg hper z heig t]

/-- The regular oscillator frame is π-periodic for the positive Bloch multiplier
of the period transfer. -/
theorem periodic_regularHillFrame_pi (hPg : ∀ t, HasDerivAt P (g t) t)
    (hPa : Function.Antiperiodic P Real.pi) (z : Fin 2 → ℂ)
    (heig : Complex.ofRealHom.mapMatrix (M Real.pi) *ᵥ z =
      Complex.exp ((↑(β * Real.pi) : ℂ) * Complex.I) • z) :
    Function.Periodic (R z) Real.pi :=
  periodic_regularHillFrame hP hg
    (periodic_smallHillGenerator hPa (antiperiodic_of_hasDerivAt hPg hPa)) z heig

private theorem hasDerivAt_regularHillColumn_entry (z : Fin 2 → ℂ) (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s => U z s i)
      ((Complex.ofRealHom.mapMatrix (A t) *ᵥ U z t) i -
        (β : ℂ) * Complex.I * U z t i) t := by
  have h (j : Fin 2) := hasDerivAt_pi.mp (hasDerivAt_pi.mp
    (hasDerivAt_smallHillTransfer hP hg α E k t) i) j
  have hc (j : Fin 2) :
      HasDerivAt (fun s => (↑(M s i j) : ℂ)) (↑((A t * M t) i j) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h j)
  have hd := ((hc 0).mul_const (z 0)).fun_add ((hc 1).mul_const (z 1))
  have harg : HasDerivAt (fun s : ℝ => (↑(-β * s) : ℂ) * Complex.I)
      (-(β : ℂ) * Complex.I) t := by
    simpa only [Function.comp_apply, Complex.ofRealCLM_apply, mul_one, Complex.ofReal_neg] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).const_mul (-β))).mul_const Complex.I
  have he := (Complex.hasStrictFDerivAt_exp_real _).hasFDerivAt.comp_hasDerivAt t harg
  change HasDerivAt (fun s : ℝ => Complex.exp ((↑(-β * s) : ℂ) * Complex.I))
    (Complex.exp ((↑(-β * t) : ℂ) * Complex.I) * (-(β : ℂ) * Complex.I)) t at he
  have hprod := (he.div_const (↑(Real.sqrt (E * (conj (z 0) * z 1).im)) : ℂ)).fun_mul hd
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [regularHillColumn, Pi.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.ofRealHom_eq_coe]
  · simp only [regularHillColumn, Pi.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul, div_eq_mul_inv]
    ring

/-- The positive column satisfies the reduced Hill ODE with its Bloch phase removed. -/
theorem hasDerivAt_regularHillColumn (z : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (U z)
      (Complex.ofRealHom.mapMatrix (A t) *ᵥ U z t -
        ((β : ℂ) * Complex.I) • U z t) t :=
  hasDerivAt_pi.mpr (hasDerivAt_regularHillColumn_entry hP hg z t)

/-- The frame satisfies the angle equation of the regular diagonalization. -/
theorem hasDerivAt_regularHillFrame (z : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (R z)
      (Complex.ofRealHom.mapMatrix (A t) * R z t -
        R z t * Matrix.diagonal ![(β : ℂ) * Complex.I, -((β : ℂ) * Complex.I)]) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  simp only [Fin.forall_fin_two]
  constructor
  · refine (hasDerivAt_regularHillColumn_entry hP hg z t i).congr_deriv ?_
    rw [Matrix.sub_apply, Matrix.mul_diagonal]
    simp [regularHillFrame, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, mul_comm]
  · refine (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_regularHillColumn_entry hP hg z t i)).congr_deriv ?_
    change conj (_ - _) = _
    rw [Matrix.sub_apply, Matrix.mul_diagonal]
    simp only [regularHillFrame, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, RingHom.mapMatrix_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

/-- The determinant-one transfer preserves the imaginary current before normalization,
so the normalized column has energy-weighted current one. -/
theorem regularHillColumn_current (z : Fin 2 → ℂ) (hE : 0 < E)
    (hz : 0 < (conj (z 0) * z 1).im) (t : ℝ) :
    E * (conj (U z t 0) * U z t 1).im = 1 := by
  let c := (conj (z 0) * z 1).im
  let w := Complex.ofRealHom.mapMatrix (M t) *ᵥ z
  let r : ℂ := Real.sqrt (E * c)
  let p := Complex.exp ((↑(-β * t) : ℂ) * Complex.I)
  have hw : (conj (w 0) * w 1).im = c := by
    simpa only [w, c, Complex.star_def, det_smallHillTransfer, one_mul] using
      im_conj_mul_ofReal_mulVec (M t) z
  have hp : conj p * p = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  have hr : conj r = r := Complex.conj_ofReal _
  have hm : r⁻¹ * r⁻¹ = (↑((E * c)⁻¹) : ℂ) := by
    rw [← mul_inv, ← pow_two]
    change ((↑(Real.sqrt (E * c)) : ℂ) ^ 2)⁻¹ = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_pos hE hz).le, Complex.ofReal_inv]
  change E * (conj ((p / r) * w 0) * ((p / r) * w 1)).im = 1
  simp only [div_eq_mul_inv]
  rw [map_mul, map_mul, map_inv₀, hr,
    mul_mul_mul_comm (conj p * r⁻¹) _ (p * r⁻¹),
    mul_mul_mul_comm (conj p) _ p, hp, one_mul, hm,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hw,
    mul_comm ((E * c)⁻¹) c, ← mul_assoc]
  exact mul_inv_cancel₀ (mul_pos hE hz).ne'

private theorem current_self (x y : ℂ) :
    (conj x * y - conj y * x) / (2 * Complex.I) = (↑(conj x * y).im : ℂ) := by
  rw [Complex.im_eq_sub_conj, map_mul, Complex.conj_conj, mul_comm x]

/-- The energy-weighted Hermitian current of the frame is the signed diagonal form. -/
theorem regularHillFrame_current (z : Fin 2 → ℂ) (hE : 0 < E)
    (hz : 0 < (conj (z 0) * z 1).im) (t : ℝ) :
    (R z t)ᴴ * ((E : ℂ) • hillCurrentMatrix) * R z t =
      Matrix.diagonal ![1, -1] := by
  let x := U z t 0
  let y := U z t 1
  have hp : E * (conj x * y).im = 1 := regularHillColumn_current hP hg z hE hz t
  have hpC : (E : ℂ) * (↑(conj x * y).im : ℂ) = 1 := by exact_mod_cast hp
  have hn : (conj (conj x) * conj y).im = -(conj x * y).im := by
    rw [← map_mul, Complex.conj_im]
  have hentry (i j : Fin 2) :
      ((R z t)ᴴ * ((E : ℂ) • hillCurrentMatrix) * R z t) i j =
      (E : ℂ) * ((conj (R z t 0 i) * R z t 1 j -
        conj (R z t 1 i) * R z t 0 j) / (2 * Complex.I)) := by
    simp only [hillCurrentMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul]
    ring
  ext i j
  rw [hentry]
  fin_cases i <;> fin_cases j
  · change (E : ℂ) * ((conj x * y - conj y * x) / (2 * Complex.I)) = 1
    rw [current_self, hpC]
  · change (E : ℂ) * ((conj x * conj y - conj y * conj x) / (2 * Complex.I)) = 0
    rw [mul_comm (conj y), sub_self, zero_div, mul_zero]
  · change (E : ℂ) * ((conj (conj x) * y - conj (conj y) * x) / (2 * Complex.I)) = 0
    rw [Complex.conj_conj, Complex.conj_conj, mul_comm y, sub_self, zero_div, mul_zero]
  · change (E : ℂ) * ((conj (conj x) * conj y - conj (conj y) * conj x) /
      (2 * Complex.I)) = -1
    rw [current_self, hn, Complex.ofReal_neg, mul_neg, hpC]

/-- The signed current identity implies that the reduced frame is invertible. -/
theorem det_regularHillFrame_ne_zero (z : Fin 2 → ℂ) (hE : 0 < E)
    (hz : 0 < (conj (z 0) * z 1).im) (t : ℝ) : (R z t).det ≠ 0 := by
  intro hdet
  have hd := congrArg Matrix.det (regularHillFrame_current hP hg (α := α) (k := k) (β := β) z hE hz t)
  simp [Matrix.det_mul, hdet, Matrix.det_diagonal, Fin.prod_univ_two] at hd

/-- Positive oscillator energy and positive initial current make the frame a unit
in the complex matrix algebra. -/
theorem isUnit_regularHillFrame (z : Fin 2 → ℂ) (hE : 0 < E)
    (hz : 0 < (conj (z 0) * z 1).im) (t : ℝ) : IsUnit (R z t) :=
  (Matrix.isUnit_iff_isUnit_det (R z t)).mpr
    (isUnit_iff_ne_zero.mpr (det_regularHillFrame_ne_zero hP hg z hE hz t))

end Regular

/-- The zero-frequency frame for the oscillator's divided period eigenpair,
with the exact initial phase slope in its second row. -/
theorem regularHillFrame_oscillator_zero {p : ℕ} {P g : ℝ → ℝ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (heven : Function.Even P) (hanti : Function.Antiperiodic P Real.pi)
    (t : ℝ) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
    let hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
    let E := smallHillEnergy p P g
    let M := smallHillPeriodMatrix p hPc hgc
    let b := 1 / Real.sqrt (1 + 2 * oscillatorAlpha p)
    regularHillFrame hPc hgc (oscillatorAlpha p) E 0 (smallBlochPhase M 0) (smallBlochVector M 0) t =
      (↑(Real.sqrt (E * b)) : ℂ)⁻¹ • !![1, 1; (b : ℂ) * Complex.I, -((b : ℂ) * Complex.I)] := by
  dsimp only
  let hPc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hP s).continuousAt
  let hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  let E := smallHillEnergy p P g
  let M := smallHillPeriodMatrix p hPc hgc
  let b := 1 / Real.sqrt (1 + 2 * oscillatorAlpha p)
  change regularHillFrame hPc hgc (oscillatorAlpha p) E 0 (smallBlochPhase M 0)
    (smallBlochVector M 0) t = _
  have hα : 0 ≤ oscillatorAlpha p := by
    unfold oscillatorAlpha
    refine div_nonneg (by norm_num) (sub_nonneg.mpr ?_)
    exact_mod_cast hp.le
  have hα' : 0 < 1 + 2 * oscillatorAlpha p :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zero_le_two hα)
  have hM : ContDiff ℝ ∞ M := contDiff_smallHillTransfer hPc hgc _ _ Real.pi
  have hjet : deriv M 0 =
      !![0, Real.pi; -(Real.pi / (1 + 2 * oscillatorAlpha p)), 0] :=
    deriv_smallHillTransfer_period_zero hp hodd hP hg h₀ heven hanti
  have hcol : regularHillColumn hPc hgc (oscillatorAlpha p) E 0 (smallBlochPhase M 0)
      (smallBlochVector M 0) t = (↑(Real.sqrt (E * b)) : ℂ)⁻¹ •
        ![1, (b : ℂ) * Complex.I] := by
    rw [small_bloch_phase_zero, regularHillColumn_zero]
    have hnorm := (small_bloch_extension_zero (E := E) hM
      (smallHillTransfer_period_zero hPc hgc _ _) hα' hjet).2
    simpa only [smallBlochCurrentVector, smallBlochDiscriminant, smallBlochVector,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      small_hill_current, Complex.ofReal_inv, b] using hnorm
  unfold regularHillFrame
  rw [hcol]
  change Matrix.of (fun i => ![
    ((↑(Real.sqrt (E * b)) : ℂ)⁻¹ • ![1, (b : ℂ) * Complex.I]) i,
    conj (((↑(Real.sqrt (E * b)) : ℂ)⁻¹ • ![1, (b : ℂ) * Complex.I]) i)]) =
    (↑(Real.sqrt (E * b)) : ℂ)⁻¹ • !![1, 1; (b : ℂ) * Complex.I, -((b : ℂ) * Complex.I)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [map_mul, map_inv₀, Complex.conj_I]

end NLW
