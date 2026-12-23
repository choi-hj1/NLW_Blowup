module

public import NLW.Oscillator.HillPeriod
public import NLW.Oscillator.PulseAverage

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The change of variables for small Hill frequencies

The translation mode and the scaling mode give a real change of variables for the scaled Hill
system. Its transformed generator is regular at frequency zero, and the change scales the Hermitian
current by the constant `E`, as in (A.29).
-/

public section

namespace NLW

open scoped Matrix Matrix.Norms.Elementwise Topology

/-- The real matrix taking the small-frequency coordinates to the scaled Hill coordinates. -/
@[expose] noncomputable def smallHillChange (P g : ℝ → ℝ) (α k t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![g t, k * (α * P t); deriv g t / k, (1 + α) * g t]

/-- The change is the translation and scaling matrix conjugated by the frequency scaling. -/
theorem smallHillChange_eq_scaled (P g : ℝ → ℝ) (α k t : ℝ) (hk : k ≠ 0) :
    smallHillChange P g α k t =
      !![k, 0; 0, 1] * !![g t, α * P t; deriv g t, (1 + α) * g t] * !![k⁻¹, 0; 0, 1] := by
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [smallHillChange, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, zero_add, add_zero,
      one_mul, mul_one, div_eq_mul_inv]
  rw [mul_right_comm, mul_inv_cancel₀ hk, one_mul]

/-- The coefficient of the frequency factor in the transformed generator. -/
@[expose] noncomputable def smallHillReducedGenerator (P g : ℝ → ℝ) (α E k t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![k * (α * P t) * g t / E, 1 + k ^ 2 * (α * P t) ^ 2 / E;
    -(g t ^ 2 / E), -(k * (α * P t) * g t / E)]

/-- The full generator in the regular small-frequency coordinates. -/
@[expose] noncomputable def smallHillGenerator (P g : ℝ → ℝ) (α E k t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  k • smallHillReducedGenerator P g α E k t

/-- The transformed generator vanishes at zero frequency. -/
@[simp] theorem smallHillGenerator_zero (P g : ℝ → ℝ) (α E t : ℝ) :
    smallHillGenerator P g α E 0 t = 0 :=
  zero_smul ℝ _

/-- At nonzero frequency the determinant is the translation-scaling Wronskian. -/
theorem det_smallHillChange {P g : ℝ → ℝ} {p : ℕ} {k t : ℝ} (hk : k ≠ 0)
    (hP : HasDerivAt P (g t) t) (hg : HasDerivAt g (-(P t ^ p)) t) :
    (smallHillChange P g (oscillatorAlpha p) k t).det =
      (1 + oscillatorAlpha p) * g t ^ 2 + oscillatorAlpha p * P t ^ (p + 1) := by
  rw [smallHillChange, Matrix.det_fin_two_of]
  have hcancel : k * (oscillatorAlpha p * P t) * (deriv g t / k) =
      oscillatorAlpha p * P t * deriv g t := by
    rw [mul_comm k, mul_assoc, mul_div_cancel₀ _ hk]
  rw [hcancel, ← oscillator_wronskian_eq_hill_energy hP hg,
    (hasDerivAt_oscillatorScalingMode hP hg).deriv, hg.deriv, oscillatorScalingMode]
  ring

/-- Along the oscillator the determinant is the constant energy in Hill normalization. -/
theorem det_smallHillChange_eq_energy {P g : ℝ → ℝ} {p : ℕ} {k : ℝ} (hp : 1 < p)
    (hk : k ≠ 0) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (s t : ℝ) :
    (smallHillChange P g (oscillatorAlpha p) k t).det =
      (1 + oscillatorAlpha p) * oscillatorEnergy p (P s) (g s) := by
  rw [det_smallHillChange hk (hP t) (hg t), ← oscillator_wronskian_eq_hill_energy (hP t) (hg t),
    oscillator_wronskian_eq_energy hp (hP t) (hg t), ← oscillatorEnergy_conserved hP hg s t]

private theorem change_mul_generator {a b c d E k : ℝ} (hk : k ≠ 0) (hE : E ≠ 0)
    (hdet : a * d - b * c = E) :
    (!![a, k * b; c / k, d] : Matrix (Fin 2) (Fin 2) ℝ) *
      (k • !![k * b * a / E, 1 + k ^ 2 * b ^ 2 / E;
        -(a ^ 2 / E), -(k * b * a / E)]) = !![0, k * a; -k * a, c - k ^ 2 * b] := by
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · ring
  · ring
  · field_simp [hk, hE]
    linear_combination -a * hdet
  · field_simp [hk, hE]
    linear_combination -k ^ 2 * b * hdet

/-- The derivative of the change of basis is the scaled Hill generator times the change,
minus the change times the small-frequency generator. -/
theorem hasDerivAt_smallHillChange {P g : ℝ → ℝ} {p : ℕ} {E k t : ℝ} (hp : 1 < p)
    (hk : k ≠ 0) (hE : E ≠ 0) (hP : HasDerivAt P (g t) t)
    (hg : ∀ s, HasDerivAt g (-(P s ^ p)) s)
    (henergy : (1 + oscillatorAlpha p) * g t ^ 2 +
      oscillatorAlpha p * P t ^ (p + 1) = E) :
    HasDerivAt (smallHillChange P g (oscillatorAlpha p) k)
      (scaledHillGenerator k ((p : ℝ) * P t ^ (p - 1)) *
        smallHillChange P g (oscillatorAlpha p) k t -
        smallHillChange P g (oscillatorAlpha p) k t *
          smallHillGenerator P g (oscillatorAlpha p) E k t) t := by
  have hpow : P t ^ (p - 1) * P t = P t ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.le_of_lt hp)]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hα : (p : ℝ) * oscillatorAlpha p = 2 + oscillatorAlpha p := by
    unfold oscillatorAlpha
    field_simp [sub_ne_zero.mpr hp'.ne']
    ring
  have hdet : g t * ((1 + oscillatorAlpha p) * g t) -
      (oscillatorAlpha p * P t) * deriv g t = E := by
    rw [← henergy, (hg t).deriv, pow_succ]
    ring
  have hmul : smallHillChange P g (oscillatorAlpha p) k t *
      smallHillGenerator P g (oscillatorAlpha p) E k t =
        !![0, k * g t; -k * g t, deriv g t - k ^ 2 * (oscillatorAlpha p * P t)] :=
    change_mul_generator hk hE hdet
  rw [hmul]
  change HasDerivAt (fun s i j => smallHillChange P g (oscillatorAlpha p) k s i j)
    (fun i j => (_ : Matrix (Fin 2) (Fin 2) ℝ) i j) t
  simp only [hasDerivAt_pi, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [smallHillChange, scaledHillGenerator, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, zero_add, add_zero, sub_zero, (hg t).deriv]
  · rw [mul_div_cancel₀ _ hk]
    exact hg t
  · refine (hP.const_mul (oscillatorAlpha p) |>.const_mul k).congr_deriv ?_
    ring
  · simp_rw [show deriv g = fun s => -(P s ^ p) from funext fun s => (hg s).deriv]
    refine ((hasDerivAt_oscillator_translation_velocity hP).div_const k).congr_deriv ?_
    ring
  · refine ((hg t).const_mul (1 + oscillatorAlpha p)).congr_deriv ?_
    have hpotential :
        ((p : ℝ) * P t ^ (p - 1)) * (oscillatorAlpha p * P t) =
          (2 + oscillatorAlpha p) * P t ^ p := by
      rw [← hα, ← hpow]
      ring
    rw [show (-k - ((p : ℝ) * P t ^ (p - 1)) / k) * (k * (oscillatorAlpha p * P t)) =
      -(k ^ 2 * (oscillatorAlpha p * P t)) -
        ((p : ℝ) * P t ^ (p - 1)) * (oscillatorAlpha p * P t) by
          rw [sub_mul, ← mul_assoc (_ / k), div_mul_cancel₀ _ hk]
          ring, hpotential]
    ring


private theorem hasDerivAt_matrix_mulVec {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
    {S : ℝ → Matrix (Fin 2) (Fin 2) K} {D : Matrix (Fin 2) (Fin 2) K}
    {Z : ℝ → Fin 2 → K} {z' : Fin 2 → K} {t : ℝ}
    (hS : ∀ i j, HasDerivAt (fun s => S s i j) (D i j) t) (hZ : HasDerivAt Z z' t) :
    HasDerivAt (fun s => S s *ᵥ Z s) (D *ᵥ Z t + S t *ᵥ z') t := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := ((hS i 0).mul (hasDerivAt_pi.mp hZ 0)).add
    ((hS i 1).mul (hasDerivAt_pi.mp hZ 1))
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply]
  refine h.congr_deriv ?_
  ring

private theorem differentiableAt_of_change_mulVec {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
    {S : ℝ → Matrix (Fin 2) (Fin 2) K} {Z : ℝ → Fin 2 → K} {t : ℝ}
    (hdet : (S t).det ≠ 0) (hS : ∀ i j, DifferentiableAt ℝ (fun s => S s i j) t)
    (h : DifferentiableAt ℝ (fun s => S s *ᵥ Z s) t) : DifferentiableAt ℝ Z t := by
  have hd : DifferentiableAt ℝ (fun s => (S s).det) t := by
    simp only [Matrix.det_fin_two]
    exact ((hS 0 0).mul (hS 1 1)).sub ((hS 0 1).mul (hS 1 0))
  have hadj : ∀ i j, DifferentiableAt ℝ (fun s => (S s).adjugate i j) t := by
    simp only [Fin.forall_fin_two, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨hS 1 1, (hS 0 1).neg⟩, ⟨(hS 1 0).neg, hS 0 0⟩⟩
  have hInv (i j) : DifferentiableAt ℝ (fun s => (S s)⁻¹ i j) t := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact (hd.inv hdet).mul (hadj i j)
  have hrec : (fun s => (S s)⁻¹ *ᵥ (S s *ᵥ Z s)) =ᶠ[𝓝 t] Z :=
    (hd.continuousAt.eventually_ne hdet).mono fun s hs => by
      change (S s)⁻¹ *ᵥ (S s *ᵥ Z s) = Z s
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs),
        Matrix.one_mulVec]
  have hprod := hasDerivAt_matrix_mulVec
    (S := fun s => (S s)⁻¹) (D := fun i j => deriv (fun s => (S s)⁻¹ i j) t)
    (fun i j => (hInv i j).hasDerivAt) h.hasDerivAt
  exact hprod.differentiableAt.congr_of_eventuallyEq hrec.symm

private theorem small_change_mulVec_iff {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
    {S : ℝ → Matrix (Fin 2) (Fin 2) K} {A B : Matrix (Fin 2) (Fin 2) K}
    {Z : ℝ → Fin 2 → K} {t : ℝ} (hdet : (S t).det ≠ 0)
    (hS : ∀ i j, HasDerivAt (fun s => S s i j) ((A * S t - S t * B) i j) t) :
    HasDerivAt (fun s => S s *ᵥ Z s) (A *ᵥ (S t *ᵥ Z t)) t ↔
      HasDerivAt Z (B *ᵥ Z t) t := by
  constructor
  · intro h
    have hZ := differentiableAt_of_change_mulVec hdet (fun i j => (hS i j).differentiableAt)
      h.differentiableAt
    have hd := (hasDerivAt_matrix_mulVec hS hZ.hasDerivAt).unique h
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hd
    have heq : S t *ᵥ deriv Z t = S t *ᵥ (B *ᵥ Z t) := by
      rw [sub_add_eq_add_sub, sub_eq_iff_eq_add] at hd
      exact add_left_cancel hd
    have heq' := congrArg (fun v => (S t)⁻¹ *ᵥ v) heq
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mul, Matrix.one_mulVec] at heq'
    exact hZ.hasDerivAt.congr_deriv heq'
  · intro h
    refine (hasDerivAt_matrix_mulVec hS h).congr_deriv ?_
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel]

/-- The change of variables intertwines the two real vector ODEs. -/
theorem hasDerivAt_smallHillChange_mulVec_iff {P g : ℝ → ℝ} {p : ℕ} {E k t : ℝ}
    {Z : ℝ → Fin 2 → ℝ} (hp : 1 < p) (hk : k ≠ 0) (hE : E ≠ 0)
    (hP : HasDerivAt P (g t) t) (hg : ∀ s, HasDerivAt g (-(P s ^ p)) s)
    (henergy : (1 + oscillatorAlpha p) * g t ^ 2 +
      oscillatorAlpha p * P t ^ (p + 1) = E) :
    let S := smallHillChange P g (oscillatorAlpha p) k
    let A := scaledHillGenerator k ((p : ℝ) * P t ^ (p - 1))
    let B := smallHillGenerator P g (oscillatorAlpha p) E k t
    HasDerivAt (fun s => S s *ᵥ Z s) (A *ᵥ (S t *ᵥ Z t)) t ↔
      HasDerivAt Z (B *ᵥ Z t) t := by
  dsimp only
  apply small_change_mulVec_iff
  · rwa [det_smallHillChange hk hP (hg t), henergy]
  · have h := hasDerivAt_smallHillChange hp hk hE hP hg henergy
    exact fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

/-- The same real change of basis intertwines the equations for complex-valued solutions. -/
theorem hasDerivAt_smallHillChange_mulVec_complex_iff {P g : ℝ → ℝ} {p : ℕ} {E k t : ℝ}
    {Z : ℝ → Fin 2 → ℂ} (hp : 1 < p) (hk : k ≠ 0) (hE : E ≠ 0)
    (hP : HasDerivAt P (g t) t) (hg : ∀ s, HasDerivAt g (-(P s ^ p)) s)
    (henergy : (1 + oscillatorAlpha p) * g t ^ 2 +
      oscillatorAlpha p * P t ^ (p + 1) = E) :
    let S s := Complex.ofRealHom.mapMatrix (smallHillChange P g (oscillatorAlpha p) k s)
    let A := Complex.ofRealHom.mapMatrix (scaledHillGenerator k ((p : ℝ) * P t ^ (p - 1)))
    let B := Complex.ofRealHom.mapMatrix (smallHillGenerator P g (oscillatorAlpha p) E k t)
    HasDerivAt (fun s => S s *ᵥ Z s) (A *ᵥ (S t *ᵥ Z t)) t ↔
      HasDerivAt Z (B *ᵥ Z t) t := by
  dsimp only
  apply small_change_mulVec_iff
  · rw [← RingHom.map_det, det_smallHillChange hk hP (hg t), henergy]
    exact Complex.ofReal_ne_zero.mpr hE
  · rw [← map_mul, ← map_mul, ← map_sub]
    have h := hasDerivAt_smallHillChange hp hk hE hP hg henergy
    exact fun i j => (hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j).ofReal_comp

/-- The Hermitian matrix whose quadratic form is the imaginary part of
the conjugate of position times scaled velocity. -/
@[expose] noncomputable def hillCurrentMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (2 * Complex.I); -(1 / (2 * Complex.I)), 0]

/-- A real two-dimensional matrix pulls back the Hermitian current by its determinant. -/
theorem conjTranspose_hillCurrentMatrix_mul_ofReal (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Complex.ofRealHom.mapMatrix M)ᴴ * hillCurrentMatrix * Complex.ofRealHom.mapMatrix M =
      (M.det : ℂ) • hillCurrentMatrix := by
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [hillCurrentMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.star_def,
      Complex.conj_ofReal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two, Complex.ofReal_sub, Complex.ofReal_mul] <;>
    ring

/-- The real change multiplies the Hermitian current by the constant Hill energy. -/
theorem smallHillChange_current_matrix {P g : ℝ → ℝ} {p : ℕ} {k : ℝ} (hp : 1 < p)
    (hk : k ≠ 0) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (s t : ℝ) :
    let S := Complex.ofRealHom.mapMatrix (smallHillChange P g (oscillatorAlpha p) k t)
    Sᴴ * hillCurrentMatrix * S =
      (((1 + oscillatorAlpha p) * oscillatorEnergy p (P s) (g s) : ℝ) : ℂ) • hillCurrentMatrix := by
  dsimp only
  rw [conjTranspose_hillCurrentMatrix_mul_ofReal, det_smallHillChange_eq_energy hp hk hP hg s t]

/-- For arbitrary complex input, the imaginary current is multiplied by the real determinant. -/
theorem im_conj_mul_ofReal_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℂ) :
    let w := Complex.ofRealHom.mapMatrix M *ᵥ z
    (star (w 0) * w 1).im = M.det * (star (z 0) * z 1).im := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Matrix.det_fin_two, Complex.star_def, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The scalar current in the scaled complex Hill coordinates equals the
small-coordinate current times the constant Hill energy. -/
theorem smallHillChange_current {P g : ℝ → ℝ} {p : ℕ} {k : ℝ} (hp : 1 < p)
    (hk : k ≠ 0) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (s t : ℝ) (z : Fin 2 → ℂ) :
    let w := Complex.ofRealHom.mapMatrix (smallHillChange P g (oscillatorAlpha p) k t) *ᵥ z
    (star (w 0) * w 1).im =
      ((1 + oscillatorAlpha p) * oscillatorEnergy p (P s) (g s)) * (star (z 0) * z 1).im := by
  dsimp only
  rw [im_conj_mul_ofReal_mulVec, det_smallHillChange_eq_energy hp hk hP hg s t]

/-- The mean of the reduced generator over the centered oscillator pulse
at frequency zero, with the energy evaluated at the right endpoint. -/
theorem average_smallHillReducedGenerator_zero {P g : ℝ → ℝ} {p : ℕ} (hp : 1 < p)
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (ha : P (-(Real.pi / 2)) = 0) (hb : P (Real.pi / 2) = 0)
    (hgb : g (Real.pi / 2) ≠ 0) :
    let E := (1 + oscillatorAlpha p) * oscillatorEnergy p (P (Real.pi / 2)) (g (Real.pi / 2))
    Matrix.of (fun i j : Fin 2 =>
      (∫ t in -(Real.pi / 2)..(Real.pi / 2),
        smallHillReducedGenerator P g (oscillatorAlpha p) E 0 t i j) / Real.pi) =
      !![0, 1; -(1 / (1 + 2 * oscillatorAlpha p)), 0] := by
  dsimp only
  simp only [oscillatorEnergy, hb, zero_pow (Nat.succ_ne_zero p), mul_zero, add_zero]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hα : 0 < oscillatorAlpha p := div_pos zero_lt_two (sub_pos.mpr hp')
  have h₁ : 1 + oscillatorAlpha p ≠ 0 := (add_pos zero_lt_one hα).ne'
  have hlength : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [smallHillReducedGenerator, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, neg_zero,
      intervalIntegral.integral_const, smul_eq_mul, hlength, mul_zero, mul_one,
      div_self Real.pi_ne_zero]
  rw [show (fun t => -(g t ^ 2 / ((1 + oscillatorAlpha p) * g (Real.pi / 2) ^ 2))) =
    (fun t => -((g t / g (Real.pi / 2)) ^ 2 / (1 + oscillatorAlpha p))) from
      funext fun t => by rw [div_pow, ← div_mul_eq_div_div, mul_comm (g (Real.pi / 2) ^ 2)],
    intervalIntegral.integral_neg, intervalIntegral.integral_div,
    oscillator_integral_normalized_sq_velocity hp hP hg ha hb hgb]
  field_simp [Real.pi_ne_zero, h₁]

end NLW
