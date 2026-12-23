module

public import NLW.Oscillator.SmallChange
public import Mathlib.Analysis.Calculus.Deriv.Prod

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed current in the low-frequency frame

The current normalization gives a skew derivative term for the inverse frame.
The Hermitian part of the transported lower matrix then determines both diagonal rates.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter

namespace NLW

/-- The normalized current in the two traveling coordinates. -/
@[expose] def lowSignedCurrent : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

/-- The lower matrix in the low-frequency amplitude system. -/
@[expose] noncomputable def lowDriftMatrix (r₁ c δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((r₁ - c - δ / 2 : ℝ) : ℂ), ((-c + δ / 2 : ℝ) : ℂ)]

/-- The lower matrix after the inverse frame and its slow frequency derivative act. -/
@[expose] noncomputable def lowFrameDriftMatrix (r₁ c δ k : ℝ)
    (T R T' : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  T * lowDriftMatrix r₁ c δ * R + ((((r₁ - δ) * k : ℝ) : ℂ) • (T' * R))

/-- The original lower matrix has scalar Hermitian part relative to the Hill current. -/
theorem lowDriftMatrix_current (r₁ c δ : ℝ) :
    (lowDriftMatrix r₁ c δ)ᴴ * hillCurrentMatrix +
      hillCurrentMatrix * lowDriftMatrix r₁ c δ =
        ((r₁ - 2 * c : ℝ) : ℂ) • hillCurrentMatrix := by
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [lowDriftMatrix, hillCurrentMatrix, Matrix.vecMul_diagonal, smul_eq_mul] <;> ring

private theorem current_pair_mul {A B C D J : Matrix (Fin 2) (Fin 2) ℂ} :
    (A * B)ᴴ * J * (C * D) = Bᴴ * (Aᴴ * J * C) * D := by
  simp only [Matrix.conjTranspose_mul, mul_assoc]

private theorem hasDerivWithinAt_matrix_mul {F G : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {F' G' : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {k : ℝ}
    (hF : HasDerivWithinAt F F' s k) (hG : HasDerivWithinAt G G' s k) :
    HasDerivWithinAt (fun x => F x * G x) (F' * G k + F k * G') s k := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply hasDerivWithinAt_pi.mpr
  intro j
  have hentry (a : Fin 2) :=
    ((hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hF i) a).fun_mul
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hG a) j))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two, add_add_add_comm]
    using (hentry 0).fun_add (hentry 1)

private theorem hasDerivWithinAt_matrix_mulVec {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {F' : Matrix (Fin 2) (Fin 2) ℂ} {Z : ℝ → Fin 2 → ℂ} {Z' : Fin 2 → ℂ}
    {s : Set ℝ} {k : ℝ} (hF : HasDerivWithinAt F F' s k)
    (hZ : HasDerivWithinAt Z Z' s k) :
    HasDerivWithinAt (fun x => F x *ᵥ Z x) (F' *ᵥ Z k + F k *ᵥ Z') s k := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  have hentry (a : Fin 2) :=
    (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hF i) a).fun_mul
      (hasDerivWithinAt_pi.mp hZ a)
  simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, add_add_add_comm]
    using (hentry 0).fun_add (hentry 1)

/-- Along the slow frequency drift, changing an amplitude to the inverse frame
gives the lower coefficient from the chain and product rules. -/
theorem hasDerivWithinAt_lowFrame_amplitude {T : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {R T' : Matrix (Fin 2) (Fin 2) ℂ} {Z : ℝ → Fin 2 → ℂ}
    {κ : ℝ → ℝ} {s t : Set ℝ} {a : ℝ} (r₁ c δ : ℝ)
    (hκ : HasDerivWithinAt κ ((r₁ - δ) * κ a) t a)
    (hκmaps : Set.MapsTo κ t s)
    (hT : HasDerivWithinAt T T' s (κ a))
    (hRT : R * T (κ a) = 1)
    (hZ : HasDerivWithinAt Z (lowDriftMatrix r₁ c δ *ᵥ Z a) t a) :
    HasDerivWithinAt (fun x => T (κ x) *ᵥ Z x)
      (lowFrameDriftMatrix r₁ c δ (κ a) (T (κ a)) R T' *ᵥ (T (κ a) *ᵥ Z a)) t a := by
  refine (hasDerivWithinAt_matrix_mulVec (hT.scomp a hκ hκmaps) hZ).congr_deriv ?_
  simp only [lowFrameDriftMatrix, Matrix.mulVec_mulVec, add_mul, smul_mul_assoc, mul_assoc,
    hRT, mul_one, Matrix.add_mulVec, Matrix.smul_mulVec, Function.comp_apply]
  have hsmul (b : ℝ) (v : Fin 2 → ℂ) : b • v = (b : ℂ) • v := by
    funext i
    exact Complex.real_smul
  rw [hsmul, add_comm]

private theorem hasDerivWithinAt_matrix_conjTranspose {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {F' : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {k : ℝ}
    (hF : HasDerivWithinAt F F' s k) :
    HasDerivWithinAt (fun x => (F x)ᴴ) F'ᴴ s k := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply hasDerivWithinAt_pi.mpr
  intro j
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivWithinAt k
    (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hF j) i)

private theorem inverse_pullback {T R J D : Matrix (Fin 2) (Fin 2) ℂ}
    (hRT : R * T = 1) (hcurrent : Rᴴ * J * R = D) :
    Tᴴ * D * T = J := by
  rw [← hcurrent, ← current_pair_mul, hRT, Matrix.conjTranspose_one, one_mul, mul_one]

/-- Differentiating the current normalization gives signed skewness of the inverse-frame
logarithmic derivative. The identities need only hold in a neighborhood within the domain. -/
theorem lowFrame_derivative_current {T R : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {T' : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {k E : ℝ}
    (hk : k ∈ s) (hs : UniqueDiffWithinAt ℝ s k)
    (hT : HasDerivWithinAt T T' s k)
    (hTR : T k * R k = 1)
    (hRT : ∀ᶠ x in 𝓝[s] k, R x * T x = 1)
    (hcurrent : ∀ᶠ x in 𝓝[s] k,
      (R x)ᴴ * ((E : ℂ) • hillCurrentMatrix) * R x = lowSignedCurrent) :
    (T' * R k)ᴴ * lowSignedCurrent + lowSignedCurrent * (T' * R k) = 0 := by
  have hback : ∀ᶠ x in 𝓝[s] k,
      (T x)ᴴ * lowSignedCurrent * T x = (E : ℂ) • hillCurrentMatrix :=
    (hRT.and hcurrent).mono fun _ h => inverse_pullback h.1 h.2
  have hderiv : HasDerivWithinAt (fun x => (T x)ᴴ * lowSignedCurrent * T x)
      (T'ᴴ * lowSignedCurrent * T k + (T k)ᴴ * lowSignedCurrent * T') s k := by
    have h := hasDerivWithinAt_matrix_mul
      (hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_conjTranspose hT)
        (hasDerivWithinAt_const k s lowSignedCurrent)) hT
    simpa only [mul_zero, add_zero] using h
  have hzero : HasDerivWithinAt (fun x => (T x)ᴴ * lowSignedCurrent * T x) 0 s k :=
    (hasDerivWithinAt_const k s ((E : ℂ) • hillCurrentMatrix)).congr_of_eventuallyEq_of_mem
      hback hk
  have h := (hderiv.derivWithin hs).symm.trans (hzero.derivWithin hs)
  have hcongr := congrArg (fun M => (R k)ᴴ * M * R k) h
  simpa only [mul_add, add_mul, ← current_pair_mul, hTR, Matrix.conjTranspose_one,
    one_mul, mul_one, mul_zero, zero_mul] using hcongr

private theorem lowFrame_conjugated_current {T R C J D : Matrix (Fin 2) (Fin 2) ℂ}
    (hRT : R * T = 1) (hcurrent : Rᴴ * J * R = D) :
    (T * C * R)ᴴ * D + D * (T * C * R) = Rᴴ * (Cᴴ * J + J * C) * R := by
  rw [← hcurrent, mul_add, add_mul]
  congr 1
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      _ = Rᴴ * (Cᴴ * ((Tᴴ * Rᴴ) * J)) * R := by simp only [mul_assoc]
      _ = _ := by rw [← Matrix.conjTranspose_mul, hRT, Matrix.conjTranspose_one, one_mul,
        mul_assoc]
  · calc
      _ = Rᴴ * J * ((R * T) * (C * R)) := by simp only [mul_assoc]
      _ = _ := by simp only [hRT, one_mul, mul_assoc]

/-- The transported lower matrix has the same scalar current rate in the signed frame. -/
theorem lowFrameDriftMatrix_current {T R : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {T' : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {k E : ℝ}
    (r₁ c δ : ℝ) (hk : k ∈ s) (hs : UniqueDiffWithinAt ℝ s k)
    (hT : HasDerivWithinAt T T' s k)
    (hTR : T k * R k = 1)
    (hRT : ∀ᶠ x in 𝓝[s] k, R x * T x = 1)
    (hcurrent : ∀ᶠ x in 𝓝[s] k,
      (R x)ᴴ * ((E : ℂ) • hillCurrentMatrix) * R x = lowSignedCurrent) :
    (lowFrameDriftMatrix r₁ c δ k (T k) (R k) T')ᴴ * lowSignedCurrent +
      lowSignedCurrent * lowFrameDriftMatrix r₁ c δ k (T k) (R k) T' =
        ((r₁ - 2 * c : ℝ) : ℂ) • lowSignedCurrent := by
  have hskew := lowFrame_derivative_current hk hs hT hTR hRT hcurrent
  have hnormal : (R k)ᴴ * ((E : ℂ) • hillCurrentMatrix) * R k = lowSignedCurrent :=
    Filter.EventuallyEq.eq_of_nhdsWithin
      (f := fun x => (R x)ᴴ * ((E : ℂ) • hillCurrentMatrix) * R x)
      (g := fun _ => lowSignedCurrent) hcurrent hk
  have hRTk : R k * T k = 1 :=
    Filter.EventuallyEq.eq_of_nhdsWithin (f := fun x => R x * T x) (g := fun _ => 1) hRT hk
  have horiginal :
      (lowDriftMatrix r₁ c δ)ᴴ * ((E : ℂ) • hillCurrentMatrix) +
        ((E : ℂ) • hillCurrentMatrix) * lowDriftMatrix r₁ c δ =
          ((r₁ - 2 * c : ℝ) : ℂ) • ((E : ℂ) • hillCurrentMatrix) := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, lowDriftMatrix_current, smul_comm]
  simp only [lowFrameDriftMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, add_add_add_comm, ← smul_add, hskew, smul_zero, add_zero]
  rw [lowFrame_conjugated_current hRTk hnormal, horiginal,
    mul_smul_comm, smul_mul_assoc, hnormal]

/-- On any domain with a unique frequency derivative, twice the real part of each
diagonal entry of the transformed lower matrix equals the original current rate. -/
theorem two_mul_re_lowFrameDriftMatrix_diag {T R : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {T' : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {k E : ℝ}
    (r₁ c δ : ℝ) (hk : k ∈ s) (hs : UniqueDiffWithinAt ℝ s k)
    (hT : HasDerivWithinAt T T' s k)
    (hTR : T k * R k = 1)
    (hRT : ∀ᶠ x in 𝓝[s] k, R x * T x = 1)
    (hcurrent : ∀ᶠ x in 𝓝[s] k,
      (R x)ᴴ * ((E : ℂ) • hillCurrentMatrix) * R x = lowSignedCurrent)
    (i : Fin 2) :
    2 * (lowFrameDriftMatrix r₁ c δ k (T k) (R k) T' i i).re = r₁ - 2 * c := by
  have h := lowFrameDriftMatrix_current r₁ c δ hk hs hT hTR hRT hcurrent
  have hdiag := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M i i).re) h
  fin_cases i <;>
    simp [lowSignedCurrent, Matrix.conjTranspose_apply,
      smul_eq_mul, Complex.add_re] at hdiag ⊢ <;> linarith

/-- The diagonal rates at frequency zero only require right-hand differentiability
and the normalization in a right neighborhood. -/
theorem two_mul_re_lowFrameDriftMatrix_diag_zero {T R : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {T' : Matrix (Fin 2) (Fin 2) ℂ} {E : ℝ}
    (r₁ c δ : ℝ)
    (hT : HasDerivWithinAt T T' (Set.Ici 0) 0)
    (hTR : T 0 * R 0 = 1)
    (hRT : ∀ᶠ x in 𝓝[Set.Ici 0] 0, R x * T x = 1)
    (hcurrent : ∀ᶠ x in 𝓝[Set.Ici 0] 0,
      (R x)ᴴ * ((E : ℂ) • hillCurrentMatrix) * R x = lowSignedCurrent)
    (i : Fin 2) :
    2 * (lowFrameDriftMatrix r₁ c δ 0 (T 0) (R 0) T' i i).re = r₁ - 2 * c :=
  two_mul_re_lowFrameDriftMatrix_diag r₁ c δ le_rfl (uniqueDiffWithinAt_Ici 0)
    hT hTR hRT hcurrent i

end NLW
