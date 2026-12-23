module

public import NLW.Angular.LayerRecursion
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Formal coefficients of the scalar trial residual

The formal parameter is `H`. The phase correction has positive degree and
the leading angle profile is the constant coefficient of the profile series.
The frozen acoustic Taylor data are taken at the reference graph.
-/

public section

open Finset

namespace NLW

section Power

variable {A : Type*} [CommRing A]

private theorem cauchyPowCoeff_congr_le {V W : ℕ → A} (p : ℕ) {m : ℕ}
    (h : ∀ i ≤ m, V i = W i) : cauchyPowCoeff V p m = cauchyPowCoeff W p m := by
  induction p generalizing m with
  | zero => simp only [cauchyPowCoeff_zero]
  | succ p ih =>
    rw [cauchyPowCoeff_succ, cauchyPowCoeff_succ]
    apply sum_congr rfl
    intro i hi
    rw [h i (Nat.lt_succ_iff.mp (mem_range.mp hi)),
      ih (fun j hj ↦ h j (hj.trans (Nat.sub_le _ _)))]

private theorem cauchyPowCoeff_at_zero (V : ℕ → A) (p : ℕ) :
    cauchyPowCoeff V p 0 = V 0 ^ p := by
  induction p with
  | zero => simp only [cauchyPowCoeff_zero, ite_true, pow_zero]
  | succ p ih =>
    rw [cauchyPowCoeff_succ]
    change (∑ j ∈ range 1, V j * cauchyPowCoeff V p (0 - j)) = _
    rw [sum_range_one, Nat.sub_zero, ih, pow_succ']

/-- For positive degree, the difference between Cauchy powers of two
series agreeing in lower degrees is exactly the linearized power. -/
theorem cauchyPowCoeff_sub_of_agree_lt {V W : ℕ → A} (p : ℕ) {n : ℕ} (hn : 0 < n)
    (h : ∀ i < n, V i = W i) :
    cauchyPowCoeff V p n - cauchyPowCoeff W p n =
      (p : A) * (V 0) ^ (p - 1) * (V n - W n) := by
  induction p with
  | zero => simp only [cauchyPowCoeff_zero, sub_self, Nat.cast_zero, zero_mul]
  | succ p ih =>
    have hInner :
        (∑ i ∈ Ico 1 n, V i * cauchyPowCoeff V p (n - i)) =
          ∑ i ∈ Ico 1 n, W i * cauchyPowCoeff W p (n - i) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
      rw [h i hi₂, cauchyPowCoeff_congr_le p (fun j hj ↦ h j (by omega))]
    simp only [cauchyPowCoeff_succ, sum_range_succ, Nat.sub_self, cauchyPowCoeff_at_zero]
    simp only [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hn, Nat.sub_zero, hInner]
    rw [h 0 hn] at ih ⊢
    cases p with
    | zero =>
      simp only [cauchyPowCoeff_zero, ite_eq_right hn.ne', pow_zero, mul_one]
      ring
    | succ p =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ] at ih ⊢
      linear_combination W 0 * ih

private theorem cauchyPowCoeff_const_of_pos (P : A) (p n : ℕ) (hn : 0 < n) :
    cauchyPowCoeff (fun i ↦ if i = 0 then P else 0) p n = 0 := by
  induction p with
  | zero => simp only [cauchyPowCoeff_zero, ite_eq_right hn.ne']
  | succ p ih =>
    rw [cauchyPowCoeff_succ]
    apply sum_eq_zero
    intro i _
    by_cases hi : i = 0
    · subst i
      rw [Nat.sub_zero, ih, mul_zero]
    · simp only [ite_eq_right hi, zero_mul]

private theorem cauchyPowCoeff_eq_linear_of_lower_zero (V : ℕ → A) (p : ℕ) {n : ℕ}
    (hn : 0 < n) (hV : ∀ i, 0 < i → i < n → V i = 0) :
    cauchyPowCoeff V p n = (p : A) * V 0 ^ (p - 1) * V n := by
  let W : ℕ → A := fun i ↦ if i = 0 then V 0 else 0
  have hAgree : ∀ i < n, V i = W i := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [W, ite_eq_right (Nat.succ_ne_zero i), hV _ (Nat.succ_pos _) hi]
  have h := cauchyPowCoeff_sub_of_agree_lt p hn hAgree
  rw [show cauchyPowCoeff W p n = 0 from cauchyPowCoeff_const_of_pos _ _ _ hn,
    show W n = 0 from ite_eq_right hn.ne', sub_zero, sub_zero] at h
  exact h

end Power

variable {A J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]

/-- The slow time operator on the coefficient of `H^m`, for
`H = h exp(-δa)`. -/
@[expose] def trialShiftedTime (Da : A →ₗ[ℚ] A) (δ : A) (m : ℕ) : A →ₗ[ℚ] A :=
  Da - LinearMap.mulLeft ℚ ((m : A) * δ)

/-- Slow differentiation of a degree `m` term subtracts `mδ` times its coefficient. -/
theorem trialShiftedTime_apply (Da : A →ₗ[ℚ] A) (δ : A) (m : ℕ) (u : A) :
    trialShiftedTime Da δ m u = Da u - (m : A) * δ * u := rfl

/-- Formal operator data for the trial residual. The first index of each
slow operator is its coefficient degree, and the second is the degree of
the profile on which it acts. A prefix of length `k` gives the phase
coefficients of degrees `1` through `k`; the base graph is frozen. -/
structure TrialFormalData (A J : Type*) [CommRing A] [Algebra ℚ A]
    [AddCommGroup J] [Module ℚ J] where
  /-- Differentiation in the independent oscillator angle. -/
  angle : A →ₗ[ℚ] A
  /-- The unshifted slow time derivative. -/
  slowTime : A →ₗ[ℚ] A
  /-- The exponential decay parameter in `H`. -/
  decay : A
  /-- The graph two-jet for the acoustic coefficient, parameterized by its
  slow time derivative. This uses the specified derivative only on the variation. -/
  acousticJet : (A →ₗ[ℚ] A) → (A →ₗ[ℚ] J)
  /-- The first Taylor derivative of the acoustic coefficient at the base jet. -/
  acousticLinear : J →ₗ[ℚ] A
  /-- Taylor forms of order two and higher, including reciprocal factorials. -/
  acousticTaylor : (k : ℕ) → MultilinearMap (RingHom.id ℚ) (fun _ : Fin k ↦ J) A
  /-- Coefficients of the slow drift acting on a profile coefficient. The
  physical drift uses first derivatives of the graph. -/
  drift : (k : ℕ) → ℕ → (Fin k → A) → (A →ₗ[ℚ] A)
  /-- Coefficients of the second-order slow operator acting on a profile
  coefficient. The physical operator uses graph derivatives through order three. -/
  slowWave : (k : ℕ) → ℕ → (Fin k → A) → (A →ₗ[ℚ] A)

namespace TrialFormalData

variable (T : TrialFormalData A J)

/-- The acoustic linearization with `∂_τ` replaced on the variation by `∂_τ - mδ`. -/
@[expose] def shiftedAcoustic (m : ℕ) : A →ₗ[ℚ] A :=
  T.acousticLinear.comp (T.acousticJet (trialShiftedTime T.slowTime T.decay m))

/-- The nonlinear acoustic Taylor coefficient, summed over ordered
positive-degree assignments to the Taylor slots. -/
@[expose] noncomputable def acousticHigherCoeff (f : ℕ → A) (m : ℕ) : A :=
  ∑ k ∈ Icc 2 m,
    ∑ d ∈ (univ : Finset (Fin k → Fin m)).filter (fun d ↦ (∑ i, (d i).val) + k = m),
      T.acousticTaylor k (fun i ↦
        T.acousticJet (trialShiftedTime T.slowTime T.decay ((d i).val + 1))
          (f ((d i).val + 1)))

/-- The acoustic coefficient series at a reference graph satisfying
`B₀ = 0`. Its positive coefficients come from the Taylor forms at that graph. -/
@[expose] noncomputable def acousticCoeff (f : ℕ → A) : ℕ → A
  | 0 => 0
  | m + 1 => T.shiftedAcoustic (m + 1) (f (m + 1)) + T.acousticHigherCoeff f (m + 1)

/-- The reference graph solves the degree-zero acoustic equation. -/
@[simp] theorem acousticCoeff_zero (f : ℕ → A) : T.acousticCoeff f 0 = 0 := rfl

/-- The degree `m` action of a slow operator on a profile series. -/
@[expose] def trialSlowCoeff
    (op : (k : ℕ) → ℕ → (Fin k → A) → (A →ₗ[ℚ] A))
    (f U : ℕ → A) (m : ℕ) : A :=
  ∑ k ∈ range (m + 1), op k (m - k) (fun i ↦ f (i.val + 1)) (U (m - k))

/-- The coefficient of the scalar residual
`V_θθ + V^p + H (2D + B) V_θ + H^2 L V`. -/
@[expose] noncomputable def residualCoeff (p : ℕ) (f V : ℕ → A) (n : ℕ) : A :=
  T.angle (T.angle (V n)) + cauchyPowCoeff V p n +
    layerShift (fun m ↦
      2 * trialSlowCoeff T.drift f (fun j ↦ T.angle (V j)) m +
        layerCauchyCoeff (T.acousticCoeff f) (fun j ↦ T.angle (V j)) m) n +
    layerShift (layerShift (trialSlowCoeff T.slowWave f V)) n

/-- The linearization of the angle equation at the leading profile `P`. -/
@[expose] def angleLinearization (p : ℕ) (P W : A) : A :=
  T.angle (T.angle W) + (p : A) * P ^ (p - 1) * W

/-- Taylor terms with two or more positive degrees use only phase
coefficients strictly below their output degree. -/
theorem acousticHigherCoeff_congr {f g : ℕ → A} {m : ℕ}
    (h : ∀ i, 0 < i → i < m → f i = g i) :
    T.acousticHigherCoeff f m = T.acousticHigherCoeff g m := by
  classical
  unfold acousticHigherCoeff
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro d hd
  have hk₂ := (mem_Icc.mp hk).1
  have hdSum := (mem_filter.mp hd).2
  congr 1
  funext i
  have hi : (d i).val ≤ ∑ j, (d j).val :=
    single_le_sum (fun j _ ↦ Nat.zero_le (d j).val) (mem_univ i)
  rw [h _ (Nat.succ_pos _) (by omega)]

private theorem acousticCoeff_congr {f g : ℕ → A} {m : ℕ}
    (h : ∀ i, 0 < i → i ≤ m → f i = g i) :
    T.acousticCoeff f m = T.acousticCoeff g m := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [acousticCoeff, h _ (Nat.succ_pos _) le_rfl,
      T.acousticHigherCoeff_congr (fun i hi hj ↦ h i hi hj.le)]

/-- At degree `m`, the slow operator action uses the phase and profile
coefficients through degree `m`. The constant phase is frozen separately. -/
theorem trialSlowCoeff_congr
    (op : (k : ℕ) → ℕ → (Fin k → A) → (A →ₗ[ℚ] A))
    {f g U W : ℕ → A} {m : ℕ} (hf : ∀ i, 0 < i → i ≤ m → f i = g i)
    (hU : ∀ i ≤ m, U i = W i) :
    trialSlowCoeff op f U m = trialSlowCoeff op g W m := by
  unfold trialSlowCoeff
  apply sum_congr rfl
  intro k hk
  have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [hU _ (Nat.sub_le _ _)]
  congr 2
  funext i
  exact hf _ (Nat.succ_pos _) ((Nat.succ_le_of_lt i.isLt).trans hk')

private theorem driftCoeff_congr_top {f g V W : ℕ → A} {m : ℕ}
    (hV : ∀ i ≤ m, V i = W i) (hP : V 0 = W 0)
    (hf : ∀ i, 0 < i → i < m → f i = g i)
    (hD : ∀ k (b : Fin k → A), T.drift k 0 b (T.angle (V 0)) = 0) :
    trialSlowCoeff T.drift f (fun j ↦ T.angle (V j)) m =
      trialSlowCoeff T.drift g (fun j ↦ T.angle (W j)) m := by
  unfold trialSlowCoeff
  simp only [sum_range_succ, Nat.sub_self, ← hP, hD, add_zero]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [hV _ (Nat.sub_le _ _)]
  congr 2
  funext i
  exact hf _ (Nat.succ_pos _) ((Nat.succ_le_of_lt i.isLt).trans_lt hk')

private theorem acousticProduct_sub {f g U W : ℕ → A} {m : ℕ} (hm : 0 < m)
    (hU : ∀ i ≤ m, U i = W i) (hf : ∀ i, 0 < i → i < m → f i = g i) :
    layerCauchyCoeff (T.acousticCoeff f) U m -
      layerCauchyCoeff (T.acousticCoeff g) W m =
        U 0 * T.shiftedAcoustic m (f m - g m) := by
  have hLower :
      (∑ k ∈ range m, T.acousticCoeff f k * U (m - k)) =
        ∑ k ∈ range m, T.acousticCoeff g k * W (m - k) := by
    apply sum_congr rfl
    intro k hk
    rw [T.acousticCoeff_congr (fun i hi hj ↦ hf i hi (hj.trans_lt (mem_range.mp hk))),
      hU _ (Nat.sub_le _ _)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [layerCauchyCoeff, sum_range_succ _ (m + 1), Nat.sub_self]
  rw [hLower]
  simp only [← hU 0 (Nat.zero_le _), acousticCoeff, T.acousticHigherCoeff_congr hf, map_sub]
  ring

/-- For degree `n ≥ 2`, fixing positive phase degrees below `n - 1`
and profile degrees below `n` leaves exactly the angle linearization and
the shifted acoustic variation. Here the slow drift annihilates the leading
angle derivative at every coefficient degree, including the frozen drift. -/
theorem residualCoeff_sub_of_agree_lt (p : ℕ) {f g V W : ℕ → A} {n : ℕ}
    (hn : 2 ≤ n) (hV : ∀ i < n, V i = W i)
    (hf : ∀ i, 0 < i → i < n - 1 → f i = g i)
    (hD : ∀ k (b : Fin k → A), T.drift k 0 b (T.angle (V 0)) = 0) :
    T.residualCoeff p f V n - T.residualCoeff p g W n =
      T.angleLinearization p (V 0) (V n - W n) +
        T.angle (V 0) * T.shiftedAcoustic (n - 1) (f (n - 1) - g (n - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show n + 2 - 1 = n + 1 by omega]
  have hVm : ∀ i ≤ n + 1, V i = W i := fun i hi ↦ hV i (Nat.lt_succ_of_le hi)
  have hP := hVm 0 (Nat.zero_le _)
  have hDrift := T.driftCoeff_congr_top hVm hP hf hD
  have hWave := trialSlowCoeff_congr T.slowWave (m := n)
    (fun i hi hj ↦ hf i hi (Nat.lt_succ_of_le hj)) (fun i hi ↦ hVm i (by omega))
  have hB := T.acousticProduct_sub (U := fun i ↦ T.angle (V i))
    (W := fun i ↦ T.angle (W i)) (Nat.succ_pos n) (fun i hi ↦ congrArg T.angle (hVm i hi)) hf
  have hPow := cauchyPowCoeff_sub_of_agree_lt p (by omega : 0 < n + 2) hV
  rw [map_sub] at hB
  simp only [residualCoeff, angleLinearization, layerShift, hDrift, hWave, map_sub]
  linear_combination hPow + hB

/-- The forcing in the degree-`n` equation, computed by retaining the profile
below `n` and the positive phase correction below `n - 1`. -/
@[expose] noncomputable def lowerResidualCoeff (p : ℕ) (f V : ℕ → A) (n : ℕ) : A :=
  T.residualCoeff p
    (fun i ↦ if 0 < i ∧ i < n - 1 then f i else 0)
    (fun i ↦ if i < n then V i else 0) n

/-- The forcing agrees whenever the earlier phase and profile jets agree. -/
theorem lowerResidualCoeff_congr (p : ℕ) {f g V W : ℕ → A} {n : ℕ}
    (hV : ∀ i < n, V i = W i) (hf : ∀ i, 0 < i → i < n - 1 → f i = g i) :
    T.lowerResidualCoeff p f V n = T.lowerResidualCoeff p g W n := by
  have hf' : (fun i ↦ if 0 < i ∧ i < n - 1 then f i else 0) =
      (fun i ↦ if 0 < i ∧ i < n - 1 then g i else 0) := by
    funext i
    split
    next hi => exact hf i hi.1 hi.2
    next => rfl
  have hV' : (fun i ↦ if i < n then V i else 0) = (fun i ↦ if i < n then W i else 0) := by
    funext i
    split
    next hi => exact hV i hi
    next => rfl
  unfold lowerResidualCoeff
  rw [hf', hV']

/-- The degree-`n` residual is the sum of the angle linearization at `V n`,
the shifted acoustic variation at `f (n - 1)` multiplied by `P'`, and the
forcing from strictly earlier coefficients. -/
theorem residualCoeff_eq_linear_add_lower (p : ℕ) (f V : ℕ → A) {n : ℕ}
    (hn : 2 ≤ n)
    (hD : ∀ k (b : Fin k → A), T.drift k 0 b (T.angle (V 0)) = 0) :
    T.residualCoeff p f V n =
      T.angleLinearization p (V 0) (V n) +
        T.angle (V 0) * T.shiftedAcoustic (n - 1) (f (n - 1)) +
        T.lowerResidualCoeff p f V n := by
  have h := T.residualCoeff_sub_of_agree_lt p (f := f) (V := V) hn
    (W := fun i ↦ if i < n then V i else 0)
    (g := fun i ↦ if 0 < i ∧ i < n - 1 then f i else 0)
    (fun i hi ↦ by rw [ite_eq_left hi]) (fun i hi hj ↦ by rw [ite_eq_left ⟨hi, hj⟩]) hD
  have hf : ¬(0 < n - 1 ∧ n - 1 < n - 1) := fun h ↦ (lt_irrefl _) h.2
  simp only [ite_eq_right (lt_irrefl n), ite_eq_right hf, sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

/-- The degree-one residual is the angle linearization because the base
acoustic graph has `B₀ = 0` and the frozen drift kills `P'`. -/
theorem residualCoeff_one (p : ℕ) (f V : ℕ → A)
    (hD : T.drift 0 0 (fun i ↦ f (i.val + 1)) (T.angle (V 0)) = 0) :
    T.residualCoeff p f V 1 = T.angleLinearization p (V 0) (V 1) := by
  have h := cauchyPowCoeff_eq_linear_of_lower_zero V p Nat.one_pos (by omega)
  simp only [residualCoeff, angleLinearization, layerShift, trialSlowCoeff, layerCauchyCoeff,
    Nat.zero_add, sum_range_one, Nat.sub_zero, acousticCoeff, hD, mul_zero, zero_mul,
    add_zero, h]

/-- Setting the first profile correction to zero cancels the degree-one residual. -/
theorem residualCoeff_one_of_one_eq_zero (p : ℕ) (f V : ℕ → A) (hV : V 1 = 0)
    (hD : T.drift 0 0 (fun i ↦ f (i.val + 1)) (T.angle (V 0)) = 0) :
    T.residualCoeff p f V 1 = 0 := by
  rw [T.residualCoeff_one p f V hD, hV]
  simp only [angleLinearization, map_zero, mul_zero, add_zero]

/-- With `V₁ = 0`, the degree-two residual is the angle linearization,
the first shifted phase variation and `P` times the frozen slow operator
on `1`. The last rule expresses that the slow derivatives kill `P`. -/
theorem residualCoeff_two_of_one_eq_zero (p : ℕ) (f V : ℕ → A) (hV : V 1 = 0)
    (hD : T.drift 1 0 (fun i ↦ f (i.val + 1)) (T.angle (V 0)) = 0)
    (hL : T.slowWave 0 0 (fun i ↦ f (i.val + 1)) (V 0) =
      V 0 * T.slowWave 0 0 (fun i ↦ f (i.val + 1)) 1) :
    T.residualCoeff p f V 2 = T.angleLinearization p (V 0) (V 2) +
      T.angle (V 0) * T.shiftedAcoustic 1 (f 1) +
      V 0 * T.slowWave 0 0 (fun i ↦ f (i.val + 1)) 1 := by
  have h := cauchyPowCoeff_eq_linear_of_lower_zero V p (by decide : 0 < 2)
    (fun i hi hj ↦ by rw [show i = 1 by omega, hV])
  have hHigher : T.acousticHigherCoeff f 1 = 0 := by
    unfold acousticHigherCoeff
    apply sum_eq_zero
    intro k hk
    have := mem_Icc.mp hk
    omega
  simp only [residualCoeff, angleLinearization, layerShift, trialSlowCoeff, layerCauchyCoeff,
    sum_range_succ _ 1, sum_range_one, Nat.sub_zero, Nat.sub_self, acousticCoeff,
    hD, hL, hV, map_zero, mul_zero, add_zero, zero_add, h, hHigher]
  ring

/-- With both first-order corrections zero, the degree-two forcing
is the leading profile times the frozen slow operator on the unit. -/
theorem residualCoeff_two_of_first_corrections_eq_zero (p : ℕ) (f V : ℕ → A)
    (hV : V 1 = 0) (hf : f 1 = 0)
    (hD : T.drift 1 0 (fun i ↦ f (i.val + 1)) (T.angle (V 0)) = 0)
    (hL : T.slowWave 0 0 (fun i ↦ f (i.val + 1)) (V 0) =
      V 0 * T.slowWave 0 0 (fun i ↦ f (i.val + 1)) 1) :
    T.residualCoeff p f V 2 = T.angleLinearization p (V 0) (V 2) +
      V 0 * T.slowWave 0 0 (fun i ↦ f (i.val + 1)) 1 := by
  rw [T.residualCoeff_two_of_one_eq_zero p f V hV hD hL, hf, map_zero, mul_zero, add_zero]

end TrialFormalData

end NLW
