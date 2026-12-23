module

public import NLW.Acoustic.TiltedShiftedMatrix
import Mathlib.Tactic.Ring

/-! # Second order operators under the straightening map

(4.8), Lemma 6.5 and Theorem 3(i). A second order operator applied to `h ∘ Φ`, with `Φ` the
straightening map, is a second order operator applied to `h`. Its principal matrix is `DΦ a DΦᵀ`, so
it is symmetric with `a`, its value on the radial conormal is a positive multiple of the value of
`a` on `dτ`, and the drift receives the second derivatives of `Φ`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

section Sums

private theorem tiltedShifted_sum_swap (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ l, ∑ k, ∑ i, ∑ j, t l k i j = ∑ i, ∑ j, ∑ l, ∑ k, t l k i j := by
  calc ∑ l, ∑ k, ∑ i, ∑ j, t l k i j = ∑ l, ∑ i, ∑ k, ∑ j, t l k i j :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ k, ∑ j, t l k i j := Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ j, ∑ k, t l k i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ l, ∑ k, t l k i j := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

private theorem tiltedShifted_quadratic (a M : Fin 4 → Fin 4 → ℝ) (p q : Fin 4 → ℝ) :
    ∑ l, ∑ k, (∑ i, ∑ j, a i j * M l i * M k j) * p l * q k =
      ∑ i, ∑ j, a i j * (∑ l, M l i * p l) * (∑ k, M k j * q k) := by
  simp only [Finset.sum_mul]
  rw [tiltedShifted_sum_swap fun l k i j ↦ a i j * M l i * M k j * p l * q k]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem tiltedShifted_operator (a M H : Fin 4 → Fin 4 → ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (b G : Fin 4 → ℝ) :
    (∑ i, ∑ j, a i j * ∑ k, (D k j i * G k + M k j * ∑ l, M l i * H l k)) +
        ∑ i, b i * ∑ k, M k i * G k =
      (∑ l, ∑ k, (∑ i, ∑ j, a i j * M l i * M k j) * H l k) +
        ∑ k, ((∑ i, ∑ j, a i j * D k j i) + ∑ i, b i * M k i) * G k := by
  have h₁ : ∑ l, ∑ k, (∑ i, ∑ j, a i j * M l i * M k j) * H l k =
      ∑ i, ∑ j, a i j * ∑ k, M k j * ∑ l, M l i * H l k := by
    simp only [Finset.sum_mul]
    rw [tiltedShifted_sum_swap fun l k i j ↦ a i j * M l i * M k j * H l k]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h₂ : ∑ k, (∑ i, ∑ j, a i j * D k j i) * G k =
      ∑ i, ∑ j, a i j * ∑ k, D k j i * G k := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h₃ : ∑ k, (∑ i, b i * M k i) * G k = ∑ i, b i * ∑ k, M k i * G k := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [add_mul, Finset.sum_add_distrib, mul_add]
  rw [h₁, h₂, h₃]
  ring

end Sums

variable {τ : Slow → ℝ} {rate : Angles}

/-- The principal matrix `DΦ a DΦᵀ`, read at the original point. -/
@[expose] def tiltedShiftedPrincipal (rate : Angles) (τ : Slow → ℝ)
    (a : Fin 4 → Fin 4 → Slow → ℝ) (l k : Fin 4) (z : Slow) : ℝ :=
  ∑ i, ∑ j, a i j z * tiltedShiftedMatrix rate τ l i z * tiltedShiftedMatrix rate τ k j z

/-- The drift of the straightened operator, read at the original point. -/
@[expose] def tiltedShiftedDrift (rate : Angles) (τ : Slow → ℝ) (a : Fin 4 → Fin 4 → Slow → ℝ)
    (b : Fin 4 → Slow → ℝ) (k : Fin 4) (z : Slow) : ℝ :=
  (∑ i, ∑ j, a i j z *
    fderiv ℝ (tiltedShiftedMatrix rate τ k j) z (outwardFoliationDirection rate i)) +
      ∑ i, b i z * tiltedShiftedMatrix rate τ k i z

theorem tiltedShiftedPrincipal_symm {a : Fin 4 → Fin 4 → Slow → ℝ} {z : Slow}
    (ha : ∀ i j, a i j z = a j i z) (l k : Fin 4) :
    tiltedShiftedPrincipal rate τ a l k z = tiltedShiftedPrincipal rate τ a k l z := by
  unfold tiltedShiftedPrincipal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ha j i]
  ring

/-- The straightened principal form is the original one on the pulled back
covectors. -/
theorem tiltedShiftedPrincipal_quadratic (a : Fin 4 → Fin 4 → Slow → ℝ) (z : Slow)
    (p q : Fin 4 → ℝ) :
    ∑ l, ∑ k, tiltedShiftedPrincipal rate τ a l k z * p l * q k =
      ∑ i, ∑ j, a i j z * (∑ l, tiltedShiftedMatrix rate τ l i z * p l) *
        (∑ k, tiltedShiftedMatrix rate τ k j z * q k) :=
  tiltedShifted_quadratic (fun i j ↦ a i j z) (fun l i ↦ tiltedShiftedMatrix rate τ l i z) p q

/-- First derivatives of `h ∘ Φ` in the four slow directions. -/
theorem fderiv_comp_tiltedShiftedMap (hτ : ContDiff ℝ ∞ τ) {h : Slow → ℝ} {z : Slow}
    (hz : z.2 ≠ 0) (hpos : 0 < τ z) (hh : DifferentiableAt ℝ h (tiltedShiftedMap τ z))
    (i : Fin 4) :
    fderiv ℝ (fun x ↦ h (tiltedShiftedMap τ x)) z (outwardFoliationDirection rate i) =
      ∑ l, tiltedShiftedMatrix rate τ l i z *
        fderiv ℝ h (tiltedShiftedMap τ z) (outwardFoliationDirection rate l) := by
  have hd := ((contDiffAt_tiltedShiftedMap hτ hz hpos).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hh.hasFDerivAt.comp z hd).fderiv
  refine (congrArg (fun L : Slow →L[ℝ] ℝ ↦ L (outwardFoliationDirection rate i)) h₁).trans ?_
  change fderiv ℝ h (tiltedShiftedMap τ z) (fderiv ℝ (tiltedShiftedMap τ) z
    (outwardFoliationDirection rate i)) = _
  rw [fderiv_tiltedShiftedMap_direction hτ hz hpos, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Second derivatives of `h ∘ Φ` in the four slow directions. -/
theorem fderiv_fderiv_comp_tiltedShiftedMap (hτ : ContDiff ℝ ∞ τ) {h : Slow → ℝ} {z : Slow}
    (hz : z.2 ≠ 0) (hpos : 0 < τ z) (hh : ContDiffAt ℝ 2 h (tiltedShiftedMap τ z))
    (i j : Fin 4) :
    fderiv ℝ (fun x ↦ fderiv ℝ (fun x ↦ h (tiltedShiftedMap τ x)) x
        (outwardFoliationDirection rate j)) z (outwardFoliationDirection rate i) =
      ∑ k, (fderiv ℝ (tiltedShiftedMatrix rate τ k j) z (outwardFoliationDirection rate i) *
          fderiv ℝ h (tiltedShiftedMap τ z) (outwardFoliationDirection rate k) +
        tiltedShiftedMatrix rate τ k j z * ∑ l, tiltedShiftedMatrix rate τ l i z *
          fderiv ℝ (fun w ↦ fderiv ℝ h w (outwardFoliationDirection rate k))
            (tiltedShiftedMap τ z) (outwardFoliationDirection rate l)) := by
  let g (k : Fin 4) (w : Slow) : ℝ := fderiv ℝ h w (outwardFoliationDirection rate k)
  have hc := (contDiffAt_tiltedShiftedMap hτ hz hpos).continuousAt
  have hnear : (fun x ↦ fderiv ℝ (fun x ↦ h (tiltedShiftedMap τ x)) x
      (outwardFoliationDirection rate j)) =ᶠ[𝓝 z]
        fun x ↦ ∑ k, tiltedShiftedMatrix rate τ k j x * g k (tiltedShiftedMap τ x) := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hz,
      (isOpen_lt continuous_const hτ.continuous).mem_nhds hpos,
      hc.eventually (hh.eventually (by simp))] with x hx₁ hx₂ hx₃
    exact fderiv_comp_tiltedShiftedMap hτ hx₁ hx₂ (hx₃.differentiableAt (by simp)) j
  have hg (k : Fin 4) : DifferentiableAt ℝ (g k) (tiltedShiftedMap τ z) :=
    ((hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hgΦ (k : Fin 4) : DifferentiableAt ℝ (fun x ↦ g k (tiltedShiftedMap τ x)) z :=
    (hg k).comp z ((contDiffAt_tiltedShiftedMap hτ hz hpos).differentiableAt (by simp))
  have hM (k : Fin 4) : DifferentiableAt ℝ (tiltedShiftedMatrix rate τ k j) z :=
    (contDiffAt_tiltedShiftedMatrix hτ hz hpos k j).differentiableAt (by simp)
  rw [hnear.fderiv_eq]
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    (hM k).hasFDerivAt.mul (hgΦ k).hasFDerivAt).fderiv
  refine (congrArg (fun L : Slow →L[ℝ] ℝ ↦ L (outwardFoliationDirection rate i)) hsum).trans ?_
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_comp_tiltedShiftedMap hτ hz hpos (hg k) i]
  ring

/-- Theorem 3(i): a second order operator on `h ∘ Φ` is the straightened operator on `h`. -/
theorem tiltedShifted_operator_comp (hτ : ContDiff ℝ ∞ τ) {h : Slow → ℝ} {z : Slow}
    (hz : z.2 ≠ 0) (hpos : 0 < τ z) (hh : ContDiffAt ℝ 2 h (tiltedShiftedMap τ z))
    (a : Fin 4 → Fin 4 → Slow → ℝ) (b : Fin 4 → Slow → ℝ) (c : Slow → ℝ) :
    (∑ i, ∑ j, a i j z * fderiv ℝ (fun x ↦ fderiv ℝ (fun x ↦ h (tiltedShiftedMap τ x)) x
        (outwardFoliationDirection rate j)) z (outwardFoliationDirection rate i)) +
      (∑ i, b i z * fderiv ℝ (fun x ↦ h (tiltedShiftedMap τ x)) z
        (outwardFoliationDirection rate i)) + c z * h (tiltedShiftedMap τ z) =
      (∑ l, ∑ k, tiltedShiftedPrincipal rate τ a l k z *
        fderiv ℝ (fun w ↦ fderiv ℝ h w (outwardFoliationDirection rate k))
          (tiltedShiftedMap τ z) (outwardFoliationDirection rate l)) +
        (∑ k, tiltedShiftedDrift rate τ a b k z *
          fderiv ℝ h (tiltedShiftedMap τ z) (outwardFoliationDirection rate k)) +
            c z * h (tiltedShiftedMap τ z) := by
  simp only [fderiv_fderiv_comp_tiltedShiftedMap hτ hz hpos hh,
    fderiv_comp_tiltedShiftedMap hτ hz hpos (hh.differentiableAt (by simp))]
  exact congrArg (fun t ↦ t + c z * h (tiltedShiftedMap τ z))
    (tiltedShifted_operator (fun i j ↦ a i j z) (fun l i ↦ tiltedShiftedMatrix rate τ l i z)
      (fun l k ↦ fderiv ℝ (fun w ↦ fderiv ℝ h w (outwardFoliationDirection rate k))
        (tiltedShiftedMap τ z) (outwardFoliationDirection rate l))
      (fun k j i ↦ fderiv ℝ (tiltedShiftedMatrix rate τ k j) z (outwardFoliationDirection rate i))
      (fun i ↦ b i z)
      fun k ↦ fderiv ℝ h (tiltedShiftedMap τ z) (outwardFoliationDirection rate k))

/-- Regularity of the straightened coefficients at the original point. -/
theorem contDiffAt_tiltedShifted_coefficients (hτ : ContDiff ℝ ∞ τ) {k : ℕ} {z : Slow}
    (hz : z.2 ≠ 0) (hpos : 0 < τ z) {a : Fin 4 → Fin 4 → Slow → ℝ} {b : Fin 4 → Slow → ℝ}
    (ha : ∀ i j, ContDiffAt ℝ k (a i j) z) (hb : ∀ i, ContDiffAt ℝ k (b i) z) :
    (∀ l m, ContDiffAt ℝ k (tiltedShiftedPrincipal rate τ a l m) z) ∧
      ∀ m, ContDiffAt ℝ k (tiltedShiftedDrift rate τ a b m) z := by
  have hM (l i : Fin 4) : ContDiffAt ℝ ∞ (tiltedShiftedMatrix rate τ l i) z :=
    contDiffAt_tiltedShiftedMatrix hτ hz hpos l i
  have hMk (l i : Fin 4) : ContDiffAt ℝ k (tiltedShiftedMatrix rate τ l i) z :=
    (hM l i).of_le (by exact_mod_cast le_top)
  have hD (l j i : Fin 4) : ContDiffAt ℝ k (fun x ↦ fderiv ℝ (tiltedShiftedMatrix rate τ l j) x
      (outwardFoliationDirection rate i)) z :=
    ((hM l j).fderiv_right (m := k) (by exact_mod_cast le_top)).clm_apply contDiffAt_const
  exact ⟨fun l m ↦ ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      ((ha i j).mul (hMk l i)).mul (hMk m j),
    fun m ↦ (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ (ha i j).mul (hD m j i)).add
      (ContDiffAt.sum fun i _ ↦ (hb i).mul (hMk m i))⟩

/-- The straightened coefficients have the angle periods of the original
ones. -/
theorem periodic_tiltedShifted_coefficients {d : Angles} (hτ : Periodic τ (d, 0))
    {a : Fin 4 → Fin 4 → Slow → ℝ} {b : Fin 4 → Slow → ℝ}
    (ha : ∀ i j, Periodic (a i j) (d, 0)) (hb : ∀ i, Periodic (b i) (d, 0)) :
    (∀ l m, Periodic (tiltedShiftedPrincipal rate τ a l m) (d, 0)) ∧
      ∀ m, Periodic (tiltedShiftedDrift rate τ a b m) (d, 0) := by
  have hM (l i : Fin 4) := periodic_tiltedShiftedMatrix (rate := rate) hτ l i
  have hD (l i : Fin 4) (z : Slow) : fderiv ℝ (tiltedShiftedMatrix rate τ l i) (z + (d, 0)) =
      fderiv ℝ (tiltedShiftedMatrix rate τ l i) z := by
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f ↦ fderiv ℝ f z) (funext (hM l i))
  exact ⟨fun l m z ↦ by simp only [tiltedShiftedPrincipal, ha _ _ z, hM _ _ z],
    fun m z ↦ by simp only [tiltedShiftedDrift, ha _ _ z, hb _ z, hM _ _ z, hD]⟩

end NLW
