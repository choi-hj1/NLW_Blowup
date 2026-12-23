module

public import NLW.Acoustic.OutwardFoliationSymbol

import all NLW.Acoustic.OutwardFoliationSymbol
import all NLW.Acoustic.TimeLineClosePerturbed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positivity of the energy form for a covector with `A(n,n) < 0`

Section 6.2, (6.6). The principal part of the linearized acoustic operator is minus the Minkowski
form plus a multiple of the square of the pairing with the velocity. Under `1 + p 0 > 0`, positive
mass and `α > -1/2` this form has Lorentzian signature; at `α = -1/2` it is degenerate and below
that no negative direction exists. The energy form of the first order system is positive definite on
a covector `n` satisfying the energy condition `A(n,n) < 0`, which is a hypothesis of the form used
below.
-/

public section

noncomputable section

open Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space

private theorem outwardFoliation_orthogonal {T₀ T₁ T₂ T₃ p₀ p₁ p₂ p₃ : ℝ}
    (hT : 0 < T₀ ^ 2 - (T₁ ^ 2 + T₂ ^ 2 + T₃ ^ 2))
    (h : T₀ * p₀ - (T₁ * p₁ + T₂ * p₂ + T₃ * p₃) = 0) :
    p₀ ^ 2 - (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) ≤ 0 ∧
      (p₀ ^ 2 - (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) = 0 → p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0) := by
  have hcs : (T₀ * p₀) ^ 2 ≤ (T₁ ^ 2 + T₂ ^ 2 + T₃ ^ 2) * (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) := by
    rw [sub_eq_zero.mp h]
    nlinarith [sq_nonneg (T₁ * p₂ - T₂ * p₁), sq_nonneg (T₁ * p₃ - T₃ * p₁),
      sq_nonneg (T₂ * p₃ - T₃ * p₂)]
  have hT₀ : 0 < T₀ ^ 2 := by nlinarith [sq_nonneg T₁, sq_nonneg T₂, sq_nonneg T₃]
  have hP : 0 ≤ p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 := by positivity
  rcases hP.eq_or_lt with h0 | h0
  · have h₁ : p₁ = 0 := by nlinarith [sq_nonneg p₁, sq_nonneg p₂, sq_nonneg p₃]
    have h₂ : p₂ = 0 := by nlinarith [sq_nonneg p₁, sq_nonneg p₂, sq_nonneg p₃]
    have h₃ : p₃ = 0 := by nlinarith [sq_nonneg p₁, sq_nonneg p₂, sq_nonneg p₃]
    rw [← h0, mul_zero, mul_pow] at hcs
    have h₀ : p₀ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hcs hT₀
    have h₀' : p₀ = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h₀ (sq_nonneg _))
    exact ⟨by rw [← h0]; linarith, fun _ ↦ ⟨h₀', h₁, h₂, h₃⟩⟩
  · have hlt : p₀ ^ 2 < p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 := by
      have h₁ : T₀ ^ 2 * p₀ ^ 2 < T₀ ^ 2 * (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) := by
        rw [← mul_pow]
        refine hcs.trans_lt (mul_lt_mul_of_pos_right (by linarith) h0)
      exact lt_of_mul_lt_mul_left h₁ hT₀.le
    exact ⟨by linarith, fun h ↦ absurd h (by linarith)⟩

private theorem outwardFoliation_both_zero {a b : ℝ} (h : (a + b) ^ 2 ≤ 2 * (a * b)) :
    a = 0 ∧ b = 0 := by
  have h₁ : a ^ 2 + b ^ 2 ≤ 0 := by linarith [add_sq a b]
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  exact ⟨pow_eq_zero_iff two_ne_zero |>.mp (by linarith),
    pow_eq_zero_iff two_ne_zero |>.mp (by linarith)⟩

/-- The reverse Cauchy inequality in the form needed for the energy. -/
private theorem outwardFoliation_lorentz_pos {T₀ T₁ T₂ T₃ n₀ n₁ n₂ n₃ p₀ p₁ p₂ p₃ k tn tp : ℝ}
    (hT : 0 < T₀ ^ 2 - (T₁ ^ 2 + T₂ ^ 2 + T₃ ^ 2))
    (htn : tn = T₀ * n₀ - (T₁ * n₁ + T₂ * n₂ + T₃ * n₃))
    (htp : tp = T₀ * p₀ - (T₁ * p₁ + T₂ * p₂ + T₃ * p₃))
    (hn : 0 < n₀ ^ 2 - (n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) + k * tn ^ 2)
    (hp : ¬(p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) :
    0 < 2 * (n₀ * p₀ - (n₁ * p₁ + n₂ * p₂ + n₃ * p₃) + k * (tn * tp)) ^ 2 -
      (n₀ ^ 2 - (n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) + k * tn ^ 2) *
        (p₀ ^ 2 - (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) + k * tp ^ 2) := by
  set qn := n₀ ^ 2 - (n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) + k * tn ^ 2 with hqn
  set qp := p₀ ^ 2 - (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) + k * tp ^ 2 with hqp
  set B := n₀ * p₀ - (n₁ * p₁ + n₂ * p₂ + n₃ * p₃) + k * (tn * tp) with hB
  have htn0 : tn ≠ 0 := by
    intro h
    have h₁ := (outwardFoliation_orthogonal hT (p₀ := n₀) (p₁ := n₁) (p₂ := n₂) (p₃ := n₃)
      (by rw [← htn, h])).1
    rw [hqn, h] at hn
    linarith
  by_contra hneg
  have hle : 2 * B ^ 2 ≤ qn * qp := by linarith [not_lt.mp hneg]
  have hqp0 : 0 ≤ qp := by
    by_contra h
    have : qn * qp < 0 := mul_neg_of_pos_of_neg hn (not_le.mp h)
    nlinarith [sq_nonneg B]
  have hw := (outwardFoliation_orthogonal hT (p₀ := tp * n₀ - tn * p₀) (p₁ := tp * n₁ - tn * p₁)
    (p₂ := tp * n₂ - tn * p₂) (p₃ := tp * n₃ - tn * p₃) (by
      linear_combination (-tp) * htn + tn * htp)).1
  have hsum : tp ^ 2 * qn + tn ^ 2 * qp ≤ 2 * (tp * tn) * B := by
    have he : (tp * n₀ - tn * p₀) ^ 2 - ((tp * n₁ - tn * p₁) ^ 2 + (tp * n₂ - tn * p₂) ^ 2 +
        (tp * n₃ - tn * p₃) ^ 2) = tp ^ 2 * qn + tn ^ 2 * qp - 2 * (tp * tn) * B := by
      rw [hqn, hqp, hB]
      ring
    linarith
  have hX : 0 ≤ tp ^ 2 * qn := by positivity
  have hY : 0 ≤ tn ^ 2 * qp := by positivity
  have hsq : (tp ^ 2 * qn + tn ^ 2 * qp) ^ 2 ≤ 2 * ((tp ^ 2 * qn) * (tn ^ 2 * qp)) := by
    calc (tp ^ 2 * qn + tn ^ 2 * qp) ^ 2 ≤ (2 * (tp * tn) * B) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg hX hY) hsum 2
      _ = 2 * (tp * tn) ^ 2 * (2 * B ^ 2) := by ring
      _ ≤ 2 * (tp * tn) ^ 2 * (qn * qp) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * ((tp ^ 2 * qn) * (tn ^ 2 * qp)) := by ring
  obtain ⟨hX0, hY0⟩ := outwardFoliation_both_zero hsq
  have htp0 : tp = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    ((mul_eq_zero.mp hX0).resolve_right hn.ne')
  have hqp0' : qp = 0 := (mul_eq_zero.mp hY0).resolve_left (pow_ne_zero 2 htn0)
  exact hp ((outwardFoliation_orthogonal hT (by rw [← htp, htp0])).2
    (by rw [hqp, htp0] at hqp0'; linarith))

private theorem outwardFoliation_trace_eq (F : ST → ℝ) : graphWaveTrace F = F (1, 0) -
    (F (0, EuclideanSpace.basisFun (Fin 3) ℝ 0) + F (0, EuclideanSpace.basisFun (Fin 3) ℝ 1) +
      F (0, EuclideanSpace.basisFun (Fin 3) ℝ 2)) := by
  simp only [graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three]

private theorem outwardFoliationPairing_add (y : Space) (p ξ η : Fin 4 → ℝ) (v : ST) :
    outwardFoliationPairing y p (ξ + η) v =
      outwardFoliationPairing y p ξ v + outwardFoliationPairing y p η v := by
  simp only [outwardFoliationPairing, Fin.sum_univ_three, Pi.add_apply]
  ring

/-- The velocities determine the covector. -/
private theorem outwardFoliationPairing_eq_zero {y : Space} {p ξ : Fin 4 → ℝ}
    (hs : 1 + p 0 ≠ 0) (h₀ : outwardFoliationPairing y p ξ (1, 0) = 0)
    (h : ∀ i, outwardFoliationPairing y p ξ (0, EuclideanSpace.basisFun (Fin 3) ℝ i) = 0) :
    ξ = 0 := by
  have h₁ := h 0
  have h₂ := h 1
  have h₃ := h 2
  simp [outwardFoliationPairing, Fin.sum_univ_succ] at h₀ h₁ h₂ h₃
  have e₁ : ξ 1 = p 1 / (1 + p 0) * ξ 0 := by linear_combination h₁
  have e₂ : ξ 2 = p 2 / (1 + p 0) * ξ 0 := by linear_combination h₂
  have e₃ : ξ 3 = p 3 / (1 + p 0) * ξ 0 := by linear_combination h₃
  have e₀ : ξ 0 = 0 := by
    rw [e₁, e₂, e₃] at h₀
    field_simp at h₀
    linear_combination h₀
  funext i
  fin_cases i
  · exact e₀
  · simpa [e₀] using e₁
  · simpa [e₀] using e₂
  · simpa [e₀] using e₃

/-- Section 6.2, (6.6): if the principal part of the linearized acoustic operator is negative on the
covector `n`, the energy form of `n` is positive definite. -/
theorem outwardFoliation_energy_pos {α δ : ℝ} {y : Space} {p : Fin 4 → ℝ}
    {K : Fin 4 → Fin 4 → ℝ} (hs : 0 < 1 + p 0) (hm : 0 < outwardFoliationMass y p)
    {A : Fin 4 → Fin 4 → ℝ} (hsymm : ∀ i j, A i j = A j i)
    (hA : ∀ ξ : Fin 4 → ℝ, ∑ i, ∑ j, A i j * ξ i * ξ j =
      fderiv ℝ (unitAcousticJetMap α δ) (y, p, K) (0, 0, fun i j ↦ ξ i * ξ j))
    {n w : Fin 4 → ℝ} (hn : ∑ i, ∑ j, A i j * n i * n j < 0) (hw : w ≠ 0) :
    0 < 2 * (∑ i, ∑ j, A i j * n i * w j) ^ 2 -
      (∑ i, ∑ j, A i j * n i * n j) * ∑ i, ∑ j, A i j * w i * w j := by
  let e (i : Fin 3) : ST := (0, EuclideanSpace.basisFun (Fin 3) ℝ i)
  let ζ := outwardFoliationPairing y p
  let T := outwardFoliationTime y p
  let M := outwardFoliationMass y p
  let t (ξ : Fin 4 → ℝ) : ℝ := T (1, 0) * ζ ξ (1, 0) -
    (T (e 0) * ζ ξ (e 0) + T (e 1) * ζ ξ (e 1) + T (e 2) * ζ ξ (e 2))
  let q (ξ : Fin 4 → ℝ) : ℝ := ζ ξ (1, 0) ^ 2 -
    (ζ ξ (e 0) ^ 2 + ζ ξ (e 1) ^ 2 + ζ ξ (e 2) ^ 2) + 2 * α / M * t ξ ^ 2
  let l : ℝ := ((1 + p 0) * M)⁻¹
  have hl : 0 < l := inv_pos.mpr (mul_pos hs hm)
  have hq (ξ : Fin 4 → ℝ) : ∑ i, ∑ j, A i j * ξ i * ξ j = -(l * q ξ) := by
    rw [hA, fderiv_unitAcousticJetMap_covector α δ y K ξ hs.ne' hm.ne',
      outwardFoliation_trace_eq, outwardFoliation_trace_eq]
    change -(_ + 2 * α * t ξ ^ 2 / M) / ((1 + p 0) * M) = _
    simp only [q, l, ζ, e]
    ring
  have hM : 0 < T (1, 0) ^ 2 - (T (e 0) ^ 2 + T (e 1) ^ 2 + T (e 2) ^ 2) := by
    have h := hm
    unfold outwardFoliationMass at h
    rwa [outwardFoliation_trace_eq] at h
  have hadd (v : ST) : ζ (n + w) v = ζ n v + ζ w v := outwardFoliationPairing_add y p n w v
  have hpol : ∑ i, ∑ j, A i j * n i * w j = -(l * (ζ n (1, 0) * ζ w (1, 0) -
      (ζ n (e 0) * ζ w (e 0) + ζ n (e 1) * ζ w (e 1) + ζ n (e 2) * ζ w (e 2)) +
        2 * α / M * (t n * t w))) := by
    have h₁ : ∑ i, ∑ j, A i j * (n + w) i * (n + w) j =
        (∑ i, ∑ j, A i j * n i * n j) + 2 * (∑ i, ∑ j, A i j * n i * w j) +
          ∑ i, ∑ j, A i j * w i * w j := by
      simp only [Fin.sum_univ_four, Pi.add_apply, hsymm 1 0, hsymm 2 0, hsymm 3 0, hsymm 2 1,
        hsymm 3 1, hsymm 3 2]
      ring
    rw [hq, hq, hq] at h₁
    simp only [q, t, hadd] at h₁ ⊢
    linear_combination -h₁ / 2
  have hqn : 0 < q n := by
    rw [hq] at hn
    exact pos_of_mul_pos_right (by linarith) hl.le
  have hmain := outwardFoliation_lorentz_pos (k := 2 * α / M) hM (n₀ := ζ n (1, 0))
    (n₁ := ζ n (e 0)) (n₂ := ζ n (e 1)) (n₃ := ζ n (e 2)) (p₀ := ζ w (1, 0))
    (p₁ := ζ w (e 0)) (p₂ := ζ w (e 1)) (p₃ := ζ w (e 2)) (tn := t n) (tp := t w) rfl rfl hqn
    (fun h ↦ hw (outwardFoliationPairing_eq_zero hs.ne' h.1 fun i ↦ by
      fin_cases i
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2))
  have hfin := mul_pos (pow_pos hl 2) hmain
  rw [hpol, hq, hq]
  refine lt_of_lt_of_eq hfin ?_
  simp only [q]
  ring

end NLW
