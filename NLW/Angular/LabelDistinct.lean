module

public import NLW.Angular.IncidentLine

import NLW.Angular.ResonantMean
import Mathlib.Tactic.Ring

/-! # Separation of incident lattice lines

The explicit angular progressions remain distinct after passage to integer
harmonics or finite circle covers. This rules out mixed angular-zero convolution
coefficients for incident lines with zero constant term.
-/

public section

namespace NLW

/-- Distinct indices in the explicit angular progressions have nonzero determinant. -/
theorem angular_label_det_ne_zero_of_ne {N : ℕ} {i j : AngularIndex N} (hij : i ≠ j) :
    angularLabelDet (angularLabel N i) (angularLabel N j) ≠ 0 := by
  have hN : 1 ≤ N := by
    rcases i with i | (i | i) <;> have := i.isLt <;> omega
  simpa only [angularLabelDet, mul_comm (angularLabel N i).2 (angularLabel N j).1] using
    angular_label_det_ne_zero hN hij

/-- Clearing radial denominators preserves the nonzero angular determinant of distinct
incident generators. -/
theorem IncidentLabels.angular_label_det_ne_zero {N Λ : ℕ} (labels : IncidentLabels N Λ)
    {i j : AngularIndex N} (hij : i ≠ j) :
    angularLabelDet (labels.q i).1 (labels.q j).1 ≠ 0 := by
  rw [labels.angular_eq, labels.angular_eq]
  exact angular_label_det_ne_zero_of_ne hij

/-- A label lying on two nonparallel angular lines is zero. -/
theorem angular_label_eq_zero_of_det_eq_zero {u v w : ℤ × ℤ}
    (huv : angularLabelDet u v ≠ 0)
    (hu : angularLabelDet u w = 0) (hv : angularLabelDet v w = 0) : w = 0 := by
  apply Prod.ext
  · change w.1 = 0
    apply (mul_eq_zero.mp _).resolve_right huv
    calc
      w.1 * angularLabelDet u v = v.1 * angularLabelDet u w - u.1 * angularLabelDet v w := by
        unfold angularLabelDet
        ring
      _ = 0 := by rw [hu, hv, mul_zero, mul_zero, sub_zero]
  · change w.2 = 0
    apply (mul_eq_zero.mp _).resolve_right huv
    calc
      w.2 * angularLabelDet u v = v.2 * angularLabelDet u w - u.2 * angularLabelDet v w := by
        unfold angularLabelDet
        ring
      _ = 0 := by rw [hu, hv, mul_zero, mul_zero, sub_zero]

private theorem angular_label_det_zsmul_right (u v : ℤ × ℤ) (k : ℤ) :
    angularLabelDet u (k • v) = k * angularLabelDet u v := by
  change u.1 * (k * v.2) - u.2 * (k * v.1) = k * (u.1 * v.2 - u.2 * v.1)
  ring

private theorem angular_label_det_self (u : ℤ × ℤ) : angularLabelDet u u = 0 := by
  rw [angularLabelDet, mul_comm u.2 u.1, sub_self]

private theorem angular_label_det_eq_zero_of_nsmul_eq_zsmul {u w : ℤ × ℤ} {M : ℕ}
    {k : ℤ} (hM : 0 < M) (h : M • w = k • u) : angularLabelDet u w = 0 := by
  rw [← natCast_zsmul] at h
  have hdet := congrArg (angularLabelDet u) h
  rw [angular_label_det_zsmul_right, angular_label_det_zsmul_right, angular_label_det_self,
    mul_zero] at hdet
  exact (mul_eq_zero.mp hdet).resolve_left (Int.natCast_ne_zero.mpr hM.ne')

/-- Nonconstant harmonics of two distinct incident lines have disjoint angular labels,
even after taking independent finite covers. Only the angular pair has to match. -/
theorem IncidentLabels.disjoint_angular_harmonics {N Λ : ℕ} (labels : IncidentLabels N Λ)
    {i j : AngularIndex N} (hij : i ≠ j) :
    Disjoint
      {w : ℤ × ℤ | ∃ (M : ℕ) (k : ℤ), 0 < M ∧ k ≠ 0 ∧ M • w = k • (labels.q i).1}
      {w : ℤ × ℤ | ∃ (M : ℕ) (k : ℤ), 0 < M ∧ k ≠ 0 ∧ M • w = k • (labels.q j).1} := by
  rw [Set.disjoint_left]
  rintro w ⟨Mi, ki, hMi, hki, hi⟩ ⟨Mj, kj, hMj, _, hj⟩
  have hw := angular_label_eq_zero_of_det_eq_zero (labels.angular_label_det_ne_zero hij)
    (angular_label_det_eq_zero_of_nsmul_eq_zsmul hMi hi)
    (angular_label_det_eq_zero_of_nsmul_eq_zsmul hMj hj)
  rw [hw, smul_zero] at hi
  have hk := (IsAddTorsionFree.zsmul_left_injective (labels.angular_ne_zero i))
    (hi.symm.trans (zero_smul ℤ (labels.q i).1).symm)
  exact hki hk

/-- Matching nonconstant harmonics by their angular pairs identifies their incident index,
regardless of the radial labels. -/
theorem IncidentLabels.eq_of_angular_zsmul_eq {N Λ : ℕ} (labels : IncidentLabels N Λ)
    {i j : AngularIndex N} {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0)
    (h : k • (labels.q i).1 = l • (labels.q j).1) : i = j := by
  by_contra hij
  exact (Set.disjoint_left.mp (labels.disjoint_angular_harmonics hij))
    ⟨1, k, Nat.one_pos, hk, one_smul ℕ _⟩
    ⟨1, l, Nat.one_pos, hl, (one_smul ℕ _).trans h⟩

/-- Two distinct incident lines contribute zero to any angular-zero convolution output
when the second coefficient family vanishes on angular-zero inputs. -/
theorem IncidentLabels.lattice_conv_eq_zero_of_angular_eq_zero {N Λ : ℕ}
    (labels : IncidentLabels N Λ) {i j : AngularIndex N} (hij : i ≠ j)
    {f g : WaveLattice → ℂ}
    (hf : ∀ m, angularLabelDet (labels.q i).1 m.1 ≠ 0 → f m = 0)
    (hg : ∀ m, angularLabelDet (labels.q j).1 m.1 ≠ 0 → g m = 0)
    (hg₀ : ∀ m, m.1 = 0 → g m = 0) {n : WaveLattice} (hn : n.1 = 0) :
    latticeConv f g n = 0 := by
  apply lattice_conv_eq_zero_of_angular_det_eq_zero hf
  · intro m hm
    by_cases hj : angularLabelDet (labels.q j).1 m.1 = 0
    · exact hg₀ m (angular_label_eq_zero_of_det_eq_zero
        (labels.angular_label_det_ne_zero hij) hm hj)
    · exact hg m hj
  · change angularLabelDet (labels.q i).1 n.1 = 0
    simp only [hn, angularLabelDet, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self]

private theorem line_embedding_apply_of_angular_label_det_ne_zero {q m : WaveLattice}
    (c : ℤ → ℂ) (hm : angularLabelDet q.1 m.1 ≠ 0) : lineEmbedding q c m = 0 := by
  apply line_embedding_apply_of_not_mem_range c
  rintro ⟨k, rfl⟩
  apply hm
  change angularLabelDet q.1 (k • q.1) = 0
  rw [angular_label_det_zsmul_right, angular_label_det_self, mul_zero]

/-- The zero angular mode of the convolution of two distinct embedded incident harmonics
vanishes if the second sequence has zero constant coefficient. -/
theorem IncidentLabels.lattice_conv_line_embedding_eq_zero_of_angular_eq_zero {N Λ : ℕ}
    (labels : IncidentLabels N Λ) {i j : AngularIndex N} (hij : i ≠ j) (a : ℤ → ℂ)
    {b : ℤ → ℂ} (hb : b 0 = 0) {n : WaveLattice} (hn : n.1 = 0) :
    latticeConv (lineEmbedding (labels.q i) a) (lineEmbedding (labels.q j) b) n = 0 :=
  labels.lattice_conv_eq_zero_of_angular_eq_zero hij
    (fun _ ↦ line_embedding_apply_of_angular_label_det_ne_zero a)
    (fun _ ↦ line_embedding_apply_of_angular_label_det_ne_zero b)
    (fun _ ↦ line_embedding_apply_of_angular_eq_zero (labels.angular_ne_zero j) hb) hn

/-- The actual shifted coefficients of distinct incident waves built with the common
angular and radial denominators contribute nothing to any angular-zero output. -/
theorem lattice_conv_incident_line_coefficients_eq_zero_of_angular_eq_zero
    {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ) {i j : AngularIndex N} (hij : i ≠ j)
    {δ : ℝ} {lam : ℝ × ℝ → ℝ} {Qi Qj : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hQj : IsIncidentWave N (Λ : ℝ) δ lam j Qj) {κ : ℝ} (hκ : 1 - δ ≤ κ)
    (y : ℝ × ℝ) (φi φj : ℝ) {n : WaveLattice} (hn : n.1 = 0) :
    latticeConv (incidentLineCoefficients (incidentLabels hN hΛ) i Qi κ y φi)
      (incidentLineCoefficients (incidentLabels hN hΛ) j Qj κ y φj) n = 0 := by
  let labels := incidentLabels hN hΛ
  have hsupport := (hQj.resonant_line hN hΛ hκ y φj).2.2.1
  have hzero : incidentLineCoefficients labels j Qj κ y φj 0 = 0 := by
    by_contra h0
    exact (hsupport (show (0 : WaveLattice) ∈
      Function.support (incidentLineCoefficients labels j Qj κ y φj) from h0)).2 rfl
  simp only [incidentLineCoefficients, lineWaveCoefficients]
  apply labels.lattice_conv_line_embedding_eq_zero_of_angular_eq_zero hij _ _ hn
  have hcoeff := incident_line_coefficients_apply_zsmul labels j Qj κ y φj 0
  rw [zero_smul, hzero] at hcoeff
  exact hcoeff.symm

end NLW
