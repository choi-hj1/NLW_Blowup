module

public import NLW.Angular.OutgoingRoot
public import NLW.Angular.IncidentLabels
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Angular.LabelDistinct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed outgoing multipliers

The quadratic outgoing symbol on a sum of two incident harmonics factors
as their integer harmonic product times a smooth, strictly positive coefficient.
On `[-1, 1]` the mixed symbol has a uniform lower bound in terms of the harmonic product,
and the reciprocal coefficient controls every fixed radial derivative of the mixed inverse.
-/

public section

namespace NLW

/-- The principal multiplier with negative radial frequency `μ`. -/
@[expose] noncomputable def outgoingSymbol (κ n : ℝ) (k : ℝ × ℝ) (μ : ℝ) : ℝ :=
  2 * n * μ - 2 * (κ - 1) * μ ^ 2 - planarNormSq k / 2

/-- The polarized coefficient, with the factor two from evaluating on a sum included. -/
@[expose] noncomputable def outgoingCrossSymbol
    (κ n₁ n₂ : ℝ) (k₁ k₂ : ℝ × ℝ) (μ₁ μ₂ : ℝ) : ℝ :=
  2 * (n₁ * μ₂ + n₂ * μ₁) - 4 * (κ - 1) * μ₁ * μ₂ - planarDot k₁ k₂

/-- The radial root gives a null triple wherever the discriminant is nonnegative. -/
theorem outgoing_symbol_root_eq_zero_of_discriminant_nonneg {κ n : ℝ} (k : ℝ × ℝ)
    (hn : n ≠ 0) (hD : 0 ≤ outgoingDiscriminant n (planarNormSq k) κ) :
    outgoingSymbol κ n k (outgoingRoot n (planarNormSq k) κ) = 0 := by
  unfold outgoingSymbol
  linear_combination -2 * outgoing_root_quadratic hn hD

/-- The radial root gives a null triple on the outgoing half-line. -/
theorem outgoing_symbol_root_eq_zero {κ n : ℝ} (k : ℝ × ℝ) (hn : n ≠ 0) (hκ : κ ≤ 1) :
    outgoingSymbol κ n k (outgoingRoot n (planarNormSq k) κ) = 0 := by
  have hk : 0 ≤ planarNormSq k := by unfold planarNormSq; positivity
  exact outgoing_symbol_root_eq_zero_of_discriminant_nonneg k hn
    (zero_le_one.trans (one_le_outgoing_discriminant hk hκ))

/-- On two null triples, the symbol of a real linear combination has only the mixed term. -/
theorem outgoing_symbol_combo_eq_mul_cross {κ n₁ n₂ μ₁ μ₂ : ℝ} {k₁ k₂ : ℝ × ℝ}
    (h₁ : outgoingSymbol κ n₁ k₁ μ₁ = 0) (h₂ : outgoingSymbol κ n₂ k₂ μ₂ = 0)
    (a b : ℝ) :
    outgoingSymbol κ (a * n₁ + b * n₂) (a • k₁ + b • k₂) (a * μ₁ + b * μ₂) =
      a * b * outgoingCrossSymbol κ n₁ n₂ k₁ k₂ μ₁ μ₂ := by
  unfold outgoingSymbol planarNormSq at h₁ h₂
  unfold outgoingSymbol outgoingCrossSymbol planarNormSq planarDot
  change 2 * (a * n₁ + b * n₂) * (a * μ₁ + b * μ₂) -
      2 * (κ - 1) * (a * μ₁ + b * μ₂) ^ 2 -
      ((a * k₁.1 + b * k₂.1) ^ 2 + (a * k₁.2 + b * k₂.2) ^ 2) / 2 = _
  linear_combination a ^ 2 * h₁ + b ^ 2 * h₂

/-- On null triples the polarized coefficient is a weighted sum of two squares. -/
theorem mul_outgoing_cross_symbol_eq_planar_norm_sq {κ n₁ n₂ μ₁ μ₂ : ℝ} {k₁ k₂ : ℝ × ℝ}
    (h₁ : outgoingSymbol κ n₁ k₁ μ₁ = 0) (h₂ : outgoingSymbol κ n₂ k₂ μ₂ = 0) :
    2 * μ₁ * μ₂ * outgoingCrossSymbol κ n₁ n₂ k₁ k₂ μ₁ μ₂ =
      planarNormSq (μ₂ • k₁ - μ₁ • k₂) := by
  unfold outgoingSymbol planarNormSq at h₁ h₂
  unfold outgoingCrossSymbol planarNormSq planarDot
  change _ = (μ₂ * k₁.1 - μ₁ * k₂.1) ^ 2 + (μ₂ * k₁.2 - μ₁ * k₂.2) ^ 2
  linear_combination 2 * μ₂ ^ 2 * h₁ + 2 * μ₁ ^ 2 * h₂

private theorem planar_norm_sq_pos {k : ℝ × ℝ} (hk : k ≠ 0) : 0 < planarNormSq k := by
  unfold planarNormSq
  by_contra! h
  have h₁ : k.1 = 0 := by nlinarith only [h, sq_nonneg k.2, sq_nonneg k.1]
  have h₂ : k.2 = 0 := by nlinarith only [h, sq_nonneg k.2, sq_nonneg k.1]
  exact hk (Prod.ext h₁ h₂)

/-- Null triples with positive radial frequencies have positive mixed symbol when their
time and angular frequencies are nonproportional. -/
theorem outgoing_cross_symbol_pos {κ n₁ n₂ μ₁ μ₂ : ℝ} {k₁ k₂ : ℝ × ℝ}
    (h₁ : outgoingSymbol κ n₁ k₁ μ₁ = 0) (h₂ : outgoingSymbol κ n₂ k₂ μ₂ = 0)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hdir : n₂ • k₁ ≠ n₁ • k₂) :
    0 < outgoingCrossSymbol κ n₁ n₂ k₁ k₂ μ₁ μ₂ := by
  have hdiff : μ₂ • k₁ - μ₁ • k₂ ≠ 0 := by
    intro h
    apply hdir
    have hv := sub_eq_zero.mp h
    have hk : k₂ = (μ₂ / μ₁) • k₁ := by
      rw [div_eq_inv_mul, mul_smul, hv, inv_smul_smul₀ hμ₁.ne']
    have hn : n₂ = (μ₂ / μ₁) * n₁ := by
      have hsq : μ₁ ^ 2 * planarNormSq k₂ = μ₂ ^ 2 * planarNormSq k₁ := by
        rw [hk, planar_norm_sq_smul]
        field_simp [hμ₁.ne']
      rw [div_mul_eq_mul_div₀, eq_div_iff hμ₁.ne']
      unfold outgoingSymbol at h₁ h₂
      apply mul_left_cancel₀ (show 2 * μ₁ * μ₂ ≠ 0 by positivity)
      linear_combination μ₁ ^ 2 * h₂ - μ₂ ^ 2 * h₁ + hsq / 2
    rw [hk, hn, mul_comm (μ₂ / μ₁) n₁, mul_smul]
  have hpos := planar_norm_sq_pos hdiff
  rw [← mul_outgoing_cross_symbol_eq_planar_norm_sq h₁ h₂] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

namespace IncidentLabels

variable {N Λ : ℕ}

/-- The temporal frequency of a generator in the common angular lattice. -/
@[expose] noncomputable def outgoingTemporal (A : IncidentLabels N Λ) (i : AngularIndex N) : ℝ :=
  quadValue (A.q i).1 / A.P

/-- The angular wave vector of a generator in the common angular lattice. -/
@[expose] noncomputable def outgoingWaveVector (A : IncidentLabels N Λ)
    (i : AngularIndex N) : ℝ × ℝ :=
  ((Λ : ℝ) * (A.q i).1.1 / A.P, (Λ : ℝ) * (A.q i).1.2 / A.P)

/-- The radial frequency on the outgoing branch of a generator. -/
@[expose] noncomputable def outgoingRadial (A : IncidentLabels N Λ)
    (i : AngularIndex N) (κ : ℝ) : ℝ :=
  outgoingRoot (A.outgoingTemporal i) (planarNormSq (A.outgoingWaveVector i)) κ

/-- At the transition the outgoing radial frequency recovers the incident radial label. -/
theorem outgoing_radial_one_eq_label (A : IncidentLabels N Λ) (i : AngularIndex N) :
    A.outgoingRadial i 1 = quadValue (A.q i).2 / A.d :=
  outgoing_root_lattice_one_eq_radial_label A.P_pos (A.angular_ne_zero i)
    (A.inward_symbol_eq_zero i)

/-- The normalized mixed multiplier of two incident generators. -/
@[expose] noncomputable def outgoingMixedCoefficient (A : IncidentLabels N Λ)
    (i j : AngularIndex N) (κ : ℝ) : ℝ :=
  outgoingCrossSymbol κ (A.outgoingTemporal i) (A.outgoingTemporal j)
    (A.outgoingWaveVector i) (A.outgoingWaveVector j) (A.outgoingRadial i κ) (A.outgoingRadial j κ)

/-- The principal multiplier at the sum of two signed incident harmonics. -/
@[expose] noncomputable def outgoingMixedSymbol (A : IncidentLabels N Λ)
    (i j : AngularIndex N) (m n : ℤ) (κ : ℝ) : ℝ :=
  outgoingSymbol κ ((m : ℝ) * A.outgoingTemporal i + (n : ℝ) * A.outgoingTemporal j)
    ((m : ℝ) • A.outgoingWaveVector i + (n : ℝ) • A.outgoingWaveVector j)
    ((m : ℝ) * A.outgoingRadial i κ + (n : ℝ) * A.outgoingRadial j κ)

private theorem outgoing_temporal_pos (A : IncidentLabels N Λ) (hN : 0 < N)
    (i : AngularIndex N) : 0 < A.outgoingTemporal i := by
  rw [outgoingTemporal, A.temporal_eq]
  exact zero_lt_one.trans_le (angular_temporal_bounds hN i).1

private theorem outgoing_wave_vector_det_ne_zero (A : IncidentLabels N Λ) (hΛ : 0 < Λ)
    {i j : AngularIndex N} (hij : i ≠ j) :
    planarDet (A.outgoingWaveVector i) (A.outgoingWaveVector j) ≠ 0 := by
  have hdet := A.angular_label_det_ne_zero hij
  have hdet' : ((angularLabelDet (A.q i).1 (A.q j).1 : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr hdet
  have hP : (A.P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.P_pos.ne'
  intro h
  apply hdet'
  push_cast [angularLabelDet]
  simp only [planarDet, outgoingWaveVector] at h
  have hΛ' : (Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΛ.ne'
  field_simp [hP] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hΛ')
  linear_combination h

/-- Distinct incident directions remain nonproportional after adjoining their
positive temporal frequencies. -/
theorem outgoing_directions_nonproportional (A : IncidentLabels N Λ) (hN : 0 < N)
    (hΛ : 0 < Λ) {i j : AngularIndex N} (hij : i ≠ j) :
    A.outgoingTemporal j • A.outgoingWaveVector i ≠
      A.outgoingTemporal i • A.outgoingWaveVector j := by
  intro h
  apply A.outgoing_wave_vector_det_ne_zero hΛ hij
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change A.outgoingTemporal j * (A.outgoingWaveVector i).1 =
    A.outgoingTemporal i * (A.outgoingWaveVector j).1 at hx
  change A.outgoingTemporal j * (A.outgoingWaveVector i).2 =
    A.outgoingTemporal i * (A.outgoingWaveVector j).2 at hy
  apply mul_left_cancel₀ (A.outgoing_temporal_pos hN j).ne'
  unfold planarDet
  linear_combination (A.outgoingWaveVector j).2 * hx - (A.outgoingWaveVector j).1 * hy

/-- The actual mixed symbol factors as the signed integer harmonic product. -/
theorem outgoing_mixed_symbol_eq_mul_coefficient (A : IncidentLabels N Λ) (hN : 0 < N)
    (i j : AngularIndex N) (m n : ℤ) {κ : ℝ} (hκ : κ ≤ 1) :
    A.outgoingMixedSymbol i j m n κ = (m : ℝ) * (n : ℝ) * A.outgoingMixedCoefficient i j κ :=
  outgoing_symbol_combo_eq_mul_cross
    (outgoing_symbol_root_eq_zero _ (A.outgoing_temporal_pos hN i).ne' hκ)
    (outgoing_symbol_root_eq_zero _ (A.outgoing_temporal_pos hN j).ne' hκ) m n

/-- The sum uses the angular frequencies of the actual summed lattice label,
with radial frequency given by the sum of the two signed outgoing roots. -/
theorem outgoing_mixed_symbol_eq_lattice_symbol (A : IncidentLabels N Λ)
    (i j : AngularIndex N) (m n : ℤ) (κ : ℝ) :
    let w := m • (A.q i).1 + n • (A.q j).1
    A.outgoingMixedSymbol i j m n κ =
      outgoingSymbol κ (quadValue w / A.P) ((Λ : ℝ) * w.1 / A.P, (Λ : ℝ) * w.2 / A.P)
        ((m : ℝ) * A.outgoingRadial i κ + (n : ℝ) * A.outgoingRadial j κ) := by
  dsimp only
  have ht : quadValue (m • (A.q i).1 + n • (A.q j).1) / (A.P : ℝ) =
      (m : ℝ) * A.outgoingTemporal i + (n : ℝ) * A.outgoingTemporal j := by
    rw [quad_value_add, quad_value_zsmul, quad_value_zsmul, add_div]
    simp only [outgoingTemporal, mul_div_assoc]
  rw [ht]
  unfold outgoingMixedSymbol
  congr 1
  apply Prod.ext
  · change (m : ℝ) * ((Λ : ℝ) * (A.q i).1.1 / A.P) +
      (n : ℝ) * ((Λ : ℝ) * (A.q j).1.1 / A.P) =
      (Λ : ℝ) * ((m * (A.q i).1.1 + n * (A.q j).1.1 : ℤ) : ℝ) / A.P
    push_cast
    ring
  · change (m : ℝ) * ((Λ : ℝ) * (A.q i).1.2 / A.P) +
      (n : ℝ) * ((Λ : ℝ) * (A.q j).1.2 / A.P) =
      (Λ : ℝ) * ((m * (A.q i).1.2 + n * (A.q j).1.2 : ℤ) : ℝ) / A.P
    push_cast
    ring

/-- Distinct incident generators have a positive normalized multiplier on the outgoing half-line. -/
theorem outgoing_mixed_coefficient_pos (A : IncidentLabels N Λ) (hN : 0 < N) (hΛ : 0 < Λ)
    {i j : AngularIndex N} (hij : i ≠ j) {κ : ℝ} (hκ : κ ≤ 1) :
    0 < A.outgoingMixedCoefficient i j κ := by
  have hk (l r : AngularIndex N) (hlr : l ≠ r) : A.outgoingWaveVector l ≠ 0 := by
    intro hl
    exact A.outgoing_wave_vector_det_ne_zero hΛ hlr
      (by rw [hl]; simp only [planarDet, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_self])
  have hμ (l : AngularIndex N) (hl : A.outgoingWaveVector l ≠ 0) :
      0 < A.outgoingRadial l κ :=
    (outgoing_root_pos_iff (planar_norm_sq_pos hl)).mpr (A.outgoing_temporal_pos hN l)
  exact outgoing_cross_symbol_pos
    (outgoing_symbol_root_eq_zero _ (A.outgoing_temporal_pos hN i).ne' hκ)
    (outgoing_symbol_root_eq_zero _ (A.outgoing_temporal_pos hN j).ne' hκ)
    (hμ i (hk i j hij)) (hμ j (hk j i hij.symm))
    (A.outgoing_directions_nonproportional hN hΛ hij)

/-- The normalized coefficient is smooth at every outgoing time, including the transition. -/
theorem contDiffAt_outgoing_mixed_coefficient (A : IncidentLabels N Λ) (hN : 0 < N)
    (i j : AngularIndex N) {κ : ℝ} (hκ : κ ≤ 1) {r : WithTop ℕ∞} :
    ContDiffAt ℝ r (A.outgoingMixedCoefficient i j) κ := by
  have hrad (l : AngularIndex N) : ContDiffAt ℝ r (A.outgoingRadial l) κ := by
    have hk : 0 ≤ planarNormSq (A.outgoingWaveVector l) := by unfold planarNormSq; positivity
    exact contDiffAt_outgoing_root (A.outgoing_temporal_pos hN l).ne'
      (zero_lt_one.trans_le (one_le_outgoing_discriminant hk hκ))
  unfold outgoingMixedCoefficient outgoingCrossSymbol
  exact ((contDiffAt_const.mul
    ((contDiffAt_const.mul (hrad j)).add (contDiffAt_const.mul (hrad i)))).sub
      (((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).mul (hrad i)).mul
        (hrad j))).sub contDiffAt_const

/-- On `[-1, 1]`, the mixed symbol is bounded below by a positive constant times the
absolute harmonic product, uniformly in the integer harmonics. -/
theorem exists_pos_le_abs_outgoing_mixed_symbol (A : IncidentLabels N Λ) (hN : 0 < N)
    (hΛ : 0 < Λ) {i j : AngularIndex N} (hij : i ≠ j) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ ∈ Set.Icc (-1 : ℝ) 1, ∀ m n : ℤ,
      c * |(m : ℝ) * (n : ℝ)| ≤ |A.outgoingMixedSymbol i j m n κ| := by
  have hf : ContinuousOn (A.outgoingMixedCoefficient i j) (Set.Icc (-1 : ℝ) 1) :=
    fun _ hκ => (A.contDiffAt_outgoing_mixed_coefficient hN i j hκ.2
      (r := 0)).continuousAt.continuousWithinAt
  obtain ⟨κ₀, hκ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num)) hf
  refine ⟨_, A.outgoing_mixed_coefficient_pos hN hΛ hij hκ₀.2, fun κ hκ m n => ?_⟩
  rw [A.outgoing_mixed_symbol_eq_mul_coefficient hN i j m n hκ.2, abs_mul ((m : ℝ) * n),
    abs_of_pos (A.outgoing_mixed_coefficient_pos hN hΛ hij hκ.2)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hmin hκ) (abs_nonneg ((m : ℝ) * n))

/-- The mixed symbol of distinct incident generators is nonzero for two nonzero harmonics. -/
theorem outgoing_mixed_symbol_ne_zero (A : IncidentLabels N Λ) (hN : 0 < N) (hΛ : 0 < Λ)
    {i j : AngularIndex N} (hij : i ≠ j) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    {κ : ℝ} (hκ : κ ≤ 1) : A.outgoingMixedSymbol i j m n κ ≠ 0 := by
  rw [A.outgoing_mixed_symbol_eq_mul_coefficient hN i j m n hκ]
  exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm) (Int.cast_ne_zero.mpr hn))
    (A.outgoing_mixed_coefficient_pos hN hΛ hij hκ).ne'

/-- For distinct generators and two nonzero harmonics, the harmonic product cancels
against the mixed symbol, leaving the reciprocal of the normalized coefficient. -/
theorem normalized_inv_outgoing_mixed_symbol (A : IncidentLabels N Λ)
    (hN : 0 < N) (hΛ : 0 < Λ) {i j : AngularIndex N} (hij : i ≠ j)
    {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) {κ : ℝ} (hκ : κ ≤ 1) :
    (m : ℝ) * n / A.outgoingMixedSymbol i j m n κ =
      (A.outgoingMixedCoefficient i j κ)⁻¹ := by
  apply (div_eq_iff (A.outgoing_mixed_symbol_ne_zero hN hΛ hij hm hn hκ)).2
  rw [A.outgoing_mixed_symbol_eq_mul_coefficient hN i j m n hκ, mul_left_comm,
    inv_mul_cancel₀ (A.outgoing_mixed_coefficient_pos hN hΛ hij hκ).ne', mul_one]

/-- The reciprocal of the normalized mixed multiplier is smooth up to and across
each point of the outgoing half-line. -/
theorem contDiffAt_inv_outgoing_mixed_coefficient (A : IncidentLabels N Λ) (hN : 0 < N)
    (hΛ : 0 < Λ) {i j : AngularIndex N} (hij : i ≠ j) {κ : ℝ} (hκ : κ ≤ 1)
    {r : WithTop ℕ∞} :
    ContDiffAt ℝ r (fun t => (A.outgoingMixedCoefficient i j t)⁻¹) κ :=
  (A.contDiffAt_outgoing_mixed_coefficient hN i j hκ).inv
    (A.outgoing_mixed_coefficient_pos hN hΛ hij hκ).ne'

/-- Each fixed derivative of the harmonic-normalized reciprocal is bounded on `[-1, 1]`. -/
theorem exists_abs_iteratedDeriv_inv_outgoing_mixed_coefficient_le (A : IncidentLabels N Λ)
    (hN : 0 < N) (hΛ : 0 < Λ) {i j : AngularIndex N} (hij : i ≠ j) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDeriv r (fun t => (A.outgoingMixedCoefficient i j t)⁻¹) κ| ≤ C := by
  let I := Set.Icc (-1 : ℝ) 1
  let f := fun t => (A.outgoingMixedCoefficient i j t)⁻¹
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  have hf (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ r f t :=
    A.contDiffAt_inv_outgoing_mixed_coefficient hN hΛ hij ht.2
  have hOn : ContDiffOn ℝ r f I := fun t ht => (hf t ht).contDiffWithinAt
  have hd : ContinuousOn (iteratedDeriv r f) I :=
    (hOn.continuousOn_iteratedDerivWithin le_rfl hu).congr
      (fun t ht => (iteratedDerivWithin_eq_iteratedDeriv hu (hf t ht) ht).symm)
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num)) hd.abs
  exact ⟨_, abs_nonneg (iteratedDeriv r f t₀), fun _ ht => hmax ht⟩

private theorem eventually_outgoing_mixed_symbol_eq_mul_coefficient
    (A : IncidentLabels N Λ) (hN : 0 < N) (i j : AngularIndex N) (m n : ℤ)
    {κ : ℝ} (hκ : κ ≤ 1) :
    A.outgoingMixedSymbol i j m n =ᶠ[nhds κ]
      (fun t => (m : ℝ) * (n : ℝ) * A.outgoingMixedCoefficient i j t) := by
  have hdisc (l : AngularIndex N) :
      ∀ᶠ t in nhds κ, 0 < outgoingDiscriminant (A.outgoingTemporal l)
        (planarNormSq (A.outgoingWaveVector l)) t := by
    have hc : Continuous (outgoingDiscriminant (A.outgoingTemporal l)
        (planarNormSq (A.outgoingWaveVector l))) :=
      continuous_const.sub (((continuous_id.sub continuous_const).mul continuous_const).div_const _)
    have hk : 0 ≤ planarNormSq (A.outgoingWaveVector l) := by unfold planarNormSq; positivity
    exact (isOpen_lt continuous_const hc).mem_nhds
      (zero_lt_one.trans_le (one_le_outgoing_discriminant hk hκ))
  filter_upwards [hdisc i, hdisc j] with t hi hj
  have hnull (l : AngularIndex N) (hl : 0 ≤ outgoingDiscriminant (A.outgoingTemporal l)
      (planarNormSq (A.outgoingWaveVector l)) t) :
      outgoingSymbol t (A.outgoingTemporal l) (A.outgoingWaveVector l)
        (A.outgoingRadial l t) = 0 :=
    outgoing_symbol_root_eq_zero_of_discriminant_nonneg _
      (A.outgoing_temporal_pos hN l).ne' hl
  exact outgoing_symbol_combo_eq_mul_cross (hnull i hi.le) (hnull j hj.le) m n

/-- The derivatives of the inverse multiplier factor into the inverse harmonic product
and the derivatives of one fixed reciprocal coefficient. -/
theorem iteratedDeriv_inv_outgoing_mixed_symbol (A : IncidentLabels N Λ) (hN : 0 < N)
    (i j : AngularIndex N) (m n : ℤ) (r : ℕ) {κ : ℝ} (hκ : κ ≤ 1) :
    iteratedDeriv r (fun t => (A.outgoingMixedSymbol i j m n t)⁻¹) κ =
      ((m : ℝ) * n)⁻¹ * iteratedDeriv r (fun t => (A.outgoingMixedCoefficient i j t)⁻¹) κ := by
  have heq : (fun t => (A.outgoingMixedSymbol i j m n t)⁻¹) =ᶠ[nhds κ]
      (fun t => ((m : ℝ) * n)⁻¹ * (A.outgoingMixedCoefficient i j t)⁻¹) := by
    filter_upwards [A.eventually_outgoing_mixed_symbol_eq_mul_coefficient hN i j m n hκ]
      with t ht
    rw [ht, mul_inv_rev, mul_comm]
  rw [heq.iteratedDeriv_eq r, iteratedDeriv_const_mul_field]

/-- For nonzero harmonics, multiplying the reciprocal by the signed harmonic product
gives the same radial derivatives as the reciprocal of the normalized coefficient. -/
theorem iteratedDeriv_normalized_inv_outgoing_mixed_symbol (A : IncidentLabels N Λ)
    (hN : 0 < N) (i j : AngularIndex N) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (r : ℕ) {κ : ℝ} (hκ : κ ≤ 1) :
    iteratedDeriv r (fun t => (m : ℝ) * n / A.outgoingMixedSymbol i j m n t) κ =
      iteratedDeriv r (fun t => (A.outgoingMixedCoefficient i j t)⁻¹) κ := by
  have hmn : (m : ℝ) * n ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) (Int.cast_ne_zero.mpr hn)
  simp only [div_eq_mul_inv]
  rw [iteratedDeriv_const_mul_field, A.iteratedDeriv_inv_outgoing_mixed_symbol hN i j m n r hκ,
    ← mul_assoc, mul_inv_cancel₀ hmn, one_mul]

/-- Each fixed radial derivative of the reciprocal obeys the uniform inverse harmonic
bound on `[-1, 1]`. -/
theorem exists_abs_iteratedDeriv_inv_outgoing_mixed_symbol_le (A : IncidentLabels N Λ)
    (hN : 0 < N) (hΛ : 0 < Λ) {i j : AngularIndex N} (hij : i ≠ j) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ ∈ Set.Icc (-1 : ℝ) 1, ∀ m n : ℤ,
      |iteratedDeriv r (fun t => (A.outgoingMixedSymbol i j m n t)⁻¹) κ| ≤
        C / |(m : ℝ) * n| := by
  obtain ⟨C, hC, hb⟩ := A.exists_abs_iteratedDeriv_inv_outgoing_mixed_coefficient_le hN hΛ hij r
  refine ⟨C, hC, fun κ hκ m n => ?_⟩
  rw [A.iteratedDeriv_inv_outgoing_mixed_symbol hN i j m n r hκ.2, abs_mul, abs_inv,
    div_eq_mul_inv, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb κ hκ) (inv_nonneg.mpr (abs_nonneg _))

end IncidentLabels

/-- One positive separation constant works for all distinct directions in the actual
incident family, all times in `[-1, 1]`, and all signed harmonics. -/
theorem exists_pos_le_abs_incident_outgoing_mixed_symbol {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j : AngularIndex N, i ≠ j →
      ∀ κ ∈ Set.Icc (-1 : ℝ) 1, ∀ m n : ℤ,
        c * |(m : ℝ) * (n : ℝ)| ≤ |(incidentLabels hN hΛ).outgoingMixedSymbol i j m n κ| := by
  let A := incidentLabels hN hΛ
  have hΛ₀ : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  let Pairs := {ij : AngularIndex N × AngularIndex N // ij.1 ≠ ij.2}
  let : Nonempty Pairs := ⟨⟨(.inl ⟨0, hN⟩, .inr (.inl ⟨0, hN⟩)), by simp⟩⟩
  have hp (ij : Pairs) := A.exists_pos_le_abs_outgoing_mixed_symbol hN hΛ₀ ij.property
  choose c hc hbound using hp
  obtain ⟨ij₀, hmin⟩ := Finite.exists_min c
  refine ⟨c ij₀, hc ij₀, fun i j hij κ hκ m n => ?_⟩
  exact (mul_le_mul_of_nonneg_right (hmin ⟨(i, j), hij⟩) (abs_nonneg _)).trans
    (hbound ⟨(i, j), hij⟩ κ hκ m n)

/-- For each fixed order, one inverse-symbol derivative constant works across the
actual incident family and all signed harmonics on `[-1, 1]`. -/
theorem exists_abs_iteratedDeriv_inv_incident_outgoing_mixed_symbol_le {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : AngularIndex N, i ≠ j →
      ∀ κ ∈ Set.Icc (-1 : ℝ) 1, ∀ m n : ℤ,
        |iteratedDeriv r (fun t => ((incidentLabels hN hΛ).outgoingMixedSymbol i j m n t)⁻¹) κ| ≤
          C / |(m : ℝ) * n| := by
  let A := incidentLabels hN hΛ
  have hΛ₀ : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  let Pairs := {ij : AngularIndex N × AngularIndex N // ij.1 ≠ ij.2}
  have hp (ij : Pairs) := A.exists_abs_iteratedDeriv_inv_outgoing_mixed_symbol_le
    hN hΛ₀ ij.property r
  choose C hC hbound using hp
  obtain ⟨M, hM⟩ := Finite.exists_le C
  refine ⟨max 0 M, le_max_left _ _, fun i j hij κ hκ m n => ?_⟩
  exact (hbound ⟨(i, j), hij⟩ κ hκ m n).trans
    (div_le_div_of_nonneg_right ((hM ⟨(i, j), hij⟩).trans (le_max_right _ _)) (abs_nonneg _))

end NLW
