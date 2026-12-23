module

public import NLW.Acoustic.OuterExactTime
import all NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.OuterExactTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two rows of the normalizations at the same point

Section 6.2. At one physical point the velocity coefficient of the outgoing normalization is `ε²`
times that of the transition normalization, and the two normalizations have the same transport
coefficients, the same tangential matrix and the same modified matrix. Hence a lower bound of the
time matrix in the transition normalization gives one in the outgoing normalization, with the loss
`ε²`, and each entry of the flux matrices of the outgoing normalization has absolute value at most
`ε⁻²` times the absolute value of the entry of the transition normalization.
-/

public section

noncomputable section

open scoped Matrix

namespace NLW

local notation "Vec" => Fin 6 → ℝ

variable {ε : ℝ}

/-- Section 6.2: the principal coefficients of the two normalizations at one physical point. -/
theorem damping_signedPrincipal_outgoing (hε : ε ≠ 0) {d : ℝ} (hd : d ≠ 0) (α L κ : ℝ)
    (p : AcousticOuterFirstJet) (YB : Fin 4 → ℝ) (X' : Matrix (Fin 2) (Fin 3) ℝ) :
    let P := acousticOuterPhysicalSignedPrincipal .outgoing ε d α L κ p YB X'
    let P' := acousticOuterPhysicalSignedPrincipal .transition ε d α L κ p YB X'
    P.1 = ε ^ 2 * P'.1 ∧ P.2.1 = P'.2.1 ∧ P.2.2 = P'.2.2 := by
  intro P P'
  let C := acousticOuterPhysicalTensor α L κ p
  let S := acousticOuterSignedFrame .outgoing ε d YB (ε⁻¹ • X')
  let S' := acousticOuterSignedFrame .transition ε d YB (ε⁻¹ • X')
  have hS (i : Fin 4) : S' i 0 = (ε ^ 2)⁻¹ * S i 0 := signedFrame_transition_zero d YB _ i
  have hS₁ (i : Fin 4) (j : Fin 4) : S' i j.succ = S i j.succ := by
    refine Fin.cases rfl (fun k ↦ ?_) i
    rfl
  have h₁ (j : Fin 4) : (S'ᵀ * C * S') 0 j.succ = (ε ^ 2)⁻¹ * (Sᵀ * C * S) 0 j.succ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hS, hS₁, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h₂ (j : Fin 4) : (S'ᵀ * C * S') j.succ 0 = (ε ^ 2)⁻¹ * (Sᵀ * C * S) j.succ 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hS, hS₁, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h₃ (i j : Fin 4) : (S'ᵀ * C * S') i.succ j.succ = (Sᵀ * C * S) i.succ j.succ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hS₁]
  refine ⟨outerExact_signedPrincipal_outgoing_fst hε d α L κ p YB X', ?_, ?_⟩
  · funext i
    change d / (2 * ε) * (-(d * ε) * (Sᵀ * C * S) 0 i.succ + -(d * ε) * (Sᵀ * C * S) i.succ 0) =
      d / 2 * (-(d * ε ^ 2) * (S'ᵀ * C * S') 0 i.succ + -(d * ε ^ 2) * (S'ᵀ * C * S') i.succ 0)
    rw [h₁, h₂]
    field_simp
  · ext i j
    change -(-(d * ε) * (Sᵀ * C * S) i.succ j.succ) / (d / (2 * ε)) =
      -(-(d * ε ^ 2) * (S'ᵀ * C * S') i.succ j.succ) / (d / 2)
    rw [h₃]
    field_simp

/-- Section 6.2: the modified tangential matrix is the same in both normalizations. -/
private theorem damping_modifiedMatrix_outgoing (hε : ε ≠ 0) {d : ℝ} (hd : d ≠ 0) (A : ℝ)
    (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    finiteGraphModifiedMatrix ε (FiniteGraphNormalization.outgoing.eta ε) (ε ^ 2 * A)
        (FiniteGraphNormalization.outgoing.b ε d) T M =
      finiteGraphModifiedMatrix ε (FiniteGraphNormalization.transition.eta ε) A
        (FiniteGraphNormalization.transition.b ε d) T M := by
  have h₁ : FiniteGraphNormalization.outgoing.eta ε / FiniteGraphNormalization.outgoing.b ε d / 2 =
      FiniteGraphNormalization.transition.eta ε / FiniteGraphNormalization.transition.b ε d / 2 := by
    change ε ^ 4 / (d / (2 * ε)) / 2 = ε ^ 5 / (d / 2) / 2
    field_simp
  have h₂ : ε ^ 2 * A * FiniteGraphNormalization.outgoing.eta ε ^ 2 =
      A * FiniteGraphNormalization.transition.eta ε ^ 2 := by
    change ε ^ 2 * A * (ε ^ 4) ^ 2 = A * (ε ^ 5) ^ 2
    ring
  unfold finiteGraphModifiedMatrix finiteGraphShiftedMatrix
  rw [h₁, h₂]

private theorem damping_potentialMass_form (A : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec) :
    v ⬝ᵥ (finiteGraphPotentialMass A N *ᵥ v) = v 0 ^ 2 + A * v 1 ^ 2 +
      (fun i : Fin 4 ↦ v i.succ.succ) ⬝ᵥ (N *ᵥ fun i : Fin 4 ↦ v i.succ.succ) := by
  rw [physical_potential_mass_mulVec]
  simp only [dotProduct]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  change v 0 * v 0 + (v 1 * (A * v 1) + _) = _
  ring

/-- Section 6.2: a lower bound `c` of the time matrix in the transition normalization gives the
lower bound `ε² c` in the outgoing normalization at the same physical point. -/
theorem damping_completedMass_outgoing (hε : 0 < ε) (hε₁ : ε ≤ 1) {d : ℝ} (hd : d ≠ 0)
    {α L κ c : ℝ} (hc : 0 ≤ c) {p : AcousticOuterFirstJet} {YB : Fin 4 → ℝ}
    {X' : Matrix (Fin 2) (Fin 3) ℝ} {y : UnitSphere}
    (h : ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (acousticOuterCompletedMass .transition ε d α L κ p YB X' y *ᵥ z)) (z : Vec) :
    ε ^ 2 * c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (acousticOuterCompletedMass .outgoing ε d α L κ p YB X' y *ᵥ z) := by
  obtain ⟨hA, hT, hM⟩ := damping_signedPrincipal_outgoing hε.ne' hd α L κ p YB X'
  let P' := acousticOuterPhysicalSignedPrincipal .transition ε d α L κ p YB X'
  let N := finiteGraphModifiedMatrix ε (FiniteGraphNormalization.transition.eta ε) P'.1
    (FiniteGraphNormalization.transition.b ε d) P'.2.1
      (finiteGraphComplete (shiftedRotationKernel (y : Space)) P'.2.2)
  have hout : acousticOuterCompletedMass .outgoing ε d α L κ p YB X' y =
      finiteGraphPotentialMass (ε ^ 2 * P'.1) N := by
    have h₁ : acousticOuterCompletedMass .outgoing ε d α L κ p YB X' y =
        let P := acousticOuterPhysicalSignedPrincipal .outgoing ε d α L κ p YB X'
        finiteGraphPotentialMass P.1 (finiteGraphModifiedMatrix ε
          (FiniteGraphNormalization.outgoing.eta ε) P.1 (FiniteGraphNormalization.outgoing.b ε d)
            P.2.1 (finiteGraphComplete (shiftedRotationKernel (y : Space)) P.2.2)) := rfl
    rw [h₁]
    dsimp only at hA hT hM ⊢
    rw [hA, hT, hM, damping_modifiedMatrix_outgoing hε.ne' hd]
  have htr : acousticOuterCompletedMass .transition ε d α L κ p YB X' y =
      finiteGraphPotentialMass P'.1 N := rfl
  have hform (v : Vec) := damping_potentialMass_form P'.1 N v
  rw [htr] at h
  have h₀ := h (Pi.single 0 1)
  have h₁ := h (Pi.single 1 (z 1))
  let w : Vec := Fin.cases 0 (Fin.cases 0 fun i ↦ z i.succ.succ)
  have h₂ := h w
  rw [hform] at h₀ h₁ h₂
  rw [hout, damping_potentialMass_form]
  let q := (fun i : Fin 4 ↦ z i.succ.succ) ⬝ᵥ (N *ᵥ fun i : Fin 4 ↦ z i.succ.succ)
  let s := ∑ i : Fin 4, z i.succ.succ ^ 2
  have e₀ : c ≤ 1 := by
    simpa [Fin.sum_univ_six, Pi.single_apply, Matrix.mulVec, dotProduct] using h₀
  have e₁ : c * z 1 ^ 2 ≤ P'.1 * z 1 ^ 2 := by
    have hs : ∑ i, (Pi.single 1 (z 1) : Vec) i ^ 2 = z 1 ^ 2 := by
      simp [Pi.single_apply]
    rw [hs] at h₁
    refine h₁.trans (le_of_eq ?_)
    have h₃ : (fun i : Fin 4 ↦ (Pi.single 1 (z 1) : Vec) i.succ.succ) = 0 := by
      funext i
      exact Pi.single_eq_of_ne (Fin.succ_succ_ne_one i) _
    rw [h₃, zero_dotProduct, add_zero]
    simp
  have e₂ : c * s ≤ q := by
    have hs : ∑ i, w i ^ 2 = s := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      change (0 : ℝ) ^ 2 + (0 ^ 2 + s) = s
      ring
    rw [hs] at h₂
    refine h₂.trans (le_of_eq ?_)
    change (0 : ℝ) ^ 2 + P'.1 * 0 ^ 2 + q = q
    ring
  have hsum : ∑ i, z i ^ 2 = z 0 ^ 2 + z 1 ^ 2 + s := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, add_assoc]
    rfl
  have hε₂ : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hε₃ : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hs₀ : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [hsum]
  change ε ^ 2 * c * (z 0 ^ 2 + z 1 ^ 2 + s) ≤ z 0 ^ 2 + ε ^ 2 * P'.1 * z 1 ^ 2 + q
  have f₀ : ε ^ 2 * c * z 0 ^ 2 ≤ z 0 ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left hc hε₃).trans e₀)
  have f₁ : ε ^ 2 * (c * z 1 ^ 2) ≤ ε ^ 2 * (P'.1 * z 1 ^ 2) := mul_le_mul_of_nonneg_left e₁ hε₂
  have f₂ : ε ^ 2 * (c * s) ≤ c * s := mul_le_of_le_one_left (mul_nonneg hc hs₀) hε₃
  linarith only [f₀, f₁, f₂, e₂, mul_add (ε ^ 2 * c) (z 0 ^ 2 + z 1 ^ 2) s,
    mul_add (ε ^ 2 * c) (z 0 ^ 2) (z 1 ^ 2), mul_assoc (ε ^ 2) c (z 1 ^ 2),
    mul_assoc (ε ^ 2) c s, mul_assoc (ε ^ 2) P'.1 (z 1 ^ 2)]

/-- Section 6.2: each entry of the flux matrices of the outgoing normalization has absolute value at
most `ε⁻²` times the absolute value of the entry of the transition normalization. -/
theorem damping_completedFlux_outgoing (hε : 0 < ε) (hε₁ : ε ≤ 1) {d : ℝ} (hd : d ≠ 0)
    {α L κ : ℝ} {p : AcousticOuterFirstJet} {YB : Fin 4 → ℝ}
    {X' : Matrix (Fin 2) (Fin 3) ℝ} {y : UnitSphere} (k : Fin 4) (i j : Fin 6) :
    |acousticOuterCompletedFlux .outgoing ε d α L κ p YB X' y k i j| ≤
      (ε ^ 2)⁻¹ * |acousticOuterCompletedFlux .transition ε d α L κ p YB X' y k i j| := by
  obtain ⟨hA, hT, hM⟩ := damping_signedPrincipal_outgoing hε.ne' hd α L κ p YB X'
  let P' := acousticOuterPhysicalSignedPrincipal .transition ε d α L κ p YB X'
  let N := finiteGraphModifiedMatrix ε (FiniteGraphNormalization.transition.eta ε) P'.1
    (FiniteGraphNormalization.transition.b ε d) P'.2.1
      (finiteGraphComplete (shiftedRotationKernel (y : Space)) P'.2.2)
  let b := d / 2
  have hout : acousticOuterCompletedFlux .outgoing ε d α L κ p YB X' y k =
      finiteGraphPotentialPrincipal ε (ε ^ 4) (ε ^ 2 * P'.1) (d / (2 * ε)) P'.2.1 N k := by
    have h₁ : acousticOuterCompletedFlux .outgoing ε d α L κ p YB X' y k =
        let P := acousticOuterPhysicalSignedPrincipal .outgoing ε d α L κ p YB X'
        finiteGraphPotentialPrincipal ε (FiniteGraphNormalization.outgoing.eta ε) P.1
          (FiniteGraphNormalization.outgoing.b ε d) P.2.1 (finiteGraphModifiedMatrix ε
          (FiniteGraphNormalization.outgoing.eta ε) P.1 (FiniteGraphNormalization.outgoing.b ε d)
            P.2.1 (finiteGraphComplete (shiftedRotationKernel (y : Space)) P.2.2)) k := rfl
    rw [h₁]
    dsimp only at hA hT hM ⊢
    rw [hA, hT, hM, damping_modifiedMatrix_outgoing hε.ne' hd]
    rfl
  have htr : acousticOuterCompletedFlux .transition ε d α L κ p YB X' y k =
      finiteGraphPotentialPrincipal ε (ε ^ 5) P'.1 (d / 2) P'.2.1 N k := rfl
  rw [hout, htr]
  have hinv : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hε.le hε₁)
  have hinv₁ : ε⁻¹ ≤ (ε ^ 2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [pow_two]
    exact mul_le_of_le_one_left hε.le hε₁
  have key {u v s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ (ε ^ 2)⁻¹) (h : u = s * v) :
      |u| ≤ (ε ^ 2)⁻¹ * |v| := by
    rw [h, abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right hs' (abs_nonneg _)
  have hε0 := hε.ne'
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact key (s := 1) zero_le_one hinv (by rw [one_mul]; rfl)
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · exact key (s := 1) zero_le_one hinv (by rw [one_mul]; rfl)
  refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) j) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
  · refine key (s := 1) zero_le_one hinv ?_
    change P'.2.1 k - ε ^ 2 * P'.1 * ε ^ 4 * (d / (2 * ε)) * finiteGraphE0 k =
      1 * (P'.2.1 k - P'.1 * ε ^ 5 * (d / 2) * finiteGraphE0 k)
    field_simp
  · refine key (s := ε⁻¹) (inv_pos.mpr hε).le hinv₁ ?_
    change -(d / (2 * ε)) * (finiteGraphJ ε * N) k j = ε⁻¹ * (-(d / 2) * (finiteGraphJ ε * N) k j)
    field_simp
  · refine key (s := ε⁻¹) (inv_pos.mpr hε).le hinv₁ ?_
    change -(d / (2 * ε)) * (N * finiteGraphJ ε) i k = ε⁻¹ * (-(d / 2) * (N * finiteGraphJ ε) i k)
    field_simp
  · refine key (s := (ε ^ 2)⁻¹) (by positivity) le_rfl ?_
    change (if k = 0 then ε ^ 4 * (d / (2 * ε)) * N i j else 0) =
      (ε ^ 2)⁻¹ * (if k = 0 then ε ^ 5 * (d / 2) * N i j else 0)
    split_ifs
    · field_simp
    · rw [mul_zero]

end NLW
