module

public import NLW.Acoustic.BaseFamilyOuterLeadingCoefficient
import all NLW.Acoustic.BaseFamilyOuterLeadingFrame
import all NLW.Acoustic.BaseFamilyOuterLeadingSegment
import all NLW.Acoustic.BaseFamilyOuterLeadingMatrix
import all NLW.Acoustic.BaseFamilyOuterLeadingCoefficient
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.JetParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives of the outgoing coefficients in all parameters

(6.9) (Section 6.3). The coefficients of the finite outgoing system are smooth functions of the
point and of `ε`, `α`, `ℓ`, `δ`, `γ` together, where the height speed and both velocities are at
least `1 / 2` and `α` is small, and all joint derivatives are bounded by a power of a common bound
for the point, the parameters and `ε⁻¹`. The joint derivative in `α` serves to compare the actual
coefficients with those of the leading equation. The proof is that of
`exists_norm_iteratedFDeriv_outgoingGeneratorCoefficients_le` without freezing the parameters.
-/

public section

noncomputable section

open Set
open scoped ContDiff BigOperators Matrix Topology

namespace NLW

local notation "Z" => FiniteAcousticPoint × (ℝ × ℝ × ℝ × ℝ × ℝ)

/-- The coefficients of the finite outgoing system as a function of the point and of
all parameters `(ε, α, ℓ, δ, γ)`. -/
@[expose] def outerSlowJointCoefficients (Ω : ℝ × ℝ) (z : Z) :
    (Fin 6 → Fin 6 → ℝ) × (ShiftedAcousticTangentialLetter → Fin 6 → Fin 6 → ℝ) ×
      (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ) :=
  outgoingGeneratorCoefficients z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 Ω z.1

/-- The set of the joint estimates is contained in the domain of the coefficients. -/
private theorem mem_pointDomain_of_mem {z : Z} (hz : z ∈ coefficientDomain) :
    z.1 ∈ finiteAcousticPointDomain .outgoing z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.2 := by
  refine ⟨hz.1.2, fun s hs => ?_⟩
  obtain ⟨-, h₁, h₂, h₃⟩ := (hz.2 s hs).2
  exact ⟨h₁, h₃, h₂⟩

/-- Joint polynomial bounds, on the set where the height speed is at least `1 / 2`, both
velocities are at least `1 / 2` and `α` is small against a power of the common bound `P`. The
point belongs to the domain of the coefficients, and the same bounds hold for the derivatives
in the point at fixed parameters. -/
theorem exists_norm_iteratedFDeriv_outerSlowJoint_le (Ω : ℝ × ℝ) (m : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ {P : ℝ} {z : Z}, z.2.1 ≠ 0 → 1 / 2 ≤ z.1.speed → 2 ≤ P →
      ‖z‖ ≤ P → |z.2.1⁻¹| ≤ P → |z.2.2.1| ≤ (C * P ^ N)⁻¹ → 1 / 2 ≤ z.1.prevFirst.1 →
      1 / 2 ≤ (finiteAcousticPointJet .outgoing z.2.1 z.2.2.2.2.2 z.1).1 →
      z.1 ∈ finiteAcousticPointDomain .outgoing z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.2 ∧
      ContDiffAt ℝ ∞ (outerSlowJointCoefficients Ω) z ∧
      ∀ n ≤ m, ‖iteratedFDeriv ℝ n (outerSlowJointCoefficients Ω) z‖ ≤ C * P ^ N ∧
        ‖iteratedFDeriv ℝ n (outgoingGeneratorCoefficients z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1
          z.2.2.2.2.2 Ω) z.1‖ ≤ C * P ^ N := by
  obtain ⟨K, k, hK, hsize⟩ := exists_segment_size
  have h := coefficientFrame hK hsize
  have hforcing := residual_jets hK hsize (q := fun z => z.1.prevFirst)
    (H := fun z => z.1.prevSecond) (δ := fun z => z.2.2.2.2.1) h.prevFirst h.prevSecond h.damping
    (s := 0) (left_mem_Icc.mpr zero_le_one) (fun z => (AffineMap.lineMap_apply_zero _ _).symm)
    (fun z => (parameter_bounds z).1) (fun z => (parameter_bounds z).2.2.2.1)
  have hF := h.generatorCoefficients Ω
    (h.coefficients (tensor_jets hK hsize) (secant_jets hK hsize) hforcing)
  choose C N hC hb using hF.bound
  have hK₀ : 0 < K := two_pos.trans_le hK
  set C₁ := ∑ i ∈ Finset.range (m + 1), C i * 4 ^ N i with hC₁
  set N₁ := ∑ i ∈ Finset.range (m + 1), N i with hN₁
  have hterm (i : ℕ) : 0 ≤ C i * 4 ^ N i :=
    mul_nonneg (zero_le_one.trans (hC i)) (by positivity)
  have hC₁₀ : 0 ≤ C₁ := Finset.sum_nonneg fun i _ => hterm i
  set C₂ := 1 + C₁ + 16 * (K * 4 ^ k) ^ 4 with hC₂
  have hC₂' : 1 ≤ C₂ ∧ C₁ ≤ C₂ ∧ 16 * (K * 4 ^ k) ^ 4 ≤ C₂ := by
    have h1 : 0 ≤ 16 * (K * 4 ^ k) ^ 4 := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [hC₂, h1, hC₁₀]
  refine ⟨C₂, N₁ + 4 * k, hC₂'.1, ?_⟩
  intro P z hε hd hP₂ hz hεi hα hv hj
  have hP : 1 ≤ P := one_le_two.trans hP₂
  have hd₀ : 0 < z.1.speed := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hd
  have hdi : |z.1.speed⁻¹| ≤ P := by
    rw [abs_of_pos (inv_pos.mpr hd₀)]
    refine (inv_anti₀ (by norm_num) hd).trans (le_trans ?_ hP₂)
    norm_num
  have hW : pointWeight z ≤ 4 * P := by
    change 1 + ‖z‖ + |z.2.1⁻¹| + |z.1.speed⁻¹| ≤ 4 * P
    linarith only [hP, hz, hεi, hdi]
  have hW₁ := one_le_pointWeight z
  have hW₀ : 0 ≤ pointWeight z := zero_le_one.trans hW₁
  have hmem : z ∈ coefficientSet K k := by
    refine ⟨⟨hε, hd₀.ne'⟩, hv, hj, ?_⟩
    refine hα.trans (inv_anti₀ ?_ ?_)
    · have := pow_pos (zero_lt_one.trans_le hW₁) k
      positivity
    · calc 16 * (K * pointWeight z ^ k) ^ 4 ≤ 16 * (K * (4 * P) ^ k) ^ 4 := by gcongr
        _ = 16 * (K * 4 ^ k) ^ 4 * P ^ (4 * k) := by rw [mul_pow 4 P, mul_comm 4 k, pow_mul]; ring
        _ ≤ C₂ * P ^ (N₁ + 4 * k) := mul_le_mul hC₂'.2.2
          (pow_le_pow_right₀ hP (Nat.le_add_left _ _)) (by positivity)
          (zero_le_one.trans hC₂'.1)
  refine ⟨mem_pointDomain_of_mem (h.subset hmem), hF.contDiffOn.contDiffAt (h.isOpen.mem_nhds (h.subset hmem)), fun n hn => ?_⟩
  suffices hmain : ‖iteratedFDeriv ℝ n (outerSlowJointCoefficients Ω) z‖ ≤
      C₂ * P ^ (N₁ + 4 * k) from ⟨hmain, (norm_iteratedFDeriv_freeze_le h.isOpen hF.contDiffOn
        (p := z.1) (c := z.2) (h.subset hmem) n).trans hmain⟩
  refine (hb n z hmem).trans ?_
  have hnm := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  have h1 : C n * 4 ^ N n ≤ C₁ :=
    Finset.single_le_sum (f := fun i => C i * 4 ^ N i) (fun i _ => hterm i) hnm
  have h2 : N n ≤ N₁ := Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le _) hnm
  calc C n * pointWeight z ^ N n ≤ C n * (4 * P) ^ N n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW₀ hW _) (zero_le_one.trans (hC n))
    _ = C n * 4 ^ N n * P ^ N n := by rw [mul_pow, mul_assoc]
    _ ≤ C₂ * P ^ (N₁ + 4 * k) := mul_le_mul (h1.trans hC₂'.2.1)
        (pow_le_pow_right₀ hP (h2.trans (Nat.le_add_right _ _))) (by positivity)
        (zero_le_one.trans hC₂'.1)

end NLW
