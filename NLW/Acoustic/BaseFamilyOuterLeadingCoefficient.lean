module

public import NLW.Acoustic.BaseFamilyOuterPrefixReference
public import NLW.Acoustic.BaseFamilyOuterLeadingSegment
public import NLW.Acoustic.BaseFamilyOuterLeadingMatrix
import all NLW.Acoustic.BaseFamilyOuterLeadingFrame
import all NLW.Acoustic.BaseFamilyOuterLeadingSegment
import all NLW.Acoustic.BaseFamilyOuterLeadingMatrix
import all NLW.Acoustic.FiniteClock
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives of the outgoing coefficients at a leading reference

Section 6.2, (6.9): all derivatives of the mass, the fluxes, the reaction and the forcing of the
finite outgoing system, in the background and in the unknowns, are bounded by a power of a common
bound for the point, the parameters, `ε⁻¹` and the reciprocal height speed, on the quantitative
boxes stated below. The constants depend on the clock direction `Ω` and on the derivative order, and
not on the point or the other parameters.
-/

public section

noncomputable section

open Set
open scoped ContDiff BigOperators Matrix Topology

namespace NLW

local notation "Z" => FiniteAcousticPoint × (ℝ × ℝ × ℝ × ℝ × ℝ)
local notation "PJ" => polynomial_jets

private theorem PointFrame.generatorCoefficients {U S : Set Z} {B : Z → ℝ}
    (h : PointFrame U S B) (Ω : ℝ × ℝ)
    (hF : PJ U S B (fun z => finiteAcousticPointCoefficients .outgoing z.2.1 z.2.2.1 z.2.2.2.1
      z.2.2.2.2.1 z.2.2.2.2.2 z.1)) :
    PJ U S B (fun z => outgoingGeneratorCoefficients z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1
      z.2.2.2.2.2 Ω z.1) := by
  have hflux (k : Fin 4) := h.app (h.fst (h.snd hF)) k
  refine h.prod (h.fst hF) (h.prod (h.pi fun j => ?_) (h.snd (h.snd hF)))
  rcases j with j | j
  · fin_cases j
    · exact (hflux 0).clm_comp (Ω.1 • ContinuousLinearMap.id ℝ (Fin 6 → Fin 6 → ℝ))
        h.isOpen h.subset h.one_le
    · exact (hflux 0).clm_comp (Ω.2 • ContinuousLinearMap.id ℝ (Fin 6 → Fin 6 → ℝ))
        h.isOpen h.subset h.one_le
  · exact hflux j.succ

/-- Section 6.2, (6.9): through every order, the derivatives of the coefficients of the outgoing
comparison system at a point are bounded by a power of a common bound `P` for the point, the
parameters, `ε⁻¹` and the reciprocal of the height speed. The velocities of the comparison jet and
of the actual jet are at least `1 / 2`, and `α` is small against a power of `P`. The constants `C`,
`N` are chosen after `Ω` and the order `m` (the generator flux is linear in `Ω`); they do not depend
on the point, on `ε`, `α`, `ℓ`, `δ`, `γ` or on `P`. -/
theorem exists_norm_iteratedFDeriv_outgoingGeneratorCoefficients_le (Ω : ℝ × ℝ) (m : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ {ε α ℓ δ γ P : ℝ} {p : FiniteAcousticPoint}, ε ≠ 0 →
      p.speed ≠ 0 → 1 ≤ P → ‖p‖ ≤ P → |ε| ≤ P → |ε⁻¹| ≤ P → |p.speed⁻¹| ≤ P → |ℓ| ≤ P →
      |δ| ≤ P → |γ| ≤ P → |α| ≤ (C * P ^ N)⁻¹ → 1 / 2 ≤ p.prevFirst.1 →
      1 / 2 ≤ (finiteAcousticPointJet .outgoing ε γ p).1 → ∀ n ≤ m,
      ‖iteratedFDeriv ℝ n (outgoingGeneratorCoefficients ε α ℓ δ γ Ω) p‖ ≤ C * P ^ N := by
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
  intro ε α ℓ δ γ P p hε hd hP hp hεP hεi hdi hℓ hδ hγ hα hv hj n hn
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hpow : 1 ≤ C₂ * P ^ (N₁ + 4 * k) :=
    one_le_mul_of_one_le_of_one_le hC₂'.1 (one_le_pow₀ hP)
  have hαP : |α| ≤ P := hα.trans ((inv_le_one₀ (zero_lt_one.trans_le hpow)).mpr hpow |>.trans hP)
  let z : Z := (p, ε, α, ℓ, δ, γ)
  have hz : ‖z‖ ≤ P := norm_prod_le_iff.mpr ⟨hp, norm_prod_le_iff.mpr ⟨hεP, norm_prod_le_iff.mpr
    ⟨hαP, norm_prod_le_iff.mpr ⟨hℓ, norm_prod_le_iff.mpr ⟨hδ, hγ⟩⟩⟩⟩⟩
  have hW : pointWeight z ≤ 4 * P := by
    change 1 + ‖z‖ + |ε⁻¹| + |p.speed⁻¹| ≤ 4 * P
    linarith only [hP, hz, hεi, hdi]
  have hW₁ := one_le_pointWeight z
  have hW₀ : 0 ≤ pointWeight z := zero_le_one.trans hW₁
  have hmem : z ∈ coefficientSet K k := by
    refine ⟨⟨hε, hd⟩, hv, hj, ?_⟩
    change |α| ≤ _
    refine hα.trans (inv_anti₀ ?_ ?_)
    · have := pow_pos (zero_lt_one.trans_le hW₁) k
      positivity
    · calc 16 * (K * pointWeight z ^ k) ^ 4 ≤ 16 * (K * (4 * P) ^ k) ^ 4 := by gcongr
        _ = 16 * (K * 4 ^ k) ^ 4 * P ^ (4 * k) := by rw [mul_pow 4 P, mul_comm 4 k, pow_mul]; ring
        _ ≤ C₂ * P ^ (N₁ + 4 * k) := mul_le_mul hC₂'.2.2
          (pow_le_pow_right₀ hP (Nat.le_add_left _ _)) (by positivity)
          (zero_le_one.trans hC₂'.1)
  refine (norm_iteratedFDeriv_freeze_le h.isOpen hF.contDiffOn (p := p) (c := (ε, α, ℓ, δ, γ))
    (h.subset hmem) n).trans ((hb n z hmem).trans ?_)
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
