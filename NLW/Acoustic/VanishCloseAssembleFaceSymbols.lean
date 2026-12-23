module

public import NLW.Acoustic.VanishCloseAssembleFaceSmooth

import NLW.Acoustic.VanishCloseFixedRowsPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covector factors and the Hamiltonian symbols

Appendix B.4, (B.19), and (8.13). A factor `H ξᵢ` next to the operator of a test is a factor `ζᵢ` in
the symbol, up to a multiple of `H` times the operator of a position derivative; these identities
are exact. The symbols `H_{B·ζ} G` and `H_{|ζ|²/2} G` of a drift and of a metric are again tests.
Here `H_F G` is the bracket `{F, G}`.

* `assembleOp`: the operator of a test, linear in the test.
* `assembleOp_covector`, `covector_assembleOp`: the covector factors.
* `assembleDriftSymbol`, `assembleMetricSymbol`: the Hamiltonian derivatives.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "PS" => ℝ × WeylPhaseAmbient × Space

/-- The operator of a test at the scale `H` and the phase `θ`. -/
@[expose] def assembleOp (G : PS × Space → ℝ) (H : ℝ) (θ : WeylPhaseAmbient) (ψ : Space → ℂ) : Space → ℂ :=
  weylFourierOp volume (assembleAmp G H θ) ψ

/-- A factor `ζᵢ`. -/
@[expose] def assembleZeta (i : Fin 3) (G : PS × Space → ℝ) (x : PS × Space) : ℝ := x.1.2.2 i * G x

variable {G : PS × Space → ℝ} {H : ℝ} {θ : WeylPhaseAmbient} {ψ : Space → ℂ} {B : ℝ}

theorem contDiff_assemble_zeta (i : Fin 3) : ContDiff ℝ ∞ fun x : PS × Space ↦ x.1.2.2 i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst.snd.snd

theorem AssembleTest.zeta (hG : AssembleTest G) (i : Fin 3) : AssembleTest (assembleZeta i G) :=
  hG.mul fun _ _ ↦ (contDiff_assemble_zeta i).contDiffAt

theorem measurable_assembleOp (hG : AssembleTest G) (H : ℝ) (θ : WeylPhaseAmbient) (hψ : Measurable ψ) :
    Measurable (assembleOp G H θ ψ) := by
  obtain ⟨_, -, h⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  exact measurable_fixedRows_op (h H θ).measurable hψ

/-- The operator of a finite linear combination of tests. -/
theorem assembleOp_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {G : ι → PS × Space → ℝ}
    (hG : ∀ i, AssembleTest (G i)) (hψ : Measurable ψ) (hB : ∀ x, ‖ψ x‖ ≤ B) (x : Space) :
    assembleOp (fun x ↦ ∑ i ∈ s, c i * G i x) H θ ψ x = ∑ i ∈ s, (c i : ℂ) * assembleOp (G i) H θ ψ x := by
  choose C _ h using fun i ↦ exists_assembleAmp_le (hG i).toAssembleSmooth
  unfold assembleOp weylFourierOp
  rw [← Finset.sum_congr rfl fun i _ ↦ integral_const_mul (c i : ℂ) _, ← integral_finsetSum _ fun i _ ↦
    ((assemble_op_integrable (h i H θ) hψ hB x).1.const_mul _)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have e := assembleFourier_sum s c (fun i ↦ (hG i).toAssembleSmooth) (H, θ, H • (x - (1 / 2 : ℝ) • z)) z
  change assembleFourier (fun x ↦ ∑ i ∈ s, c i * G i x) (H, θ, H • (x - (1 / 2 : ℝ) • z)) z * ψ (x - z) = _
  rw [e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _

theorem assembleOp_add {G' : PS × Space → ℝ} (hG : AssembleTest G) (hG' : AssembleTest G')
    (hψ : Measurable ψ) (hB : ∀ x, ‖ψ x‖ ≤ B) (x : Space) :
    assembleOp (fun x ↦ G x + G' x) H θ ψ x = assembleOp G H θ ψ x + assembleOp G' H θ ψ x := by
  have h := assembleOp_sum (H := H) (θ := θ) Finset.univ (fun _ : Bool ↦ (1 : ℝ))
    (G := fun b ↦ if b then G else G') (fun b ↦ by cases b <;> simpa) hψ hB x
  simpa using h

theorem assembleOp_sub {G' : PS × Space → ℝ} (hG : AssembleTest G) (hG' : AssembleTest G')
    (hψ : Measurable ψ) (hB : ∀ x, ‖ψ x‖ ≤ B) (x : Space) :
    assembleOp (fun x ↦ G x - G' x) H θ ψ x = assembleOp G H θ ψ x - assembleOp G' H θ ψ x := by
  have h := assembleOp_sum (H := H) (θ := θ) Finset.univ (fun b : Bool ↦ if b then (1 : ℝ) else -1)
    (G := fun b ↦ if b then G else G') (fun b ↦ by cases b <;> simpa) hψ hB x
  simpa [sub_eq_add_neg] using h

theorem assembleOp_const_mul (hG : AssembleTest G) (c : ℝ) (hψ : Measurable ψ) (hB : ∀ x, ‖ψ x‖ ≤ B)
    (x : Space) : assembleOp (fun x ↦ c * G x) H θ ψ x = (c : ℂ) * assembleOp G H θ ψ x := by
  have h := assembleOp_sum (H := H) (θ := θ) Finset.univ (fun _ : Unit ↦ c) (fun _ ↦ hG) hψ hB x
  simpa using h

private theorem amp_pos (hG : AssembleTest G) (i : Fin 3) (z ξ : Space) :
    assembleAmp (assemblePos G i) H θ z ξ =
      2 * Real.pi * Complex.I * (z i : ℝ) * assembleAmp G H θ z ξ := by
  have h := assembleFourier_position hG.toAssembleSmooth (EuclideanSpace.single i 1) (H, θ, H • ξ) z
  rw [EuclideanSpace.inner_single_left, map_one, one_mul] at h
  exact h

private theorem amp_zeta (G : PS × Space → ℝ) (i : Fin 3) (z ξ : Space) :
    assembleAmp (assembleZeta i G) H θ z ξ = ((H * ξ i : ℝ) : ℂ) * assembleAmp G H θ z ξ := by
  unfold assembleAmp assembleFourier assembleZeta
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [PiLp.smul_apply, smul_eq_mul, Circle.smul_def, Complex.ofReal_mul]
  ring

private theorem two_pi_I_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- A covector factor on the input: `Op(F) (H ξᵢ ψ) = Op(ζᵢ F) ψ - (H / 4 π i) Op(∂_{yᵢ} F) ψ`. -/
theorem assembleOp_covector (hG : AssembleTest G) (i : Fin 3) (hψ : Measurable ψ) (hB : ∀ x, ‖ψ x‖ ≤ B)
    (x : Space) : assembleOp G H θ (fun ξ ↦ ((H * ξ i : ℝ) : ℂ) * ψ ξ) x =
      assembleOp (assembleZeta i G) H θ ψ x -
        (H / (2 * (2 * Real.pi * Complex.I)) : ℂ) * assembleOp (assemblePos G i) H θ ψ x := by
  obtain ⟨_, -, h₁⟩ := exists_assembleAmp_le (hG.zeta i).toAssembleSmooth
  obtain ⟨_, -, h₂⟩ := exists_assembleAmp_le (hG.pos i).toAssembleSmooth
  unfold assembleOp weylFourierOp
  rw [← integral_const_mul, ← integral_sub (assemble_op_integrable (h₁ H θ) hψ hB x).1
    ((assemble_op_integrable (h₂ H θ) hψ hB x).1.const_mul _)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [amp_pos hG, amp_zeta]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hπ := two_pi_I_ne
  push_cast
  field_simp
  ring

/-- A covector factor on the output: `H ξᵢ Op(F) ψ = Op(ζᵢ F) ψ + (H / 4 π i) Op(∂_{yᵢ} F) ψ`. -/
theorem covector_assembleOp (hG : AssembleTest G) (i : Fin 3) (hψ : Measurable ψ) (hB : ∀ x, ‖ψ x‖ ≤ B)
    (x : Space) : ((H * x i : ℝ) : ℂ) * assembleOp G H θ ψ x = assembleOp (assembleZeta i G) H θ ψ x +
        (H / (2 * (2 * Real.pi * Complex.I)) : ℂ) * assembleOp (assemblePos G i) H θ ψ x := by
  obtain ⟨_, -, h₁⟩ := exists_assembleAmp_le (hG.zeta i).toAssembleSmooth
  obtain ⟨_, -, h₂⟩ := exists_assembleAmp_le (hG.pos i).toAssembleSmooth
  unfold assembleOp weylFourierOp
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (assemble_op_integrable (h₁ H θ) hψ hB x).1
    ((assemble_op_integrable (h₂ H θ) hψ hB x).1.const_mul _)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [amp_pos hG, amp_zeta]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hπ := two_pi_I_ne
  push_cast
  field_simp
  ring

/-- The commutator with a coordinate: `ξᵢ Op(G) ψ = Op(G) (ξᵢ ψ) + (1 / 2 π i) Op(∂_{yᵢ} G) ψ`. -/
theorem coordinate_assembleOp (hG : AssembleTest G) (i : Fin 3) (hψ : Measurable ψ) (hB : ∀ x, ‖ψ x‖ ≤ B)
    {B' : ℝ} (hB' : ∀ x, ‖((x i : ℝ) : ℂ) * ψ x‖ ≤ B') (x : Space) :
    ((x i : ℝ) : ℂ) * assembleOp G H θ ψ x = assembleOp G H θ (fun ξ ↦ ((ξ i : ℝ) : ℂ) * ψ ξ) x +
        (1 / (2 * Real.pi * Complex.I) : ℂ) * assembleOp (assemblePos G i) H θ ψ x := by
  obtain ⟨_, -, h₁⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  obtain ⟨_, -, h₂⟩ := exists_assembleAmp_le (hG.pos i).toAssembleSmooth
  have hm : Measurable fun ξ : Space ↦ ((ξ i : ℝ) : ℂ) * ψ ξ :=
    (Complex.measurable_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).mul hψ
  unfold assembleOp weylFourierOp
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (assemble_op_integrable (h₁ H θ) hm hB' x).1
    ((assemble_op_integrable (h₂ H θ) hψ hB x).1.const_mul _)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [amp_pos hG]
  simp only [PiLp.sub_apply]
  have hπ := two_pi_I_ne
  push_cast
  field_simp
  ring

/-- The symbol `H_{B·ζ} G = ∑ᵢ Bᵢ ∂_{yᵢ} G - ∑ᵢₖ ζᵢ ∂ₖ Bᵢ ∂_{ζₖ} G` of a drift. -/
@[expose] def assembleDriftSymbol (P : Fin 3 → WeylPhaseAmbient × Space → ℝ) (G : PS × Space → ℝ)
    (x : PS × Space) : ℝ :=
  ∑ i, assembleProduct (assemblePos G i) (P i) x -
    ∑ i, ∑ k, assembleZeta i (assembleProduct (assembleCov G k) (assembleGrad (P i) k)) x

/-- The symbol `H_{|ζ|²/2} G = ∑ᵢⱼ gᵢⱼ ζⱼ ∂_{yᵢ} G - ∑ᵢⱼₖ ∂ₖ gᵢⱼ ζᵢ ζⱼ ∂_{ζₖ} G / 2` of the metric `g = 1 + P`. -/
@[expose] def assembleMetricSymbol (P : Fin 3 → Fin 3 → WeylPhaseAmbient × Space → ℝ) (G : PS × Space → ℝ)
    (x : PS × Space) : ℝ :=
  ∑ i, assembleZeta i (assemblePos G i) x +
      ∑ i, ∑ j, assembleZeta j (assembleProduct (assemblePos G i) (P i j)) x -
    1 / 2 * ∑ i, ∑ j, ∑ k, assembleZeta j (assembleZeta i
      (assembleProduct (assembleCov G k) (assembleGrad (P i j) k))) x

theorem AssembleTest.driftSymbol (hG : AssembleTest G) {P : Fin 3 → WeylPhaseAmbient × Space → ℝ}
    (hP : ∀ i, AssembleSmooth (P i)) : AssembleTest (assembleDriftSymbol P G) :=
  (AssembleTest.sum _ fun i ↦ (hG.pos i).product (hP i).smooth).sub (AssembleTest.sum _ fun i ↦
    AssembleTest.sum _ fun k ↦ ((hG.cov k).product ((hP i).grad k).smooth).zeta i)

theorem AssembleTest.metricSymbol (hG : AssembleTest G) {P : Fin 3 → Fin 3 → WeylPhaseAmbient × Space → ℝ}
    (hP : ∀ i j, AssembleSmooth (P i j)) : AssembleTest (assembleMetricSymbol P G) :=
  ((AssembleTest.sum _ fun i ↦ (hG.pos i).zeta i).add (AssembleTest.sum _ fun i ↦ AssembleTest.sum _ fun j ↦
    ((hG.pos i).product (hP i j).smooth).zeta j)).sub ((AssembleTest.sum _ fun i ↦ AssembleTest.sum _ fun j ↦
      AssembleTest.sum _ fun k ↦ (((hG.cov k).product ((hP i j).grad k).smooth).zeta i).zeta j).const_mul _)

end NLW
