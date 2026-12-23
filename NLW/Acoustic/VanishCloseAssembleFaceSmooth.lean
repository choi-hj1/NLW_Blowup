module

public import NLW.Acoustic.VanishCloseAssembleFacePotential

import NLW.Acoustic.VanishCloseFixedRowsOperators
import NLW.Acoustic.VanishCloseFixedRowsPairing
import NLW.Acoustic.VanishCloseFixedRowsUniform
import NLW.Acoustic.VanishCloseSlotCovProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A test and a coefficient close to a fixed smooth one

Appendix B.4, (B.19), and Lemmas 8.9 and 8.10. The coefficients of the members of a sequence
converge with finitely many derivatives only. In the products with a test they are replaced by a
fixed smooth coefficient `P` of the phase and the position; the error is measured by the Fourier
coefficients of the difference.

* `assembleProduct`: the product of a test and a coefficient of the phase and the position.
* `exists_assemble_smooth`: the commutator and the product, with their principal symbols.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "PS" => ℝ × WeylPhaseAmbient × Space

/-- For bounded inputs the shift integral of an amplitude converges at every point, with a uniform bound. -/
theorem assemble_op_integrable {q : Space → Space → ℂ} {C : ℝ} (hq : FixedRowsAmp C q) {ψ : Space → ℂ}
    (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) (x : Space) :
    Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) * ψ (x - z)) ∧
      ‖weylFourierOp volume q ψ x‖ ≤ C * (∫ z : Space, (J z ^ (8 : ℕ))⁻¹) * B := by
  have hm : Measurable fun z : Space ↦ q z (x - (1 / 2 : ℝ) • z) * ψ (x - z) := by
    have h : Measurable fun z : Space ↦ (z, x - (1 / 2 : ℝ) • z) := by fun_prop
    exact (hq.measurable.comp h).mul (hψ.comp (measurable_const.sub measurable_id))
  have hle (z : Space) : ‖q z (x - (1 / 2 : ℝ) • z) * ψ (x - z)‖ ≤ C * (J z ^ (8 : ℕ))⁻¹ * B := by
    rw [norm_mul]
    exact mul_le_mul (hq.norm_le _ _) (hB _) (norm_nonneg _)
      (mul_nonneg hq.nonneg (fixedRows_inv_nonneg z 8))
  have hi : Integrable fun z : Space ↦ C * (J z ^ (8 : ℕ))⁻¹ * B :=
    (integrable_fixedRows_decay.const_mul C).mul_const B
  refine ⟨hi.mono' hm.aestronglyMeasurable (.of_forall hle), ?_⟩
  refine (norm_integral_le_of_norm_le hi (.of_forall hle)).trans_eq ?_
  rw [integral_mul_const, integral_const_mul]

/-- For bounded inputs the action of an amplitude is additive at every point. -/
theorem assemble_op_add {q : Space → Space → ℂ} {C : ℝ} (hq : FixedRowsAmp C q) {ψ φ : Space → ℂ}
    (hψ : Measurable ψ) (hφ : Measurable φ) {B B' : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) (hB' : ∀ x, ‖φ x‖ ≤ B')
    (x : Space) : weylFourierOp volume q (fun x ↦ ψ x + φ x) x =
      weylFourierOp volume q ψ x + weylFourierOp volume q φ x := by
  unfold weylFourierOp
  rw [← integral_add (assemble_op_integrable hq hψ hB x).1 (assemble_op_integrable hq hφ hB' x).1]
  exact integral_congr_ae (.of_forall fun z ↦ mul_add _ _ _)

/-- The product of a test and a coefficient of the phase and the position. -/
@[expose] def assembleProduct (G : PS × Space → ℝ) (P : WeylPhaseAmbient × Space → ℝ) (x : PS × Space) : ℝ :=
  P (x.1.2.1, x.2) * G x

variable {G : PS × Space → ℝ} {P : WeylPhaseAmbient × Space → ℝ}

theorem AssembleTest.product (hG : AssembleTest G) (hP : ContDiff ℝ ∞ P) :
    AssembleTest (assembleProduct G P) := by
  have h : ContDiff ℝ ∞ fun x : PS × Space ↦ P (x.1.2.1, x.2) :=
    hP.comp (contDiff_fst.snd.fst.prodMk contDiff_snd)
  exact hG.mul fun x _ ↦ h.contDiffAt

/-- The derivative of a coefficient in the position. -/
@[expose] def assembleGrad (P : WeylPhaseAmbient × Space → ℝ) (k : Fin 3) (x : WeylPhaseAmbient × Space) :
    ℝ := fderiv ℝ P x (0, EuclideanSpace.single k 1)

theorem AssembleSmooth.grad (hP : AssembleSmooth P) (k : Fin 3) : AssembleSmooth (assembleGrad P k) :=
  hP.deriv contDiff_const

private theorem assemble_slice_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × Space → ℝ} (hF : AssembleSmooth F) (e : E) :
    ContDiff ℝ ∞ (fun y ↦ ((F (e, y) : ℝ) : ℂ)) ∧ HasCompactSupport fun y ↦ ((F (e, y) : ℝ) : ℂ) := by
  obtain ⟨r, hr⟩ := hF.exists_radius
  refine ⟨Complex.ofRealCLM.contDiff.comp (hF.smooth.comp (contDiff_const.prodMk contDiff_id)),
    hasCompactSupport_fixedRows (r := r) fun y hy ↦ ?_⟩
  rw [hr e y hy, Complex.ofReal_zero]

/-- The quantized product of a test and a fixed coefficient. -/
theorem weylPairIntegral_assembleProduct (hG : AssembleTest G) (hP : AssembleSmooth P) (H : ℝ)
    (θ : WeylPhaseAmbient) {ψ : Space → ℂ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) (x : Space) :
    weylPairIntegral volume volume (fun s ξ ↦ assembleAmp G H θ s.1 ξ * assembleFourier P θ s.2) ψ x =
      weylFourierOp volume (assembleAmp (assembleProduct G P) H θ) ψ x := by
  obtain ⟨C, hC, hq⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  obtain ⟨D, hD, hp⟩ := exists_assembleFourier_le hP
  have hw := integrable_fixedRows_decay
  have hpc : Measurable fun z ↦ assembleFourier P θ z :=
    ((continuous_assembleFourier hP).comp (continuous_const.prodMk continuous_id)).measurable
  have h := weylPairIntegral_fourier_eq_weylFourierOp_mul
    (a := fun ξ y ↦ ((G ((H, θ, H • ξ), y) : ℝ) : ℂ)) (b := fun _ y ↦ ((P (θ, y) : ℝ) : ℂ))
    (fun ξ ↦ (assemble_slice_test hG.toAssembleSmooth _).1) (fun ξ ↦ (assemble_slice_test hG.toAssembleSmooth _).2)
    (fun _ ↦ (assemble_slice_test hP θ).1) (fun _ ↦ (assemble_slice_test hP θ).2) (hq H θ).measurable
    (hpc.comp measurable_fst) (hw.const_mul C) (hw.const_mul D) (fun z ξ ↦ (hq H θ).norm_le z ξ)
    (fun z _ ↦ hp θ z) hψ hB x
  refine h.trans ?_
  unfold weylFourierOp assembleAmp assembleFourier assembleProduct
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  refine congrArg (· * ψ (x - z)) (congrArg (fun f : Space → ℂ ↦ 𝓕 f z) (funext fun y ↦ ?_))
  rw [Complex.ofReal_mul, mul_comm]

/-- The amplitude of a fixed coefficient. -/
theorem exists_assembleFourier_amp (hP : AssembleSmooth P) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ θ, FixedRowsAmp D fun z _ ↦ assembleFourier P θ z := by
  obtain ⟨D, hD, hp⟩ := exists_assembleFourier_le hP
  refine ⟨D, hD, fun θ ↦ ⟨?_, fun z _ ↦ hp θ z⟩⟩
  exact (((continuous_assembleFourier hP).comp (continuous_const.prodMk continuous_id)).measurable).comp
    measurable_fst

/-- (B.19): for a coefficient `p` whose Fourier coefficients differ from those of the fixed smooth
coefficient `P` by an amplitude of size `x₀`, and for inputs `ψ` with `|ψ| ≤ ω |f|`:

* the commutator of the test with `p` is `H / (2 π i)` times the quantization of `∑ₖ ∂_{ζₖ} G ∂ₖ P`, up to an error of
  size `(x₀ + H) H`;
* the product is the quantization of `P G`, up to an error of size `x₀ + H`.

The constant of `x₀` depends on the test only. -/
theorem exists_assemble_smooth (hG : AssembleTest G) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {P : WeylPhaseAmbient × Space → ℝ}, AssembleSmooth P →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 → ∀ θ {p : Space → ℂ} {x₀ : ℝ},
      FixedRowsAmp x₀ (fun z _ ↦ p z - assembleFourier P θ z) → Measurable p →
      ∀ {ψ f : Space → ℂ}, Measurable ψ → Measurable f → ∀ {B : ℝ},
      (∀ x, ‖ψ x‖ ≤ B) → (∀ x, ‖f x‖ ≤ B) → (∀ x, ‖ψ x‖ ≤ assembleWeight H x * ‖f x‖) → ∀ {e : ℝ},
      FixedRowsLe f e →
      let q := assembleAmp G H θ
      let QP := fun x ↦ weylFourierOp volume q (weylFourierOp volume (fun z _ ↦ p z) ψ) x
      let PQ := fun x ↦ weylFourierOp volume (fun z _ ↦ p z) (weylFourierOp volume q ψ) x
      FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * (QP x - PQ x - (H / (2 * Real.pi * Complex.I) : ℂ) *
        ∑ k, weylFourierOp volume (assembleAmp (assembleProduct (assembleCov G k) (assembleGrad P k)) H θ) ψ x))
          ((C₀ * x₀ + C * H) * H * e) ∧
      FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * (PQ x -
        weylFourierOp volume (assembleAmp (assembleProduct G P) H θ) ψ x)) ((C₀ * x₀ + C * H) * e) := by
  obtain ⟨C, hC, h⟩ := exists_assemble_commutator hG
  refine ⟨C, hC, fun {P} hP ↦ ?_⟩
  obtain ⟨D, hD, hDp⟩ := exists_assembleFourier_amp hP
  refine ⟨C * D, by positivity, fun {H} hH hH₁ θ p x₀ hp hpm ψ f hψ hf B hB hB' hψf e he ↦ ?_⟩
  intro q QP PQ
  have hx₀ := hp.nonneg
  have he₀ := he.nonneg
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let P' (z : Space) : ℂ := assembleFourier P θ z
  have hqa := (exists_assembleAmp_le hG.toAssembleSmooth).choose_spec.2 H θ
  -- the operators are linear in the coefficient
  have hsplit (φ : Space → ℂ) (hφ : Measurable φ) {B₁ : ℝ} (hφB : ∀ x, ‖φ x‖ ≤ B₁) (x : Space) :
      weylFourierOp volume (fun z _ ↦ p z) φ x =
        weylFourierOp volume (fun z _ ↦ p z - P' z) φ x + weylFourierOp volume (fun z _ ↦ P' z) φ x := by
    unfold weylFourierOp
    rw [← integral_add (assemble_op_integrable hp hφ hφB x).1 (assemble_op_integrable (hDp θ) hφ hφB x).1]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)
  obtain ⟨h₁, -, -, h₄⟩ := h hH hH₁ θ hp hψ hf hB hB' hψf he
  obtain ⟨-, k₂, k₃, -⟩ := h hH hH₁ θ (hDp θ) hψ hf hB hB' hψf he
  have hqψ : Measurable (weylFourierOp volume q ψ) := measurable_fixedRows_op hqa.measurable hψ
  have hB₂ (x : Space) := (assemble_op_integrable hqa hψ hB x).2
  have hPQ (x : Space) : PQ x = weylFourierOp volume (fun z _ ↦ p z - P' z) (weylFourierOp volume q ψ) x +
      weylFourierOp volume (fun z _ ↦ P' z) (weylFourierOp volume q ψ) x := hsplit _ hqψ hB₂ x
  have hQP (x : Space) : QP x = weylFourierOp volume q (weylFourierOp volume (fun z _ ↦ p z - P' z) ψ) x +
      weylFourierOp volume q (weylFourierOp volume (fun z _ ↦ P' z) ψ) x := by
    have hB₃ (x : Space) := (assemble_op_integrable hp hψ hB x).2
    have hB₄ (x : Space) := (assemble_op_integrable (hDp θ) hψ hB x).2
    have e : weylFourierOp volume (fun z _ ↦ p z) ψ = fun x ↦
        weylFourierOp volume (fun z _ ↦ p z - P' z) ψ x + weylFourierOp volume (fun z _ ↦ P' z) ψ x :=
      funext (hsplit ψ hψ hB)
    simp only [QP]
    rw [e]
    exact assemble_op_add hqa (measurable_fixedRows_op hp.measurable hψ)
      (measurable_fixedRows_op (hDp θ).measurable hψ) hB₃ hB₄ x
  -- the principal part
  have hlin (x : Space) : weylPairIntegral volume volume (assembleLinear G H θ P') ψ x =
      (H / (2 * Real.pi * Complex.I) : ℂ) * ∑ k, weylFourierOp volume
        (assembleAmp (assembleProduct (assembleCov G k) (assembleGrad P k)) H θ) ψ x := by
    simp only [← weylPairIntegral_assembleProduct (hG.cov _) (hP.grad _) H θ hψ hB x]
    have hi (k : Fin 3) : Integrable (fun s : Space × Space ↦
        assembleAmp (assembleCov G k) H θ s.1 (x - (1 / 2 : ℝ) • (s.1 + s.2)) *
          assembleFourier (assembleGrad P k) θ s.2 * ψ (x - (s.1 + s.2)))
            ((volume : Measure Space).prod volume) := by
      obtain ⟨_, -, hc⟩ := exists_assembleAmp_le (hG.cov k).toAssembleSmooth
      obtain ⟨_, -, hd⟩ := exists_assembleFourier_amp (hP.grad k)
      have hm := assemblePairAmp_mul (hc H θ) (hd θ) 0
      simp only [zero_smul, add_zero] at hm
      exact hm.integrable hψ hB x
    unfold weylPairIntegral
    rw [← integral_finsetSum _ fun k _ ↦ hi k, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [assembleLinear, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hg : assembleFourier (assembleGrad P k) θ s.2 =
        2 * Real.pi * Complex.I * (s.2 k : ℝ) * assembleFourier P θ s.2 := by
      have hs := assembleFourier_position hP (EuclideanSpace.single k 1) θ s.2
      rw [EuclideanSpace.inner_single_left, map_one, one_mul] at hs
      exact hs
    rw [hg, Complex.ofReal_mul]
    simp only [P']
    field_simp
  constructor
  · refine ((h₁.add k₂).mono (le_of_eq (by ring))).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hQP, hPQ, ← hlin]
    ring
  · refine ((h₄.add k₃).mono (le_of_eq (by ring))).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hPQ, ← weylPairIntegral_assembleProduct hG hP H θ hψ hB x]
    ring

end NLW
