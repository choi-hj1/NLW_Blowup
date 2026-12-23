module

public import NLW.Acoustic.VanishCloseAssembleFaceFourier
public import NLW.Acoustic.VanishCloseFixedRowsCommutator

import NLW.Acoustic.VanishCloseFixedRowsUniform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Amplitudes of tests of the phase, the position and the scaled covector

Appendix B.4, (B.19), and Lemmas 8.9 and 8.10. A test is a smooth function of the scale `H`, the
phase, the scaled covector `ζ = H ξ` and the position, with compact support away from `ζ = 0`. Its
amplitude at the scale `H` decays rapidly in the shift, and each derivative in `ξ` gains a factor
`H`.

* `AssembleTest`: the tests, closed under derivatives and smooth factors.
* `assembleAmp`: the amplitude, with `exists_assembleAmp_le` and `exists_assembleAmp_support`.
* `exists_assembleAmp_taylor`: the first two terms of the expansion in the frequency.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "PS" => ℝ × WeylPhaseAmbient × Space

section Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Fourier coefficients of a finite linear combination. -/
theorem assembleFourier_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {G : ι → E × Space → ℝ}
    (hG : ∀ i, AssembleSmooth (G i)) (e : E) (z : Space) :
    assembleFourier (fun x ↦ ∑ i ∈ s, c i * G i x) e z = ∑ i ∈ s, (c i : ℂ) * assembleFourier (G i) e z := by
  have hi (i : ι) : Integrable fun y : Space ↦ ((G i (e, y) : ℝ) : ℂ) := by
    obtain ⟨r, hr⟩ := (hG i).exists_radius
    exact (Complex.continuous_ofReal.comp ((hG i).smooth.continuous.comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (hasCompactSupport_fixedRows (r := r) fun y hy ↦ by
          change ((G i (e, y) : ℝ) : ℂ) = 0
          rw [hr e y hy, Complex.ofReal_zero])
  have hc (i : ι) : Integrable fun y : Space ↦ Real.fourierChar (-⟪y, z⟫) • ((G i (e, y) : ℝ) : ℂ) :=
    (Real.fourierIntegral_convergent_iff z).2 (hi i)
  unfold assembleFourier
  simp only [Real.fourier_eq]
  rw [← Finset.sum_congr rfl fun i _ ↦ integral_const_mul (c i : ℂ) _,
    ← integral_finsetSum _ fun i _ ↦ (hc i).const_mul _]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.smul_sum, Circle.smul_def, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end Linear

/-- The tests: smooth, with compact support away from `ζ = 0`. -/
structure AssembleTest (G : PS × Space → ℝ) : Prop extends AssembleSmooth G where
  away : ∀ x ∈ tsupport G, x.1.2.2 ≠ 0

namespace AssembleTest

variable {G G' : PS × Space → ℝ}

theorem of_tsupport (hG : AssembleTest G) (hG' : AssembleSmooth G') (h : tsupport G' ⊆ tsupport G) :
    AssembleTest G' := ⟨hG', fun x hx ↦ hG.away x (h hx)⟩

theorem deriv (hG : AssembleTest G) {X : PS × Space → PS × Space} (hX : ContDiff ℝ ∞ X) :
    AssembleTest fun x ↦ fderiv ℝ G x (X x) := by
  have h : support (fun x ↦ fderiv ℝ G x (X x)) ⊆ support (fderiv ℝ G) := fun x hx h ↦ hx (by
    dsimp only
    rw [h, zero_apply])
  exact hG.of_tsupport (hG.toAssembleSmooth.deriv hX) ((closure_mono h).trans (tsupport_fderiv_subset ℝ))

theorem add (hG : AssembleTest G) (hG' : AssembleTest G') : AssembleTest fun x ↦ G x + G' x :=
  ⟨hG.toAssembleSmooth.add hG'.toAssembleSmooth, fun x hx ↦
    (tsupport_add G G' hx).elim (hG.away x) (hG'.away x)⟩

theorem mul (hG : AssembleTest G) {F : PS × Space → ℝ} (hF : ∀ x ∈ tsupport G, ContDiffAt ℝ ∞ F x) :
    AssembleTest fun x ↦ F x * G x :=
  hG.of_tsupport (hG.toAssembleSmooth.mul hF) (tsupport_mul_subset_right (f := F))

theorem const_mul (hG : AssembleTest G) (c : ℝ) : AssembleTest fun x ↦ c * G x :=
  hG.mul fun _ _ ↦ contDiffAt_const

theorem sub (hG : AssembleTest G) (hG' : AssembleTest G') : AssembleTest fun x ↦ G x - G' x := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hG.add (hG'.const_mul (-1))

theorem sum {ι : Type*} (s : Finset ι) {G : ι → PS × Space → ℝ} (hG : ∀ i, AssembleTest (G i)) :
    AssembleTest fun x ↦ ∑ i ∈ s, G i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.sum ∅ fun i ↦ (hG i).toAssembleSmooth, fun x hx ↦ ?_⟩
    simp only [Finset.sum_empty] at hx
    exact absurd hx (by simp [tsupport, Function.support])
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hG i).add ih

end AssembleTest

/-- The amplitude of a test at the scale `H` and the phase `θ`. -/
@[expose] def assembleAmp (G : PS × Space → ℝ) (H : ℝ) (θ : WeylPhaseAmbient) (z ξ : Space) : ℂ :=
  assembleFourier G (H, θ, H • ξ) z

/-- The derivative of a test in the scaled covector. -/
@[expose] def assembleCov (G : PS × Space → ℝ) (k : Fin 3) (x : PS × Space) : ℝ :=
  fderiv ℝ G x ((0, 0, EuclideanSpace.single k 1), 0)

/-- The derivative of a test in the position. -/
@[expose] def assemblePos (G : PS × Space → ℝ) (k : Fin 3) (x : PS × Space) : ℝ :=
  fderiv ℝ G x (0, EuclideanSpace.single k 1)

variable {G : PS × Space → ℝ}

theorem AssembleTest.cov (hG : AssembleTest G) (k : Fin 3) : AssembleTest (assembleCov G k) :=
  hG.deriv contDiff_const

theorem AssembleTest.pos (hG : AssembleTest G) (k : Fin 3) : AssembleTest (assemblePos G k) :=
  hG.deriv contDiff_const

/-- The amplitudes are jointly continuous. -/
theorem continuous_assembleAmp (hG : AssembleSmooth G) (H : ℝ) (θ : WeylPhaseAmbient) :
    Continuous fun p : Space × Space ↦ assembleAmp G H θ p.1 p.2 := by
  have h₁ : Continuous fun p : Space × Space ↦ (((H, θ, H • p.2), p.1) : PS × Space) :=
    (continuous_const.prodMk (continuous_const.prodMk (continuous_snd.const_smul H))).prodMk continuous_fst
  have h := (continuous_assembleFourier hG).comp h₁
  simp only [comp_def] at h
  exact h

/-- The amplitudes decay rapidly in the shift, uniformly in the scale, the phase and the frequency. -/
theorem exists_assembleAmp_le (hG : AssembleSmooth G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H θ, FixedRowsAmp C (assembleAmp G H θ) := by
  obtain ⟨C, hC, h⟩ := exists_assembleFourier_le hG
  refine ⟨C, hC, fun H θ ↦ ?_⟩
  have h₁ : Measurable (uncurry (assembleAmp G H θ)) := (continuous_assembleAmp hG H θ).measurable
  have h₂ (z ξ : Space) : ‖assembleAmp G H θ z ξ‖ ≤ C * (J z ^ (8 : ℕ))⁻¹ := h (H, θ, H • ξ) z
  exact ⟨h₁, h₂⟩

/-- The symbols are real. -/
theorem conj_assembleAmp (G : PS × Space → ℝ) (H : ℝ) (θ : WeylPhaseAmbient) (z ξ : Space) :
    conj (assembleAmp G H θ (-z) ξ) = assembleAmp G H θ z ξ := by
  unfold assembleAmp assembleFourier
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal, inner_neg_right, neg_neg]
  congr 1
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

/-- Where the amplitude does not vanish, the test does not vanish at some position. -/
theorem assembleAmp_ne_zero {H : ℝ} {θ : WeylPhaseAmbient} {z ξ : Space}
    (h : assembleAmp G H θ z ξ ≠ 0) : ∃ y, G ((H, θ, H • ξ), y) ≠ 0 := by
  by_contra! h₀
  refine h ?_
  unfold assembleAmp assembleFourier
  simp only [h₀, Complex.ofReal_zero]
  rw [Real.fourier_eq]
  simp

/-- The amplitude of a test lives at frequencies comparable to `1 / H`. -/
theorem exists_assembleAmp_support (hG : AssembleTest G) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ {H : ℝ}, 0 ≤ H → ∀ θ z ξ, assembleAmp G H θ z ξ ≠ 0 →
      c₁ ≤ H * ‖ξ‖ ∧ H * ‖ξ‖ ≤ c₂ := by
  have hK : IsCompact (tsupport G) := hG.compact
  have hn : Continuous fun x : PS × Space ↦ ‖x.1.2.2‖ :=
    (continuous_snd.comp (continuous_snd.comp continuous_fst)).norm
  have hc : IsCompact ((fun x : PS × Space ↦ ‖x.1.2.2‖) '' tsupport G) := hK.image hn
  obtain ⟨c₁, hc₁, hle⟩ := hK.exists_forall_le' (a := 0) hn.continuousOn
    fun x hx ↦ norm_pos_iff.mpr (hG.away x hx)
  obtain ⟨c₂, hc₂⟩ := hc.bddAbove
  refine ⟨c₁, hc₁, max c₂ 1, lt_max_of_lt_right one_pos, fun {H} hH θ z ξ h ↦ ?_⟩
  obtain ⟨y, hy⟩ := assembleAmp_ne_zero h
  have hx : (((H, θ, H • ξ), y) : PS × Space) ∈ tsupport G := subset_tsupport G hy
  have hn : ‖H • ξ‖ = H * ‖ξ‖ := by rw [norm_smul, Real.norm_of_nonneg hH]
  have h₁ := hle _ hx
  have h₂ := hc₂ (mem_image_of_mem _ hx)
  simp only [hn] at h₁ h₂
  exact ⟨h₁, h₂.trans (le_max_left _ _)⟩

private theorem hasDerivAt_segment (hG : AssembleSmooth G) (H : ℝ) (θ : WeylPhaseAmbient)
    (z ξ v : Space) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ assembleAmp G H θ z (ξ + s • v))
      (∑ k, ((H * v k : ℝ) : ℂ) * assembleAmp (assembleCov G k) H θ z (ξ + t • v)) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ ((H, θ, H • (ξ + s • v)) : PS)) (0, 0, H • v) t := by
    refine (hasDerivAt_const t H).prodMk ((hasDerivAt_const t θ).prodMk ?_)
    exact ((((hasDerivAt_id' t).smul_const v).const_add ξ).fun_const_smul H).congr_deriv (by rw [one_smul])
  have h := hasDerivAt_assembleFourier hG hγ z
  refine h.congr_deriv ?_
  have hv : H • v = ∑ k, (H * v k) • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hd (x : PS × Space) : fderiv ℝ G x ((0, 0, H • v), 0) = ∑ k, H * v k * assembleCov G k x := by
    have he : (((0, 0, H • v), 0) : PS × Space) =
        ∑ k, (H * v k) • (((0, 0, EuclideanSpace.single k (1 : ℝ)), 0) : PS × Space) := by
      rw [hv]
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    rw [he, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]; rfl
  simp only [hd]
  exact assembleFourier_sum _ _ (fun k ↦ hG.deriv contDiff_const) _ _

/-- The expansion of the amplitude in the frequency: the difference is of size `H`, and after removal of
the linear term it is of size `H²`. -/
theorem exists_assembleAmp_taylor (hG : AssembleTest G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ}, 0 ≤ H → ∀ θ z ξ v,
      ‖assembleAmp G H θ z (ξ + v) - assembleAmp G H θ z ξ‖ ≤ C * (H * ‖v‖) * (J z ^ (8 : ℕ))⁻¹ ∧
      ‖assembleAmp G H θ z (ξ + v) - assembleAmp G H θ z ξ -
        ∑ k, ((H * v k : ℝ) : ℂ) * assembleAmp (assembleCov G k) H θ z ξ‖ ≤
          C * (H * ‖v‖) ^ 2 * (J z ^ (8 : ℕ))⁻¹ := by
  have first {G : PS × Space → ℝ} (hG : AssembleTest G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ}, 0 ≤ H →
      ∀ θ z ξ v, ‖assembleAmp G H θ z (ξ + v) - assembleAmp G H θ z ξ‖ ≤
        C * (H * ‖v‖) * (J z ^ (8 : ℕ))⁻¹ := by
    choose C hC h using fun k ↦ exists_assembleAmp_le (hG.cov k).toAssembleSmooth
    refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ ↦ hC k, fun {H} hH θ z ξ v ↦ ?_⟩
    have hb (t : ℝ) : ‖∑ k, ((H * v k : ℝ) : ℂ) * assembleAmp (assembleCov G k) H θ z (ξ + t • v)‖ ≤
        (∑ k, C k) * (H * ‖v‖) * (J z ^ (8 : ℕ))⁻¹ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hH]
      calc _ ≤ H * ‖v‖ * (C k * (J z ^ (8 : ℕ))⁻¹) := mul_le_mul (mul_le_mul_of_nonneg_left
            (PiLp.norm_apply_le v k) hH) ((h k H θ).norm_le _ _) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ ↦ assembleAmp G H θ z (ξ + s • v))
      (fun t _ ↦ (hasDerivAt_segment hG.toAssembleSmooth H θ z ξ v t).hasDerivWithinAt)
      (fun t _ ↦ hb t)
    simpa only [one_smul, zero_smul, add_zero] using hm
  obtain ⟨C₀, hC₀, h₀⟩ := first hG
  choose C hC h using fun k ↦ first (hG.cov k)
  refine ⟨C₀ + ∑ k, C k, add_nonneg hC₀ (Finset.sum_nonneg fun k _ ↦ hC k), fun {H} hH θ z ξ v ↦ ⟨?_, ?_⟩⟩
  · have hw := fixedRows_inv_nonneg z 8
    exact (h₀ hH θ z ξ v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ hC k)) (by positivity)) hw)
  · let L := ∑ k, ((H * v k : ℝ) : ℂ) * assembleAmp (assembleCov G k) H θ z ξ
    have hw := fixedRows_inv_nonneg z 8
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ assembleAmp G H θ z (ξ + s • v) - s • L)
        ((∑ k, ((H * v k : ℝ) : ℂ) * assembleAmp (assembleCov G k) H θ z (ξ + t • v)) - L) t := by
      exact ((hasDerivAt_segment hG.toAssembleSmooth H θ z ξ v t).fun_sub
        ((hasDerivAt_id' t).smul_const L)).congr_deriv (by rw [one_smul])
    have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
        ‖(∑ k, ((H * v k : ℝ) : ℂ) * assembleAmp (assembleCov G k) H θ z (ξ + t • v)) - L‖ ≤
          (∑ k, C k) * (H * ‖v‖) ^ 2 * (J z ^ (8 : ℕ))⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hH]
      have h₁ := h k hH θ z ξ (t • v)
      have h₂ : ‖t • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
      calc _ ≤ H * ‖v‖ * (C k * (H * ‖v‖) * (J z ^ (8 : ℕ))⁻¹) := mul_le_mul (mul_le_mul_of_nonneg_left
            (PiLp.norm_apply_le v k) hH) (h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h₂ hH) (hC k)) hw)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ ↦ assembleAmp G H θ z (ξ + s • v) - s • L)
      (fun t _ ↦ (hd t).hasDerivWithinAt) hb
    have he : assembleAmp G H θ z (ξ + v) - assembleAmp G H θ z ξ - L =
        (assembleAmp G H θ z (ξ + (1 : ℝ) • v) - (1 : ℝ) • L) -
          (assembleAmp G H θ z (ξ + (0 : ℝ) • v) - (0 : ℝ) • L) := by
      rw [one_smul, zero_smul, add_zero, one_smul, zero_smul, sub_zero]
      ring
    change ‖assembleAmp G H θ z (ξ + v) - assembleAmp G H θ z ξ - L‖ ≤ _
    rw [he]
    refine hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC₀) (by positivity)) hw)

end NLW
