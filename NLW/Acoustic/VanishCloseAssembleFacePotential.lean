module

public import NLW.Acoustic.VanishCloseAssembleFaceCommutator

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commutator of a test with a coefficient

Appendix B.4, (B.19), and Lemmas 8.9 and 8.10. The estimates of `assemble_localized` for the four
combinations which occur in the derivative of the current: the commutator with the multiplication by
a coefficient, its principal part, the product, and the product with a small coefficient. The
constants depend only on the test; the coefficient enters by the decay of its Fourier coefficients.

* `exists_assemble_uniform`: uniform bounds of the amplitudes of a test.
* `assembleLinear`: the principal part of the commutator.
* `exists_assemble_commutator`: the estimates.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "PS" => ℝ × WeylPhaseAmbient × Space

variable {G : PS × Space → ℝ}

/-- Uniform bounds for the amplitudes of a test and of its covector derivatives. -/
theorem exists_assemble_uniform (hG : AssembleTest G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c > (0 : ℝ), ∀ {H : ℝ}, 0 ≤ H → ∀ θ, FixedRowsAmp C (assembleAmp G H θ) ∧
      (∀ k, FixedRowsAmp C (assembleAmp (assembleCov G k) H θ)) ∧
      (∀ z ξ, assembleAmp G H θ z ξ ≠ 0 → c ≤ H * ‖ξ‖) ∧
      (∀ k z ξ, assembleAmp (assembleCov G k) H θ z ξ ≠ 0 → c ≤ H * ‖ξ‖) ∧
      ∀ z ξ v, ‖assembleAmp G H θ z (ξ + v) - assembleAmp G H θ z ξ‖ ≤
          C * (H * ‖v‖) * (J z ^ (8 : ℕ))⁻¹ ∧
        ‖assembleAmp G H θ z (ξ + v) - assembleAmp G H θ z ξ -
          ∑ k, ((H * v k : ℝ) : ℂ) * assembleAmp (assembleCov G k) H θ z ξ‖ ≤
            C * (H * ‖v‖) ^ 2 * (J z ^ (8 : ℕ))⁻¹ := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  choose C₁ hC₁ h₁ using fun k ↦ exists_assembleAmp_le (hG.cov k).toAssembleSmooth
  obtain ⟨C₂, hC₂, h₂⟩ := exists_assembleAmp_taylor hG
  obtain ⟨c₀, hc₀, _, _, hs₀⟩ := exists_assembleAmp_support hG
  choose c₁ hc₁ _ _ hs₁ using fun k ↦ exists_assembleAmp_support (hG.cov k)
  let S := ∑ k, C₁ k
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hC₁ k
  have hSk (k : Fin 3) : C₁ k ≤ S := Finset.single_le_sum (fun k _ ↦ hC₁ k) (Finset.mem_univ k)
  obtain ⟨c₃, hc₃, hc₃k⟩ : ∃ c₃ > (0 : ℝ), ∀ k, c₃ ≤ c₁ k :=
    ⟨min (c₁ 0) (min (c₁ 1) (c₁ 2)), lt_min (hc₁ 0) (lt_min (hc₁ 1) (hc₁ 2)), fun k ↦ by
      fin_cases k
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨C₀ + S + C₂, by positivity, min c₀ c₃, lt_min hc₀ hc₃, fun {H} hH θ ↦ ⟨(h₀ H θ).mono ?_,
    fun k ↦ (h₁ k H θ).mono ?_, fun z ξ h ↦ (min_le_left _ _).trans (hs₀ hH θ z ξ h).1,
    fun k z ξ h ↦ ((min_le_right _ _).trans (hc₃k k)).trans (hs₁ k hH θ z ξ h).1, fun z ξ v ↦ ?_⟩⟩
  · linarith only [hS, hC₂]
  · linarith only [hSk k, hC₀, hC₂]
  · have hw := fixedRows_inv_nonneg z 8
    have hle : C₂ ≤ C₀ + S + C₂ := by linarith only [hC₀, hS]
    exact ⟨(h₂ hH θ z ξ v).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
      (by positivity)) hw), (h₂ hH θ z ξ v).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (by positivity)) hw)⟩

/-- The amplitude of the principal part of the commutator with a coefficient `p`. -/
@[expose] def assembleLinear (G : PS × Space → ℝ) (H : ℝ) (θ : WeylPhaseAmbient) (p : Space → ℂ)
    (s : Space × Space) (ξ : Space) : ℂ :=
  ∑ k, assembleAmp (assembleCov G k) H θ s.1 ξ * (((H * s.2 k : ℝ) : ℂ) * p s.2)

private theorem inv_pow_le (z : Space) : ‖z‖ ^ 2 * (J z ^ (8 : ℕ))⁻¹ ≤ (J z ^ (6 : ℕ))⁻¹ ∧
    ‖z‖ * (J z ^ (8 : ℕ))⁻¹ ≤ (J z ^ (6 : ℕ))⁻¹ ∧ (J z ^ (8 : ℕ))⁻¹ ≤ (J z ^ (6 : ℕ))⁻¹ := by
  have hz := japaneseBracket_pos z
  have h₁ := one_le_japaneseBracket z
  have hn := norm_le_japaneseBracket z
  have h₀ := fixedRows_inv_nonneg z 8
  have e : J z ^ 2 * (J z ^ (8 : ℕ))⁻¹ = (J z ^ (6 : ℕ))⁻¹ := by
    rw [show J z ^ (8 : ℕ) = J z ^ 2 * J z ^ 6 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hz.ne'), one_mul]
  have h₂ : 1 ≤ J z ^ 2 := one_le_pow₀ h₁
  have h₃ : ‖z‖ ≤ J z ^ 2 := hn.trans (le_self_pow₀ h₁ two_ne_zero)
  rw [← e]
  exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) h₀,
    mul_le_mul_of_nonneg_right h₃ h₀, le_mul_of_one_le_left h₀ h₂⟩

/-- (B.19): weighted estimates for a test `G` at the scale `H` and a coefficient `p`, for inputs `ψ`
with `|ψ| ≤ ω |f|` and `f` in `L²` with norm at most `e`:

* the commutator `Op(q) p - p Op(q)` is of size `P H`;
* the commutator minus its principal part `assembleLinear` is of size `P H²`;
* `p Op(q)` minus the quantized product is of size `P H`;
* `p Op(q)` is of size `P`. -/
theorem exists_assemble_commutator (hG : AssembleTest G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 → ∀ θ {p : Space → ℂ} {P : ℝ},
      FixedRowsAmp P (fun z _ ↦ p z) → ∀ {ψ f : Space → ℂ}, Measurable ψ → Measurable f → ∀ {B : ℝ},
      (∀ x, ‖ψ x‖ ≤ B) → (∀ x, ‖f x‖ ≤ B) → (∀ x, ‖ψ x‖ ≤ assembleWeight H x * ‖f x‖) → ∀ {e : ℝ},
      FixedRowsLe f e →
      let q := assembleAmp G H θ
      let QP := fun x ↦ weylFourierOp volume q (weylFourierOp volume (fun z _ ↦ p z) ψ) x
      let PQ := fun x ↦ weylFourierOp volume (fun z _ ↦ p z) (weylFourierOp volume q ψ) x
      FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * (QP x - PQ x)) (C * P * H * e) ∧
      FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * (QP x - PQ x -
        weylPairIntegral volume volume (assembleLinear G H θ p) ψ x)) (C * P * H ^ 2 * e) ∧
      FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * (PQ x -
        weylPairIntegral volume volume (fun s ξ ↦ q s.1 ξ * p s.2) ψ x)) (C * P * H * e) ∧
      FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * PQ x) (C * P * e) := by
  obtain ⟨C, hC, c, hc, hu⟩ := exists_assemble_uniform hG
  let K := fixedRowsMass * (16 * (1 + 2 / c) ^ 2) * fixedRowsMass
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg fixedRowsMass_nonneg (by positivity)) fixedRowsMass_nonneg
  refine ⟨K * (3 * C), by positivity, fun {H} hH hH₁ θ p P hp ψ f hψ hf B hB hB' hψf e he ↦ ?_⟩
  obtain ⟨hq, hqk, hs, hsk, ht⟩ := hu hH.le θ
  intro q QP PQ
  have hP := hp.nonneg
  have he₀ := he.nonneg
  have hpm : Measurable p := hp.measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : Space))))
  have hw (z : Space) (k : ℕ) := fixedRows_inv_nonneg z k
  have hpb (w : Space) : ‖p w‖ ≤ P * (J w ^ (8 : ℕ))⁻¹ := hp.norm_le w 0
  let a₁ : Space × Space → Space → ℂ := fun s ξ ↦ q s.1 (ξ + (1 / 2 : ℝ) • s.2) * p s.2
  let a₂ : Space × Space → Space → ℂ := fun s ξ ↦ q s.1 (ξ + (-(1 / 2) : ℝ) • s.2) * p s.2
  let a₀ : Space × Space → Space → ℂ := fun s ξ ↦ q s.1 ξ * p s.2
  have h₁ : AssemblePairAmp (C * P) a₁ := assemblePairAmp_mul hq hp _
  have h₂ : AssemblePairAmp (C * P) a₂ := assemblePairAmp_mul hq hp _
  have h₀ : AssemblePairAmp (C * P) a₀ := by
    have h := assemblePairAmp_mul hq hp 0
    simpa only [zero_smul, add_zero] using h
  have hQP (x : Space) : QP x = weylPairIntegral volume volume a₁ ψ x := weylFourierOp_pair_left hq hp hψ hB x
  have hPQ (x : Space) : PQ x = weylPairIntegral volume volume a₂ ψ x :=
    weylFourierOp_pair_right hq hp hψ hB x
  have hhalf (w : Space) : ‖(1 / 2 : ℝ) • w‖ ≤ ‖w‖ ∧ ‖(-(1 / 2) : ℝ) • w‖ ≤ ‖w‖ := by
    rw [norm_smul, norm_smul]
    norm_num
    linarith only [norm_nonneg w]
  -- supports
  have hsup {b : Space × Space → Space → ℂ} (s : Space × Space) (ξ : Space)
      (hb : q s.1 (ξ + (1 / 2 : ℝ) • s.2) = 0 → q s.1 (ξ + (-(1 / 2) : ℝ) • s.2) = 0 → q s.1 ξ = 0 →
        (∀ k, assembleAmp (assembleCov G k) H θ s.1 ξ = 0) → b s ξ = 0) (h : b s ξ ≠ 0) :
      ∃ v, ‖v‖ ≤ ‖s.2‖ ∧ c ≤ H * ‖ξ + v‖ := by
    by_contra! hn
    refine h (hb ?_ ?_ ?_ fun k ↦ ?_)
    · by_contra h'
      exact (hs _ _ h').not_gt (hn _ (hhalf s.2).1)
    · by_contra h'
      exact (hs _ _ h').not_gt (hn _ (hhalf s.2).2)
    · by_contra h'
      have := hn 0 (by simp)
      rw [add_zero] at this
      exact (hs _ _ h').not_gt this
    · by_contra h'
      have := hn 0 (by simp)
      rw [add_zero] at this
      exact (hsk k _ _ h').not_gt this
  have hconst {M : ℝ} (N : ℝ) (hM : M ≤ 3 * C * N) (hN : 0 ≤ N) :
      fixedRowsMass * (16 * (1 + 2 / c) ^ 2 * M) * (fixedRowsMass * e) ≤ K * (3 * C) * N * e := by
    have := mul_le_mul_of_nonneg_left hM hK
    calc _ = K * M * e := by simp only [K]; ring
      _ ≤ K * (3 * C * N) * e := mul_le_mul_of_nonneg_right this he₀
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the commutator
    have hd := h₁.sub h₂
    have hbd (s : Space × Space) (ξ : Space) : ‖a₁ s ξ - a₂ s ξ‖ ≤
        C * P * H * ((J s.1 ^ (8 : ℕ))⁻¹ * (J s.2 ^ (6 : ℕ))⁻¹) := by
      have e : ξ + (1 / 2 : ℝ) • s.2 = ξ + (-(1 / 2) : ℝ) • s.2 + s.2 := by module
      have h := (ht s.1 (ξ + (-(1 / 2) : ℝ) • s.2) s.2).1
      rw [← e] at h
      simp only [a₁, a₂]
      rw [← sub_mul, norm_mul]
      calc _ ≤ C * (H * ‖s.2‖) * (J s.1 ^ (8 : ℕ))⁻¹ * (P * (J s.2 ^ (8 : ℕ))⁻¹) :=
          mul_le_mul h (hpb _) (norm_nonneg _) (mul_nonneg (by positivity) (hw _ 8))
        _ = C * P * H * ((J s.1 ^ (8 : ℕ))⁻¹ * (‖s.2‖ * (J s.2 ^ (8 : ℕ))⁻¹)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_pow_le s.2).2.1 (hw _ 8))
          (by positivity)
    have h := (assemble_localized hd.measurable (by positivity : 0 ≤ C * P * H) hc hH hbd
      fun s ξ ↦ hsup (b := fun s ξ ↦ a₁ s ξ - a₂ s ξ) s ξ fun e₁ e₂ _ _ ↦ by
        simp only [a₁, a₂, e₁, e₂, zero_mul, sub_zero]).2 hψ hf hB hB'
        hψf he
    refine (h.mono ((hconst (P * H) (by nlinarith only [mul_nonneg hC (mul_nonneg hP hH.le)])
      (by positivity)).trans_eq (by ring))).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [h₁.pair_sub h₂ hψ hB, hQP, hPQ]
  · -- the principal part
    have hlm : Measurable (uncurry (assembleLinear G H θ p)) := by
      have he (y : (Space × Space) × Space) : uncurry (assembleLinear G H θ p) y =
        ∑ k, assembleAmp (assembleCov G k) H θ y.1.1 y.2 * (((H * y.1.2 k : ℝ) : ℂ) * p y.1.2) := rfl
      rw [show uncurry (assembleLinear G H θ p) = _ from funext he]
      refine Finset.measurable_sum _ fun k _ ↦ ?_
      have hm₁ : Measurable fun y : (Space × Space) × Space ↦ (y.1.1, y.2) := by fun_prop
      have hm₂ : Measurable fun y : (Space × Space) × Space ↦ y.1.2 := by fun_prop
      have hm₃ : Measurable fun w : Space ↦ ((H * w k : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp (measurable_const.mul
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) k).continuous.measurable))
      exact ((hqk k).measurable.comp hm₁).mul ((hm₃.comp hm₂).mul (hpm.comp hm₂))
    have hlin (s : Space × Space) (ξ : Space) : ‖assembleLinear G H θ p s ξ‖ ≤
        3 * C * P * H * ((J s.1 ^ (8 : ℕ))⁻¹ * (J s.2 ^ (6 : ℕ))⁻¹) := by
      have hk (k : Fin 3) : ‖assembleAmp (assembleCov G k) H θ s.1 ξ * (((H * s.2 k : ℝ) : ℂ) * p s.2)‖ ≤
          C * P * H * ((J s.1 ^ (8 : ℕ))⁻¹ * (J s.2 ^ (6 : ℕ))⁻¹) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hH.le]
        calc _ ≤ C * (J s.1 ^ (8 : ℕ))⁻¹ * (H * ‖s.2‖ * (P * (J s.2 ^ (8 : ℕ))⁻¹)) :=
            mul_le_mul ((hqk k).norm_le _ _) (mul_le_mul (mul_le_mul_of_nonneg_left
              (PiLp.norm_apply_le s.2 k) hH.le) (hpb _) (norm_nonneg _) (by positivity))
                (by positivity) (mul_nonneg hC (hw _ 8))
          _ = C * P * H * ((J s.1 ^ (8 : ℕ))⁻¹ * (‖s.2‖ * (J s.2 ^ (8 : ℕ))⁻¹)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_pow_le s.2).2.1 (hw _ 8))
            (by positivity)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hk k).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hlamp : AssemblePairAmp (3 * C * P * H) (assembleLinear G H θ p) :=
      (assemble_localized hlm (by positivity) hc hH hlin fun s ξ ↦ hsup s ξ fun _ _ _ h ↦ by
        simp only [assembleLinear, h, zero_mul, Finset.sum_const_zero]).1
    have hd := (h₁.sub h₂).sub hlamp
    have hbd (s : Space × Space) (ξ : Space) : ‖a₁ s ξ - a₂ s ξ - assembleLinear G H θ p s ξ‖ ≤
        3 * C * (P * H ^ 2) * ((J s.1 ^ (8 : ℕ))⁻¹ * (J s.2 ^ (6 : ℕ))⁻¹) := by
      have t₁ := (ht s.1 ξ ((1 / 2 : ℝ) • s.2)).2
      have t₂ := (ht s.1 ξ ((-(1 / 2) : ℝ) • s.2)).2
      let S := ∑ k, ((H * s.2 k : ℝ) : ℂ) * assembleAmp (assembleCov G k) H θ s.1 ξ
      have e₁ : ∑ k, ((H * ((1 / 2 : ℝ) • s.2) k : ℝ) : ℂ) * assembleAmp (assembleCov G k) H θ s.1 ξ =
          (1 / 2 : ℂ) * S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [PiLp.smul_apply, smul_eq_mul]
        push_cast
        ring
      have e₂ : ∑ k, ((H * ((-(1 / 2) : ℝ) • s.2) k : ℝ) : ℂ) *
          assembleAmp (assembleCov G k) H θ s.1 ξ = -(1 / 2 : ℂ) * S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [PiLp.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [e₁] at t₁
      rw [e₂] at t₂
      have e₃ : assembleLinear G H θ p s ξ = S * p s.2 := by
        simp only [assembleLinear, S]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hhs := (hhalf s.2).1
      have hhs' := (hhalf s.2).2
      have hb (v : Space) (hv : ‖v‖ ≤ ‖s.2‖) : C * (H * ‖v‖) ^ 2 * (J s.1 ^ (8 : ℕ))⁻¹ ≤
          C * (H * ‖s.2‖) ^ 2 * (J s.1 ^ (8 : ℕ))⁻¹ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hv hH.le) 2) hC) (hw _ 8)
      have hsum : ‖q s.1 (ξ + (1 / 2 : ℝ) • s.2) - q s.1 (ξ + (-(1 / 2) : ℝ) • s.2) - S‖ ≤
          2 * (C * (H * ‖s.2‖) ^ 2 * (J s.1 ^ (8 : ℕ))⁻¹) := by
        have e : q s.1 (ξ + (1 / 2 : ℝ) • s.2) - q s.1 (ξ + (-(1 / 2) : ℝ) • s.2) - S =
            (q s.1 (ξ + (1 / 2 : ℝ) • s.2) - q s.1 ξ - (1 / 2 : ℂ) * S) -
              (q s.1 (ξ + (-(1 / 2) : ℝ) • s.2) - q s.1 ξ - -(1 / 2 : ℂ) * S) := by ring
        rw [e, two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (t₁.trans (hb _ hhs)) (t₂.trans (hb _ hhs')))
      have e₄ : a₁ s ξ - a₂ s ξ - assembleLinear G H θ p s ξ =
          (q s.1 (ξ + (1 / 2 : ℝ) • s.2) - q s.1 (ξ + (-(1 / 2) : ℝ) • s.2) - S) * p s.2 := by
        rw [e₃]
        simp only [a₁, a₂]
        ring
      rw [e₄, norm_mul]
      calc _ ≤ 2 * (C * (H * ‖s.2‖) ^ 2 * (J s.1 ^ (8 : ℕ))⁻¹) * (P * (J s.2 ^ (8 : ℕ))⁻¹) :=
          mul_le_mul hsum (hpb _) (norm_nonneg _) (by have := hw s.1 8; positivity)
        _ = 2 * C * (P * H ^ 2) * ((J s.1 ^ (8 : ℕ))⁻¹ * (‖s.2‖ ^ 2 * (J s.2 ^ (8 : ℕ))⁻¹)) := by ring
        _ ≤ 2 * C * (P * H ^ 2) * ((J s.1 ^ (8 : ℕ))⁻¹ * (J s.2 ^ (6 : ℕ))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_pow_le s.2).1 (hw _ 8)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hC (mul_nonneg hP
          (sq_nonneg H))]) (mul_nonneg (hw _ 8) (hw _ 6))
    have h := (assemble_localized hd.measurable (by positivity : 0 ≤ 3 * C * (P * H ^ 2)) hc hH hbd
      fun s ξ ↦ hsup (b := fun s ξ ↦ a₁ s ξ - a₂ s ξ - assembleLinear G H θ p s ξ) s ξ
        fun e₁ e₂ _ e₃ ↦ by simp only [a₁, a₂, e₁, e₂, assembleLinear, e₃, zero_mul, sub_zero,
          Finset.sum_const_zero]).2 hψ hf hB hB' hψf he
    refine (h.mono ((hconst (P * H ^ 2) le_rfl (by positivity)).trans_eq (by ring))).congr
      (.of_forall fun x ↦ ?_)
    dsimp only
    rw [(h₁.sub h₂).pair_sub hlamp hψ hB, h₁.pair_sub h₂ hψ hB, hQP, hPQ]
  · -- the product
    have hd := h₂.sub h₀
    have hbd (s : Space × Space) (ξ : Space) : ‖a₂ s ξ - a₀ s ξ‖ ≤
        C * P * H * ((J s.1 ^ (8 : ℕ))⁻¹ * (J s.2 ^ (6 : ℕ))⁻¹) := by
      have h := (ht s.1 ξ ((-(1 / 2) : ℝ) • s.2)).1
      simp only [a₀, a₂]
      rw [← sub_mul, norm_mul]
      calc _ ≤ C * (H * ‖s.2‖) * (J s.1 ^ (8 : ℕ))⁻¹ * (P * (J s.2 ^ (8 : ℕ))⁻¹) :=
          mul_le_mul (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hhalf s.2).2 hH.le) hC) (hw _ 8))) (hpb _) (norm_nonneg _)
              (mul_nonneg (by positivity) (hw _ 8))
        _ = C * P * H * ((J s.1 ^ (8 : ℕ))⁻¹ * (‖s.2‖ * (J s.2 ^ (8 : ℕ))⁻¹)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_pow_le s.2).2.1 (hw _ 8))
          (by positivity)
    have h := (assemble_localized hd.measurable (by positivity : 0 ≤ C * P * H) hc hH hbd
      fun s ξ ↦ hsup (b := fun s ξ ↦ a₂ s ξ - a₀ s ξ) s ξ fun _ e₂ e₀ _ ↦ by
        simp only [a₀, a₂, e₀, e₂, zero_mul, sub_zero]).2 hψ hf hB hB'
        hψf he
    refine (h.mono ((hconst (P * H) (by nlinarith only [mul_nonneg hC (mul_nonneg hP hH.le)])
      (by positivity)).trans_eq (by ring))).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [h₂.pair_sub h₀ hψ hB, hPQ]
  · -- the bound of the product
    have hbd (s : Space × Space) (ξ : Space) : ‖a₂ s ξ‖ ≤
        C * P * ((J s.1 ^ (8 : ℕ))⁻¹ * (J s.2 ^ (6 : ℕ))⁻¹) := by
      simp only [a₂]
      rw [norm_mul]
      calc _ ≤ C * (J s.1 ^ (8 : ℕ))⁻¹ * (P * (J s.2 ^ (8 : ℕ))⁻¹) :=
          mul_le_mul (hq.norm_le _ _) (hpb _) (norm_nonneg _) (mul_nonneg hC (hw _ 8))
        _ = C * P * ((J s.1 ^ (8 : ℕ))⁻¹ * (J s.2 ^ (8 : ℕ))⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_pow_le s.2).2.2 (hw _ 8))
          (by positivity)
    have h := (assemble_localized h₂.measurable (by positivity : 0 ≤ C * P) hc hH hbd
      fun s ξ ↦ hsup s ξ fun _ e₂ _ _ ↦ by simp only [a₂, e₂, zero_mul]).2 hψ hf hB hB' hψf he
    refine (h.mono ((hconst P (by nlinarith only [mul_nonneg hC hP]) hP).trans_eq (by ring))).congr
      (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hPQ]

end NLW
