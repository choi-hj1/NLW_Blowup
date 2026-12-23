module

public import NLW.Scalar.BackwardJointSpace
public import NLW.Scalar.FieldWeight
public import NLW.Scalar.JoinBackwardInputs

import all NLW.Scalar.BackwardSlope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Backward outputs of the complementary joining multiplier

Encode the actual complementary source in the common backward input space.
The decoded components of the joint solver satisfy the exact regular join
weights and the two lower-order estimates used for the potential.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal SchwartzMap Topology

namespace NLW

variable {h δ γ C : ℝ} {A t K : ℕ → ℝ}
variable {μ : Measure (ℝ × Space)}

local notation "H" => sourceScheduleScale h δ
local notation "f" => smoothLevelLimit γ (δ / 32) A t
local notation "U" => backwardWaveWeight h δ γ A t
local notation "E" => Lp ℂ 2 μ
local notation "λ₀" => japaneseBracket

private theorem terminalInputProfile_one_eq (p : ℤ × ℤ) (F : ℝ × Space → ℂ) :
    terminalInputProfile h δ γ A t p (fun _ ↦ 1) F =
      fun x ↦ backwardCoordinateWeight U 1 p x • F x := by
  funext x
  simp only [terminalInputProfile, backwardCoordinateWeight, one_smul]

private noncomputable def joinBackwardSourceLinearMap (χ : 𝓢(Space, ℂ))
    (W : ℝ × Space → ℝ)
    (hm : ∀ u : E, MemLp (backwardEncode U 1 (joinBackwardSource χ h δ (sourceDecode H f W u)))
      2 μ) : E →ₗ[ℝ] E where
  toFun u := (hm u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(hm (u + v)).coeFn_toLp, (hm u).coeFn_toLp, (hm v).coeFn_toLp,
      Lp.coeFn_add u v, Lp.coeFn_add ((hm u).toLp _) ((hm v).toLp _)]
      with x huv hu hv hadd hsum
    simp only [hsum, Pi.add_apply, huv, hu, hv, backwardEncode, joinBackwardSource, sourceDecode,
      hadd, smul_add, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(hm (c • u)).coeFn_toLp, (hm u).coeFn_toLp, Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((hm u).toLp _)] with x hcu hu hsmul hscaled
    simp only [RingHom.id_apply, hscaled, hcu, hu, backwardEncode, joinBackwardSource, sourceDecode,
      hsmul, Pi.smul_apply, mul_smul_comm]
    rw [smul_comm (sourceTotalWeight H f W x)⁻¹ c,
      smul_comm (backwardTotalWeight U 1 x) c]

/-- The unshifted zero-order backward coordinate. -/
@[expose] def backwardPairZero : ↥backwardWavePairs := ⟨(0, 0), by simp [backwardWavePairs]⟩

/-- The fourth-order backward coordinate with scale power twenty. -/
@[expose] def backwardPairFour : ↥backwardWavePairs := ⟨(4, 20), by simp [backwardWavePairs]⟩

local notation "p₀" => backwardPairZero
local notation "p₄" => backwardPairFour

private theorem backwardCoordinateWeight_loss_one_eq (p : ℤ × ℤ) (x : ℝ × Space) :
    backwardCoordinateWeight U 1 p x = backwardCoordinateWeight U 0 p x * (λ₀ x.2)⁻¹ := by
  rw [backwardCoordinateWeight, backwardCoordinateWeight, sub_zero,
    zpow_sub₀ (japaneseBracket_pos x.2).ne', zpow_one, div_eq_mul_inv, mul_assoc]

private theorem backward_d4_eq (x : ℝ × Space) :
    U 0 x.1 * d4 (H x.1) (λ₀ x.2) =
      backwardCoordinateWeight U 0 p₀ x + backwardCoordinateWeight U 0 p₄ x := by
  norm_num [backwardCoordinateWeight, backwardWaveWeight, backwardPairZero, backwardPairFour, d4]
  ring

private theorem backward_d4_loss_one_eq (x : ℝ × Space) :
    U 0 x.1 * (d4 (H x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹) =
      backwardCoordinateWeight U 1 p₀ x + backwardCoordinateWeight U 1 p₄ x := by
  rw [← mul_assoc, backward_d4_eq, add_mul, backwardCoordinateWeight_loss_one_eq,
    backwardCoordinateWeight_loss_one_eq]

/-- The two regular join profiles are sums of the decoded zero-order and
fourth-order coordinates, with the same sums of coordinate norms as bounds. -/
theorem backwardDecode_d4_memLp_and_lpNorm_le
    (hU : ∀ p ∈ backwardWavePairs, Measurable (backwardWaveWeight h δ γ A t p.2))
    (hpos : ∀ᵐ x ∂μ, ∀ p ∈ backwardWavePairs, 0 < backwardWaveWeight h δ γ A t p.2 x.1)
    (y : E × E) :
    let z := backwardDecode U 0 y.1
    let dz := backwardDecode U 1 y.2
    let Z := fun x ↦ (U 0 x.1 * d4 (H x.1) (λ₀ x.2)) • z x
    let DZ := fun x ↦ (U 0 x.1 * (d4 (H x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x
    MemLp Z 2 μ ∧ MemLp DZ 2 μ ∧
      lpNorm Z 2 μ + lpNorm DZ 2 μ ≤
        (‖backwardCoordinate hU hpos (loss := 0) p₀ y.1‖ +
          ‖backwardCoordinate hU hpos (loss := 1) p₀ y.2‖) +
        (‖backwardCoordinate hU hpos (loss := 0) p₄ y.1‖ +
          ‖backwardCoordinate hU hpos (loss := 1) p₄ y.2‖) := by
  intro z dz Z DZ
  have hz : (↑↑(backwardCoordinate hU hpos (loss := 0) p₀ y.1 +
      backwardCoordinate hU hpos (loss := 0) p₄ y.1) : ℝ × Space → ℂ) =ᵐ[μ] Z := by
    filter_upwards [Lp.coeFn_add (backwardCoordinate hU hpos (loss := 0) p₀ y.1)
      (backwardCoordinate hU hpos (loss := 0) p₄ y.1),
      backwardCoordinate_ae_decode hU hpos (loss := 0) p₀ y.1,
      backwardCoordinate_ae_decode hU hpos (loss := 0) p₄ y.1] with x hs h₀ h₄
    rw [hs, Pi.add_apply, h₀, h₄]
    change _ = (U 0 x.1 * d4 (H x.1) (λ₀ x.2)) • z x
    rw [backward_d4_eq, add_smul]
  have hd : (↑↑(backwardCoordinate hU hpos (loss := 1) p₀ y.2 +
      backwardCoordinate hU hpos (loss := 1) p₄ y.2) : ℝ × Space → ℂ) =ᵐ[μ] DZ := by
    filter_upwards [Lp.coeFn_add (backwardCoordinate hU hpos (loss := 1) p₀ y.2)
      (backwardCoordinate hU hpos (loss := 1) p₄ y.2),
      backwardCoordinate_ae_decode hU hpos (loss := 1) p₀ y.2,
      backwardCoordinate_ae_decode hU hpos (loss := 1) p₄ y.2] with x hs h₀ h₄
    rw [hs, Pi.add_apply, h₀, h₄]
    change _ = (U 0 x.1 * (d4 (H x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x
    rw [backward_d4_loss_one_eq, add_smul]
  refine ⟨(Lp.memLp _).ae_eq hz, (Lp.memLp _).ae_eq hd, ?_⟩
  have hzNorm := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) hz)
  have hdNorm := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) hd)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← hzNorm, ← hdNorm]
  simp only [← Lp.norm_def]
  calc
    _ ≤ (‖backwardCoordinate hU hpos (loss := 0) p₀ y.1‖ +
          ‖backwardCoordinate hU hpos (loss := 0) p₄ y.1‖) +
        (‖backwardCoordinate hU hpos (loss := 1) p₀ y.2‖ +
          ‖backwardCoordinate hU hpos (loss := 1) p₄ y.2‖) :=
      add_le_add (norm_add_le ..) (norm_add_le ..)
    _ = _ := add_add_add_comm ..

/-- Common time and stage delays give a bounded real-linear encoding of the
actual complementary source. Composing it with the joint backward solver
gives the regular join estimates and all four decoded coordinate estimates in
the source norm. The pairs `(-1,-4)` and `(3,16)` supply the orders used for
the potential. -/
theorem exists_joinBackward_output_delays (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (a₀ : ℝ) (b₀ : ℕ → ℝ) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) :
    ∃ (aStar : ℝ) (b : ℕ → ℝ) (_ : a₀ ≤ aStar) (haStar : 0 ≤ aStar) (_ : ∀ i, b₀ i ≤ b i),
      ∀ R : ℕ, ∃ D : ℝ, 1 ≤ D ∧
        ∀ (A t K : ℕ → ℝ) (γ C : ℝ) (ht : ∀ i, 0 < t i),
          (∀ i, 0 ≤ A i) → (hlim : Tendsto A atTop atTop) →
          let starts := fun i ↦ A i - Real.sqrt (A i)
          ∀ (hB : Tendsto starts atTop atTop), Monotone starts → (∀ i, b i ≤ starts i) →
          1 ≤ C → (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ starts i) →
          ∀ (μ : Measure (ℝ × Space)) (ha : ∀ᵐ x ∂μ, aStar < x.1),
            let exponent := smoothLevelLimit γ (δ / 32) A t
            let weights := backwardWaveWeight h δ γ A t
            let W := sourcePlusWeight (sourceActiveLevels starts hB) K
              (smoothStageIncrement A t δ) (fun a ↦ γ * a) H C
            let hU := fun p (_ : p ∈ backwardWavePairs) ↦
              measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ) ht hlim p.2
            let hpos := ae_backwardWaveWeight_pos (γ := γ) (A := A) (t := t) hh hδ
              (ha.mono fun _ hx ↦ (div_nonpos_of_nonpos_of_nonneg
                (Real.log_nonpos hh.le hh₁) hδ.le).trans_lt (haStar.trans_lt hx))
            ∃ Q : (Lp ℂ 2 μ) →L[ℝ] (Lp ℂ 2 μ),
              (∀ u : (Lp ℂ 2 μ), Q u =ᵐ[μ] backwardEncode weights 1
                (joinBackwardSource χ h δ (sourceDecode H exponent W u))) ∧
              (∀ (p : ↥backwardWavePairs) (u : (Lp ℂ 2 μ)),
                ‖backwardCoordinate hU hpos (loss := 1) p (Q u)‖ ≤
                  (1 + D * H aStar ^ R) * sourceXNorm μ H exponent W u) ∧
              ‖Q‖ ≤ 8 * (1 + D * H aStar ^ R) ∧
              ∀ (G : Lp ℂ 2 μ →L[ℝ] (Lp ℂ 2 μ × Lp ℂ 2 μ))
                (c : ↥backwardWavePairs → ℝ), (∀ p, 0 ≤ c p) →
                (∀ (p : ↥backwardWavePairs) (x : Lp ℂ 2 μ),
                  ‖backwardCoordinate hU hpos (loss := 0) p (G x).1‖ +
                    ‖backwardCoordinate hU hpos (loss := 1) p (G x).2‖ ≤
                      c p * ‖backwardCoordinate hU hpos (loss := 1) p x‖) →
                ∀ u : Lp ℂ 2 μ,
                  let y := (G.comp Q) u
                  let z := backwardDecode weights 0 y.1
                  let dz := backwardDecode weights 1 y.2
                  let Z := fun s ↦ (weights 0 s.1 * d4 (H s.1) (λ₀ s.2)) • z s
                  let DZ := fun s ↦ (weights 0 s.1 * (d4 (H s.1) (λ₀ s.2) * (λ₀ s.2)⁻¹)) • dz s
                  let B := (1 + D * H aStar ^ R) * sourceXNorm μ H exponent W u
                  (MemLp Z 2 μ ∧ MemLp DZ 2 μ ∧
                    lpNorm Z 2 μ + lpNorm DZ 2 μ ≤ (c p₀ + c p₄) * B) ∧
                  ∀ p : ↥backwardWavePairs,
                    let P := fun s ↦ backwardCoordinateWeight weights 0 p s • z s
                    let DP := fun s ↦ backwardCoordinateWeight weights 1 p s • dz s
                    MemLp P 2 μ ∧ MemLp DP 2 μ ∧ lpNorm P 2 μ + lpNorm DP 2 μ ≤ c p * B := by
  obtain ⟨aStar, b, ha₀, haStar, hb₀, hinput⟩ :=
    exists_joinBackwardSource_input_delays χ hχ a₀ b₀ hh hh₁ hδ
  refine ⟨aStar, b, ha₀, haStar, hb₀, ?_⟩
  intro R
  obtain ⟨D, hD, hinput⟩ := hinput R
  refine ⟨D, hD, ?_⟩
  intro A t K γ C ht hA hlim starts hB hmono hb hC hdelay μ ha exponent weights W hU hpos
  have hinput := hinput A t K γ C ht hA hlim hB hmono hb hC hdelay μ ha
  let F := fun u : (Lp ℂ 2 μ) ↦ joinBackwardSource χ h δ (sourceDecode H exponent W u)
  have hfactor : 0 ≤ D * H aStar ^ R :=
    mul_nonneg (zero_le_one.trans hD) (pow_nonneg (mul_nonneg hh.le (Real.exp_nonneg _)) _)
  have hp (u : (Lp ℂ 2 μ)) (p : ℤ × ℤ) (hp : p ∈ backwardWavePairs) :
      MemLp (fun x ↦ backwardCoordinateWeight weights 1 p x • F u x) 2 μ ∧
        lpNorm (fun x ↦ backwardCoordinateWeight weights 1 p x • F u x) 2 μ ≤
          (1 + D * H aStar ^ R) * sourceXNorm μ H exponent W u := by
    have hpair := (hinput u).1 p hp
    change MemLp (terminalInputProfile h δ γ A t p (fun _ ↦ 1) (F u)) 2 μ ∧
      lpNorm (terminalInputProfile h δ γ A t p (fun _ ↦ 1) (F u)) 2 μ ≤
        sourceXNorm μ H exponent W u +
          (D * H aStar ^ R) * sourceX0 μ H W (sourceDecode H exponent W u) at hpair
    rw [terminalInputProfile_one_eq] at hpair
    refine ⟨hpair.1, hpair.2.trans ?_⟩
    rw [add_mul, one_mul]
    have hfull : sourceX0 μ H W (sourceDecode H exponent W u) ≤
        sourceXNorm μ H exponent W u := by
      unfold sourceXNorm sourceX sourceXHigh
      exact le_add_of_nonneg_right lpNorm_nonneg
    exact add_le_add_right (mul_le_mul_of_nonneg_left hfull hfactor) _
  have hm (u : (Lp ℂ 2 μ)) : MemLp (backwardEncode weights 1 (F u)) 2 μ :=
    (memLp_backwardEncode_iff hU hpos).2 fun p hp' ↦ (hp u p hp').1
  have hH : Measurable H := by
    apply Continuous.measurable
    unfold sourceScheduleScale
    fun_prop
  have hf : Measurable exponent := (contDiff_smoothLevelLimit γ (ν := δ / 32) ht hlim).continuous.measurable
  have hW : Measurable W ∧ ∀ x, 0 < W x :=
    measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ C⁻¹
  have hsource : ∀ᵐ x ∂μ, 0 < H x.1 ∧ H x.1 < 1 ∧ 0 < W x := by
    filter_upwards [ha] with x hx
    have he : Real.exp (-δ * x.1) < 1 := by
      rw [Real.exp_lt_one_iff, neg_mul]
      exact neg_neg_of_pos (mul_pos hδ (haStar.trans_lt hx))
    exact ⟨mul_pos hh (Real.exp_pos _), (mul_lt_of_lt_one_right hh he).trans_le hh₁, hW.2 x⟩
  let L := joinBackwardSourceLinearMap (γ := γ) (A := A) (t := t) χ W hm
  have hD₀ : 0 ≤ 8 * (1 + D * H aStar ^ R) :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one hfactor)
  have hL (u : (Lp ℂ 2 μ)) : ‖L u‖ ≤ (8 * (1 + D * H aStar ^ R)) * ‖u‖ := by
    change ‖(hm u).toLp _‖ ≤ _
    rw [norm_toLp_backwardEncode]
    have hsum := (hinput u).2
    change (∑ p ∈ backwardWavePairs,
      lpNorm (terminalInputProfile h δ γ A t p (fun _ ↦ 1) (F u)) 2 μ) ≤
        4 * (1 + D * H aStar ^ R) * sourceXNorm μ H exponent W u at hsum
    simp_rw [terminalInputProfile_one_eq] at hsum
    calc
      _ ≤ _ := (backwardEncode_norm_bounds hU hpos (fun p hp' ↦ (hp u p hp').1)).1
      _ ≤ 4 * (1 + D * H aStar ^ R) * sourceXNorm μ H exponent W u := hsum
      _ ≤ 4 * (1 + D * H aStar ^ R) * (2 * ‖u‖) :=
        mul_le_mul_of_nonneg_left (sourceXNorm_bounds hH hf hW.1 hsource u).2
          (mul_nonneg (by norm_num) (add_nonneg zero_le_one hfactor))
      _ = _ := by ring
  let Q := L.mkContinuous _ hL
  have hQ (p : ↥backwardWavePairs) (u : Lp ℂ 2 μ) :
      ‖backwardCoordinate hU hpos (loss := 1) p (Q u)‖ ≤
        (1 + D * H aStar ^ R) * sourceXNorm μ H exponent W u := by
    change ‖backwardCoordinate hU hpos (loss := 1) p ((hm u).toLp _)‖ ≤ _
    rw [norm_backwardCoordinate_toLp]
    exact (hp u p p.property).2
  refine ⟨Q, fun u ↦ (hm u).coeFn_toLp, hQ, L.mkContinuous_norm_le hD₀ hL, ?_⟩
  intro G c hc hG u y z dz Z DZ B
  have hout (p : ↥backwardWavePairs) :=
    (hG p (Q u)).trans (mul_le_mul_of_nonneg_left (hQ p u) (hc p))
  obtain ⟨hZ, hDZ, hnorm⟩ := backwardDecode_d4_memLp_and_lpNorm_le hU hpos y
  refine ⟨⟨hZ, hDZ, hnorm.trans ?_⟩, ?_⟩
  · change _ ≤ (c p₀ + c p₄) * B
    rw [add_mul]
    exact add_le_add (hout p₀) (hout p₄)
  · intro p P DP
    refine ⟨(backwardDecode_lp_rep hU hpos (loss := 0) y.1).1 p p.property,
      (backwardDecode_lp_rep hU hpos (loss := 1) y.2).1 p p.property, ?_⟩
    simpa only [P, DP, z, dz, y, ContinuousLinearMap.comp_apply,
      norm_backwardCoordinate_eq_lpNorm] using hout p

end NLW
