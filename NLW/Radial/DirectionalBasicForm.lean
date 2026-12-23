module

public import NLW.Radial.DirectionalBasicExtra

import all NLW.Radial.JoinedLinearBasicForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The wave form on the cut-off field with the directional averages

Section 5.4, (5.41), and Lemma 5.5, with the directional averages. The form bound of the lemma is
applied to `Π_τ (√ρ χ F)` with the directional average `Π_τ`. The pairing of the leading terms `∂_Ω
(χ F_x) + (1/4) Σ X_k² (χ F)` with the averaged test cancels the form `σ₀ ⟨(∂ₓ P₁) Π_τ u, Π_τ u⟩` up
to the error of the lemma and a term from the logarithmic gradient of the weight. The form bound
`BasicWaveForm` is a hypothesis.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable {q : JoinedParams} {s τ : ℝ}
  {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)}

section Average

variable {i : Option UnitSphere} {g : Smooth}

/-- The directional average on `L²` and the directional average of smooth functions, with a
derivative along `∂ₓ` or `∂_Ω`. -/
theorem directionalBasic_lineVec_average_deriv (hτ : |τ| ≤ 1) {l : SmallDirection} (hl : l = none ∨
    l = some none)
    (hg : SmallInside g) (h : SmallInside (q.outerField l (directionalOuterAverage q.S q.Ω τ
      (q.basicRoot i * g)))) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    q.lineVec none h = directionalLineAverage smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ)
      (q.lineVec i (q.small_outerField_inside hg l)) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  rw [directionalLineAverage_lineVec hτ]
  refine lineVec_congr _ _ ?_
  rw [directionalBasic_average_outerField, Derivation.leibniz, root_fixed hl, smul_zero, add_zero,
      smul_eq_mul]

/-- The averaged operator `S₀` does not see functions which vanish near its support. -/
theorem BasicWaveOperator.directionalBasic_off (h : q.BasicWaveOperator s S₀) (hτ : |τ| ≤ 1) (hg :
    SmallInside g) (h₀ : ∀ z : Outer,
      z.1 ∈ Icc (-(3 / 4) / q.ε - 1) ((3 / 4 * q.K - 1) / q.ε + 1) → (g : Outer → ℝ) z = 0) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    S₀ (directionalLineAverage smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ) (q.lineVec i
        hg)) = 0 := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  rw [directionalLineAverage_lineVec hτ hg]
  refine h.off _ fun z hz => directionalBasic_average_eq_zero hτ (fun w hw => ?_) hz
  change _ * (g : Outer → ℝ) w = 0
  rw [h₀ w hw, mul_zero]

end Average

variable {i : Option UnitSphere} {F : Smooth} {Λ : ℝ}

/-- Section 5.4: assuming `BasicWaveForm`, the leading terms against the averaged test cancel the
form of the large term up to an error. The number `N` bounds the weighted norms of the field and its
first derivatives; its square appears with the logarithmic gradient `Λ` of the weight only. -/
theorem directionalBasic_abs_leadPairing_le (hq : JoinedLinearOrderRange q) (hε : q.ε ≤ 1 / 16)
    (hτ : |τ| ≤ 1) {P₁ : Smooth} {p σ θ : ℝ} (hP : P₁ ∈ smallPeriodic)
    (hs : JoinedRadialSupport q.largeSupport P₁)
    (hb : SmallBounded (smallLineFun (joinedSmoothRadial P₁)) p) (hS : q.BasicWaveOperator s S₀)
    (hform : q.BasicWaveForm hb σ θ S₀) (hθ : 0 ≤ θ) {D : ℝ} (hD₁ : 1 ≤ D)
    (hD : ∀ t, |deriv (joinedLinearBand (-2) (9 / 10)) t| ≤ D)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ)
    (hΛ₁ : Λ ≤ 1) (hF : F ∈ smallPeriodic) {U Φ N : ℝ}
    (hU : joinedWeightedSeminorm (q.outerMeasure_memLp i) (joinedSmoothRadial F) ≤ U)
    (hΦ : joinedWeightedSeminorm (q.outerMeasure_memLp i) F ≤ Φ)
    (hUN : U + D * Φ ≤ N) (hG : ∀ k : Fin 3, D * joinedWeightedSeminorm (q.outerMeasure_memLp i)
      (q.outerField (some (some k)) F) ≤ N) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    let Q := directionalLineAverage smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ)
    |q.ε * q.leadPairing i hF (q.directionalBasicTest τ S₀ (q.cutRadial i hF)) +
        σ * ⟪smallMul (smallLineMeasure q.S) hb (Q (q.cutRadial i hF)), Q (q.cutRadial i hF)⟫_ℝ| ≤
      q.ε * θ * (U + D * (q.ε / q.K) * Φ) ^ 2 + q.ε * (5 * (Λ * s) * N ^ 2) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  intro Q
  have hν := smallRotationLaw_cayley q.S_pos τ
  have hs₀ := hS.nonneg
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  have hU₀ : 0 ≤ U := (apply_nonneg _ _).trans hU
  have hΦ₀ : 0 ≤ Φ := (apply_nonneg _ _).trans hΦ
  have hεK : q.ε / q.K ≤ 1 := (div_le_one q.K_pos).2 (q.eps_lt_one.le.trans q.one_le_K)
  have hεK₀ : 0 ≤ q.ε / q.K := div_nonneg q.eps_pos.le q.K_pos.le
  have hQs := (joinedBasicAverage_directional (S := q.S) (τ := τ) smallShellProfile q.Ω hν hτ
      none).symm
  have hQn := norm_directionalLineAverage_apply_le (S := q.S) (τ := τ)
    (ν := smallCayleyLaw q.S_pos τ) smallShellProfile q.Ω
  have hFx := radial_mem_smallPeriodic hF
  let u := q.cutRadial i hF
  let hf := (basicCut_mul_outerInside q hF).small
  let hu := (basicCut_mul_outerInside q hFx).small
  let hc := radialCut_mul_inside q hF
  let c := q.lineVec i hc
  let hg := (hf.mul_left (q.basicRoot_periodic i)).directionalBasic q.S q.Ω τ
  have hzero : ∀ z : Outer, z.1 ∈ Icc (-(3 / 4) / q.ε - 1) ((3 / 4 * q.K - 1) / q.ε + 1) →
      (joinedSmoothRadial q.cut * F : Outer → ℝ) z = 0 := fun z hz => by
    change (joinedSmoothRadial q.cut : Outer → ℝ) z * _ = 0
    rw [radial_cut_eq_zero_wave hq hε hz, zero_mul]
  -- the radial derivative of the averaged field
  have eU : q.lineVec none (q.small_outerField_inside hg none) = Q u + Q c := by
    refine (directionalBasic_lineVec_average_deriv hτ (Or.inl rfl) hf _).trans ?_
    rw [← map_add, ← lineVec_add hu hc]
    exact congrArg Q (lineVec_congr _ _ (radial_cut_mul F))
  have hSc : S₀ (Q c) = 0 := hS.directionalBasic_off hτ hc hzero
  have hSU : S₀ (Q u + Q c) = S₀ (Q u) := by rw [map_add, hSc, add_zero]
  have hPc : smallMul (smallLineMeasure q.S) hb (Q c) = 0 :=
    smallMul_directionalAverage_eq_zero hτ hb (radial_mem_smallPeriodic hP) (radialSupport_radial
        hs) hc
      fun z hz => by
        change (joinedSmoothRadial q.cut : Outer → ℝ) z * _ = 0
        rw [radial_cut_eq_zero hq hz, zero_mul]
  have hPU : ⟪smallMul (smallLineMeasure q.S) hb (Q u + Q c), Q u + Q c⟫_ℝ =
      ⟪smallMul (smallLineMeasure q.S) hb (Q u), Q u⟫_ℝ := by
    rw [map_add, hPc, add_zero, inner_add_right, smallMul_symm hb (Q u) (Q c), hPc,
        inner_zero_right,
      add_zero]
  -- the time derivative
  have eT : ⟪q.lineVec none (q.small_outerField_inside (q.small_outerField_inside hg none)
      (some none)), S₀ (Q u)⟫_ℝ = ⟪q.lineVec i (q.small_outerField_inside hu (some none)),
        q.directionalBasicTest τ S₀ u⟫_ℝ := by
    have h₁ : SmallInside (q.outerField (some none) (joinedSmoothRadial q.cut * F)) :=
      q.small_outerField_inside hc _
    have e₁ : q.lineVec none (q.small_outerField_inside (q.small_outerField_inside hg none)
        (some none)) = Q (q.lineVec i (q.small_outerField_inside hu (some none))) + Q (q.lineVec i
            h₁) := by
      have h₂ := q.small_outerField_inside (q.small_outerField_inside hf none) (some none)
      have e₂ : q.outerField (some none) (q.outerField none (directionalOuterAverage q.S q.Ω τ
          (q.basicRoot i * (q.cut * F)))) = directionalOuterAverage q.S q.Ω τ (q.basicRoot i *
            q.outerField (some none) (q.outerField none (q.cut * F))) := by
        rw [directionalBasic_average_outerField, directionalBasic_average_outerField,
            Derivation.leibniz, root_fixed (Or.inl rfl),
          smul_zero, add_zero, smul_eq_mul, Derivation.leibniz, root_fixed (Or.inr rfl), smul_zero,
          add_zero, smul_eq_mul]
      rw [lineVec_congr _ ((h₂.mul_left (q.basicRoot_periodic i)).directionalBasic q.S q.Ω τ) e₂,
        ← directionalLineAverage_lineVec hτ h₂, ← map_add,
        ← lineVec_add (q.small_outerField_inside hu (some none)) h₁]
      refine congrArg Q (lineVec_congr _ _ ?_)
      rw [← map_add]
      exact congrArg _ (radial_cut_mul F)
    have h₂ : S₀ (Q (q.lineVec i h₁)) = 0 := by
      refine hS.directionalBasic_off hτ h₁ fun z hz => ?_
      have e₂ : q.outerField (some none) (joinedSmoothRadial q.cut * F) =
          joinedSmoothRadial q.cut * q.outerField (some none) F := by
        have h₃ : q.outerField (some none) (joinedSmoothRadial q.cut) = 0 := by
          rw [← time_radial]
          have h₄ : q.outerField (some none) q.cut = 0 := by
            have h₅ := time_cut_mul (q := q) 1
            rwa [mul_one, Derivation.map_one_eq_zero, mul_zero] at h₅
          rw [h₄, map_zero]
        rw [Derivation.leibniz, h₃, smul_zero, add_zero, smul_eq_mul]
      rw [e₂]
      change (joinedSmoothRadial q.cut : Outer → ℝ) z * _ = 0
      rw [radial_cut_eq_zero_wave hq hε hz, zero_mul]
    rw [e₁, inner_add_left, ← hS.smallTest.symm (Q (q.lineVec i h₁)), h₂, inner_zero_left,
        add_zero, hQs]
    rfl
  -- the angular derivatives
  have eA (k : Fin 3) : |⟪q.lineVec none (smallInside_angular q hg k), S₀ (Q u)⟫_ℝ -
      ⟪q.lineVec i (smallInside_angular q hf k), q.directionalBasicTest τ S₀ u⟫_ℝ| ≤ 6 * (Λ * s) *
          N ^ 2 := by
    let hrf := hf.mul_left (q.basicRoot_periodic i)
    have h₁ := smallInside_angular q hrf k
    have e₁ : q.lineVec none (smallInside_angular q hg k) = Q (q.lineVec none h₁) := by
      rw [directionalLineAverage_lineVec hτ h₁]
      refine lineVec_congr _ _ ?_
      rw [basicRoot_none_mul, directionalBasic_average_outerField,
          directionalBasic_average_outerField]
    rw [e₁, hQs]
    change |⟪q.lineVec none h₁, q.directionalBasicTest τ S₀ u⟫_ℝ - _| ≤ _
    rw [← inner_sub_left]
    have hgrad : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho none) y‖ ≤ 1 / 3 :=
      norm_outerLogWeightGradient_one_le
    have hd : flowDeriv (smallOuterFlow q.S q.Ω (some (some k))).lpFlow 0
        (q.cutRotation i hF k + rotationWeight hΛ k (q.cutField i hF)) (q.lineVec none h₁) := by
      have h₂ := rotation_lineVec hgrad (q.small_outerField_inside hrf (some (some k))) k
      have h₃ := (joinedBasicGeometry_deriv q.Ω (some (some k)) _ _).1 h₂
      rwa [lineVec_rotation_root hΛ hf k] at h₃
    have ht := hS.directionalBasicTest hτ
    refine abs_inner_weight_commutator_le ht.norm_le (ht.comm (some (some k))) (ht.comm none)
      (norm_rotationWeight_le hΛ hΛ₀ k) (rotationWeight_deriv hΛ k) hΛ₁ hd
      (rotation_lineVec hΛ (q.small_outerField_inside hf (some (some k))) k) (radial_cutField hF)
      (rotation_lineVec hΛ hu k) (radial_cutRotation hF k) ?_ ?_ ?_ ?_ ?_
    · exact (norm_lineVec_cut_le hF).trans (hΦ.trans (by nlinarith))
    · refine (norm_add_le _ _).trans ((add_le_add ((norm_lineVec_cut_le hFx).trans hU)
        ((norm_radialCut_mul_le hD hF).trans (mul_le_mul (mul_le_of_le_one_right hD₀ hεK) hΦ
          (apply_nonneg _ _) hD₀))).trans hUN)
    · exact (norm_cutRotation_le hF k).trans ((le_mul_of_one_le_left (apply_nonneg _ _) hD₁).trans
        (hG k))
    · exact (norm_lineVec_cut_le hFx).trans (hU.trans (by nlinarith))
    · exact (norm_radialCut_mul_le hD (q.small_outerField_periodic hF (some (some k)))).trans
        ((mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hD₀ hεK) (apply_nonneg _ _)).trans (hG k))
  -- conclusion
  have h₁ := hform hg
  dsimp only at h₁
  rw [eU, hSU, hPU, eT] at h₁
  have hsum : |∑ k, (⟪q.lineVec none (smallInside_angular q hg k), S₀ (Q u)⟫_ℝ -
      ⟪q.lineVec i (smallInside_angular q hf k), q.directionalBasicTest τ S₀ u⟫_ℝ)| ≤
        3 * (6 * (Λ * s) * N ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => eA k).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_sub_distrib] at hsum
  have hn : ‖Q u + Q c‖ ≤ U + D * (q.ε / q.K) * Φ := (norm_add_le _ _).trans (add_le_add
    ((hQn u).trans ((norm_lineVec_cut_le hFx).trans hU)) ((hQn c).trans
      ((norm_radialCut_mul_le hD hF).trans (mul_le_mul_of_nonneg_left hΦ (by positivity)))))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    (mul_nonneg q.eps_pos.le hθ))
  have hN₂ : 0 ≤ Λ * s * N ^ 2 := by positivity
  rw [leadPairing]
  set A := ⟪q.lineVec i (q.small_outerField_inside hu (some none)), q.directionalBasicTest τ S₀ u⟫_ℝ
  set B := ∑ k, ⟪q.lineVec none (smallInside_angular q hg k), S₀ (Q u)⟫_ℝ
  set C := ∑ k, ⟪q.lineVec i (smallInside_angular q hf k), q.directionalBasicTest τ S₀ u⟫_ℝ
  set W := σ * ⟪smallMul (smallLineMeasure q.S) hb (Q u), Q u⟫_ℝ
  have e₃ : q.ε * (A + 1 / 4 * C) + W = (q.ε * (A + 1 / 4 * B) + W) - q.ε * (1 / 4 * (B - C)) := by
      ring
  change |q.ε * (A + 1 / 4 * C) + W| ≤ _
  rw [e₃]
  refine (abs_sub _ _).trans (add_le_add h₂ ?_)
  rw [abs_mul, abs_of_pos q.eps_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  refine mul_le_mul_of_nonneg_left ?_ q.eps_pos.le
  linarith only [hsum, hN₂]

end JoinedParams

end NLW
