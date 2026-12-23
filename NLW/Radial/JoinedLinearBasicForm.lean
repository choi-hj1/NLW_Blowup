module

public import NLW.Radial.JoinedLinearBasicField

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The wave form on the averaged cut-off field

Proposition 5.7, step 3 of the proof, (5.41), and Lemma 5.5. The form bound of the lemma is stated
for smooth functions with weight one, in terms of `∂ₓ P₁`, which is `ε W` up to a smaller error. It
is applied to `Π_τ (√ρ χ F)`. The operator `S₀` (`𝒬` in the lemma) and the coefficient do not see
the derivative of the cutoff `χ`, the averages commute with the derivatives, and the conjugation of
the angular derivatives by `√ρ` costs the logarithmic gradient of the weight. The result is that `ε`
times the pairing of the leading terms `∂_Ω (χ F_x) + (1/4) Σ X_k² (χ F)` with the averaged test
cancels, for `σ₀ = j₀ + 1/2`, the form `σ₀ ⟨(∂ₓ P₁) Π_τ u, Π_τ u⟩` up to two errors: the error `ε θ
(U + D (ε / K) Φ)²` from the assumed form bound `BasicWaveForm`, and the error `5 ε Λ s N²` from the
conjugation by the weight. Here `U`, `Φ`, `N` bound weighted norms of `F_x`, of `F` and of first
derivatives, `D` bounds the derivative of the cutoff and `s` is the size of `S₀`. The estimate
assumes `JoinedLinearOrderRange q`, `ε ≤ 1/16`, `|τ| ≤ 1` and `Λ ≤ 1`.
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

theorem smallInside_angular (q : JoinedParams) {g : Smooth} (hg : SmallInside g) (k : Fin 3) :
    SmallInside (q.outerField (some (some k)) (q.outerField (some (some k)) g)) :=
  q.small_outerField_inside (q.small_outerField_inside hg _) _

/-- The form bound of Lemma 5.5, multiplied by `ε` and by a number `σ`, which is `j₀ + 1/2` in
(5.41): for smooth periodic `g` which vanish for large `|x|`, with `U = g_x`, the number `ε (∂_Ω U +
(1/4) Δ_* g, S₀ U) + σ ((∂ₓ P₁) U, U)` is at most `ε θ ‖U‖²`. The lemma gives `θ = |σ| (C / √N +
o(1))`, with `C` independent of `N`. -/
@[expose] def BasicWaveForm (q : JoinedParams) {P₁ : Smooth} {p : ℝ}
    (hb : SmallBounded (smallLineFun (joinedSmoothRadial P₁)) p) (σ θ : ℝ)
    (S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)) : Prop :=
  ∀ ⦃g : Smooth⦄ (hg : SmallInside g),
    let U := q.lineVec none (q.small_outerField_inside hg none)
    |q.ε * (⟪q.lineVec none (q.small_outerField_inside (q.small_outerField_inside hg none)
        (some none)), S₀ U⟫_ℝ + 1 / 4 * ∑ k, ⟪q.lineVec none (smallInside_angular q hg k), S₀ U⟫_ℝ) +
      σ * ⟪smallMul (smallLineMeasure q.S) hb U, U⟫_ℝ| ≤ q.ε * θ * ‖U‖ ^ 2

section Average

variable {i : Option UnitSphere} {g : Smooth}

theorem basicRoot_none_mul (g : Smooth) : q.basicRoot none * g = g := by
  refine Subtype.ext <| funext fun z => ?_
  change Real.sqrt 1 * (g : Outer → ℝ) z = _
  rw [Real.sqrt_one, one_mul]

private theorem root_fixed {l : SmallDirection} (hl : l = none ∨ l = some none) :
    q.outerField l (q.basicRoot i) = 0 := by
  have h (v : Outer) (hv : v.2.2 = 0) : joinedAffineDerivation v 0 (q.basicRoot i) = 0 := by
    refine Subtype.ext <| funext fun z => ?_
    change fderiv ℝ (q.basicRoot i : Outer → ℝ) z (v + 0) = 0
    rw [add_zero]
    have h₁ : HasDerivAt (fun t : ℝ => (q.basicRoot i : Outer → ℝ) (z + t • v))
        (fderiv ℝ (q.basicRoot i : Outer → ℝ) z v) 0 := by
      have h₂ := ((joinedSmoothAlgebra_contDiff (q.basicRoot i)).differentiable (by simp)
        (z + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)
      rw [zero_smul, add_zero, one_smul] at h₂
      exact h₂
    refine h₁.unique ((hasDerivAt_const (0 : ℝ) ((q.basicRoot i : Outer → ℝ) z)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_))
    change Real.sqrt (q.basicRho i (z.2.2 + t • v.2.2)) = Real.sqrt (q.basicRho i z.2.2)
    rw [hv, smul_zero, add_zero]
  rcases hl with rfl | rfl
  · exact h _ rfl
  · change q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) _ + q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) _ = 0
    have h₁ : joinedSmoothLetter q.S (Sum.inl 0) (q.basicRoot i) = 0 := h _ rfl
    have h₂ : joinedSmoothLetter q.S (Sum.inl 1) (q.basicRoot i) = 0 := h _ rfl
    rw [h₁, h₂, smul_zero, smul_zero, add_zero]

theorem average_outerField (l : SmallDirection) (g : Smooth) :
    q.outerField l (joinedLinearOuterAverage q.S τ g) =
      joinedLinearOuterAverage q.S τ (q.outerField l g) := by
  rcases l with _ | _ | k
  · exact joinedLinearOuterAverage_radial q.S_pos τ g
  · change q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) _ + q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) _ =
      joinedLinearOuterAverage q.S τ (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) g +
        q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) g)
    rw [joinedLinearOuterAverage_letter q.S_pos, joinedLinearOuterAverage_letter q.S_pos, map_add,
      map_smul, map_smul]
  · exact joinedLinearOuterAverage_letter q.S_pos τ (Sum.inr k) g

/-- The average on `L²` and the average of smooth functions, with a derivative along `∂ₓ` or `∂_Ω`.
-/
theorem lineVec_average_deriv (hτ : |τ| ≤ 1) {l : SmallDirection} (hl : l = none ∨ l = some none)
    (hg : SmallInside g) (h : SmallInside (q.outerField l (joinedLinearOuterAverage q.S τ
      (q.basicRoot i * g)))) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    q.lineVec none h = smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
      (q.lineVec i (q.small_outerField_inside hg l)) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  rw [smallUnitAverage_lineVec hτ]
  refine lineVec_congr _ _ ?_
  rw [average_outerField, Derivation.leibniz, root_fixed hl, smul_zero, add_zero, smul_eq_mul]

/-- The averaged operator `S₀` does not see functions which vanish near its support. -/
theorem BasicWaveOperator.off_average (h : q.BasicWaveOperator s S₀) (hq : JoinedLinearOrderRange q)
    (hτ : |τ| ≤ 1) (hg : SmallInside g) (h₀ : ∀ z : Outer,
      z.1 ∈ Icc (-(3 / 4) / q.ε - 1) ((3 / 4 * q.K - 1) / q.ε + 1) → (g : Outer → ℝ) z = 0) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    S₀ (smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ) (q.lineVec i hg)) = 0 := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  rw [smallUnitAverage_lineVec hτ hg]
  refine h.off _ fun z hz => outerAverage_eq_zero hq hτ (fun w hw => ?_) hz
  change _ * (g : Outer → ℝ) w = 0
  rw [h₀ w hw, mul_zero]

end Average

/-- The cutoff is constant near the support of `S₀`. -/
theorem radial_cut_eq_zero_wave (hq : JoinedLinearOrderRange q) (hε : q.ε ≤ 1 / 16) {z : Outer}
    (hz : z.1 ∈ Icc (-(3 / 4) / q.ε - 1) ((3 / 4 * q.K - 1) / q.ε + 1)) :
    (joinedSmoothRadial q.cut : Outer → ℝ) z = 0 := by
  have hε₀ := q.eps_pos
  have hK := hq.four_le_K
  have h₁ := mul_le_mul_of_nonneg_left hz.1 hε₀.le
  have h₂ := mul_le_mul_of_nonneg_left hz.2 hε₀.le
  have h₃ : q.ε * (-(3 / 4) / q.ε - 1) = -(3 / 4) - q.ε := by field_simp
  have h₄ : q.ε * ((3 / 4 * q.K - 1) / q.ε + 1) = 3 / 4 * q.K - 1 + q.ε := by field_simp
  rw [h₃] at h₁
  rw [h₄] at h₂
  refine (hasDerivAt_joinedLinearRadial q.cut z.1 z.2).unique
    ((hasDerivAt_const z.1 (1 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (sub_one_lt z.1) (lt_add_one z.1)] with x hx
  have h₅ := mul_lt_mul_of_pos_left hx.1 hε₀
  have h₆ := mul_lt_mul_of_pos_left hx.2 hε₀
  exact q.basicProfile_eq_one (by linarith) (by linarith)

variable {i : Option UnitSphere} {F : Smooth} {Λ : ℝ}

/-- The leading terms of the outer operator on the cut-off field. -/
@[expose] noncomputable def leadPairing (q : JoinedParams) (i : Option UnitSphere)
    (hF : F ∈ smallPeriodic) (z : Lp ℝ 2 (smallLineMeasure q.S)) : ℝ :=
  ⟪q.lineVec i (q.small_outerField_inside (basicCut_mul_outerInside q
    (radial_mem_smallPeriodic hF)).small (some none)), z⟫_ℝ +
      1 / 4 * ∑ k, ⟪q.lineVec i (smallInside_angular q (basicCut_mul_outerInside q hF).small k), z⟫_ℝ

/-- Proposition 5.7, step 3 of the proof: `ε` times the pairing of the leading terms with the
averaged test cancels the form of the large term. The number `N` bounds the weighted norms of the
field and its first derivatives; its square appears with the logarithmic gradient `Λ` of the weight
only. -/
theorem abs_leadPairing_add_form_le (hq : JoinedLinearOrderRange q) (hε : q.ε ≤ 1 / 16)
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
    let Q := smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
    |q.ε * q.leadPairing i hF (q.averagedTest τ S₀ (q.cutRadial i hF)) +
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
  have hQs := (joinedBasicAverage_unit (S := q.S) (τ := τ) smallShellProfile q.Ω hν hτ none).symm
  have hQn := norm_smallUnitAverage_apply_le (S := q.S) (τ := τ)
    (ν := smallCayleyLaw q.S_pos τ) smallShellProfile
  have hFx := radial_mem_smallPeriodic hF
  let u := q.cutRadial i hF
  let hf := (basicCut_mul_outerInside q hF).small
  let hu := (basicCut_mul_outerInside q hFx).small
  let hc := radialCut_mul_inside q hF
  let c := q.lineVec i hc
  let hg := (hf.mul_left (q.basicRoot_periodic i)).outerAverage q.S τ
  have hzero : ∀ z : Outer, z.1 ∈ Icc (-(3 / 4) / q.ε - 1) ((3 / 4 * q.K - 1) / q.ε + 1) →
      (joinedSmoothRadial q.cut * F : Outer → ℝ) z = 0 := fun z hz => by
    change (joinedSmoothRadial q.cut : Outer → ℝ) z * _ = 0
    rw [radial_cut_eq_zero_wave hq hε hz, zero_mul]
  -- the radial derivative of the averaged field
  have eU : q.lineVec none (q.small_outerField_inside hg none) = Q u + Q c := by
    refine (lineVec_average_deriv hτ (Or.inl rfl) hf _).trans ?_
    rw [← map_add, ← lineVec_add hu hc]
    exact congrArg Q (lineVec_congr _ _ (radial_cut_mul F))
  have hSc : S₀ (Q c) = 0 := hS.off_average hq hτ hc hzero
  have hSU : S₀ (Q u + Q c) = S₀ (Q u) := by rw [map_add, hSc, add_zero]
  have hPc : smallMul (smallLineMeasure q.S) hb (Q c) = 0 :=
    smallMul_average_eq_zero hq hτ hb (radial_mem_smallPeriodic hP) (radialSupport_radial hs) hc
      fun z hz => by
        change (joinedSmoothRadial q.cut : Outer → ℝ) z * _ = 0
        rw [radial_cut_eq_zero hq hz, zero_mul]
  have hPU : ⟪smallMul (smallLineMeasure q.S) hb (Q u + Q c), Q u + Q c⟫_ℝ =
      ⟪smallMul (smallLineMeasure q.S) hb (Q u), Q u⟫_ℝ := by
    rw [map_add, hPc, add_zero, inner_add_right, smallMul_symm hb (Q u) (Q c), hPc, inner_zero_right,
      add_zero]
  -- the time derivative
  have eT : ⟪q.lineVec none (q.small_outerField_inside (q.small_outerField_inside hg none)
      (some none)), S₀ (Q u)⟫_ℝ = ⟪q.lineVec i (q.small_outerField_inside hu (some none)),
        q.averagedTest τ S₀ u⟫_ℝ := by
    have h₁ : SmallInside (q.outerField (some none) (joinedSmoothRadial q.cut * F)) :=
      q.small_outerField_inside hc _
    have e₁ : q.lineVec none (q.small_outerField_inside (q.small_outerField_inside hg none)
        (some none)) = Q (q.lineVec i (q.small_outerField_inside hu (some none))) + Q (q.lineVec i h₁) := by
      have h₂ := q.small_outerField_inside (q.small_outerField_inside hf none) (some none)
      have e₂ : q.outerField (some none) (q.outerField none (joinedLinearOuterAverage q.S τ
          (q.basicRoot i * (q.cut * F)))) = joinedLinearOuterAverage q.S τ (q.basicRoot i *
            q.outerField (some none) (q.outerField none (q.cut * F))) := by
        rw [average_outerField, average_outerField, Derivation.leibniz, root_fixed (Or.inl rfl),
          smul_zero, add_zero, smul_eq_mul, Derivation.leibniz, root_fixed (Or.inr rfl), smul_zero,
          add_zero, smul_eq_mul]
      rw [lineVec_congr _ ((h₂.mul_left (q.basicRoot_periodic i)).outerAverage q.S τ) e₂,
        ← smallUnitAverage_lineVec hτ h₂, ← map_add,
        ← lineVec_add (q.small_outerField_inside hu (some none)) h₁]
      refine congrArg Q (lineVec_congr _ _ ?_)
      rw [← map_add]
      exact congrArg _ (radial_cut_mul F)
    have h₂ : S₀ (Q (q.lineVec i h₁)) = 0 := by
      refine hS.off_average hq hτ h₁ fun z hz => ?_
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
    rw [e₁, inner_add_left, ← hS.smallTest.symm (Q (q.lineVec i h₁)), h₂, inner_zero_left, add_zero, hQs]
    rfl
  -- the angular derivatives
  have eA (k : Fin 3) : |⟪q.lineVec none (smallInside_angular q hg k), S₀ (Q u)⟫_ℝ -
      ⟪q.lineVec i (smallInside_angular q hf k), q.averagedTest τ S₀ u⟫_ℝ| ≤ 6 * (Λ * s) * N ^ 2 := by
    let hrf := hf.mul_left (q.basicRoot_periodic i)
    have h₁ := smallInside_angular q hrf k
    have e₁ : q.lineVec none (smallInside_angular q hg k) = Q (q.lineVec none h₁) := by
      rw [smallUnitAverage_lineVec hτ h₁]
      refine lineVec_congr _ _ ?_
      rw [basicRoot_none_mul, average_outerField, average_outerField]
    rw [e₁, hQs]
    change |⟪q.lineVec none h₁, q.averagedTest τ S₀ u⟫_ℝ - _| ≤ _
    rw [← inner_sub_left]
    have hgrad : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S (q.basicRho none) y‖ ≤ 1 / 3 :=
      norm_outerLogWeightGradient_one_le
    have hd : flowDeriv (smallOuterFlow q.S q.Ω (some (some k))).lpFlow 0
        (q.cutRotation i hF k + rotationWeight hΛ k (q.cutField i hF)) (q.lineVec none h₁) := by
      have h₂ := rotation_lineVec hgrad (q.small_outerField_inside hrf (some (some k))) k
      have h₃ := (joinedBasicGeometry_deriv q.Ω (some (some k)) _ _).1 h₂
      rwa [lineVec_rotation_root hΛ hf k] at h₃
    have ht := hS.averagedTest hτ
    refine abs_inner_weight_commutator_le ht.norm_le (ht.comm (some (some k))) (ht.comm none)
      (norm_rotationWeight_le hΛ hΛ₀ k) (rotationWeight_deriv hΛ k) hΛ₁ hd
      (rotation_lineVec hΛ (q.small_outerField_inside hf (some (some k))) k) (radial_cutField hF)
      (rotation_lineVec hΛ hu k) (radial_cutRotation hF k) ?_ ?_ ?_ ?_ ?_
    · exact (norm_lineVec_cut_le hF).trans (hΦ.trans (by nlinarith))
    · refine (norm_add_le _ _).trans ((add_le_add ((norm_lineVec_cut_le hFx).trans hU)
        ((norm_radialCut_mul_le hD hF).trans (mul_le_mul (mul_le_of_le_one_right hD₀ hεK) hΦ
          (apply_nonneg _ _) hD₀))).trans hUN)
    · exact (norm_cutRotation_le hF k).trans ((le_mul_of_one_le_left (apply_nonneg _ _) hD₁).trans (hG k))
    · exact (norm_lineVec_cut_le hFx).trans (hU.trans (by nlinarith))
    · exact (norm_radialCut_mul_le hD (q.small_outerField_periodic hF (some (some k)))).trans ((mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hD₀ hεK) (apply_nonneg _ _)).trans (hG k))
  -- conclusion
  have h₁ := hform hg
  dsimp only at h₁
  rw [eU, hSU, hPU, eT] at h₁
  have hsum : |∑ k, (⟪q.lineVec none (smallInside_angular q hg k), S₀ (Q u)⟫_ℝ -
      ⟪q.lineVec i (smallInside_angular q hf k), q.averagedTest τ S₀ u⟫_ℝ)| ≤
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
  set A := ⟪q.lineVec i (q.small_outerField_inside hu (some none)), q.averagedTest τ S₀ u⟫_ℝ
  set B := ∑ k, ⟪q.lineVec none (smallInside_angular q hg k), S₀ (Q u)⟫_ℝ
  set C := ∑ k, ⟪q.lineVec i (smallInside_angular q hf k), q.averagedTest τ S₀ u⟫_ℝ
  set W := σ * ⟪smallMul (smallLineMeasure q.S) hb (Q u), Q u⟫_ℝ
  have e₃ : q.ε * (A + 1 / 4 * C) + W = (q.ε * (A + 1 / 4 * B) + W) - q.ε * (1 / 4 * (B - C)) := by ring
  change |q.ε * (A + 1 / 4 * C) + W| ≤ _
  rw [e₃]
  refine (abs_sub _ _).trans (add_le_add h₂ ?_)
  rw [abs_mul, abs_of_pos q.eps_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  refine mul_le_mul_of_nonneg_left ?_ q.eps_pos.le
  linarith only [hsum, hN₂]

end JoinedParams

end NLW
