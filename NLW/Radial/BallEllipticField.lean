module

public import NLW.Radial.BallEllipticOrder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interior estimate of order `m` for the operator `L_b`

Section 5.5 (the elliptic part of (5.44)). For the actual radial solution and all small `ε`, the
derivatives `∇^i ∂_τ^n Y^b f` with `i + n + |b| ≤ m + 1`, `|b| ≤ m`, on a hyperbolic ball are
bounded in square integral by `Y^b f, ∇ Y^b f, ∂_τ Y^b f`, `|b| ≤ m`, and `∇^i Y^b L_b f`, `i + |b|
< m`, on a larger ball, with a loss `ε ^ (-c)`. The exponent `c` depends only on `m`. The weight is
comparable with a constant `W` at distance one, and the measure in the torus variables is arbitrary.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

private theorem slice_equation {J : Type*} [Fintype J] {v : ℝ → ℝ} (hv : IsBallProfile v)
    {α ε : ℝ} {Ω : ℝ × ℝ} {Y : J → Derivation ℝ Ball Ball} {c : J → ℝ} {A : ℝ}
    (h : IsBallLetterSystem (ballActualOperator hv α ε Ω) (ballTimeField ε Ω) Y c A) (u : Ball)
    (θ : ℝ × ℝ) (n : ℕ) (x : Space) :
    ballChartOperator α v 0 (ballSlice ((ballTimeField ε Ω)^[n] u) θ)
      (ballSlice ((ballTimeField ε Ω)^[n + 1] u) θ) (ballSlice ((ballTimeField ε Ω)^[n + 2] u) θ) x =
      ballSlice ((ballTimeField ε Ω)^[n] (ballActualOperator hv α ε Ω u)) θ x := by
  rw [h.iterate_comm, ballSlice_actualOperator, Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem measurable_sum_integrand {w : Space → ℝ} (hw : Measurable w) (s : Finset ℕ)
    (j : ℕ → ℕ) (u : ℕ → Ball) : Measurable fun z : Cell => ENNReal.ofReal (w z.2) *
      ∑ i ∈ s, ballJetSq (j i) (ballSlice (u i) z.1) z.2 :=
  (hw.comp measurable_snd).ennreal_ofReal.mul
    (Finset.measurable_fun_sum s fun i _ => (continuous_ballJetSq_slice (u i) (j i)).measurable)

private theorem aemeasurable_sum {w : Space → ℝ} (hw : Measurable w) (s : Finset ℕ) (j : ℕ → ℕ)
    (u : ℕ → Ball) (θ : ℝ × ℝ) {μ : Measure Space} : AEMeasurable (fun x => ENNReal.ofReal (w x) *
      ∑ i ∈ s, ballJetSq (j i) (ballSlice (u i) θ) x) μ :=
  ((measurable_sum_integrand hw s j u).comp measurable_prodMk_left).aemeasurable

private theorem aemeasurable_sum_integral {w : Space → ℝ} (hw : Measurable w) (s : Finset ℕ)
    (j : ℕ → ℕ) (u : ℕ → Ball) {R : ℝ} {σ : Measure (ℝ × ℝ)} :
    AEMeasurable (fun θ => ∫⁻ x in hyperbolicChartClosedBall 0 R, ENNReal.ofReal (w x) *
      ∑ i ∈ s, ballJetSq (j i) (ballSlice (u i) θ) x ∂hyperbolicChartVolume) σ :=
  (measurable_sum_integrand hw s j u).lintegral_prod_right'.aemeasurable

/-- Section 5.5, the elliptic part of (5.44) for one smooth field `u` on the ball: the derivatives
`∇^i ∂_τ^n u`, `i + n ≤ M`, are bounded by those with `i ≤ 1` and by `∇^i ∂_τ^n L_b u`, `i + n + 2 ≤
M`. -/
theorem eventually_ball_field_estimate (M : ℕ) :
    ∃ q : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, ∀ hα : 0 < α, α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α → ∀ v : ℝ → ℝ, ∀ hv : IsActualRadialSlope α v,
          ∀ (σ : Measure (ℝ × ℝ)) (w : Space → ℝ) (W : ℝ), Measurable w → 0 ≤ W →
            (∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x') →
          ∀ R R' : ℝ, R + ε ≤ R' → R' ≤ radialXi α L K + 1 →
          ∀ {J : Type} [Fintype J] (Y : J → Derivation ℝ Ball Ball) (c : J → ℝ) (A : ℝ) (Ω : ℝ × ℝ),
            let P := ballActualOperator (hv.isBallProfile hα) α ε Ω
            let D := ballTimeField ε Ω
            IsBallLetterSystem P D Y c A → ∀ u : Ball,
              ballFamilyIntegral σ w R D M u ≤ ENNReal.ofReal (W ^ 2 * ε⁻¹ ^ q) *
                (∑ n ∈ range (M + 1), ballJetIntegral σ w R' (min 1 (M - n)) (D^[n] u) +
                  ∑ n ∈ range (M - 1), ballJetIntegral σ w R' (M - 2 - n) (D^[n] (P u))) := by
  obtain ⟨q, hq⟩ := eventually_ball_interior_estimate M
  refine ⟨q, fun {ℓ} hℓ => ?_⟩
  filter_upwards [hq hℓ] with ε hε
  intro L K α hα hα₁ hround hlog v hv σ w W hw hW hwW R R' hR hR' J _ Y c A Ω P D hs u
  rw [ballFamilyIntegral, ballJetIntegral_sum hw, ballJetIntegral_sum hw, ballJetIntegral_sum hw]
  rw [← lintegral_add_left' (aemeasurable_sum_integral hw _ _ _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => ?_
  have h₁ := hε α hα hα₁ hround hlog v hv w W hW hwW R R' hR hR'
    (fun n => ballSlice (D^[n] u) θ) (fun n => ballSlice (D^[n] (P u)) θ)
    (fun n => contDiff_ballSlice _ θ) (fun n => contDiff_ballSlice _ θ)
    (fun n x => slice_equation (hv.isBallProfile hα) hs u θ n x)
  refine h₁.trans_eq ?_
  rw [← lintegral_add_left' (aemeasurable_sum hw _ _ _ θ)]
  refine congrArg _ (lintegral_congr fun x => ?_)
  rw [familyDataSq, mul_add]

private theorem one_order_le {J : Type} [Fintype J] {Y : J → Derivation ℝ Ball Ball} {D : Derivation ℝ Ball Ball}
    {P : Ball →ₗ[ℝ] Ball} {c : J → ℝ} {A : ℝ} (hs : IsBallLetterSystem P D Y c A) (hA : 1 ≤ A)
    {σ : Measure (ℝ × ℝ)} {w : Space → ℝ} (hw : Measurable w) {R R' : ℝ} {m k : ℕ} (hk : k ≤ m)
    {B : ℝ≥0∞} (h : ∀ u : Ball, ballFamilyIntegral σ w R D (m + 1 - k) u ≤ B *
      (∑ n ∈ range (m + 1 - k + 1), ballJetIntegral σ w R' (min 1 (m + 1 - k - n)) (D^[n] u) +
        ∑ n ∈ range (m + 1 - k - 1), ballJetIntegral σ w R' (m + 1 - k - 2 - n) (D^[n] (P u))))
    (f : Ball) : ballWordSum Y (ballFamilyIntegral σ w R D (m + 1 - k)) k f ≤
      B * (2 * (m + 1) * ENNReal.ofReal A ^ m *
        (ballTangentialIntegral σ w R' D Y m f + ballSourceIntegral σ w R' Y m (P f))) := by
  refine (ballWordSum_mono Y h k f).trans ?_
  rw [ballWordSum_const_mul]
  refine mul_le_mul_right ?_ _
  have h₁ : ballWordSum Y (fun u =>
      ∑ n ∈ range (m + 1 - k + 1), ballJetIntegral σ w R' (min 1 (m + 1 - k - n)) (D^[n] u) +
        ∑ n ∈ range (m + 1 - k - 1), ballJetIntegral σ w R' (m + 1 - k - 2 - n) (D^[n] (P u))) k f =
      ballWordSum Y (fun u => ∑ n ∈ range (m + 1 - k + 1),
        ballJetIntegral σ w R' (min 1 (m + 1 - k - n)) (D^[n] u)) k f +
      ballWordSum Y (fun u => ∑ n ∈ range (m + 1 - k - 1),
        ballJetIntegral σ w R' (m + 1 - k - 2 - n) (D^[n] (P u))) k f := Finset.sum_add_distrib
  rw [h₁]
  refine (add_le_add (word_base_le hs hA hw hk f) (word_source_le hs hA hw f)).trans ?_
  set T := ballTangentialIntegral σ w R' D Y m f
  set S := ballSourceIntegral σ w R' Y m (P f)
  calc
    _ ≤ 2 * (ENNReal.ofReal A ^ m * T) * (m + 1) + 2 * (ENNReal.ofReal A ^ m * S * (m + 1)) :=
      add_le_add le_rfl (le_mul_of_one_le_left zero_le one_le_two)
    _ = _ := by ring

/-- Section 5.5, the elliptic part of (5.44), for every smooth field `f` on the ball. The letters
`Y_j` commute with `L_b`, and `∂_τ` is a linear combination of them with coefficients of square sum
at most `ε ^ (-3)`. The derivatives `∇^i ∂_τ^n Y^b f` with `i + n + |b| ≤ m + 1`, `|b| ≤ m`, on the
ball of radius `R` are bounded in square integral by `Y^b f, ∇ Y^b f, ∂_τ Y^b f`, `|b| ≤ m`, and by
`∇^i Y^b L_b f`, `i + |b| < m`, on the ball of radius `R'`, for `R + ε ≤ R' ≤ ξ_K + 1`. The loss is
`W ^ 2 ε ^ (-q)`, where `q` depends only on `m`. The weight has to be comparable with constant `W`
at distance one. -/
theorem eventually_ball_order_estimate (m : ℕ) :
    ∃ q : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, ∀ hα : 0 < α, α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α → ∀ v : ℝ → ℝ, ∀ hv : IsActualRadialSlope α v,
          ∀ (σ : Measure (ℝ × ℝ)) (w : Space → ℝ) (W : ℝ), Measurable w → 0 ≤ W →
            (∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x') →
          ∀ R R' : ℝ, R + ε ≤ R' → R' ≤ radialXi α L K + 1 →
          ∀ {J : Type} [Fintype J] (Y : J → Derivation ℝ Ball Ball) (c : J → ℝ) (Ω : ℝ × ℝ),
            let P := ballActualOperator (hv.isBallProfile hα) α ε Ω
            let D := ballTimeField ε Ω
            IsBallLetterSystem P D Y c (ε⁻¹ ^ 3) → ∀ f : Ball,
              ballFullIntegral σ w R D Y m f ≤ ENNReal.ofReal (W ^ 2 * ε⁻¹ ^ q) *
                (ballTangentialIntegral σ w R' D Y m f + ballSourceIntegral σ w R' Y m (P f)) := by
  choose q hq using fun M : ℕ => eventually_ball_field_estimate M
  let Q := ∑ M ∈ range (m + 2), q M
  refine ⟨Q + 3 * m + 1, fun {ℓ} hℓ => ?_⟩
  have h₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [(Finset.eventually_all (range (m + 2))).mpr fun M _ => hq M hℓ, h₀,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop (2 * (m + 1) * (m + 1))] with ε hε hε₀ hεm
  intro L K α hα hα₁ hround hlog v hv σ w W hw hW hwW R R' hR hR' J _ Y c Ω P D hs f
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hε₁ : 1 ≤ ε⁻¹ := le_trans (by nlinarith only [hm₀]) hεm
  have hA : 1 ≤ ε⁻¹ ^ 3 := one_le_pow₀ hε₁
  set T := ballTangentialIntegral σ w R' D Y m f
  set S := ballSourceIntegral σ w R' Y m (P f)
  have h₁ : ∀ k ∈ range (m + 1), ballWordSum Y (ballFamilyIntegral σ w R D (m + 1 - k)) k f ≤
      ENNReal.ofReal (W ^ 2 * ε⁻¹ ^ Q) * (2 * (m + 1) * ENNReal.ofReal (ε⁻¹ ^ 3) ^ m * (T + S)) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    refine one_order_le hs hA hw (by omega) (fun u => ?_) f
    refine (hε (m + 1 - k) (Finset.mem_range.mpr (by omega)) α hα hα₁ hround hlog v hv σ w W hw hW
      hwW R R' hR hR' Y c _ Ω hs u).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hε₁ ?_) (sq_nonneg W)
    exact Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  refine (Finset.sum_le_card_nsmul _ _ _ h₁).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  have h₂ : ((m + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (W ^ 2 * ε⁻¹ ^ Q) *
      (2 * (m + 1) * ENNReal.ofReal (ε⁻¹ ^ 3) ^ m * (T + S))) =
      ENNReal.ofReal (2 * (m + 1) * (m + 1) * (W ^ 2 * ε⁻¹ ^ Q * (ε⁻¹ ^ 3) ^ m)) * (T + S) := by
    have h₃ : ((m : ℝ≥0∞) + 1) = ENNReal.ofReal ((m : ℝ) + 1) := by
      rw [ENNReal.ofReal_add hm₀ zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    have h₄ : ENNReal.ofReal (2 * (m + 1) * (m + 1) * (W ^ 2 * ε⁻¹ ^ Q * (ε⁻¹ ^ 3) ^ m)) =
        2 * (m + 1) * (m + 1) * (ENNReal.ofReal (W ^ 2 * ε⁻¹ ^ Q) * ENNReal.ofReal (ε⁻¹ ^ 3) ^ m) := by
      rw [ENNReal.ofReal_mul (p := 2 * ((m : ℝ) + 1) * (m + 1)) (by positivity),
        ENNReal.ofReal_mul (p := 2 * ((m : ℝ) + 1)) (by positivity),
        ENNReal.ofReal_mul (p := (2 : ℝ)) zero_le_two,
        ENNReal.ofReal_mul (p := W ^ 2 * ε⁻¹ ^ Q) (by positivity),
        ENNReal.ofReal_pow (p := ε⁻¹ ^ 3) (by positivity), ← h₃, ENNReal.ofReal_ofNat]
    rw [h₄, Nat.cast_add, Nat.cast_one]
    ring
  rw [h₂]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc
    _ ≤ ε⁻¹ * (W ^ 2 * ε⁻¹ ^ Q * (ε⁻¹ ^ 3) ^ m) := mul_le_mul_of_nonneg_right hεm (by positivity)
    _ = _ := by ring

end NLW
