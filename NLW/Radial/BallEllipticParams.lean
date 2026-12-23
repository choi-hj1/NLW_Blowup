module

public import NLW.Radial.BallEllipticJoined
public import NLW.Radial.BallEllipticSlots
public import NLW.Radial.JoinedLinearDefsMeasure

import all NLW.Radial.Asymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The elliptic estimate for the ball operator of the joined problem

Section 5.5, the elliptic part of (5.44), for the operator `JoinedParams.ballOperator` on smooth
fields on the ball and for the weights `JoinedParams.ballWeight`. All words in the torus derivatives
and the frame, of length at most `m`, of `f`, `∂_τ f` and `E_i f` on `{κ ≥ a K}` are bounded, with a
polynomial loss, by the tangential words of the first-order quantities and by the words of length at
most `m - 1` of `L_b f` on `{κ ≥ b K}`, `1 / 4 ≤ b < a`. There are two versions. In the first the
torus derivatives are the letters. In the second only the single derivative `Ω · ∂_Θ` occurs. The
localization exponent `N₀` is arbitrary for each small `ε`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The two coordinate directions of the torus. -/
@[expose] def ballCoordinate (i : Fin 2) : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1)

theorem smallBallLetter_ballCoordinate (S : ℝ) : smallBallLetter ballCoordinate S = joinedBallLetter S :=
  smallBallLetter_coordinate S

theorem ballFrameLetter_ballCoordinate : ballFrameLetter ballCoordinate = joinedLinearBallLetter :=
  ballFrameLetter_coordinate

theorem smallBallLetter_time (Ω : ℝ × ℝ) (S : ℝ) :
    smallBallLetter (fun _ : Unit => Ω) S = ballTimeLetter Ω S := by
  funext j
  rcases j with i | i
  · change joinedAffineDerivation (Ω, 0) 0 = joinedAffineDerivation ((1 : ℝ)⁻¹ • Ω, 0) 0
    rw [inv_one, one_smul]
  · rfl

private theorem torusLetter_timeField {T : Type*} (t : T → ℝ × ℝ) (ε : ℝ) (Ω : ℝ × ℝ) (a : T) (f : Ball) :
    ballTorusLetter t a (ballTimeField ε Ω f) = ballTimeField ε Ω (ballTorusLetter t a f) :=
  smallTorusField_comm (t a) (ε⁻¹ • Ω) f

namespace JoinedParams

theorem ballWeight_eq (q : JoinedParams) (i : Option UnitSphere) :
    q.ballWeight i = ballLocalWeight q.ε q.N₀ joinedBallCutoff i := by
  cases i <;> rfl

theorem isBallAngularCutoff_joinedBallCutoff : IsBallAngularCutoff joinedBallCutoff :=
  isControlledBallCutoff_joinedBallCutoff.choose_spec.toIsBallAngularCutoff

theorem measurable_ballWeight (q : JoinedParams) (i : Option UnitSphere) :
    Measurable (q.ballWeight i) := by
  rw [q.ballWeight_eq]
  exact measurable_ballLocalWeight _ _ isBallAngularCutoff_joinedBallCutoff i

/-- The radius `J / ε` is at least one and at least `sinh ξ` on `{κ ≥ κ₀}`, `κ₀ ≥ 1`. -/
private theorem radius_le (q : JoinedParams) (hε : q.ε ≤ 1 / 3)
    (hlog : |Real.log (1 / (q.α * (q.ε ^ 2 * q.ℓ))) - 1 / q.ε| ≤ q.α) {κ₀ : ℝ} (hκ : 1 ≤ κ₀) :
    1 ≤ q.S ∧ Real.sinh (radialXi q.α q.L κ₀) ≤ q.S := by
  have hε₀ := q.eps_pos
  have hL := q.L_pos
  have hα := q.alpha_pos
  have hx₁ : 1 ≤ radialXi q.α q.L 1 := by
    have h₁ : 3 ≤ 1 / q.ε := (le_div_iff₀ hε₀).mpr (by linarith only [hε])
    have h₂ := (abs_le.mp hlog).1
    have h₃ := q.alpha_lt
    change 1 ≤ Real.log (1 / (q.α * (q.ε ^ 2 * q.ℓ) * 1)) / 2
    rw [mul_one]
    linarith only [h₁, h₂, h₃]
  have hs₀ : 1 ≤ Real.sinh (radialXi q.α q.L 1) :=
    hx₁.trans (Real.self_le_sinh_iff.mpr (zero_le_one.trans hx₁))
  have hS : Real.sinh (radialXi q.α q.L 1) ≤ q.S := by
    change _ ≤ Real.sinh (radialXi q.α (q.ε ^ 2 * q.ℓ) 1) / q.ε
    exact le_div_self (zero_le_one.trans hs₀) hε₀ (hε.trans (by norm_num))
  refine ⟨hs₀.trans hS, le_trans (Real.sinh_le_sinh.mpr ?_) hS⟩
  unfold radialXi
  have hp : 0 < q.α * q.L := mul_pos hα hL
  refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) zero_le_two
  exact one_div_le_one_div_of_le (by rw [mul_one]; exact hp) (mul_le_mul_of_nonneg_left hκ hp.le)

/-- The elliptic estimate for one system of letters, for a given parameter. -/
private theorem field_le {T : Type} [Fintype T] {t : T → ℝ × ℝ} {m c : ℕ} {C₁ C₂ : ℝ} (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂) (h₁ : ∀ {σ : Measure (ℝ × ℝ)} {w : Space → ℝ}, Measurable w → ∀ (R S : ℝ)
      (t : T → ℝ × ℝ) {D : Derivation ℝ Ball Ball},
      (∀ a f, ballTorusLetter t a (D f) = D (ballTorusLetter t a f)) → ∀ f : Ball,
        ballFieldIntegral σ w R t D m f ≤
          ENNReal.ofReal C₁ * ballFullIntegral σ w R D (smallBallLetter t S) m f)
    (h₂ : ∀ {σ : Measure (ℝ × ℝ)} {w : Space → ℝ}, Measurable w → ∀ {R S : ℝ}, 1 ≤ S →
      Real.sinh R ≤ S → ∀ (t : T → ℝ × ℝ) (h : Ball), ballSourceIntegral σ w R (smallBallLetter t S) m h ≤
        ENNReal.ofReal C₂ * ballFrameIntegral σ w R t (m - 1) h)
    (q : JoinedParams) (hε : C₁ * C₂ ≤ q.ε⁻¹) {σ : Measure (ℝ × ℝ)} (i : Option UnitSphere)
    {R R' : ℝ} (hS : 1 ≤ q.S) (hR' : Real.sinh R' ≤ q.S) {f : Ball}
    (h : ballFullIntegral σ (q.ballWeight i) R (ballTimeField q.ε q.Ω) (smallBallLetter t q.S) m f ≤
      ENNReal.ofReal (q.ε⁻¹ ^ c) * (ballTangentialIntegral σ (q.ballWeight i) R'
        (ballTimeField q.ε q.Ω) (smallBallLetter t q.S) m f +
          ballSourceIntegral σ (q.ballWeight i) R' (smallBallLetter t q.S) m (q.ballOperator f))) :
    ballFieldIntegral σ (q.ballWeight i) R t (ballTimeField q.ε q.Ω) m f ≤
      ENNReal.ofReal (q.ε⁻¹ ^ (c + 1)) * (ballTangentialIntegral σ (q.ballWeight i) R'
        (ballTimeField q.ε q.Ω) (smallBallLetter t q.S) m f +
          ballFrameIntegral σ (q.ballWeight i) R' t (m - 1) (q.ballOperator f)) := by
  have hw := q.measurable_ballWeight i
  have hi : 0 ≤ q.ε⁻¹ := (inv_pos.mpr q.eps_pos).le
  have h₀ : 0 ≤ C₁ := zero_le_one.trans hC₁
  have h₃ := h₂ (σ := σ) hw hS hR' t (q.ballOperator f)
  set A := ballTangentialIntegral σ (q.ballWeight i) R' (ballTimeField q.ε q.Ω)
    (smallBallLetter t q.S) m f
  set B := ballFrameIntegral σ (q.ballWeight i) R' t (m - 1) (q.ballOperator f)
  refine (h₁ hw R q.S t (torusLetter_timeField t q.ε q.Ω) f).trans ?_
  have h₄ : A + ballSourceIntegral σ (q.ballWeight i) R' (smallBallLetter t q.S) m (q.ballOperator f) ≤
      ENNReal.ofReal C₂ * (A + B) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hC₂)) h₃
  refine (mul_le_mul_right (h.trans (mul_le_mul_right h₄ _)) _).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h₀,
    ← ENNReal.ofReal_mul (mul_nonneg h₀ (pow_nonneg hi c))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc
    _ = q.ε⁻¹ ^ c * (C₁ * C₂) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hε (pow_nonneg hi c)).trans_eq (pow_succ _ _).symm

/-- What holds for all small `ε` in the elliptic estimate of the ball operator. -/
private theorem eventually_level (m : ℕ) : ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {a b : ℝ}, 1 / 4 ≤ b → b < a →
    ∀ M : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) →
        M ≤ q.ε⁻¹ ∧ 1 ≤ q.S ∧ Real.sinh (radialXi q.α q.L (b * q.K)) ≤ q.S ∧
        ∀ (σ : Measure (ℝ × ℝ)) (i : Option UnitSphere) {J : Type} [Fintype J]
          (Y : J → Derivation ℝ Ball Ball) (c' : J → ℝ),
          IsBallLetterSystem q.ballOperator (ballTimeField q.ε q.Ω) Y c' (q.ε⁻¹ ^ 3) → ∀ f : Ball,
            ballFullIntegral σ (q.ballWeight i) (radialXi q.α q.L (a * q.K)) (ballTimeField q.ε q.Ω)
              Y m f ≤ ENNReal.ofReal (q.ε⁻¹ ^ c) *
                (ballTangentialIntegral σ (q.ballWeight i) (radialXi q.α q.L (b * q.K))
                  (ballTimeField q.ε q.Ω) Y m f +
                ballSourceIntegral σ (q.ballWeight i) (radialXi q.α q.L (b * q.K)) Y m
                  (q.ballOperator f)) := by
  obtain ⟨c, hc⟩ := eventually_ball_level_estimate m
  refine ⟨c, fun {ℓ} hℓ {a b} hb hab M => ?_⟩
  have hK : Tendsto radialCut (𝓝[>] 0) atTop := tendsto_radialCut_atTop
  filter_upwards [hc hℓ hb hab, eventually_joinedActual_rounding hℓ, hK.eventually_ge_atTop 4,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop M,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with ε hε hround hK₄ hM hε₃
  rintro pexp hodd hp q rfl rfl hα
  obtain ⟨hα₀, hα₁, h₁, h₂⟩ := hround pexp hodd hp
  rw [← hα] at hα₀ hα₁ h₁ h₂
  have hbK : 1 ≤ b * q.K := by
    have h₃ : 4 ≤ q.K := hK₄
    nlinarith only [h₃, hb]
  obtain ⟨hS, hR⟩ := radius_le q hε₃.2.le h₂ hbK
  refine ⟨hM, hS, hR, fun σ i {J} _ Y c' hs f => ?_⟩
  rw [q.ballWeight_eq]
  exact hε q.α hα₀ hα₁ h₁ h₂ q.v q.slope q.isBallProfile σ q.N₀ isBallAngularCutoff_joinedBallCutoff
    (fun s => (joinedBallCutoff_mem_Icc s).2) i Y c' q.Ω hs f

/-- Section 5.5, the elliptic part of (5.44), for the operator `L_b` of the joined problem. For all
small `ε`, every admissible odd exponent and all parameters `q` with these data, the words of length
at most `m` in the torus derivatives and the frame of `f`, `∂_τ f` and `E_i f` on `{κ ≥ a K}` are
bounded in the weighted square integral by `ε ^ (-c)` times the square integrals on `{κ ≥ b K}`, `1
/ 4 ≤ b < a`, of `Y^b f, ∇ Y^b f, ∂_τ Y^b f`, `|b| ≤ m`, where `Y` are the torus derivatives and the
rotations divided by `J / ε`, and of the words of length at most `m - 1` of `L_b f`. The exponent
`c` depends only on `m`. The bound is uniform in `N₀`, the center `i` of the weight and the measure
`σ` in the torus variables. -/
theorem eventually_ball_field_le (m : ℕ) : ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {a b : ℝ}, 1 / 4 ≤ b →
    b < a → ∀ Ω₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp →
      |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ →
        q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        ∀ (σ : Measure (ℝ × ℝ)) (i : Option UnitSphere) (f : Ball),
          ballFieldIntegral σ (q.ballWeight i) (radialXi q.α q.L (a * q.K)) ballCoordinate
            (ballTimeField q.ε q.Ω) m f ≤ ENNReal.ofReal (q.ε⁻¹ ^ c) *
              (ballTangentialIntegral σ (q.ballWeight i) (radialXi q.α q.L (b * q.K))
                (ballTimeField q.ε q.Ω) (joinedBallLetter q.S) m f +
              ballFrameIntegral σ (q.ballWeight i) (radialXi q.α q.L (b * q.K)) ballCoordinate
                (m - 1) (q.ballOperator f)) := by
  obtain ⟨c, hc⟩ := eventually_level m
  obtain ⟨C₁, hC₁, h₁⟩ := exists_ballFieldIntegral_le (Fin 2) m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_ballSourceIntegral_pred_le (Fin 2) m
  refine ⟨c + 1, fun {ℓ} hℓ {a b} hb hab Ω₀ => ?_⟩
  filter_upwards [hc hℓ hb hab (C₁ * C₂ + Ω₀ ^ 2)] with ε hε
  intro pexp hodd hp q hqε hqℓ hqα hΩ σ i f
  obtain ⟨hM, hS, hR, h⟩ := hε pexp hodd hp q hqε hqℓ hqα
  have hi : 0 < q.ε⁻¹ := inv_pos.mpr q.eps_pos
  have h₀ : 0 ≤ C₁ * C₂ := mul_nonneg (zero_le_one.trans hC₁) (zero_le_one.trans hC₂)
  have hs₀ := isBallLetterSystem_torus q.isBallProfile q.α q.ε q.S hΩ
  have hs : IsBallLetterSystem q.ballOperator (ballTimeField q.ε q.Ω) (joinedBallLetter q.S)
      (ballTorusCoefficient q.ε q.Ω) (q.ε⁻¹ ^ 3) :=
    ⟨hs₀.comm, hs₀.time, hs₀.coeff.trans ((mul_le_mul_of_nonneg_left
      (show Ω₀ ^ 2 ≤ q.ε⁻¹ by linarith only [hM, h₀]) (sq_nonneg _)).trans_eq (pow_succ _ _).symm)⟩
  have h₃ := h σ i (joinedBallLetter q.S) _ hs f
  rw [← smallBallLetter_ballCoordinate] at h₃ ⊢
  exact field_le hC₁ hC₂ h₁ h₂ q (by linarith only [hM, sq_nonneg Ω₀]) i hS hR h₃

/-- The version of `eventually_ball_field_le` in which the only derivative in the torus variables,
in the letters, the norms and the source, is `Ω · ∂_Θ = ε ∂_τ`. No bound for `Ω` is needed. This is
the form for the exterior problem, where the two torus derivatives are not controlled separately. -/
theorem eventually_ball_field_time_le (m : ℕ) : ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {a b : ℝ}, 1 / 4 ≤ b →
    b < a → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp →
      |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ →
        q.α = 2 / ((pexp : ℝ) - 1) →
        ∀ (σ : Measure (ℝ × ℝ)) (i : Option UnitSphere) (f : Ball),
          ballFieldIntegral σ (q.ballWeight i) (radialXi q.α q.L (a * q.K)) (fun _ : Unit => q.Ω)
            (ballTimeField q.ε q.Ω) m f ≤ ENNReal.ofReal (q.ε⁻¹ ^ c) *
              (ballTangentialIntegral σ (q.ballWeight i) (radialXi q.α q.L (b * q.K))
                (ballTimeField q.ε q.Ω) (ballTimeLetter q.Ω q.S) m f +
              ballFrameIntegral σ (q.ballWeight i) (radialXi q.α q.L (b * q.K)) (fun _ : Unit => q.Ω)
                (m - 1) (q.ballOperator f)) := by
  obtain ⟨c, hc⟩ := eventually_level m
  obtain ⟨C₁, hC₁, h₁⟩ := exists_ballFieldIntegral_le Unit m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_ballSourceIntegral_pred_le Unit m
  refine ⟨c + 1, fun {ℓ} hℓ {a b} hb hab => ?_⟩
  filter_upwards [hc hℓ hb hab (C₁ * C₂)] with ε hε
  intro pexp hodd hp q hqε hqℓ hqα σ i f
  obtain ⟨hM, hS, hR, h⟩ := hε pexp hodd hp q hqε hqℓ hqα
  have hi : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).mpr q.eps_lt_one.le
  have hs₀ := isBallLetterSystem_time q.isBallProfile q.α q.ε q.S q.Ω
  have hs : IsBallLetterSystem q.ballOperator (ballTimeField q.ε q.Ω) (ballTimeLetter q.Ω q.S)
      (ballTimeCoefficient q.ε) (q.ε⁻¹ ^ 3) :=
    ⟨hs₀.comm, hs₀.time, hs₀.coeff.trans (pow_le_pow_right₀ hi (by norm_num))⟩
  have h₃ := h σ i (ballTimeLetter q.Ω q.S) _ hs f
  rw [← smallBallLetter_time] at h₃ ⊢
  exact field_le hC₁ hC₂ h₁ h₂ q hM i hS hR h₃

end JoinedParams

end NLW
