module

public import NLW.Radial.JoinedLinearOrderRates
import NLW.Radial.JoinedHighOrderActualJets
import NLW.Radial.JoinedHighOrderActualCoefficients
import NLW.Radial.PrincipalSmallEnergyBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The change of variables on the outer interval below the interface

(5.4), for the proof of Lemma 6.2. For all small `ε` and `3 / 4 < κ < 1.5 K` the ratio `R_b`, the
derivative of the phase and the logarithmic derivative of the amplitude are written through the
principal coefficient `P_b`. The last two carry a factor `α`, and all of these functions have
derivatives in `x` of any fixed order bounded by a power of `ε⁻¹`. The identities with the actual
`R_b` and `v` are in `SeedLinearizedRadial`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The conditions at a point `x` with `3 / 4 < κ < 1.5 K` under which the change of variables is
bounded. -/
structure SeedTrialOpFar (m : ℕ) (q : JoinedParams) (x : ℝ) : Prop where
  range : JoinedLinearOrderRange q
  lower : 3 / 4 < 1 + q.ε * x
  upper : 1 + q.ε * x < 3 / 2 * q.K
  two_K_le : 2 * q.K ≤ q.ε⁻¹
  L_le : q.L * q.K ≤ 1 / 2
  scale : q.α * q.L * (2 * q.K) ≤ 1 / 2
  P_le : ∀ i ≤ m, |iteratedDeriv i (joinedOuterP q.ε q.ℓ q.α q.v) x| ≤ 1 / 2
  P_lower : q.ε ^ 3 ≤ joinedOuterP q.ε q.ℓ q.α q.v x

/-- For all small `ε` the conditions hold at every point with `3 / 4 < κ < 1.5 K`. -/
theorem eventually_seedTrialOpFar (m : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) →
        ∀ x : ℝ, 3 / 4 < 1 + q.ε * x → 1 + q.ε * x < 3 / 2 * q.K → SeedTrialOpFar m q x := by
  have hc : 0 < min 1 (ℓ / 16) := lt_min one_pos (by positivity)
  filter_upwards [eventually_joinedLinearOrderRange hℓ, eventually_joinedActual_rounding hℓ,
    eventually_joinedOuterCoefficientBounds m 3 hℓ (show (0 : ℝ) < 1 / 2 by norm_num),
    tendsto_mul_radialCut_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    Ioo_mem_nhdsGT hc] with ε hrange hround hcoef hK hLK hεc
  rintro pexp hodd hp q rfl rfl hα x hx₁ hx₂
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hround pexp hodd hp
  rw [← hα] at h₁ h₂ h₃ h₄
  have hb := hcoef q.α h₁ h₂ h₃ h₄ q.v q.slope
  have hε := q.eps_pos
  refine ⟨hrange pexp hodd hp q rfl rfl hα, hx₁, hx₂, ?_, hLK.le, ?_, fun i hi => ?_, ?_⟩
  · have h₅ : q.ε * q.K < 1 / 2 := hK
    rw [← one_div, le_div_iff₀ hε]
    linarith only [h₅, mul_comm q.ε q.K]
  · have h₅ : q.L * q.K < 1 / 2 := hLK
    have h₆ := mul_le_mul q.alpha_lt.le h₅.le (mul_pos q.L_pos q.K_pos).le (by norm_num)
    linarith only [h₆]
  · refine (hb.P_le x i hi).trans (mul_le_of_le_one_right (by norm_num) ?_)
    exact pow_le_one₀ hε.le q.eps_lt_one.le
  · refine le_trans ?_ (hb.P_lower x)
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hεc.2.le (sq_nonneg _)

/-- The scaled coordinate `κ = 1 + ε x`. -/
@[expose] noncomputable def seedTrialOpFarHeight (q : JoinedParams) (x : ℝ) : ℝ := 1 + q.ε * x

/-- The coefficient `A_b = P_b / κ`. -/
@[expose] noncomputable def seedTrialOpFarA (q : JoinedParams) (x : ℝ) : ℝ :=
  joinedOuterP q.ε q.ℓ q.α q.v x * (seedTrialOpFarHeight q x)⁻¹

/-- The slope `v` in terms of `A_b`. -/
@[expose] noncomputable def seedTrialOpFarSlope (q : JoinedParams) (x : ℝ) : ℝ :=
  √((1 - seedTrialOpFarA q x) * (1 + 2 * q.α - seedTrialOpFarA q x)⁻¹)

/-- The ratio `R_b = (1 - v) / (α κ)` without the division by `α`. -/
@[expose] noncomputable def seedTrialOpFarRatio (q : JoinedParams) (x : ℝ) : ℝ :=
  2 * ((seedTrialOpFarHeight q x)⁻¹ *
    ((1 + 2 * q.α - seedTrialOpFarA q x)⁻¹ * (1 + seedTrialOpFarSlope q x)⁻¹))

/-- The derivative of the phase divided by `α`. -/
@[expose] noncomputable def seedTrialOpFarTurn (q : JoinedParams) (x : ℝ) : ℝ :=
  (2 * √(1 + 2 * q.α) * (1 + √(1 + 2 * q.α))⁻¹ -
    (1 + 2 * q.α) * (seedTrialOpFarHeight q x * seedTrialOpFarRatio q x)) *
      (1 / 2 * (joinedOuterP q.ε q.ℓ q.α q.v x)⁻¹)

/-- The logarithmic derivative of the amplitude divided by `-α`. -/
@[expose] noncomputable def seedTrialOpFarGrowth (q : JoinedParams) (x : ℝ) : ℝ :=
  q.ε * (2 * q.L * (seedTrialOpFarHeight q x * (1 - q.α * q.L * seedTrialOpFarHeight q x)⁻¹) +
    q.α * (3 - 2 * q.α) * (1 + radialConjugationB q.α)⁻¹) *
      (1 / 2 * (joinedOuterP q.ε q.ℓ q.α q.v x)⁻¹)

namespace SeedTrialOpFar

variable {m : ℕ} {q : JoinedParams} {x : ℝ} (h : SeedTrialOpFar m q x)

include h

theorem two_le_inv : 2 ≤ q.ε⁻¹ := (by norm_num : (2 : ℝ) ≤ 4).trans h.range.four_le_inv

omit h in
theorem of_le {k : ℕ} (h : SeedTrialOpFar m q x) (hk : k ≤ m) : SeedTrialOpFar k q x :=
  ⟨h.range, h.lower, h.upper, h.two_K_le, h.L_le, h.scale, fun i hi => h.P_le i (hi.trans hk), h.P_lower⟩

theorem height_pos : 0 < seedTrialOpFarHeight q x := by
  have := h.lower
  unfold seedTrialOpFarHeight
  linarith only [this]

theorem height_le : seedTrialOpFarHeight q x ≤ q.ε⁻¹ := by
  have h₁ := h.upper
  have h₂ := h.two_K_le
  have h₃ := q.K_pos
  unfold seedTrialOpFarHeight
  linarith only [h₁, h₂, h₃]

theorem A_le : seedTrialOpFarA q x ≤ 2 / 3 := by
  have h₁ := h.P_le 0 (Nat.zero_le _)
  rw [iteratedDeriv_zero] at h₁
  have h₂ := (le_abs_self _).trans h₁
  have h₃ := h.lower
  rw [seedTrialOpFarA, ← div_eq_mul_inv, div_le_iff₀ h.height_pos, seedTrialOpFarHeight]
  linarith only [h₂, h₃]

theorem A_pos : 0 < seedTrialOpFarA q x :=
  mul_pos ((pow_pos q.eps_pos 3).trans_le h.P_lower) (inv_pos.2 h.height_pos)

theorem small_scale : q.α * q.L * seedTrialOpFarHeight q x ≤ 1 / 2 := by
  refine (mul_le_mul_of_nonneg_left ?_ (mul_pos q.alpha_pos q.L_pos).le).trans h.scale
  have h₁ := h.upper
  have h₃ := q.K_pos
  unfold seedTrialOpFarHeight
  linarith only [h₁, h₃]

theorem gap_ge : 1 / 3 ≤ 1 + 2 * q.α - seedTrialOpFarA q x := by
  linarith only [h.A_le, q.alpha_pos]

theorem gap_le : 1 + 2 * q.α - seedTrialOpFarA q x ≤ 2 := by
  linarith only [h.A_pos, q.alpha_lt]

theorem slope_mem : 0 < seedTrialOpFarSlope q x ∧ seedTrialOpFarSlope q x ≤ 1 := by
  have h₁ := h.A_le
  have h₂ := h.gap_ge
  have h₃ : 0 < 1 + 2 * q.α - seedTrialOpFarA q x := by linarith only [h₂]
  refine ⟨Real.sqrt_pos.2 (mul_pos (by linarith only [h₁]) (inv_pos.2 h₃)), ?_⟩
  refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  rw [one_pow, ← div_eq_mul_inv, div_le_one h₃]
  linarith only [q.alpha_pos]

/-- The ratio `R_b` is bounded below by a multiple of `1 / κ`. -/
theorem ratio_ge : 1 / 2 * (seedTrialOpFarHeight q x)⁻¹ ≤ seedTrialOpFarRatio q x := by
  have h₁ : (1 / 2 : ℝ) ≤ (1 + 2 * q.α - seedTrialOpFarA q x)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by linarith only [h.gap_ge])]
    simpa using h.gap_le
  have h₂ : (1 / 2 : ℝ) ≤ (1 + seedTrialOpFarSlope q x)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by linarith only [h.slope_mem.1])]
    have := h.slope_mem.2
    norm_num
    linarith only [this]
  have h₃ := mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁])
  have h₄ := mul_le_mul_of_nonneg_left h₃ (inv_pos.2 h.height_pos).le
  unfold seedTrialOpFarRatio
  linarith only [h₄]

theorem ratio_pos : 0 < seedTrialOpFarRatio q x :=
  (mul_pos (by norm_num) (inv_pos.2 h.height_pos)).trans_le h.ratio_ge

theorem growth_nonneg : 0 ≤ seedTrialOpFarGrowth q x := by
  have h₁ := h.small_scale
  have h₂ := h.height_pos
  have h₃ := q.alpha_pos
  have h₄ := q.alpha_lt
  have h₅ := q.eps_pos
  have h₆ := q.L_pos
  have h₇ : 0 < joinedOuterP q.ε q.ℓ q.α q.v x := (pow_pos q.eps_pos 3).trans_le h.P_lower
  have h₈ : 0 ≤ radialConjugationB q.α :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith only [h₄])
  have h₉ : 0 < 1 - q.α * q.L * seedTrialOpFarHeight q x := by linarith only [h₁]
  have h₁₀ : 0 < 3 - 2 * q.α := by linarith only [h₄]
  unfold seedTrialOpFarGrowth
  positivity

end SeedTrialOpFar

section Poly

private theorem two_le {k : ℕ} : ∀ q x, SeedTrialOpFar k q x → 2 ≤ q.ε⁻¹ :=
  fun _ _ h => h.two_le_inv

private theorem poly_const (n k : ℕ) {c : JoinedParams → ℝ} (hc : ∀ q, |c q| ≤ 4) :
    JoinedLinearOrderPoly n (SeedTrialOpFar k) fun q _ => c q :=
  .const (a := 1) fun q x h => by
    rw [pow_one]
    exact (hc q).trans h.range.four_le_inv

theorem seedTrialOpFarPoly_height (n k : ℕ) :
    JoinedLinearOrderPoly n (SeedTrialOpFar k) seedTrialOpFarHeight := by
  refine ⟨1, fun q x h => ?_⟩
  rw [pow_one]
  refine ⟨contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id), fun i _ => ?_⟩
  have ht := h.two_le_inv
  have h₁ : deriv (seedTrialOpFarHeight q) = fun _ => q.ε := by
    funext y
    unfold seedTrialOpFarHeight
    simp
  rcases i with _ | i
  · rw [iteratedDeriv_zero, abs_of_pos h.height_pos]
    exact h.height_le
  · rw [iteratedDeriv_succ', h₁, iteratedDeriv_const]
    split_ifs
    · rw [abs_of_pos q.eps_pos]
      linarith only [q.eps_lt_one, ht]
    · rw [abs_zero]
      exact zero_le_two.trans ht

theorem seedTrialOpFarPoly_height_inv (n k : ℕ) :
    JoinedLinearOrderPoly n (SeedTrialOpFar k) fun q x => (seedTrialOpFarHeight q x)⁻¹ :=
  (seedTrialOpFarPoly_height n k).inv two_le (b := 1) fun q x h => by
    rw [pow_one, abs_of_pos h.height_pos, seedTrialOpFarHeight]
    linarith only [h.lower, h.range.eps_le]

theorem seedTrialOpFarPoly_principal (n : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar n)
    fun q x => joinedOuterP q.ε q.ℓ q.α q.v x :=
  ⟨0, fun q x h => ⟨q.contDiff_outerP.contDiffAt, fun i hi => (h.P_le i hi).trans (by
    rw [pow_zero]
    norm_num)⟩⟩

theorem seedTrialOpFarPoly_principal_inv (n : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar n)
    fun q x => (joinedOuterP q.ε q.ℓ q.α q.v x)⁻¹ :=
  (seedTrialOpFarPoly_principal n).inv two_le (b := 3) fun _ _ h => h.P_lower.trans (le_abs_self _)

theorem seedTrialOpFarPoly_A (n : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar n) seedTrialOpFarA :=
  (seedTrialOpFarPoly_principal n).mul two_le (seedTrialOpFarPoly_height_inv n n)

private theorem abs_alpha (q : JoinedParams) : |1 + 2 * q.α| ≤ 4 := by
  rw [abs_of_pos (by linarith only [q.alpha_pos])]
  linarith only [q.alpha_lt]

private theorem poly_gap_inv (n : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar n)
    fun q x => (1 + 2 * q.α - seedTrialOpFarA q x)⁻¹ :=
  ((poly_const n n abs_alpha).sub two_le (seedTrialOpFarPoly_A n)).inv two_le (b := 1)
    fun q x h => by
      refine le_trans ?_ (le_abs_self _)
      rw [pow_one]
      linarith only [h.gap_ge, h.range.eps_le]

theorem seedTrialOpFarPoly_slope (n : ℕ) :
    JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1)) seedTrialOpFarSlope := by
  refine (((poly_const (n + 1) (n + 1) (c := fun _ => 1) fun _ => by norm_num).sub two_le
    (seedTrialOpFarPoly_A (n + 1))).mul two_le (poly_gap_inv (n + 1))).sqrt two_le (b := 2)
      fun q x h => ?_
  have h₃ : 0 < 1 + 2 * q.α - seedTrialOpFarA q x := by linarith only [h.gap_ge]
  rw [← div_eq_mul_inv, le_div_iff₀ h₃]
  have h₄ : q.ε ^ 2 ≤ 1 / 16 := by nlinarith only [h.range.eps_le, q.eps_pos]
  have h₅ := mul_le_mul h₄ h.gap_le h₃.le (by norm_num)
  linarith only [h₅, h.A_le]

theorem seedTrialOpFarPoly_ratio (n : ℕ) :
    JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1)) seedTrialOpFarRatio := by
  have h₁ : JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1)) fun q x =>
      (1 + seedTrialOpFarSlope q x)⁻¹ :=
    ((poly_const n (n + 1) (c := fun _ => 1) fun _ => by norm_num).add two_le
      (seedTrialOpFarPoly_slope n)).inv two_le (b := 0) fun q x h => by
        rw [pow_zero]
        exact (le_add_of_nonneg_right h.slope_mem.1.le).trans (le_abs_self _)
  exact (poly_const n (n + 1) (c := fun _ => 2) fun _ => by norm_num).mul two_le
    ((seedTrialOpFarPoly_height_inv n (n + 1)).mul two_le ((poly_gap_inv (n + 1)).of_succ.mul
      two_le h₁))

private theorem poly_half_inv (n : ℕ) : JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1))
    fun q x => 1 / 2 * (joinedOuterP q.ε q.ℓ q.α q.v x)⁻¹ :=
  (poly_const n (n + 1) (c := fun _ => 1 / 2) fun _ => by norm_num [abs_of_pos]).mul two_le
    (seedTrialOpFarPoly_principal_inv (n + 1)).of_succ

private theorem abs_sqrt_le (q : JoinedParams) : √(1 + 2 * q.α) ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  linarith only [q.alpha_lt]

theorem seedTrialOpFarPoly_turn (n : ℕ) :
    JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1)) seedTrialOpFarTurn := by
  refine ((poly_const n (n + 1) (c := fun q => 2 * √(1 + 2 * q.α) * (1 + √(1 + 2 * q.α))⁻¹)
    fun q => ?_).sub two_le ((poly_const n (n + 1) abs_alpha).mul two_le
      ((seedTrialOpFarPoly_height n (n + 1)).mul two_le (seedTrialOpFarPoly_ratio n)))).mul two_le
        (poly_half_inv n)
  have h₀ := Real.sqrt_nonneg (1 + 2 * q.α)
  rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith only [h₀]

theorem seedTrialOpFarPoly_growth (n : ℕ) :
    JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1)) seedTrialOpFarGrowth := by
  have hL (q : JoinedParams) (x : ℝ) (h : SeedTrialOpFar (n + 1) q x) : q.α * q.L ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left h.range.four_le_K (mul_pos q.alpha_pos q.L_pos).le
    linarith only [h₁, h.scale, mul_pos q.alpha_pos q.L_pos]
  have hinv : JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1)) fun q x =>
      (1 - q.α * q.L * seedTrialOpFarHeight q x)⁻¹ := by
    refine ((poly_const n (n + 1) (c := fun _ => 1) fun _ => by norm_num).sub two_le
      ((JoinedLinearOrderPoly.const (c := fun q => q.α * q.L) (a := 0) fun q x h => ?_).mul two_le
        (seedTrialOpFarPoly_height n (n + 1)))).inv two_le (b := 1) fun q x h => ?_
    · rw [pow_zero, abs_of_pos (mul_pos q.alpha_pos q.L_pos)]
      exact hL q x h
    · refine le_trans ?_ (le_abs_self _)
      rw [pow_one]
      linarith only [h.small_scale, h.range.eps_le]
  have hc : JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1)) fun q _ =>
      q.α * (3 - 2 * q.α) * (1 + radialConjugationB q.α)⁻¹ := by
    refine poly_const n (n + 1) fun q => ?_
    have h₃ := q.alpha_pos
    have h₄ := q.alpha_lt
    have h₈ : 0 ≤ radialConjugationB q.α :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith only [h₄])
    have h₁₀ : 0 < 3 - 2 * q.α := by linarith only [h₄]
    rw [abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith only [h₈]))).trans ?_
    nlinarith only [h₃, h₄]
  have hL₂ : JoinedLinearOrderPoly n (SeedTrialOpFar (n + 1)) fun q _ => 2 * q.L := by
    refine .const (a := 1) fun q x h => ?_
    have h₁ : q.L * q.K ≤ q.ε⁻¹ := h.L_le.trans (h.two_le_inv.trans' (by norm_num))
    rw [pow_one, abs_of_pos (mul_pos two_pos q.L_pos)]
    have h₂ := mul_le_mul_of_nonneg_left h.range.four_le_K q.L_pos.le
    linarith only [h₁, h₂, q.L_pos]
  refine (((JoinedLinearOrderPoly.const (c := fun q => q.ε) (a := 0) fun q x h => ?_).mul two_le
    ((hL₂.mul two_le ((seedTrialOpFarPoly_height n (n + 1)).mul two_le hinv)).add two_le hc))).mul
      two_le (poly_half_inv n)
  rw [pow_zero, abs_of_pos q.eps_pos]
  exact q.eps_lt_one.le

end Poly

end NLW
