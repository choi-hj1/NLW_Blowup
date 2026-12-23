module

public import NLW.Radial.SmallProductTransferVolume

import all NLW.Radial.Asymptotic
import NLW.Radial.JoinedLinearBallVolume
import NLW.Radial.SmallProductBallWeight
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted integrals over the overlap in the two representations

Proposition 5.8, step 2 of the proof (the two representations on the overlap). For an interval
`[x_c, b]` of the outer variable inside `κ < 1.7 K` the weighted integral over the outer interval of
a function of the point of the ball, of period one in the torus variables, is at most `C ε ^ (-c)`
times its weighted integral over the ball `κ ≥ K`, and the weighted integral over the ball of a
function which vanishes at `κ > κ(b)` is at most a constant times the one over the outer interval.
The conditions on `ε` are collected in `SmallTransferRange` and hold for all small `ε`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell

/-- The conditions on `ε` under which the two representations are compared to order `m`. -/
structure SmallTransferRange (m : ℕ) (q : JoinedParams) : Prop where
  good : ∀ x ∈ q.clampInterval, JoinedLinearOrderGood (m + 1) q x
  two_le : ∀ x ∈ q.clampInterval, 2 ≤ q.xi x
  alpha_le : q.α ≤ q.ε ^ 4 / 100
  L_le : q.L * q.K ≤ 1 / 2

/-- The conditions hold for all small `ε`. -/
theorem eventually_smallTransferRange (m : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) →
        SmallTransferRange m q := by
  have hc : 0 < Real.exp (-4) / 2 := by positivity
  filter_upwards [eventually_joinedLinearOrderGood (m + 1) hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 4,
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (gt_mem_nhds hc)] with ε hgood hpow hLK
  rintro pexp hodd hp q rfl rfl hα
  refine ⟨fun x hx => hgood pexp hodd hp q rfl rfl hα x hx, fun x hx => ?_,
    hα.trans_le (hpow pexp hodd hp), ?_⟩
  swap
  · have h₁ : q.L * q.K < Real.exp (-4) / 2 := hLK
    have h₂ : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith only [h₁, h₂]
  have hκ := ((hgood pexp hodd hp q rfl rfl hα x hx).kappa_bounds).2
  have h₁ : q.L * q.K < Real.exp (-4) / 2 := hLK
  have hpos : 0 < q.α * q.L * q.kappa x := mul_pos (mul_pos q.alpha_pos q.L_pos) (q.kappa_pos x)
  have h₂ : q.α * q.L * q.kappa x ≤ Real.exp (-4) := by
    have h₃ := mul_le_mul_of_nonneg_left hκ q.L_pos.le
    have h₄ : q.α * (q.L * q.kappa x) ≤ 1 * (q.L * q.kappa x) := mul_le_mul_of_nonneg_right
      (q.alpha_lt.le.trans (by norm_num)) (mul_pos q.L_pos (q.kappa_pos x)).le
    linarith only [h₁, h₃, h₄, show q.α * q.L * q.kappa x = q.α * (q.L * q.kappa x) by ring]
  have h₃ := Real.log_le_log hpos h₂
  rw [Real.log_exp] at h₃
  change 2 ≤ Real.log (1 / (q.α * q.L * q.kappa x)) / 2
  rw [one_div, Real.log_inv]
  linarith only [h₃]

namespace JoinedParams

variable {q : JoinedParams} {b : ℝ}

theorem kappa_of_right_le {x : ℝ} (hx : x ∈ q.clampInterval) (h : q.right ≤ x) :
    q.K ≤ q.kappa x ∧ q.kappa x ≤ 17 / 10 * q.K := by
  rw [kappa_eq_of_mem hx]
  have h₁ := (div_le_iff₀ q.eps_pos).1 (show (q.K - 1) / q.ε ≤ x from h)
  exact ⟨by linarith only [h₁, mul_comm x q.ε], (q.mem_clampInterval.1 hx).2.le⟩

/-- On the ball side of the interface the hyperbolic radius is close to its value there. -/
theorem xi_of_right_le {x : ℝ} (hx : x ∈ q.clampInterval) (h : q.right ≤ x) :
    q.xi x ≤ q.xiCut ∧ q.xiCut ≤ q.xi x + 1 / 2 := by
  obtain ⟨h₁, h₂⟩ := kappa_of_right_le hx h
  have hK := q.K_pos
  have hκ := q.kappa_pos x
  have hp := mul_pos q.alpha_pos q.L_pos
  have h₃ (s : ℝ) (hs : 0 < s) : radialXi q.α q.L s = -(Real.log (q.α * q.L) + Real.log s) / 2 := by
    rw [radialXi, one_div, Real.log_inv, Real.log_mul hp.ne' hs.ne']
  have h₄ : Real.log (q.kappa x) ≤ Real.log q.K + 7 / 10 := by
    have h₅ := Real.log_le_sub_one_of_pos (div_pos hκ hK)
    rw [Real.log_div hκ.ne' hK.ne'] at h₅
    have h₆ : q.kappa x / q.K ≤ 17 / 10 := (div_le_iff₀ hK).2 h₂
    linarith only [h₅, h₆]
  have h₅ := Real.log_le_log hK h₁
  rw [JoinedParams.xi, xiCut, h₃ _ hκ, h₃ _ hK]
  constructor <;> linarith only [h₄, h₅]

private theorem ballWeight_center {x : ℝ} (h : 2 ≤ q.xi x) (y ω : UnitSphere) :
    q.ballWeight (some y) (q.radius x • (ω : Space)) =
      (1 + (q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xi x)) ^ 2 * ‖(ω : Space) - y‖ ^ 2)⁻¹ := by
  have hr := q.radius_pos x
  have hn : ‖q.radius x • (ω : Space)‖ = q.radius x := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 ω.2, mul_one, Real.norm_of_nonneg hr.le]
  have ha : Real.arsinh (q.radius x) = q.xi x := Real.arsinh_sinh _
  have hψ : joinedBallCutoff (q.xi x) = 1 := isBallAngularCutoff_joinedBallCutoff.one _ h
  change (1 + q.ε ^ (2 * q.N₀) * joinedBallCutoff (Real.arsinh ‖q.radius x • (ω : Space)‖) *
    Real.exp ((2 - 2 * q.ε ^ 3) * Real.arsinh ‖q.radius x • (ω : Space)‖) *
      ‖‖q.radius x • (ω : Space)‖⁻¹ • q.radius x • (ω : Space) - y‖ ^ 2)⁻¹ = _
  rw [hn, ha, hψ, inv_smul_smul₀ hr.ne', mul_one, mul_pow, ← pow_mul, mul_comm q.N₀ 2,
    ← Real.exp_natCast_mul]
  congr 5
  push_cast
  ring

/-- The two weights at corresponding points on the ball side of the interface. -/
theorem outerWeight_le_ballWeight (i : Option UnitSphere) {x : ℝ} (hx : x ∈ q.clampInterval)
    (h : q.right ≤ x) (h₂ : 2 ≤ q.xi x) (ω : UnitSphere) :
    q.outerWeight i (0, ω) ≤ q.ballWeight i (q.radius x • (ω : Space)) ∧
      q.ballWeight i (q.radius x • (ω : Space)) ≤ 4 * q.outerWeight i (0, ω) := by
  cases i with
  | none =>
    change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 4 * 1
    norm_num
  | some y =>
    obtain ⟨h₃, h₄⟩ := xi_of_right_le hx h
    have h₁ : 0 ≤ 1 - q.ε ^ 3 := sub_nonneg.2 (pow_le_one₀ q.eps_pos.le q.eps_lt_one.le)
    have hε := pow_nonneg q.eps_pos.le q.N₀
    have hε₃ := pow_nonneg q.eps_pos.le 3
    set d := ‖(ω : Space) - y‖ ^ 2 with hd
    have hd₀ : 0 ≤ d := sq_nonneg _
    set A := q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xi x) with hA
    set B := q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xiCut) with hB
    have hA₀ : 0 ≤ A := by positivity
    have hAB : A ≤ B := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h₃ h₁)) hε
    have hBA : B ≤ 2 * A := by
      have h₅ : Real.exp ((1 - q.ε ^ 3) * q.xiCut) ≤ 2 * Real.exp ((1 - q.ε ^ 3) * q.xi x) := by
        have h₆ : (1 - q.ε ^ 3) * q.xiCut ≤ 1 / 2 + (1 - q.ε ^ 3) * q.xi x := by
          have h₇ := mul_le_mul_of_nonneg_left h₄ h₁
          linarith only [h₇, hε₃]
        refine (Real.exp_le_exp.2 h₆).trans ?_
        rw [Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h₈ := Real.add_one_le_exp (-(1 / 2))
        rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h₈
        linarith only [h₈]
      calc
        B ≤ q.ε ^ q.N₀ * (2 * Real.exp ((1 - q.ε ^ 3) * q.xi x)) := mul_le_mul_of_nonneg_left h₅ hε
        _ = 2 * A := by rw [hA]; ring
    rw [ballWeight_center h₂ y ω]
    change (1 + B ^ 2 * d)⁻¹ ≤ (1 + A ^ 2 * d)⁻¹ ∧ (1 + A ^ 2 * d)⁻¹ ≤ 4 * (1 + B ^ 2 * d)⁻¹
    have h₅ : A ^ 2 * d ≤ B ^ 2 * d :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA₀ hAB 2) hd₀
    have h₆ : B ^ 2 * d ≤ 4 * (A ^ 2 * d) := by
      have h₇ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hA₀.trans hAB) hBA 2) hd₀
      linarith only [h₇, show (2 * A) ^ 2 * d = 4 * (A ^ 2 * d) by ring]
    have h₇ : 0 ≤ A ^ 2 * d := by positivity
    have h₈ : 0 < 1 + B ^ 2 * d := by linarith only [h₅, h₇]
    refine ⟨inv_anti₀ (by linarith only [h₇]) (by linarith only [h₅]), ?_⟩
    rw [← div_eq_mul_inv, le_div_iff₀ h₈, inv_mul_le_iff₀ (by linarith only [h₇])]
    linarith only [h₆]

theorem smallShell_subset (hb : q.right ≤ b) (hsub : Icc q.right b ⊆ q.clampInterval) :
    q.smallShell q.right b ⊆ hyperbolicChartClosedBall 0 q.xiCut := fun Y hY => by
  rw [mem_hyperbolicChartClosedBall_zero]
  exact hY.2.trans (Real.sinh_le_sinh.2 (xi_of_right_le (hsub (left_mem_Icc.2 hb)) le_rfl).1)

end JoinedParams

/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap). The weighted
integral over the outer interval `[x_c, b]` of a function of the point of the ball, of period one in
the torus variables, is at most `2 ε ^ (-c)` times its weighted integral over the ball `κ ≥ K`. -/
theorem exists_lintegral_window_le : ∃ c : ℕ, ∀ {m : ℕ} {q : JoinedParams}, SmallTransferRange m q →
    ∀ {b : ℝ}, q.right ≤ b → Icc q.right b ⊆ q.clampInterval → ∀ (i : Option UnitSphere)
      {H : Cell → ℝ≥0∞}, Measurable H → (∀ r s y, H ((r + 1, s), y) = H ((r, s), y)) →
      (∀ r s y, H ((r, s + 1), y) = H ((r, s), y)) →
      ∫⁻ z in Icc q.right b ×ˢ univ, ENNReal.ofReal (q.outerWeight i z.2) * H (q.outerPoint z)
          ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) ≤
        ENNReal.ofReal (2 * q.ε⁻¹ ^ c) * smallBallSq (q.ballWeight i) q.xiCut fun Θ Y => H (Θ, Y) := by
  obtain ⟨c, hc⟩ := joinedLinearOrderPoly_ratio 0 0
  refine ⟨2 * c + 2, fun {m q} hq {b} hb hsub i {H} hH h₁ h₂ => ?_⟩
  let K : Space → ℝ≥0∞ := fun Y => ∫⁻ Θ, H (Θ, Y) ∂smallTorusMeasure
  have hK : Measurable K := hH.lintegral_prod_left'
  have hw : Measurable fun Y => ENNReal.ofReal (q.ballWeight i Y) :=
    (q.continuous_ballWeight i).measurable.ennreal_ofReal
  rw [JoinedParams.lintegral_smallWindow q.right b i hH h₁ h₂]
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set
    (JoinedParams.smallShell_subset hb hsub)) _)
  rw [JoinedParams.lintegral_smallShell hb hsub (G := fun Y => ENNReal.ofReal (q.ballWeight i Y) * K Y)
    (hw.mul hK), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
  have hx' := hsub hx
  have hgood := hq.good x hx'
  have hκ := hgood.kappa_bounds
  have hκ₀ := q.kappa_pos x
  have hr := q.radius_pos x
  have ht : 0 < q.ε⁻¹ := inv_pos.2 q.eps_pos
  have hratio : q.S / q.radius x ≤ q.ε⁻¹ ^ c := by
    have h := (hc q x (hgood.of_le (Nat.zero_le _))).le 0 le_rfl
    rw [iteratedDeriv_zero] at h
    exact (le_abs_self _).trans h
  have hS : q.S ^ 2 ≤ q.ε⁻¹ ^ (2 * c) * q.radius x ^ 2 := by
    rw [mul_comm 2 c, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ q.S_pos.le ((div_le_iff₀ hr).1 hratio) 2
  have hone : 1 ≤ 2 * q.ε⁻¹ ^ 2 * (q.ε / (2 * q.kappa x)) := by
    have h : 2 * q.ε⁻¹ ^ 2 * (q.ε / (2 * q.kappa x)) = q.ε⁻¹ / q.kappa x := by
      have := q.eps_pos.ne'
      field_simp
    rw [h, le_div_iff₀ hκ₀, one_mul]
    exact hκ.2.trans hgood.two_K_le
  have hdens : q.S ^ 2 ≤ 2 * q.ε⁻¹ ^ (2 * c + 2) * (q.ε / (2 * q.kappa x) * q.radius x ^ 2) := by
    calc
      q.S ^ 2 ≤ q.ε⁻¹ ^ (2 * c) * q.radius x ^ 2 := hS
      _ ≤ q.ε⁻¹ ^ (2 * c) * q.radius x ^ 2 * (2 * q.ε⁻¹ ^ 2 * (q.ε / (2 * q.kappa x))) :=
        le_mul_of_one_le_right (by positivity) hone
      _ = _ := by ring
  have hwt := (JoinedParams.outerWeight_le_ballWeight i hx' hx.1 (hq.two_le x hx') ω).1
  rw [← mul_assoc (ENNReal.ofReal (2 * q.ε⁻¹ ^ (2 * c + 2))), ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hdens)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hwt) _)

/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap). The weighted
integral over the ball `κ ≥ K` of a function which vanishes for `r < r(b)`, of period one in the
torus variables, is at most four times the weighted integral over the outer interval `[x_c, b]` of
its values at the corresponding points. -/
theorem smallBallSq_le_window {m : ℕ} {q : JoinedParams} (hq : SmallTransferRange m q) {b : ℝ}
    (hb : q.right ≤ b) (hsub : Icc q.right b ⊆ q.clampInterval) (i : Option UnitSphere)
    {H : Cell → ℝ≥0∞} (hH : Measurable H) (h₁ : ∀ r s y, H ((r + 1, s), y) = H ((r, s), y))
    (h₂ : ∀ r s y, H ((r, s + 1), y) = H ((r, s), y))
    (h₀ : ∀ Θ Y, ‖Y‖ < q.radius b → H (Θ, Y) = 0) :
    smallBallSq (q.ballWeight i) q.xiCut (fun Θ Y => H (Θ, Y)) ≤
      4 * ∫⁻ z in Icc q.right b ×ˢ univ, ENNReal.ofReal (q.outerWeight i z.2) * H (q.outerPoint z)
          ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) := by
  let K : Space → ℝ≥0∞ := fun Y => ∫⁻ Θ, H (Θ, Y) ∂smallTorusMeasure
  have hK : Measurable K := hH.lintegral_prod_left'
  have hw : Measurable fun Y => ENNReal.ofReal (q.ballWeight i Y) :=
    (q.continuous_ballWeight i).measurable.ennreal_ofReal
  have hright : q.radius q.right = Real.sinh q.xiCut := by
    rw [JoinedParams.radius, JoinedParams.xi,
      JoinedParams.kappa_eq_of_mem (hsub (left_mem_Icc.2 hb)), JoinedParams.right,
      mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel, JoinedParams.xiCut]
  have hshell : smallBallSq (q.ballWeight i) q.xiCut (fun Θ Y => H (Θ, Y)) ≤
      ∫⁻ Y in q.smallShell q.right b, ENNReal.ofReal (q.ballWeight i Y) * K Y
        ∂hyperbolicChartVolume := by
    have hB := measurableSet_hyperbolicChartClosedBall 0 q.xiCut
    unfold smallBallSq
    rw [← lintegral_indicator hB, ← lintegral_indicator (q.measurableSet_smallShell _ _)]
    refine lintegral_mono fun Y => ?_
    by_cases hY : Y ∈ hyperbolicChartClosedBall 0 q.xiCut
    · rw [indicator_of_mem hY]
      rcases lt_or_ge ‖Y‖ (q.radius b) with h | h
      · simp only [h₀ _ Y h, lintegral_zero, mul_zero]
        exact zero_le
      · have hY' : Y ∈ q.smallShell q.right b :=
          ⟨h, hright ▸ mem_hyperbolicChartClosedBall_zero.1 hY⟩
        rw [indicator_of_mem hY']
    · rw [indicator_of_notMem hY]
      exact zero_le
  refine hshell.trans ?_
  rw [JoinedParams.lintegral_smallWindow q.right b i hH h₁ h₂,
    JoinedParams.lintegral_smallShell hb hsub (G := fun Y => ENNReal.ofReal (q.ballWeight i Y) * K Y)
    (hw.mul hK), ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun ω => ?_
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
  have hx' := hsub hx
  have hgood := hq.good x hx'
  have hκ := hgood.kappa_bounds
  have hdens : q.ε / (2 * q.kappa x) * q.radius x ^ 2 ≤ q.S ^ 2 := by
    have h₇ : q.ε / (2 * q.kappa x) ≤ 1 := by
      rw [div_le_one (by linarith only [hκ.1])]
      linarith only [q.eps_lt_one, hκ.1]
    exact (mul_le_of_le_one_left (sq_nonneg _) h₇).trans
      (pow_le_pow_left₀ (q.radius_pos x).le (hgood.range.sinh_radialXi_le hκ.1) 2)
  have hwt := (JoinedParams.outerWeight_le_ballWeight i hx' hx.1 (hq.two_le x hx') ω).2
  have hwt' : ENNReal.ofReal (q.ballWeight i (q.radius x • (ω : Space))) ≤
      4 * ENNReal.ofReal (q.outerWeight i (0, ω)) := by
    refine (ENNReal.ofReal_le_ofReal hwt).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc
    _ ≤ ENNReal.ofReal (q.S ^ 2) * (4 * ENNReal.ofReal (q.outerWeight i (0, ω)) *
        K (q.radius x • (ω : Space))) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hdens) (mul_le_mul_left hwt' _)
    _ = _ := by ring

end NLW
