module

public import NLW.Radial.SmallProductBallPoint
public import NLW.Radial.JoinedLinearDefsOperator
import NLW.Acoustic.SeedTrialOpTurn
import NLW.Radial.HyperbolicBallCoefficientBounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cutoff of the ball in the hyperbolic charts

Section 5.4, (5.37) (the partition `χ₂`, `1 - χ₂` of the small operator). The part of the partition
on `κ > 1.1 K` is a function of the hyperbolic distance to the origin, which is constant near the
origin. In the chart with center `c` it is a fixed smooth function of `w`, of `c / T_c`, of `T_c⁻²`
and of `1 / (α L K T_c²)`. Where it is not constant these parameters lie in a fixed compact set.
Hence its derivatives in the charts are bounded independently of all parameters.
-/

public section

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Par" => (Space × ℝ × ℝ) × Space

section Model

/-- The normalized time coordinate. -/
private noncomputable def cutTime (x : Par) : ℝ := joinedHyperboloidTime x.2 + ⟪x.2, x.1.1⟫

/-- The normalized form of `κ / K`. -/
private noncomputable def cutKappa (x : Par) : ℝ :=
  x.1.2.2 / (cutTime x + √(cutTime x ^ 2 - x.1.2.1)) ^ 2

/-- The normalized form of the cutoff. -/
private noncomputable def cutModel (x : Par) : ℝ := Real.smoothTransition (5 * cutKappa x - 11 / 2)

private def cutDomain : Set Par := {x | 0 < cutTime x ∧ 0 < cutTime x ^ 2 - x.1.2.1}

private theorem time_pos (x : Space) : 0 < joinedHyperboloidTime x := Real.sqrt_pos.2 (by positivity)

private theorem time_sq (x : Space) : joinedHyperboloidTime x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem contDiff_cutTime : ContDiff ℝ ∞ cutTime := by
  have ht : ContDiff ℝ ∞ joinedHyperboloidTime :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ => ne_of_gt (by positivity)
  exact (ht.comp contDiff_snd).add (contDiff_snd.inner ℝ (contDiff_fst.comp contDiff_fst))

private theorem isOpen_cutDomain : IsOpen cutDomain := by
  have h := contDiff_cutTime.continuous
  exact (isOpen_lt continuous_const h).inter (isOpen_lt continuous_const
    ((h.pow 2).sub (continuous_fst.comp (continuous_snd.comp continuous_fst))))

private theorem contDiffOn_cutModel : ContDiffOn ℝ ∞ cutModel cutDomain := by
  have h := contDiff_cutTime
  have hδ : ContDiff ℝ ∞ fun x : Par => x.1.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hA : ContDiff ℝ ∞ fun x : Par => x.1.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hs : ContDiffOn ℝ ∞ (fun x : Par => √(cutTime x ^ 2 - x.1.2.1)) cutDomain :=
    ((h.pow 2).sub hδ).contDiffOn.sqrt fun x hx => hx.2.ne'
  have hk : ContDiffOn ℝ ∞ cutKappa cutDomain :=
    hA.contDiffOn.div ((h.contDiffOn.add hs).pow 2) fun x hx =>
      (pow_pos (add_pos_of_pos_of_nonneg hx.1 (Real.sqrt_nonneg _)) 2).ne'
  exact Real.smoothTransition.contDiff.comp_contDiffOn
    ((contDiffOn_const.mul hk).sub contDiffOn_const)

private noncomputable def cutCompact : Set Par :=
  ((closedBall 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 47)) ×ˢ closedBall 0 1) ∩
    {x | 1 / 3 ≤ cutTime x ∧ 1 / 100 ≤ cutTime x ^ 2 - x.1.2.1}

private theorem isCompact_cutCompact : IsCompact cutCompact := by
  have h := contDiff_cutTime.continuous
  refine (((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)).prod
    (isCompact_closedBall _ _)).inter_right ?_
  exact (isClosed_le continuous_const h).inter (isClosed_le continuous_const
    ((h.pow 2).sub (continuous_fst.comp (continuous_snd.comp continuous_fst))))

private theorem exists_cutModel_jets (n : ℕ) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ a w, (a, w) ∈ cutCompact →
    BallPointJetLe n (fun w => cutModel (a, w)) w Λ := by
  choose A hA₀ hA using fun j : ℕ => exists_norm_iteratedFDeriv_slice_le isOpen_cutDomain
    isCompact_cutCompact (fun x hx => ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩)
    contDiffOn_cutModel j
  refine ⟨∑ j ∈ Finset.range (n + 1), A j, Finset.sum_nonneg fun j _ => hA₀ j,
    fun a w h j hj => (hA j a w h).trans ?_⟩
  exact Finset.single_le_sum (f := A) (fun j _ => hA₀ j) (Finset.mem_range.2 (by omega))

end Model

section Actual

variable (q : JoinedParams)

/-- The parameters of the chart with center `c`. -/
private noncomputable def cutParameter (c : Space) : Space × ℝ × ℝ :=
  ((joinedHyperboloidTime c)⁻¹ • c, (joinedHyperboloidTime c ^ 2)⁻¹,
    (q.α * q.L * q.K * joinedHyperboloidTime c ^ 2)⁻¹)

private theorem cutTime_eq (c w : Space) : cutTime (cutParameter q c, w) =
    joinedHyperboloidTime (joinedHyperboloidBoost w (-c)) / joinedHyperboloidTime c := by
  have hc := time_pos c
  rw [(joinedHyperboloidTime_boost_neg w c).2, cutTime, cutParameter, inner_smul_right]
  field_simp

private theorem cutRoot_eq (c w : Space) :
    √(cutTime (cutParameter q c, w) ^ 2 - (joinedHyperboloidTime c ^ 2)⁻¹) =
      ‖joinedHyperboloidBoost w (-c)‖ / joinedHyperboloidTime c := by
  have hc := time_pos c
  have h : cutTime (cutParameter q c, w) ^ 2 - (joinedHyperboloidTime c ^ 2)⁻¹ =
      (‖joinedHyperboloidBoost w (-c)‖ / joinedHyperboloidTime c) ^ 2 := by
    rw [cutTime_eq, div_pow, div_pow, time_sq (joinedHyperboloidBoost w (-c))]
    field_simp
    ring
  rw [h, Real.sqrt_sq (by positivity)]

private theorem ballKappa_eq (Y : Space) : q.ballKappa Y =
    ((‖Y‖ + joinedHyperboloidTime Y) ^ 2 * (q.α * q.L))⁻¹ := by
  have h : Real.exp (-2 * Real.arsinh ‖Y‖) = ((‖Y‖ + joinedHyperboloidTime Y) ^ 2)⁻¹ := by
    rw [show -2 * Real.arsinh ‖Y‖ = -(Real.arsinh ‖Y‖ + Real.arsinh ‖Y‖) by ring, Real.exp_neg,
      Real.exp_add, Real.exp_arsinh, ← pow_two]
    rfl
  rw [JoinedParams.ballKappa, radialKappa, h, mul_inv, div_eq_mul_inv]

private theorem cutKappa_eq (c w : Space) : cutKappa (cutParameter q c, w) =
    q.ballKappa (joinedHyperboloidBoost w (-c)) / q.K := by
  have hc := time_pos c
  have hY := time_pos (joinedHyperboloidBoost w (-c))
  have hα := q.alpha_pos
  have hL := q.L_pos
  have hK := q.K_pos
  rw [ballKappa_eq, cutKappa]
  change (q.α * q.L * q.K * joinedHyperboloidTime c ^ 2)⁻¹ /
    (cutTime (cutParameter q c, w) + √(cutTime (cutParameter q c, w) ^ 2 -
      (joinedHyperboloidTime c ^ 2)⁻¹)) ^ 2 = _
  rw [cutRoot_eq, cutTime_eq]
  have hr := norm_nonneg (joinedHyperboloidBoost w (-c))
  generalize ‖joinedHyperboloidBoost w (-c)‖ = r at hr ⊢
  generalize joinedHyperboloidTime (joinedHyperboloidBoost w (-c)) = T at hY ⊢
  have h : 0 < r + T := by linarith
  have h' : 0 < T + r := by linarith
  field_simp
  ring

private theorem cutModel_eq (c w : Space) : cutModel (cutParameter q c, w) =
    1 - joinedShellErrorCutoff q.K (q.ballKappa (joinedHyperboloidBoost w (-c))) := by
  have hK := q.K_pos
  rw [cutModel, cutKappa_eq, joinedShellErrorCutoff, sub_sub_cancel]
  congr 1
  field_simp
  ring

/-- Where the cutoff is not constant the parameters lie in the compact set. -/
private theorem mem_cutCompact {c w : Space} (hw : ‖w‖ ≤ 1)
    (h : q.ballKappa (joinedHyperboloidBoost w (-c)) ≤ 13 / 10 * q.K) :
    (cutParameter q c, w) ∈ cutCompact := by
  have hc := time_pos c
  have hc₁ : 1 ≤ joinedHyperboloidTime c ^ 2 := by rw [time_sq]; nlinarith only [norm_nonneg c]
  have hcn : ‖c‖ ≤ joinedHyperboloidTime c :=
    Real.le_sqrt_of_sq_le (by linarith only)
  have hα := q.alpha_pos
  have hL := q.L_pos
  have hK := q.K_pos
  have hcap : q.α * q.L * q.K < 1 / 3 := by
    have := q.mul_L_mul_lt (κ := 3 * q.K) le_rfl
    linarith
  have hB : 0 < q.α * q.L * q.K := by positivity
  set Y := joinedHyperboloidBoost w (-c) with hY
  set T := joinedHyperboloidTime Y with hT
  have hT₀ : 0 < T := time_pos Y
  have hTs : T ^ 2 = 1 + ‖Y‖ ^ 2 := time_sq Y
  have hr := norm_nonneg Y
  have hrT : ‖Y‖ ≤ T := Real.le_sqrt_of_sq_le (by linarith only)
  have hu : cutTime (cutParameter q c, w) = T / joinedHyperboloidTime c := cutTime_eq q c w
  -- the normalized time
  have hp : ‖(joinedHyperboloidTime c)⁻¹ • c‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc, mul_one]
    exact hcn
  have hwT := time_pos w
  have hwT₂ : joinedHyperboloidTime w ^ 2 = 1 + ‖w‖ ^ 2 := time_sq w
  have hw₀ := norm_nonneg w
  have hwT₃ : joinedHyperboloidTime w ≤ 3 / 2 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [hwT₂]
    nlinarith only [hw₀, hw]
  have hin : |⟪w, (joinedHyperboloidTime c)⁻¹ • c⟫| ≤ ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right hw₀ hp)
  have hlow : 1 / 3 ≤ cutTime (cutParameter q c, w) := by
    have h₁ : 2 / 5 ≤ joinedHyperboloidTime w - ‖w‖ := by
      have h₂ : (joinedHyperboloidTime w - ‖w‖) * (joinedHyperboloidTime w + ‖w‖) = 1 := by
        linear_combination hwT₂
      by_contra! hcon
      nlinarith only [h₂, hcon, hwT, hw₀, hw, hwT₃]
    have h₂ := (abs_le.1 hin).1
    change 1 / 3 ≤ joinedHyperboloidTime w + ⟪w, (joinedHyperboloidTime c)⁻¹ • c⟫
    linarith only [h₁, h₂]
  have hup : cutTime (cutParameter q c, w) ≤ 5 / 2 := by
    have h₂ := (abs_le.1 hin).2
    change joinedHyperboloidTime w + ⟪w, (joinedHyperboloidTime c)⁻¹ • c⟫ ≤ 5 / 2
    linarith only [h₂, hwT₃, hw]
  -- the bound of `κ`
  have hκ : 1 ≤ 13 / 10 * (q.α * q.L * q.K) * (‖Y‖ + T) ^ 2 := by
    rw [ballKappa_eq, inv_le_iff_one_le_mul₀ (by positivity)] at h
    refine h.trans (le_of_eq ?_)
    ring
  have hrT₂ : 1 / 9 * T ^ 2 ≤ ‖Y‖ ^ 2 := by
    have h₁ : 1 ≤ 13 / 30 * (‖Y‖ + T) ^ 2 := by
      refine hκ.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      linarith only [hcap]
    have h₂ : 1 / 3 * T ≤ ‖Y‖ := by
      by_contra! hcon
      have h₃ : (‖Y‖ + T) ^ 2 ≤ (4 / 3 * T) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hcon]) 2
      have h₄ : ‖Y‖ ^ 2 ≤ (1 / 3 * T) ^ 2 := pow_le_pow_left₀ hr hcon.le 2
      nlinarith only [h₁, h₃, h₄, hTs]
    have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
    linarith only [h₃]
  have hδ₀ : 0 ≤ (joinedHyperboloidTime c ^ 2)⁻¹ := by positivity
  have hA₀ : 0 ≤ (q.α * q.L * q.K * joinedHyperboloidTime c ^ 2)⁻¹ := by positivity
  refine ⟨⟨⟨mem_closedBall_zero_iff.2 hp, ⟨hδ₀, inv_le_one_of_one_le₀ hc₁⟩, ⟨hA₀, ?_⟩⟩, mem_closedBall_zero_iff.2 hw⟩, hlow, ?_⟩
  · have h₁ : (‖Y‖ + T) ^ 2 ≤ 25 * joinedHyperboloidTime c ^ 2 := by
      have h₂ : T ≤ 5 / 2 * joinedHyperboloidTime c := by
        rwa [hu, div_le_iff₀ hc] at hup
      have h₃ := pow_le_pow_left₀ (by positivity)
        (show ‖Y‖ + T ≤ 5 * joinedHyperboloidTime c by linarith only [h₂, hrT]) 2
      linarith only [h₃]
    change (q.α * q.L * q.K * joinedHyperboloidTime c ^ 2)⁻¹ ≤ 47
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 13 / 10 * (q.α * q.L * q.K) by positivity)
    have h₃ : 0 < q.α * q.L * q.K * joinedHyperboloidTime c ^ 2 := by positivity
    linarith only [h₂, h₃, hκ]
  · have h₁ : cutTime (cutParameter q c, w) ^ 2 - (joinedHyperboloidTime c ^ 2)⁻¹ =
        ‖Y‖ ^ 2 / joinedHyperboloidTime c ^ 2 := by
      rw [hu, div_pow, hTs]
      field_simp
      ring
    change 1 / 100 ≤ cutTime (cutParameter q c, w) ^ 2 - (joinedHyperboloidTime c ^ 2)⁻¹
    rw [h₁]
    have h₂ : 1 / 9 * cutTime (cutParameter q c, w) ^ 2 ≤
        ‖Y‖ ^ 2 / joinedHyperboloidTime c ^ 2 := by
      rw [hu, div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hrT₂ (by positivity)
    nlinarith only [h₂, hlow]

/-- Section 5.4, (5.37): the cutoff of the small operator inside the ball has bounded derivatives in
the hyperbolic charts. The constant depends only on the order and on the number of the torus
directions. -/
theorem exists_smallBallCutoff_jet_le (T : Type*) [Fintype T] (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : JoinedParams) (t : T → ℝ × ℝ) (c : Space) (z : Cell), ‖z.2‖ ≤ 1 →
      smallJet (smallPoint z) (smallBallField t) n (smallChart c q.ballOuterCutoff) ≤ C := by
  obtain ⟨Λ, hΛ, h⟩ := exists_cutModel_jets n
  refine ⟨4 ^ n * (Λ + 1), by positivity, fun q t c z hz => ?_⟩
  let φ : Space → ℝ := ballSlice (smallChart c q.ballOuterCutoff) 0
  have hφ : ContDiff ℝ ∞ φ := contDiff_ballSlice _ _
  have he : smallChart c q.ballOuterCutoff = smallSpaceFunction φ hφ := rfl
  have hv (w : Space) : φ w =
      1 - joinedShellErrorCutoff q.K (q.ballKappa (joinedHyperboloidBoost w (-c))) := rfl
  have hcont : Continuous fun w => q.ballKappa (joinedHyperboloidBoost w (-c)) :=
    q.continuous_ballKappa.comp (contDiff_joinedHyperboloidBoost_fixed (-c)).continuous
  have hΛ₁ : Λ ≤ Λ + 1 := by linarith
  have h₁ : (1 : ℝ) ≤ Λ + 1 := by linarith
  rw [he]
  refine smallJet_spaceFunction_le t n hφ ?_ z.1
  rcases lt_or_ge (q.ballKappa (joinedHyperboloidBoost z.2 (-c))) (11 * q.K / 10) with hk | hk
  · refine ((BallPointJetLe.const n z.2 (0 : ℝ)).mono le_rfl ?_).congr ?_
    · rw [norm_zero]
      linarith
    · filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hk)] with w hw
      rw [hv, joinedShellErrorCutoff_eq_one q.K_pos hw.le, sub_self]
  rcases le_or_gt (q.ballKappa (joinedHyperboloidBoost z.2 (-c))) (13 / 10 * q.K) with hk' | hk'
  · have he' : φ = fun w => cutModel (cutParameter q c, w) :=
      funext fun w => (hv w).trans (cutModel_eq q c w).symm
    rw [he']
    exact (h _ _ (mem_cutCompact q hz hk')).mono le_rfl hΛ₁
  · refine ((BallPointJetLe.const n z.2 (1 : ℝ)).mono le_rfl ?_).congr ?_
    · rwa [norm_one]
    · filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hk')] with w hw
      rw [hv, joinedShellErrorCutoff_eq_zero q.K_pos (by linarith), sub_zero]

end Actual

end NLW
