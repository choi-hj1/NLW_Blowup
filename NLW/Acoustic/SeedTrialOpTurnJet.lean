module

public import NLW.Acoustic.SeedTrialOpTurn
public import NLW.Acoustic.SeedTrialOpPair
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives of the rotation of the frame

Section 5.1. The entries of the rotation between the global frame of the ball and the frame of the
chart recentered at `x`, and the coefficients `Y_j / (1 + T)` of the global frame in that chart,
have derivatives of every order at the center of the chart which are bounded uniformly in `x`.
-/

public section

open Filter Finset
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Slow" => (ℝ × ℝ) × Space

theorem SeedTrialOpJet.clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {L : E →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) {x : E} (hx : ‖x‖ ≤ 1) :
    SeedTrialOpJet m (fun y => L y) x 1 := by
  refine .of_forall_le L.contDiff.contDiffAt fun i _ => ?_
  have hd : fderiv ℝ (fun y => L y) = fun _ => L := funext fun _ => L.fderiv
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm x).trans
      ((mul_le_mul hL hx (norm_nonneg x) zero_le_one).trans (one_mul 1).le)
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv, hd]
    cases i with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hL
    | succ i =>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
      exact zero_le_one

private theorem time_ge (x : Space) : 1 ≤ joinedHyperboloidTime x := by
  unfold joinedHyperboloidTime
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖x‖])

private theorem time_zero : joinedHyperboloidTime (0 : Space) = 1 := by
  simp [joinedHyperboloidTime]

private theorem norm_center (x : Space) : ‖(1 + joinedHyperboloidTime x)⁻¹ • x‖ ≤ 1 := by
  have h := time_ge x
  have hx : ‖x‖ ≤ joinedHyperboloidTime x := Real.le_sqrt_of_sq_le (by linarith)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by linarith)]
  linarith

private theorem contDiff_time : ContDiff ℝ ∞ joinedHyperboloidTime :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ => ne_of_gt (by positivity)

private theorem exists_time_jet (m : ℕ) : ∃ C ≥ (1 : ℝ),
    SeedTrialOpJet m joinedHyperboloidTime (0 : Space) C := by
  refine ⟨1 + ∑ i ∈ range (m + 1), ‖iteratedFDeriv ℝ i joinedHyperboloidTime (0 : Space)‖,
    le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _),
    .of_forall_le (contDiff_time.of_le (by exact_mod_cast le_top)).contDiffAt fun i hi => ?_⟩
  have h := single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i joinedHyperboloidTime (0 : Space)‖)
    (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hi))
  exact h.trans (by linarith)

/-- The basic functions of the chart variable, with constants independent of the center. -/
private theorem exists_basic (m : ℕ) : ∃ C : ℝ, seedTrialOpThreshold m ≤ C ∧ ∀ Λ ≥ C,
    SeedTrialOpPair m Λ 0 1 joinedHyperboloidTime joinedHyperboloidTime (0 : Space) ∧
      ∀ u : Space, ‖u‖ ≤ 1 → SeedTrialOpPair m Λ 0 0 (fun w : Space => ⟪w, u⟫) (fun w => ⟪w, u⟫) 0 := by
  obtain ⟨C, hC, hT⟩ := exists_time_jet m
  refine ⟨seedTrialOpThreshold m + C, by linarith, fun Λ hΛ => ?_⟩
  have h2 := two_le_seedTrialOpThreshold m
  have h0 : 0 ≤ Λ := by linarith
  refine ⟨SeedTrialOpPair.same (hT.mono (by rw [pow_one]; linarith)) h0 le_rfl, fun u hu =>
    SeedTrialOpPair.same ?_ h0 le_rfl⟩
  have hL : ‖innerSL ℝ u‖ ≤ 1 := by rwa [innerSL_apply_norm]
  refine ((SeedTrialOpJet.clm (m := m) hL (x := (0 : Space)) (by simp)).congr
    (Eventually.of_forall fun w => ?_)).mono (by rw [pow_zero])
  exact real_inner_comm u w

/-- The denominator of the rotation in the chart. -/
private theorem denom_split (x w : Space) : seedTrialOpTurnDenom x w =
    ((1 + joinedHyperboloidTime x)⁻¹ + joinedHyperboloidTime x / (1 + joinedHyperboloidTime x) *
      joinedHyperboloidTime w) + ⟪w, (1 + joinedHyperboloidTime x)⁻¹ • x⟫ := by
  rw [seedTrialOpTurnDenom]
  ring

private theorem denom_zero (x : Space) : seedTrialOpTurnDenom x 0 = 1 := by
  have h := time_ge x
  rw [seedTrialOpTurnDenom, time_zero, inner_zero_left, one_mul, add_zero, div_self (by linarith)]

private theorem denom_split_zero (x : Space) :
    ((1 + joinedHyperboloidTime x)⁻¹ + joinedHyperboloidTime x / (1 + joinedHyperboloidTime x) *
      joinedHyperboloidTime 0) + ⟪(0 : Space), (1 + joinedHyperboloidTime x)⁻¹ • x⟫ = 1 := by
  rw [← denom_split, denom_zero]

/-- The entries of the rotation have bounded derivatives at the center of the chart,
uniformly in the center and in the frame. -/
theorem exists_seedTrialOpTurn_jet (m : ℕ) : ∃ (N : ℕ) (C : ℝ), ∀ Λ ≥ C,
    ∀ (x u v : Space), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ∀ θ : ℝ × ℝ,
      SeedTrialOpJet m (fun z : Slow => ⟪seedTrialOpTurn x z.2 u, v⟫) (θ, 0) (Λ ^ N) := by
  obtain ⟨C, hC, hb⟩ := exists_basic m
  apply Exists.intro
  refine ⟨C, fun Λ hΛ x u v hu hv θ => ?_⟩
  obtain ⟨hT, hL⟩ := hb Λ hΛ
  have ht : seedTrialOpThreshold m ≤ Λ := hC.trans hΛ
  have h2 : 2 ≤ Λ := (two_le_seedTrialOpThreshold m).trans ht
  have h0 : 0 ≤ Λ := by linarith
  have hX := time_ge x
  have ha := norm_center x
  have hin {a c : Space} (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) : |⟪a, c⟫| ≤ 1 :=
    (abs_real_inner_le_norm a c).trans
      ((mul_le_mul ha hc (norm_nonneg c) zero_le_one).trans (one_mul 1).le)
  have cst {c : ℝ} (hc : |c| ≤ 1) :=
    SeedTrialOpPair.const (E := Space) (x := 0) (m := m) (k := 0) (Λ := Λ)
      (by rwa [pow_zero]) h0 (le_refl (0 : ℝ))
  have hr : |(1 - joinedHyperboloidTime x) / (1 + joinedHyperboloidTime x)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + joinedHyperboloidTime x),
      div_le_one (by linarith), abs_le]
    constructor <;> linarith
  have hν : |(1 + joinedHyperboloidTime x)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hμ : |joinedHyperboloidTime x / (1 + joinedHyperboloidTime x)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith
  have hone : |(1 : ℝ)| ≤ 1 := by rw [abs_one]
  have h1T := (cst hone).add hT h2 le_rfl
  have hD := (((cst hν).add ((cst hμ).mul hT ht le_rfl) h2 le_rfl).add (hL _ ha) h2 le_rfl)
  have hE := (h1T.mul hD ht le_rfl).inv ht le_rfl
    (by rw [denom_split_zero, time_zero]; norm_num)
    (by rw [denom_split_zero, time_zero]; norm_num)
  have hc₁ := ((cst hr).mul (hL u hu) ht le_rfl).sub ((cst (hin ha hu)).mul h1T ht le_rfl) h2 le_rfl
  have hc₂ := ((cst (hin ha hu)).mul ((cst hone).sub (hT.mul hT ht le_rfl) h2 le_rfl) ht le_rfl).add
    ((hL u hu).mul (h1T.add ((hL _ ha).add (hL _ ha) h2 le_rfl) h2 le_rfl) ht le_rfl) h2 le_rfl
  have h := ((cst (hin hu hv)).add ((hc₁.mul hE ht le_rfl).mul (hL v hv) ht le_rfl) h2 le_rfl).add
    ((hc₂.mul hE ht le_rfl).mul (cst (hin ha hv)) ht le_rfl) h2 le_rfl
  have hsnd : ‖ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]
      exact norm_snd_le z
  refine (SeedTrialOpJet.comp_clm hsnd (y := ((θ, 0) : Slow)) h.left).congr
    (Eventually.of_forall fun z => ?_)
  simp only [seedTrialOpTurn, inner_add_left, real_inner_smul_left, denom_split,
    ContinuousLinearMap.coe_snd']
  ring

/-- The coordinates of the image point, divided by one plus its time coordinate. -/
theorem inner_boost_div_time (x w v : Space) :
    ⟪joinedHyperboloidBoost w (-x), v⟫ / (1 + joinedHyperboloidTime (joinedHyperboloidBoost w (-x))) =
      ((1 + joinedHyperboloidTime x)⁻¹ * ⟪w, v⟫ +
        (⟪w, (1 + joinedHyperboloidTime x)⁻¹ • x⟫ + joinedHyperboloidTime w) *
          ⟪(1 + joinedHyperboloidTime x)⁻¹ • x, v⟫) * (seedTrialOpTurnDenom x w)⁻¹ := by
  obtain ⟨hZ, hT⟩ := joinedHyperboloidTime_boost_neg w x
  have hX := time_ge x
  have hn : joinedHyperboloidTime (-x) = joinedHyperboloidTime x := by
    rw [joinedHyperboloidTime, norm_neg, joinedHyperboloidTime]
  have hD : seedTrialOpTurnDenom x w =
      (1 + (joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫)) *
        (1 + joinedHyperboloidTime x)⁻¹ := by
    rw [seedTrialOpTurnDenom, real_inner_smul_right]
    ring
  rw [hT, hD, joinedHyperboloidBoost, hn]
  have hZ' : 1 + (joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫) ≠ 0 :=
    (add_pos one_pos hZ).ne'
  simp only [inner_add_left, real_inner_smul_left, inner_neg_left, inner_neg_right,
    real_inner_smul_right]
  field_simp
  ring

/-- The coefficients of the global frame have bounded derivatives at the center of the
chart, uniformly in the center. -/
theorem exists_boost_div_time_jet (m : ℕ) : ∃ (N : ℕ) (C : ℝ), ∀ Λ ≥ C,
    ∀ (x v : Space), ‖v‖ ≤ 1 → ∀ θ : ℝ × ℝ,
      SeedTrialOpJet m (fun z : Slow => ⟪joinedHyperboloidBoost z.2 (-x), v⟫ /
        (1 + joinedHyperboloidTime (joinedHyperboloidBoost z.2 (-x)))) (θ, 0) (Λ ^ N) := by
  obtain ⟨C, hC, hb⟩ := exists_basic m
  apply Exists.intro
  refine ⟨C, fun Λ hΛ x v hv θ => ?_⟩
  obtain ⟨hT, hL⟩ := hb Λ hΛ
  have ht : seedTrialOpThreshold m ≤ Λ := hC.trans hΛ
  have h2 : 2 ≤ Λ := (two_le_seedTrialOpThreshold m).trans ht
  have h0 : 0 ≤ Λ := by linarith
  have hX := time_ge x
  have ha := norm_center x
  have cst {c : ℝ} (hc : |c| ≤ 1) :=
    SeedTrialOpPair.const (E := Space) (x := 0) (m := m) (k := 0) (Λ := Λ)
      (by rwa [pow_zero]) h0 (le_refl (0 : ℝ))
  have hν : |(1 + joinedHyperboloidTime x)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hμ : |joinedHyperboloidTime x / (1 + joinedHyperboloidTime x)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith
  have hav : |⟪(1 + joinedHyperboloidTime x)⁻¹ • x, v⟫| ≤ 1 :=
    (abs_real_inner_le_norm _ v).trans
      ((mul_le_mul ha hv (norm_nonneg v) zero_le_one).trans (one_mul 1).le)
  have hD := (((cst hν).add ((cst hμ).mul hT ht le_rfl) h2 le_rfl).add (hL _ ha) h2 le_rfl)
  have hE := hD.inv ht le_rfl
    (by rw [denom_split_zero]; norm_num)
    (by rw [denom_split_zero]; norm_num)
  have h := ((((cst hν).mul (hL v hv) ht le_rfl).add
    (((hL _ ha).add hT h2 le_rfl).mul (cst hav) ht le_rfl) h2 le_rfl).mul hE ht le_rfl)
  have hsnd : ‖ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]
      exact norm_snd_le z
  refine (SeedTrialOpJet.comp_clm hsnd (y := ((θ, 0) : Slow)) h.left).congr
    (Eventually.of_forall fun z => ?_)
  exact (inner_boost_div_time x z.2 v).trans (by rw [denom_split]; rfl)

end NLW
