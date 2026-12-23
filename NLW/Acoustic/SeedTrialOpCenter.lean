module

public import NLW.Acoustic.SeedTrialOpSetup
public import NLW.Radial.SmallProductTransferJet
import NLW.Acoustic.SeedTrialOpChart
import NLW.Acoustic.SeedTrialOpTurnJet
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first jets of a trial field from its derivatives in centered charts

Sections 5.1 and 6.1. The derivatives through order `m` of a field on the ball, of its derivative
along the clock and of its derivatives along the frame, in the chart centered at a point, are the
quantities whose square integral is the norm `𝒳_m`. They bound the derivatives through order `m` of
the first jet of the trial field, order by order, which is the hypothesis `SeedTrialOpChartJets` of
the coefficient estimates for every weight.
-/

public section

set_option linter.concreteInstances false

open Finset
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow

open SeedTrialOpWeight (weight)

/-- The coordinates of a vector of a chart. -/
private noncomputable def coordinate : Fin 2 ⊕ Fin 3 → Slow →L[ℝ] ℝ
  | Sum.inl i => if i = 0 then (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Angles Space)
      else (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Angles Space)
  | Sum.inr l => (innerSL ℝ (smallAxis l)).comp (ContinuousLinearMap.snd ℝ Angles Space)

private theorem norm_coordinate_le (j : Fin 2 ⊕ Fin 3) : ‖coordinate j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  rcases j with i | l
  · have h₁ : |v.1.1| ≤ ‖v.1‖ := norm_fst_le v.1
    have h₂ : |v.1.2| ≤ ‖v.1‖ := norm_snd_le v.1
    have h₃ : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    rw [coordinate]
    split_ifs
    · exact h₁.trans h₃
    · exact h₂.trans h₃
  · refine (norm_inner_le_norm (𝕜 := ℝ) (smallAxis l) v.2).trans ?_
    rw [norm_smallAxis, one_mul]
    exact norm_snd_le v

private theorem fderiv_eq_sum (u : Ball) (z : Slow) : fderiv ℝ (u : Slow → ℝ) z =
    ∑ j, (smallBallField smallCoordinates j u : Slow → ℝ) z • coordinate j := by
  have h₁ (i : Fin 2) : (smallBallField smallCoordinates (Sum.inl i) u : Slow → ℝ) z =
      fderiv ℝ (u : Slow → ℝ) z (smallCoordinates i, 0) := smallTorusField_apply _ u z
  have h₂ (l : Fin 3) : (smallBallField smallCoordinates (Sum.inr l) u : Slow → ℝ) z =
      fderiv ℝ (u : Slow → ℝ) z (0, smallAxis l) := smallSpaceField_apply _ u z
  refine ContinuousLinearMap.ext fun v => ?_
  have h₀ : (∑ j, (smallBallField smallCoordinates j u : Slow → ℝ) z • coordinate j) v =
      ∑ j, (smallBallField smallCoordinates j u : Slow → ℝ) z * coordinate j v := by
    rw [_root_.sum_apply]
    rfl
  rw [h₀, Fintype.sum_sum_type]
  simp only [h₁, h₂]
  have hv : v = v.1.1 • ((smallCoordinates 0, 0) : Slow) + v.1.2 • ((smallCoordinates 1, 0) : Slow) +
      ∑ l, ⟪smallAxis l, v.2⟫_ℝ • ((0, smallAxis l) : Slow) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [smallCoordinates, Prod.fst_sum]
    · simp [smallCoordinates, Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum]
      exact (smallAxis_expansion v.2).symm
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_sum, Fin.sum_univ_two]
  simp only [map_smul, smul_eq_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _))
    (sum_congr rfl fun l _ => mul_comm _ _)

/-- The derivative of order `n` is bounded by the derivatives of order at most `n` along the constant
fields of a chart. -/
theorem norm_iteratedFDeriv_le_smallJet (n : ℕ) (u : Ball) (z : Slow) :
    ‖iteratedFDeriv ℝ n (u : Slow → ℝ) z‖ ≤ smallJet (smallPoint z) (smallBallField smallCoordinates) n u := by
  induction n generalizing u with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact le_rfl
  | succ n ih =>
    have hs (j : Fin 2 ⊕ Fin 3) : ContDiff ℝ n (smallBallField smallCoordinates j u : Slow → ℝ) :=
      (joinedSmoothAlgebra_contDiff _).of_le (by exact_mod_cast le_top)
    have hc (j : Fin 2 ⊕ Fin 3) : ContDiff ℝ n fun z : Slow =>
        (smallBallField smallCoordinates j u : Slow → ℝ) z • coordinate j := (hs j).smul contDiff_const
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (u : Slow → ℝ) = fun z =>
      ∑ j, (smallBallField smallCoordinates j u : Slow → ℝ) z • coordinate j from funext (fderiv_eq_sum u),
      iteratedFDeriv_fun_sum_apply fun j _ => (hc j).contDiffAt]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun j _ => ?_).trans (le_add_of_nonneg_left (apply_nonneg (smallPoint z) u))
    refine le_trans ?_ (ih _)
    let L : ℝ →L[ℝ] Slow →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (coordinate j)
    have hL : ‖L‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      rw [show ‖(1 : ℝ →L[ℝ] ℝ)‖ = 1 from norm_one, one_mul]
      exact norm_coordinate_le j
    have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left L (hs j).contDiffAt (x := z) (le_refl (n : ℕ∞ω))
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hL)

/-- The coefficients of the frame in the constant fields of a chart have bounded derivatives at the
center. -/
private theorem exists_entry_jet (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (b : OrthonormalBasis (Fin 3) ℝ Space)
    (θ : Angles) (j l : Fin 3), SeedTrialOpJet m
      (fun w : Slow => ⟪smallAxis l, interiorHyperbolicFrameMap w.2 (b j)⟫_ℝ) (θ, 0) C := by
  have ht : ContDiff ℝ ∞ fun x : Space => (1 + Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ :=
    (contDiff_const.add ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ =>
      ne_of_gt (by positivity))).inv fun _ => ne_of_gt (by positivity)
  let A : ℝ := ∑ i ∈ range (m + 1),
    ‖iteratedFDeriv ℝ i (fun x : Space => (1 + Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) 0‖
  have hA : 0 ≤ A := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + 2 ^ m * (A * (2 ^ m * (1 * 1))), le_add_of_nonneg_right (by positivity), fun b θ j l => ?_⟩
  have h₁ : SeedTrialOpJet m (fun w : Slow => (1 + Real.sqrt (1 + ‖w.2‖ ^ 2))⁻¹) (θ, 0) A :=
    SeedTrialOpJet.comp_clm (L := ContinuousLinearMap.snd ℝ Angles Space) (y := (θ, 0))
      (ContinuousLinearMap.norm_snd_le ℝ Angles Space)
      (.of_forall_le (ht.contDiffAt.of_le (by exact_mod_cast le_top)) fun i hi =>
        single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i
          (fun x : Space => (1 + Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) 0‖) (fun _ _ => norm_nonneg _)
            (mem_range.2 (Nat.lt_succ_of_le hi)))
  have h₂ (a : Space) (ha : ‖a‖ ≤ 1) : SeedTrialOpJet m (fun w : Slow => ⟪a, w.2⟫_ℝ) (θ, 0) 1 :=
    SeedTrialOpJet.comp_clm (f := fun x : Space => ⟪a, x⟫_ℝ) (L := ContinuousLinearMap.snd ℝ Angles Space)
      (y := (θ, 0)) (ContinuousLinearMap.norm_snd_le ℝ Angles Space)
      (SeedTrialOpJet.clm (L := innerSL ℝ a) (by rwa [innerSL_apply_norm]) (by simp))
  have h₃ : SeedTrialOpJet m (fun _ : Slow => ⟪smallAxis l, b j⟫_ℝ) (θ, 0) 1 := by
    refine .const ((abs_real_inner_le_norm _ _).trans ?_)
    rw [norm_smallAxis, b.norm_eq_one, one_mul]
  refine (h₃.add (h₁.mul ((h₂ (b j) (b.norm_eq_one j).le).mul (h₂ (smallAxis l)
    (norm_smallAxis l).le)))).congr (Filter.Eventually.of_forall fun w => ?_)
  change ⟪smallAxis l, interiorHyperbolicFrameMap w.2 (b j)⟫_ℝ = ⟪smallAxis l, b j⟫_ℝ +
    (1 + Real.sqrt (1 + ‖w.2‖ ^ 2))⁻¹ * (⟪b j, w.2⟫_ℝ * ⟪smallAxis l, w.2⟫_ℝ)
  rw [interiorHyperbolicFrameMap_apply, inner_add_right, inner_smul_right, real_inner_comm (b j) w.2]
  ring

/-- Proof of Lemma 6.2. For every weight the derivatives of the first jet of a field in the chart
recentered at a point are bounded by the derivatives at the center of the chart of the field, of `Ω
· ∂_Θ` and of the chart gradient of the field, with a factor `ε⁻¹` from the clock. -/
theorem exists_seedTrialOpChartJets_of_center (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ [SeedTrialOpWeight]
    (b : OrthonormalBasis (Fin 3) ℝ Space) {ε : ℝ} (_ : 0 < ε) (_ : ε ≤ 1) (Ω : Angles) (f : Ball)
    (θ : Angles) (x : Space) {η : ℝ},
    (∀ i ≤ m, smallCenterFrameJet smallCoordinates Ω i f (θ, x) ≤ η * weight i) →
    SeedTrialOpChartJets m (C * ε⁻¹ * η) ε Ω b f θ x := by
  obtain ⟨C, hC, hentry⟩ := exists_entry_jet m
  have h3 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  refine ⟨3 * (2 ^ m * C), by nlinarith, fun {_} b ε hε hε₁ Ω f θ x η h => ?_⟩
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hη : 0 ≤ η := by
    have h₀ := (smallCenterFrameJet_nonneg _ _ _ _ _).trans (h 0 (Nat.zero_le m))
    rwa [SeedTrialOpWeight.zero, mul_one] at h₀
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hjet {u : Ball} (hu : ∀ i, smallJet (smallPoint (θ, 0)) (smallBallField smallCoordinates) i u ≤
      smallCenterFrameJet smallCoordinates Ω i f (θ, x)) : SeedTrialOpJet m (u : Slow → ℝ) (θ, 0) η :=
    ⟨(joinedSmoothAlgebra_contDiff u).contDiffAt.of_le (by exact_mod_cast le_top), fun i hi =>
      (norm_iteratedFDeriv_le_smallJet i u _).trans ((hu i).trans (h i hi))⟩
  have hframe (k : Option (Option (Fin 3))) (i : ℕ) : smallJet (smallPoint (θ, 0))
      (smallBallField smallCoordinates) i (smallBallFrame Ω k (smallChart x f)) ≤
        smallCenterFrameJet smallCoordinates Ω i f (θ, x) :=
    single_le_sum (f := fun k => smallJet (smallPoint (θ, 0)) (smallBallField smallCoordinates) i
      (smallBallFrame Ω k (smallChart x f))) (fun _ _ => smallJet_nonneg _ _ _ _) (mem_univ k)
  have hV : ContDiff ℝ 1 (seedBoostField x f) :=
    contDiff_seedBoostField x (by simp) ((joinedSmoothAlgebra_contDiff f).of_le (by simp))
  have hP (w : Slow) : seedTrialOpChartFirst ε Ω b x f w = _ :=
    acousticInteriorCartesianFirst_seedInputsOrbit b ε Ω hV w
  constructor
  · refine (((hjet fun i => hframe (some none) i).const_mul ε⁻¹).congr
      (Filter.Eventually.of_forall fun w => ?_)).mono ?_
    · rw [hP]
      change fderiv ℝ (seedBoostField x f) w (ε⁻¹ • Ω, 0) =
        ε⁻¹ * (smallTorusField Ω (smallChart x f) : Slow → ℝ) w
      rw [smallTorusField_apply, show ((ε⁻¹ • Ω, 0) : Slow) = ε⁻¹ • (Ω, 0) from
        Prod.ext rfl (smul_zero _).symm, map_smul]
      rfl
    · rw [abs_of_nonneg (zero_le_one.trans hinv)]
      refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans hinv) ?_) hη
      nlinarith
  · intro j
    refine ((SeedTrialOpJet.sum (s := univ) fun l _ => ((hentry b θ j l).weighted.mul
      (hjet fun i => hframe (some (some l)) i))).congr (Filter.Eventually.of_forall fun w => ?_)).mono ?_
    · rw [hP]
      change fderiv ℝ (seedBoostField x f) w (0, interiorHyperbolicFrameMap w.2 (b j)) =
        ∑ l, ⟪smallAxis l, interiorHyperbolicFrameMap w.2 (b j)⟫_ℝ *
          (smallSpaceField (smallAxis l) (smallChart x f) : Slow → ℝ) w
      simp only [smallSpaceField_apply]
      have hv : ((0, interiorHyperbolicFrameMap w.2 (b j)) : Slow) =
          ∑ l, ⟪smallAxis l, interiorHyperbolicFrameMap w.2 (b j)⟫_ℝ • ((0, smallAxis l) : Slow) := by
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_sum, Prod.smul_snd]
          exact (smallAxis_expansion _).symm
      rw [hv, map_sum]
      exact sum_congr rfl fun l _ => by rw [map_smul]; rfl
    · rw [card_univ, Fintype.card_fin]
      have h₁ : (2 : ℝ) ^ m * (C * η) ≤ 2 ^ m * (C * η) * ε⁻¹ :=
        le_mul_of_one_le_right (by positivity) hinv
      push_cast
      nlinarith

end NLW
