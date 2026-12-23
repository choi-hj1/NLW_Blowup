module

public import NLW.Acoustic.SeedTrialOpBallPartSmall
public import NLW.Radial.SmallProductBallPull
public import NLW.Radial.SmallProductBallCoefficient
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformly local norms on the ball from derivatives at the centers of the charts

Section 5.1. If the derivatives of a smooth function on the ball through order `m` in the chart
recentered at a point are at most `η` at this point, for every point, then the uniformly local `H^m`
norm of the function is at most `C η`.
-/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

/-- The derivative in a constant direction of norm at most one. -/
private theorem directional_le {n : ℕ} {u u' : Ball} {z d : Slow} {A : ℝ} (hd : ‖d‖ ≤ 1)
    (hu : ∀ y, (u' : Slow → ℝ) y = fderiv ℝ (u : Slow → ℝ) y d)
    (h : ∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i (u : Slow → ℝ) z‖ ≤ A) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (u' : Slow → ℝ) z‖ ≤ A := by
  intro i hi
  have hs : ContDiff ℝ ∞ (fderiv ℝ (u : Slow → ℝ)) :=
    (joinedSmoothAlgebra_contDiff u).fderiv_right (m := ∞) (by simp)
  have he : (u' : Slow → ℝ) =
      ContinuousLinearMap.apply ℝ ℝ d ∘ fderiv ℝ (u : Slow → ℝ) := funext hu
  have hL : ‖ContinuousLinearMap.apply ℝ ℝ d‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      rw [one_mul]
      exact (L.le_opNorm d).trans (mul_le_of_le_one_right (norm_nonneg L) hd)
  have hle := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (ContinuousLinearMap.apply ℝ ℝ d)
    (hs.contDiffAt (x := z)) (cast_le_infty i)
  rw [he]
  refine hle.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans ?_)
  rw [norm_iteratedFDeriv_fderiv]
  exact h (i + 1) (by omega)

/-- The derivatives along the constant fields of a chart are bounded by the derivatives. -/
theorem smallJet_coordinates_le (n : ℕ) {u : Ball} {z : Slow} {A : ℝ}
    (h : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (u : Slow → ℝ) z‖ ≤ A) :
    smallJet (smallPoint z) (smallBallField smallCoordinates) n u ≤ 6 ^ n * A := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (h 0 (Nat.zero_le n))
  induction n generalizing u with
  | zero =>
    have h₀ := h 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h₀
    rw [pow_zero, one_mul]
    exact h₀
  | succ n ih =>
    have h₀ : smallPoint z u ≤ A := by
      have h₀ := h 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at h₀
      exact h₀
    have h₁ (i : Fin 2 ⊕ Fin 3) :
        smallJet (smallPoint z) (smallBallField smallCoordinates) n
          (smallBallField smallCoordinates i u) ≤ 6 ^ n * A := by
      refine ih ?_
      rcases i with i | l
      · refine directional_le (d := (smallCoordinates i, 0)) ?_ (smallTorusField_apply _ u) h
        rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), smallCoordinates]
        split_ifs <;> simp [Prod.norm_def]
      · refine directional_le (d := (0, smallAxis l)) ?_ (smallSpaceField_apply _ u) h
        rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smallAxis]
    refine (add_le_add h₀ (sum_le_sum fun i _ => h₁ i)).trans ?_
    have h₂ : (1 : ℝ) ≤ 6 ^ n := one_le_pow₀ (by norm_num)
    have h₃ : (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) = 5 := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      norm_num
    rw [sum_const, card_univ, nsmul_eq_mul, h₃, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h₂ hA]

private theorem boost_self (x : Space) : joinedHyperboloidBoost x x = 0 := by
  have h := hyperbolicChartDist_self x
  unfold hyperbolicChartDist at h
  exact norm_eq_zero.mp (Real.arsinh_eq_zero_iff.mp h)

/-- The derivatives of a field in the chart with center `c` at a point at bounded distance
from the center are bounded by those in the chart centered at this point. -/
theorem exists_smallJet_chart_le {T : Type*} [Fintype T] (n : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T → ℝ × ℝ) (θ : ℝ × ℝ) (c w : Space), ‖w‖ ≤ b → ∀ f : Ball,
      smallJet (smallPoint (θ, w)) (smallBallField t) n (smallChart c f) ≤
      C * smallJet (smallPoint (θ, 0)) (smallBallField t) n
        (smallChart (joinedHyperboloidBoost w (-c)) f) := by
  let _ : ProperSpace (Space →L[ℝ] Space) := FiniteDimensional.proper ℝ _
  let Φ : Space × (Space × (Space →L[ℝ] Space)) → Space :=
    fun x => x.2.2 (joinedHyperboloidBoost x.1 x.2.1)
  have hΦ : ContDiff ℝ ∞ Φ := (contDiff_snd.comp contDiff_snd).clm_apply
    (contDiff_joinedHyperboloidBoost_pair.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  let K : Set (Space × (Space × (Space →L[ℝ] Space))) :=
    closedBall 0 b ×ˢ (closedBall 0 b ×ˢ closedBall 0 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C, hC₀, hC⟩ := exists_jet_pull_le (T := T) n hK hΦ
  refine ⟨C, hC₀, fun t θ c w hw f => ?_⟩
  obtain ⟨R, hR⟩ := exists_rotation_boost_comp c w
  let q : Space × (Space →L[ℝ] Space) := (w, R.toContinuousLinearMap)
  have hq : (w, q) ∈ K := ⟨mem_closedBall_zero_iff.2 hw, mem_closedBall_zero_iff.2 hw,
    mem_closedBall_zero_iff.2 R.norm_toContinuousLinearMap_le⟩
  have h₀ : Φ (w, q) = 0 := by
    change R (joinedHyperboloidBoost w w) = 0
    rw [boost_self, map_zero]
  have he : smallChart c f = smallPull (fun w => Φ (w, q)) (contDiff_mapSlice hΦ q)
      (smallChart (joinedHyperboloidBoost w (-c)) f) := Subtype.ext <| funext fun z => by
    rw [smallChart_apply, smallPull_apply, smallChart_apply]
    refine congrArg (fun y => (f : Slow → ℝ) (z.1, y)) ?_
    change _ = joinedHyperboloidBoost (R (joinedHyperboloidBoost z.2 w)) _
    rw [← hR, joinedHyperboloidBoost_neg_inverse]
  have h := hC t θ w q hq (smallChart (joinedHyperboloidBoost w (-c)) f)
  rwa [h₀, ← he] at h

/-- Section 5.1: a smooth function whose derivatives through order `m` are at most `η` at the center
of every chart has uniformly local `H^m` norm at most `C η`. -/
theorem exists_ballLocalBound_of_jets (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ} {e : Ball}, 0 ≤ η →
    (∀ (θ : Angles) (x : Space), SeedTrialOpJet m (seedBoostField x e) (θ, 0) η) →
    ∀ c : Space, ∫⁻ z, smallJetSq smallCoordinates m (smallChart c e) z ∂smallChartMeasure 1 ≤
      ENNReal.ofReal ((C * η) ^ 2) := by
  obtain ⟨C, hC₀, hC⟩ := exists_smallJet_chart_le (T := Fin 2) m 1
  let M : ℝ≥0∞ := smallChartMeasure 1 univ
  have hM : M < ⊤ := by
    have h : M = volume (closedBall (0 : Space) 1) := by
      change (smallTorusMeasure.prod (volume.restrict (closedBall (0 : Space) 1))) univ = _
      rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
        Measure.restrict_apply_univ]
    rw [h]
    exact measure_closedBall_lt_top
  refine ⟨√M.toReal * (C * 6 ^ m), by positivity, fun {η e} hη h c => ?_⟩
  have key : ∀ᵐ z ∂smallChartMeasure 1, smallJetSq smallCoordinates m (smallChart c e) z ≤
      ENNReal.ofReal ((C * 6 ^ m * η) ^ 2) := by
    filter_upwards [ae_smallChartMeasure 1] with z hz
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) ?_ 2)
    refine (hC smallCoordinates z.1 c z.2 hz e).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (smallJet_coordinates_le m
      (u := smallChart (joinedHyperboloidBoost z.2 (-c)) e) (h z.1 _).le) hC₀
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_const]
  have h₁ : √M.toReal ^ 2 = M.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have h₂ : M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM.ne).symm
  have h₃ : (C * 6 ^ m * η) ^ 2 * M.toReal = (√M.toReal * (C * 6 ^ m) * η) ^ 2 := by
    calc
      _ = √M.toReal ^ 2 * (C * 6 ^ m * η) ^ 2 := by rw [h₁, mul_comm]
      _ = _ := by ring
  rw [← h₃, ENNReal.ofReal_mul (sq_nonneg _), ← h₂]

section Symmetry

variable (q : JoinedParams) (g : ℝ → ℝ) (v : Slow → ℝ)

private theorem contract_unitSecond_comm {M : SeedHessianJet 3} (h : ∀ i j, M.1 i j = M.1 j i)
    (k l : Option (Fin 3)) : seedContract (seedTrialOpUnitSecond k l) M =
      seedContract (seedTrialOpUnitSecond l k) M := by
  rw [seedContract_apply, seedContract_apply]
  rcases k with _ | i <;> rcases l with _ | j
  · rfl
  · rfl
  · rfl
  · simp only [seedTrialOpUnitSecond]
    simp [Finset.sum_ite_eq', h i j]

theorem seedTrialOpBallCoeff₂_comm (α ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (k l : Option (Fin 3)) (z : Slow) :
    seedTrialOpBallCoeff₂ α ε Ω g b v k l z = seedTrialOpBallCoeff₂ α ε Ω g b v l k z := by
  rw [seedTrialOpBallCoeff₂, seedTrialOpBallCoeff₂, seedTrialOperator, seedTrialOperator,
    contract_unitSecond_comm (fun i j => ?_) k l]
  simp only [seedTensor, mul_comm, eq_comm]

/-- The coefficients of second order are symmetric. -/
theorem seedTrialOpBallE₂_comm (k l : Option (Fin 3)) :
    seedTrialOpBallE₂ q g v k l = seedTrialOpBallE₂ q g v l k := by
  unfold seedTrialOpBallE₂
  refine congrArg _ (funext fun z => ?_)
  rw [seedTrialOpBallCoeff₂_comm g v _ _ _ _ k l, seedTrialOpBallCoeff₂_comm g 0 _ _ _ _ k l]

end Symmetry

end NLW
