module

public import NLW.Acoustic.SeedLinearizedOuterOperator
import all NLW.Acoustic.SeedLinearizedOuterOperator
import NLW.Acoustic.SeedTrialOpOuterTrial
import NLW.Acoustic.SeedTrialOpOuterVariation
import NLW.Acoustic.SeedTrialOpOuter
import NLW.Acoustic.BaseFamilySeedInputsPointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outer trial operator as an operator of second order in the rotations

Section 6.1. The outer prescription, the construction (6.1) for the scaled equation (3.5), evaluates
the principal coefficients at the trial endpoint and averages the first variation on the trial
segment. It is a second-order operator along `∂_κ`, `∂_a` (`a` is the slow time) and the scaled
rotations of the sphere, with the coefficients `seedTrialOpC₂` and `seedTrialOpC₁`. The base, the
trial field and the argument are three graphs of class `C²`.
-/

public section

open Finset MeasureTheory Set
open scoped BigOperators ContDiff Interval

namespace NLW

open ScaledAcousticJet

local notation "Chart" => ℝ × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))

section Mixed

variable {J a κ : ℝ} {y : UnitSphere} {e : OrthonormalBasis (Fin 3) ℝ Space} {U B W : Chart → ℝ}

/-- The contractions of the first derivatives of `B` with the second derivatives of `U`. -/
private theorem inv_mixed (he : e 0 = (y : Space)) (hU : ContDiffAt ℝ 2 U (a, κ, (y : Space))) :
    let j := scaledAcousticGraphJet J U a κ y e
    let i := scaledAcousticGraphJet J B a κ y e
    let b := seedTrialOpInvOf (seedLinearizedFirst J B a κ y) (seedLinearizedIterated J U a κ y)
    b.R = i.R ∧ b.a = i.Ga ∧ b.s = i.G₁ * i.G₁ + i.G₂ * i.G₂ ∧ b.H₀ = j.Rκ ∧ b.H₁ = j.Ra ∧
      b.H₂ = j.Gaa ∧ b.gκ = i.G₁ * j.Gκ₁ + i.G₂ * j.Gκ₂ ∧ b.ga = i.G₁ * j.Ga₁ + i.G₂ * j.Ga₂ ∧
        b.gg = i.G₁ * (j.G₁₁ * i.G₁ + j.G₁₂ * i.G₂) + i.G₂ * (j.G₁₂ * i.G₁ + j.G₂₂ * i.G₂) := by
  intro j i b
  obtain ⟨h₁, -⟩ := seedLinearized_contractions (J := J) (a := a) (κ := κ) (G := B) (V := B) he
  obtain ⟨-, h₂, h₃, -⟩ :=
      seedLinearized_contractions (J := J) (a := a) (κ := κ) (G := U) (V := B) he
  exact ⟨rfl, rfl, h₁, congrArg (2 * ·) (add_zero _), congrArg (2 * ·) (add_zero _),
      add_zero _, h₂, h₃,
    seedLinearized_contraction_hessian (G₁ := B) (G₂ := B) he hU⟩

/-- The contractions of the first derivatives of the argument. -/
private theorem arg_mixed (he : e 0 = (y : Space)) (hU : ContDiffAt ℝ 2 U (a, κ, (y : Space))) :
    let j := scaledAcousticGraphJet J U a κ y e
    let i := scaledAcousticGraphJet J B a κ y e
    let w := scaledAcousticGraphJet J W a κ y e
    let t := seedTrialOpArgOf (seedLinearizedFirst J B a κ y) (seedLinearizedIterated J U a κ y)
      (seedLinearizedFirst J W a κ y) 0
    t.q₀ = w.R ∧ t.q₁ = w.Ga ∧ t.gq = i.G₁ * w.G₁ + i.G₂ * w.G₂ ∧
      t.qκ = w.G₁ * j.Gκ₁ + w.G₂ * j.Gκ₂ ∧ t.qa = w.G₁ * j.Ga₁ + w.G₂ * j.Ga₂ ∧
      t.gh = (w.G₁ * (j.G₁₁ * i.G₁ + j.G₁₂ * i.G₂) + w.G₂ * (j.G₁₂ * i.G₁ + j.G₂₂ * i.G₂)) +
        (i.G₁ * (j.G₁₁ * w.G₁ + j.G₁₂ * w.G₂) + i.G₂ * (j.G₁₂ * w.G₁ + j.G₂₂ * w.G₂)) := by
  intro j i w t
  obtain ⟨h₁, -⟩ := seedLinearized_contractions (J := J) (a := a) (κ := κ) (G := B) (V := W) he
  obtain ⟨-, h₂, h₃, -⟩ :=
      seedLinearized_contractions (J := J) (a := a) (κ := κ) (G := U) (V := W) he
  refine ⟨rfl, rfl, h₁, h₂, h₃, ?_⟩
  simp only [t, seedTrialOpArgOf, sum_add_distrib]
  exact congrArg₂ (· + ·) (seedLinearized_contraction_hessian (G₁ := W) (G₂ := B) he hU)
    (seedLinearized_contraction_hessian (G₁ := B) (G₂ := W) he hU)

private theorem numerator_mixed (α L : ℝ) (he : e 0 = (y : Space))
    (hU : ContDiffAt ℝ 2 U (a, κ, (y : Space))) :
    (seedTrialOpInvOf (seedLinearizedFirst J B a κ y)
        (seedLinearizedIterated J U a κ y)).numerator α L κ =
      acousticOuterNumerator α L κ (acousticOuterFirst (scaledAcousticGraphJet J B a κ y e)) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := inv_mixed (J := J) (B := B) he hU
  rw [SeedTrialOpInv.numerator, h₁, h₃]
  simp only [acousticOuterNumerator, numerator, gradSq, acousticOuterJet, acousticOuterFirst]
  ring

/-- The first variation at the first jet of `B` with the second jet of `U`. -/
private theorem variation_mixed (α L : ℝ) (he : e 0 = (y : Space))
    (hU : ContDiffAt ℝ 2 U (a, κ, (y : Space))) :
    seedTrialOpOuterVar α L κ 0 (acousticOuterFirst (scaledAcousticGraphJet J B a κ y e))
        (acousticOuterFirst (scaledAcousticGraphJet J W a κ y e))
          (acousticOuterSecond (scaledAcousticGraphJet J U a κ y e)) =
      variationMap α L κ (seedLinearizedFirst J B a κ y) (seedLinearizedIterated J U a κ y)
        (seedLinearizedFirst J W a κ y) := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := inv_mixed (J := J) (B := B) he hU
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆⟩ := arg_mixed (J := J) (B := B) (W := W) he hU
  have hs : (seedTrialOpInvOf (seedLinearizedFirst J B a κ y)
      (seedLinearizedIterated J U a κ y)).slope α =
        acousticOuterSlope α (acousticOuterFirst (scaledAcousticGraphJet J B a κ y e)) := rfl
  change _ = seedTrialOpVariation α L κ _ _
  rw [seedTrialOpOuterVar_eq, seedTrialOpVariation]
  simp only [seedTrialOpVarN, seedTrialOpVarK, seedTrialOpVarA, seedTrialOpVarG,
    SeedTrialOpInv.radial, SeedTrialOpInv.time, SeedTrialOpInv.grad]
  rw [numerator_mixed α L he hU, hs]
  simp only [b₁, b₃, b₄, b₅, b₆, b₇, b₈, b₉, t₁, t₂, t₃, t₄, t₅, t₆]
  simp only [numeratorκ_acousticOuterJet, gradGNumerator_acousticOuterJet,
    numeratorA_acousticOuterJet, seedTrialOpNumeratorVar, seedTrialOpNumeratorRadialVar,
    seedTrialOpGradNumeratorVar, seedTrialOpNumeratorTimeVar]
  simp only [acousticOuterFirst, acousticOuterSecond, Matrix.cons_val]
  ring

end Mixed

section Average

variable (α L κ : ℝ) (u w : Frame → ℝ) (H : Frame → Frame → ℝ)

/-- The variation is continuous along a segment on which the denominators do not vanish. -/
private theorem continuousOn_variation (k : Frame)
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, (seedTrialOpInvOf (u + t • w) H).numerator α L κ ≠ 0)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, (seedTrialOpInvOf (u + t • w) H).slope α ≠ 0) :
    ContinuousOn (fun t : ℝ => seedTrialOpVariation α L κ (seedTrialOpInvOf (u + t • w) H)
      (seedTrialOpArgOf (u + t • w) H (Pi.single k 1) 0)) (Icc 0 1) := by
  have h₁ (n : Frame) : Continuous fun t : ℝ => (u + t • w) n :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hNc : Continuous fun t : ℝ => (seedTrialOpInvOf (u + t • w) H).numerator α L κ := by
    simp only [SeedTrialOpInv.numerator, seedTrialOpInvOf]
    fun_prop
  have hwc : Continuous fun t : ℝ => (seedTrialOpInvOf (u + t • w) H).slope α := by
    simp only [SeedTrialOpInv.slope, seedTrialOpInvOf]
    fun_prop
  have hNi := hNc.continuousOn.inv₀ hN
  have hwi := hwc.continuousOn.inv₀ hw
  have hvN : Continuous fun t : ℝ => seedTrialOpVarN α L κ (seedTrialOpInvOf (u + t • w) H)
      (seedTrialOpArgOf (u + t • w) H (Pi.single k 1) 0) := by
    simp only [seedTrialOpVarN, seedTrialOpInvOf, seedTrialOpArgOf]
    fun_prop
  have hvK : Continuous fun t : ℝ => seedTrialOpVarK α L κ (seedTrialOpInvOf (u + t • w) H)
      (seedTrialOpArgOf (u + t • w) H (Pi.single k 1) 0) := by
    simp only [seedTrialOpVarK, seedTrialOpInvOf, seedTrialOpArgOf]
    fun_prop
  have hvA : Continuous fun t : ℝ => seedTrialOpVarA α L κ (seedTrialOpInvOf (u + t • w) H)
      (seedTrialOpArgOf (u + t • w) H (Pi.single k 1) 0) := by
    simp only [seedTrialOpVarA, seedTrialOpInvOf, seedTrialOpArgOf]
    fun_prop
  have hvG : Continuous fun t : ℝ => seedTrialOpVarG α L κ (seedTrialOpInvOf (u + t • w) H)
      (seedTrialOpArgOf (u + t • w) H (Pi.single k 1) 0) := by
    simp only [seedTrialOpVarG, seedTrialOpInvOf, seedTrialOpArgOf]
    fun_prop
  have hr : Continuous fun t : ℝ => (seedTrialOpInvOf (u + t • w) H).radial α L κ := by
    simp only [SeedTrialOpInv.radial, seedTrialOpInvOf]
    fun_prop
  have ht : Continuous fun t : ℝ => (seedTrialOpInvOf (u + t • w) H).time α L κ := by
    simp only [SeedTrialOpInv.time, seedTrialOpInvOf]
    fun_prop
  have hg : Continuous fun t : ℝ => (seedTrialOpInvOf (u + t • w) H).grad α L κ := by
    simp only [SeedTrialOpInv.grad, seedTrialOpInvOf]
    fun_prop
  have hR : Continuous fun t : ℝ => (seedTrialOpInvOf (u + t • w) H).R := by
    simp only [seedTrialOpInvOf]
    fun_prop
  have hq₀ : (fun t : ℝ => (seedTrialOpArgOf (u + t • w) H (Pi.single k 1) 0).q₀) =
      fun _ => 2 * (Pi.single k (1 : ℝ) : Frame → ℝ) none := rfl
  have hq₁ : (fun t : ℝ => (seedTrialOpArgOf (u + t • w) H (Pi.single k 1) 0).q₁) =
      fun _ => (Pi.single k (1 : ℝ) : Frame → ℝ) (some none) := rfl
  have hH₂ : (fun t : ℝ => (seedTrialOpInvOf (u + t • w) H).H₂) =
      fun _ => H (some none) (some none) := rfl
  have c₀ : Continuous fun t : ℝ => (seedTrialOpArgOf (u + t • w) H (Pi.single k 1) 0).q₀ := by
    rw [hq₀]; exact continuous_const
  have c₁ : Continuous fun t : ℝ => (seedTrialOpArgOf (u + t • w) H (Pi.single k 1) 0).q₁ := by
    rw [hq₁]; exact continuous_const
  have c₂ : Continuous fun t : ℝ => (seedTrialOpInvOf (u + t • w) H).H₂ := by
    rw [hH₂]; exact continuous_const
  unfold seedTrialOpVariation
  have o {f : ℝ → ℝ} (hf : Continuous f) : ContinuousOn f (Icc 0 1) := hf.continuousOn
  have hconst (s : ℝ) : ContinuousOn (fun _ : ℝ => s) (Icc (0 : ℝ) 1) := continuousOn_const
  refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_) ?_) ?_
  · exact (hconst _).mul (o c₀)
  · exact (hconst _).mul ((hconst _).mul ((o c₀).mul ((o hr).mul hNi)))
  · exact ((hconst _).sub ((hconst _).mul ((hconst _).mul (o hR)))).mul
      ((((o hvK).mul (o hNc)).sub ((o hr).mul (o hvN))).mul (hNi.mul hNi))
  · exact (hconst _).mul ((hconst _).mul ((hconst _).mul
      ((((o hvG).mul (o hNc)).sub ((o hg).mul (o hvN))).mul (hNi.mul hNi))))
  · exact (hconst _).mul ((hconst _).mul (((((o hvA).mul (o hwc)).sub ((o ht).mul
      ((hconst _).mul (o c₁)))).mul (hwi.mul hwi)).sub ((hconst _).mul ((o c₂).mul
        ((((o hvN).mul ((o hwc).mul (o hwc))).sub ((o hNc).mul ((hconst _).mul ((o hwc).mul
          ((hconst _).mul (o c₁)))))).mul ((hwi.mul hwi).mul (hwi.mul hwi)))))))

/-- The averaged variation as a sum of the averaged coefficients. -/
private theorem integral_variationMap
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, (seedTrialOpInvOf (u + t • w) H).numerator α L κ ≠ 0)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, (seedTrialOpInvOf (u + t • w) H).slope α ≠ 0) (r : Frame → ℝ) :
    ∫ t in (0 : ℝ)..1, variationMap α L κ (u + t • w) H r =
      ∑ k, seedTrialOpC₁ α L κ u w H k * r k := by
  have h₁ (t : ℝ) : variationMap α L κ (u + t • w) H r = ∑ k, seedTrialOpVariation α L κ
      (seedTrialOpInvOf (u + t • w) H) (seedTrialOpArgOf (u + t • w) H (Pi.single k 1) 0) *
          r k := by
    conv_lhs => rw [eq_sum_single r]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact sum_congr rfl fun k _ => mul_comm _ _
  simp only [h₁]
  rw [intervalIntegral.integral_finsetSum fun k _ => ?_]
  · exact sum_congr rfl fun k _ => intervalIntegral.integral_mul_const _ _
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_variation α L κ u w H k hN hw).mul continuousOn_const

end Average

section Operator

variable {J a κ : ℝ} {y : UnitSphere} {e : OrthonormalBasis (Fin 3) ℝ Space} {U V W : Chart → ℝ}

private theorem first_add_smul (hU : ContDiffAt ℝ 2 U (a, κ, (y : Space)))
    (hV : ContDiffAt ℝ 2 V (a, κ, (y : Space))) (s : ℝ) :
    seedLinearizedFirst J (fun p => U p + s * V p) a κ y =
      seedLinearizedFirst J U a κ y + s • seedLinearizedFirst J V a κ y := by
  funext k
  have h := (hU.differentiableAt (by simp)).hasFDerivAt.add
    ((hV.differentiableAt (by simp)).hasFDerivAt.const_mul s)
  change fderiv ℝ (fun p => U p + s * V p) (a, κ, (y : Space)) _ = _
  rw [show fderiv ℝ (fun p => U p + s * V p) (a, κ, (y : Space)) = _ from h.fderiv]
  rfl

/-- Section 6.1: the outer trial operator at a point, for the base `U`, the trial field `V` and the
argument `W`, is the operator with the coefficients `seedTrialOpC₂` at the endpoint and
`seedTrialOpC₁` averaged on the segment, in the iterated derivatives along `∂_κ, ∂_a` and the scaled
rotations. -/
theorem outerSeedTrialOperator_eq_sum {α L c : ℝ} (he : e 0 = (y : Space))
    (hU : ContDiffAt ℝ 2 U (a, κ, (y : Space))) (hV : ContDiffAt ℝ 2 V (a, κ, (y : Space)))
    (hW : ContDiffAt ℝ 2 W (a, κ, (y : Space)))
    (hz : ((κ, acousticOuterFirst (scaledAcousticGraphJet J U a κ y e)),
      ((0 : ℝ), acousticOuterFirst (scaledAcousticGraphJet J V a κ y e))) ∈
        seedChirpSegmentDomain (outerSeedChirpDomain α L) c) :
    let u := seedLinearizedFirst J U a κ y
    let v := c • seedLinearizedFirst J V a κ y
    outerSeedTrialOperator α L κ c (acousticOuterFirst (scaledAcousticGraphJet J U a κ y e))
        (acousticOuterFirst (scaledAcousticGraphJet J V a κ y e))
        (acousticOuterFirst (scaledAcousticGraphJet J W a κ y e))
        (acousticOuterSecond (scaledAcousticGraphJet J U a κ y e))
        (acousticOuterSecond (scaledAcousticGraphJet J W a κ y e)) =
      ∑ k, ∑ n, seedTrialOpC₂ α L κ (u + v) k n * seedLinearizedIterated J W a κ y k n +
        ∑ k, seedTrialOpC₁ α L κ u v (seedLinearizedIterated J U a κ y) k *
          seedLinearizedFirst J W a κ y k := by
  intro u v
  set p := acousticOuterFirst (scaledAcousticGraphJet J U a κ y e) with hp
  set r := acousticOuterFirst (scaledAcousticGraphJet J V a κ y e) with hr
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (κ, p + t • (c • r)) ∈ outerSeedChirpDomain α L := fun t ht => by
    have h := hz t ht
    simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using h
  -- the graphs of the segment
  let G : ℝ → Chart → ℝ := fun s q => U q + s * V q
  have hG (s : ℝ) : ContDiffAt ℝ 2 (G s) (a, κ, (y : Space)) := hU.add (contDiffAt_const.mul hV)
  have hGj (s : ℝ) : acousticOuterFirst (scaledAcousticGraphJet J (G s) a κ y e) = p + s • r :=
    (acousticOuter_scaledAcousticGraphJet_add_mul e hU hV s).1
  have hGf (s : ℝ) : seedLinearizedFirst J (G s) a κ y = u + s • seedLinearizedFirst J V a κ y :=
    first_add_smul hU hV s
  have hseg (t : ℝ) : p + t • (c • r) = p + (t * c) • r := by rw [smul_smul]
  have hsegf (t : ℝ) : u + t • v = u + (t * c) • seedLinearizedFirst J V a κ y := by rw [smul_smul]
  have hsymm := hW.isSymmSndFDerivAt (by simp)
  have hK₀ (k : Frame) : seedLinearizedIterated J W a κ y none k =
      seedLinearizedIterated J W a κ y k none := by
    rcases k with _ | _ | k
    · rfl
    · exact congrArg (· + (0 : ℝ)) (hsymm.eq _ _)
    · exact congrArg (· + (0 : ℝ)) (hsymm.eq _ _)
  have hK₁ (k : Frame) : seedLinearizedIterated J W a κ y (some none) k =
      seedLinearizedIterated J W a κ y k (some none) := by
    rcases k with _ | _ | k
    · exact congrArg (· + (0 : ℝ)) (hsymm.eq _ _)
    · rfl
    · exact congrArg (· + (0 : ℝ)) (hsymm.eq _ _)
  have h₁ : acousticOuterPrincipal α L κ (p + c • r)
      (acousticOuterSecond (scaledAcousticGraphJet J W a κ y e)) =
        principalMap α L κ (u + v) (seedLinearizedIterated J W a κ y) := by
    have h : acousticOuterPrincipal α L κ
        (acousticOuterFirst (scaledAcousticGraphJet J (G c) a κ y e))
        (acousticOuterSecond (scaledAcousticGraphJet J W a κ y e)) =
          principalMap α L κ (seedLinearizedFirst J (G c) a κ y)
              (seedLinearizedIterated J W a κ y) :=
      acousticOuterPrincipal_eq_seedTrialOpPrincipal α L he (hG c) hW
    rwa [hGj, hGf] at h
  have hvar (t : ℝ) : seedTrialOpOuterVar α L κ 0 (p + t • (c • r))
      (acousticOuterFirst (scaledAcousticGraphJet J W a κ y e))
        (acousticOuterSecond (scaledAcousticGraphJet J U a κ y e)) =
          variationMap α L κ (u + t • v) (seedLinearizedIterated J U a κ y)
            (seedLinearizedFirst J W a κ y) := by
    have h := variation_mixed (J := J) (B := G (t * c)) (W := W) α L he hU
    rwa [hGj, hGf, ← hseg, ← hsegf] at h
  have hN : ∀ t ∈ Icc (0 : ℝ) 1, (seedTrialOpInvOf (u + t • v)
      (seedLinearizedIterated J U a κ y)).numerator α L κ ≠ 0 := fun t ht => by
    have h := numerator_mixed (J := J) (B := G (t * c)) α L he hU
    rw [hGj, hGf, ← hseg, ← hsegf] at h
    rw [h]
    exact (hmem t ht).2.1
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, (seedTrialOpInvOf (u + t • v)
      (seedLinearizedIterated J U a κ y)).slope α ≠ 0 := fun t ht => by
    have h : (seedTrialOpInvOf (seedLinearizedFirst J (G (t * c)) a κ y)
        (seedLinearizedIterated J U a κ y)).slope α =
          acousticOuterSlope α (acousticOuterFirst
              (scaledAcousticGraphJet J (G (t * c)) a κ y e)) := rfl
    rw [hGj, hGf, ← hseg, ← hsegf] at h
    rw [h]
    exact (hmem t ht).2.2
  rw [outerSeedTrialOperator_eq_integral p r _ _ _ hmem, h₁,
      principalMap_eq_sum α L κ (u + v) hK₀ hK₁]
  simp only [hvar]
  rw [integral_variationMap α L κ u v _ hN hw]

end Operator

end NLW
