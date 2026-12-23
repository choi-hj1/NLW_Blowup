module

public import NLW.Acoustic.SeedLinearizedOuterSum
import all NLW.Acoustic.AcousticEndpointLinearization
import NLW.Acoustic.SeedTrialOpOuterVariation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficients of the linearized scaled equation

Section 3.1, (3.5), and Sections 6.1 and 6.5. The variation of the damped scaled equation at a graph
`G` in the direction `V` is the sum of the coefficients of the outer prescription at the base `G`
and the trial field zero, times the iterated derivatives of `V` along `∂_κ`, `∂_a` (`a` is the slow
time) and the scaled rotations, plus `δ` times a first-order operator.
-/

public section

open Finset MeasureTheory
open scoped BigOperators ContDiff Interval

namespace NLW

open ScaledAcousticJet

local notation "Chart" => ℝ × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))

section Linear

variable (α L κ : ℝ) (u : Frame → ℝ) (H : Frame → Frame → ℝ)

/-- The principal part as a linear map of the second derivatives. -/
private noncomputable def principalMap : (Frame → Frame → ℝ) →ₗ[ℝ] ℝ where
  toFun K := seedTrialOpPrincipal α L κ (seedTrialOpInvOf u 0) (seedTrialOpArgOf u 0 0 K)
  map_add' K K' := by
    simp only [seedTrialOpPrincipal, seedTrialOpArgOf, Pi.add_apply, mul_add, add_mul,
      sum_add_distrib]
    ring
  map_smul' s K := by
    have h (f : Fin 3 → ℝ) : ∑ i, s * f i = s * ∑ i, f i := (mul_sum _ _ _).symm
    have h₁ (i : Frame) : ∑ j, u (some (some j)) * (s * K i (some (some j))) =
        s * ∑ j, u (some (some j)) * K i (some (some j)) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have h₂ : ∑ i, ∑ j, u (some (some i)) * (s * K (some (some i)) (some (some j)) *
        u (some (some j))) = s * ∑ i, ∑ j, u (some (some i)) *
          (K (some (some i)) (some (some j)) * u (some (some j))) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp only [seedTrialOpPrincipal, seedTrialOpArgOf, Pi.smul_apply, smul_eq_mul, h, h₁, h₂,
      RingHom.id_apply]
    ring

/-- The first variation as a linear map of the first derivatives. -/
private noncomputable def variationMap : (Frame → ℝ) →ₗ[ℝ] ℝ where
  toFun q := seedTrialOpVariation α L κ (seedTrialOpInvOf u H) (seedTrialOpArgOf u H q 0)
  map_add' q q' := by
    simp only [seedTrialOpVariation, seedTrialOpVarN, seedTrialOpVarK, seedTrialOpVarA,
      seedTrialOpVarG, seedTrialOpArgOf, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
    ring
  map_smul' s q := by
    have h₁ (f : Fin 3 → ℝ) : ∑ j, f j * (s * q (some (some j))) =
        s * ∑ j, f j * q (some (some j)) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have h₂ (f : Fin 3 → ℝ) : ∑ j, s * q (some (some j)) * f j =
        s * ∑ j, q (some (some j)) * f j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have h₃ : ∑ i, ∑ j, (s * q (some (some i)) * (H (some (some i)) (some (some j)) *
        u (some (some j))) + u (some (some i)) * (H (some (some i)) (some (some j)) *
          (s * q (some (some j))))) = s * ∑ i, ∑ j, (q (some (some i)) *
            (H (some (some i)) (some (some j)) * u (some (some j))) + u (some (some i)) *
              (H (some (some i)) (some (some j)) * q (some (some j)))) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp only [seedTrialOpVariation, seedTrialOpVarN, seedTrialOpVarK, seedTrialOpVarA,
      seedTrialOpVarG, seedTrialOpArgOf, Pi.smul_apply, smul_eq_mul, h₁, h₂, h₃, RingHom.id_apply]
    ring

/-- The coefficients of the damping term: the variation of `k ℋ / (2 w)`. -/
@[expose] noncomputable def seedLinearizedFarDamp (k : Frame) : ℝ :=
  let b := seedTrialOpInvOf u 0
  let t := seedTrialOpArgOf u 0 (Pi.single k 1) 0
  1 / 2 * ((1 + 2 * α) * ((seedTrialOpVarN α L κ b t * b.slope α -
    b.numerator α L κ * (α * t.q₁)) * ((b.slope α)⁻¹ * (b.slope α)⁻¹)))

private noncomputable def dampMap : (Frame → ℝ) →ₗ[ℝ] ℝ where
  toFun q := 1 / 2 * ((1 + 2 * α) * ((seedTrialOpVarN α L κ (seedTrialOpInvOf u 0)
      (seedTrialOpArgOf u 0 q 0) * (seedTrialOpInvOf u 0).slope α -
    (seedTrialOpInvOf u 0).numerator α L κ * (α * (seedTrialOpArgOf u 0 q 0).q₁)) *
      (((seedTrialOpInvOf u 0).slope α)⁻¹ * ((seedTrialOpInvOf u 0).slope α)⁻¹)))
  map_add' q q' := by
    simp only [seedTrialOpVarN, seedTrialOpArgOf, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
    ring
  map_smul' s q := by
    have h₁ (f : Fin 3 → ℝ) : ∑ j, f j * (s * q (some (some j))) =
        s * ∑ j, f j * q (some (some j)) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp only [seedTrialOpVarN, seedTrialOpArgOf, Pi.smul_apply, smul_eq_mul, h₁, RingHom.id_apply]
    ring

private theorem eq_sum_single (q : Frame → ℝ) : q = ∑ k, q k • (Pi.single k 1 : Frame → ℝ) := by
  refine funext fun j => ?_
  simp [Finset.sum_apply, Pi.single_apply]

private theorem eq_sum_unit (K : Frame → Frame → ℝ) :
    K = ∑ k, ∑ n, K k n • seedTrialOpUnit k n := by
  refine funext fun i => funext fun j => ?_
  simp only [seedTrialOpUnit, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · rw [Finset.sum_eq_single j (fun n _ hn => ?_) (fun h => absurd (Finset.mem_univ j) h)]
    · simp
    · simp [hn.symm]
  · refine Finset.sum_eq_zero fun n _ => ?_
    simp [hk.symm]

private theorem variationMap_eq_sum (q : Frame → ℝ) : variationMap α L κ u H q =
    ∑ k, seedTrialOpC₁ α L κ u 0 H k * q k := by
  conv_lhs => rw [eq_sum_single q]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine sum_congr rfl fun k _ => ?_
  have h : seedTrialOpC₁ α L κ u 0 H k = variationMap α L κ u H (Pi.single k 1) := by
    simp only [seedTrialOpC₁, smul_zero, add_zero, intervalIntegral.integral_const, sub_zero,
      one_smul]
    rfl
  rw [h, mul_comm]

private theorem dampMap_eq_sum (q : Frame → ℝ) : dampMap α L κ u q =
    ∑ k, seedLinearizedFarDamp α L κ u k * q k := by
  conv_lhs => rw [eq_sum_single q]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- The transposed second derivatives have the same principal part if the derivatives along `∂_κ` and
`∂_a` commute with the others. -/
private theorem principalMap_transpose {K : Frame → Frame → ℝ}
    (h₀ : ∀ k, K none k = K k none) (h₁ : ∀ k, K (some none) k = K k (some none)) :
    principalMap α L κ u (fun k n => K n k) = principalMap α L κ u K := by
  have h₂ : ∑ i, ∑ j, u (some (some i)) * (K (some (some j)) (some (some i)) * u (some (some j))) =
      ∑ i, ∑ j, u (some (some i)) * (K (some (some i)) (some (some j)) * u (some (some j))) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h₃ (K' : Frame → Frame → ℝ) : principalMap α L κ u K' =
      seedTrialOpPrincipal α L κ (seedTrialOpInvOf u 0) (seedTrialOpArgOf u 0 0 K') := rfl
  have h₄ (i : Fin 3) : K (some (some i)) none = K none (some (some i)) := (h₀ _).symm
  have h₅ (i : Fin 3) : K (some (some i)) (some none) = K (some none) (some (some i)) := (h₁ _).symm
  have h₆ : K none (some none) = K (some none) none := h₀ _
  rw [h₃, h₃]
  simp only [seedTrialOpPrincipal, seedTrialOpArgOf, h₂, h₄, h₅, h₆]

private theorem principalMap_eq_sum {K : Frame → Frame → ℝ}
    (h₀ : ∀ k, K none k = K k none) (h₁ : ∀ k, K (some none) k = K k (some none)) :
    principalMap α L κ u K = ∑ k, ∑ n, seedTrialOpC₂ α L κ u k n * K k n := by
  have h (K' : Frame → Frame → ℝ) : principalMap α L κ u K' =
      ∑ k, ∑ n, K' k n * principalMap α L κ u (seedTrialOpUnit k n) := by
    conv_lhs => rw [eq_sum_unit K']
    simp only [map_sum, map_smul, smul_eq_mul]
  have h₂ : principalMap α L κ u K = ∑ k, ∑ n, K k n * principalMap α L κ u (seedTrialOpUnit n k) := by
    rw [← principalMap_transpose α L κ u h₀ h₁, h, sum_comm]
  have h₃ (k n : Frame) : seedTrialOpC₂ α L κ u k n = (principalMap α L κ u (seedTrialOpUnit k n) +
      principalMap α L κ u (seedTrialOpUnit n k)) / 2 := rfl
  have h₄ : ∑ k, ∑ n, seedTrialOpC₂ α L κ u k n * K k n =
      (∑ k, ∑ n, K k n * principalMap α L κ u (seedTrialOpUnit k n) +
        ∑ k, ∑ n, K k n * principalMap α L κ u (seedTrialOpUnit n k)) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun n _ => by rw [h₃]; ring
  rw [h₄, ← h K, ← h₂]
  ring

/-- The principal part of the outer prescription is the sum of its coefficients times the second
derivatives, if the derivatives along `∂_κ` and `∂_a` commute with the others. -/
theorem seedLinearized_principal_eq_sum {K : Frame → Frame → ℝ}
    (h₀ : ∀ k, K none k = K k none) (h₁ : ∀ k, K (some none) k = K k (some none)) :
    ∑ k, ∑ n, seedTrialOpC₂ α L κ u k n * K k n =
      seedTrialOpPrincipal α L κ (seedTrialOpInvOf u 0) (seedTrialOpArgOf u 0 0 K) :=
  (principalMap_eq_sum α L κ u h₀ h₁).symm

/-- The first variation at one base is the sum of its coefficients times the first derivatives. -/
theorem seedLinearized_variation_eq_sum (q : Frame → ℝ) :
    ∑ k, seedTrialOpC₁ α L κ u 0 H k * q k =
      seedTrialOpVariation α L κ (seedTrialOpInvOf u H) (seedTrialOpArgOf u H q 0) :=
  (variationMap_eq_sum α L κ u H q).symm

end Linear

section Outer

variable {J a κ : ℝ} {y : UnitSphere} {e : OrthonormalBasis (Fin 3) ℝ Space} {G V : Chart → ℝ}

/-- The variation of the damped scaled equation is the undamped one plus `δ` times the damping term. -/
private theorem outerVar_damp (α L κ δ : ℝ) (p q : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) :
    seedTrialOpOuterVar α L κ δ p q H = seedTrialOpOuterVar α L κ 0 p q H +
      δ * (1 / 2 * ((1 + 2 * α) * ((seedTrialOpNumeratorVar α L κ p q * acousticOuterSlope α p -
        acousticOuterNumerator α L κ p * (α * q.2.1)) *
          ((acousticOuterSlope α p)⁻¹ * (acousticOuterSlope α p)⁻¹)))) := by
  simp only [seedTrialOpOuterVar, div_eq_mul_inv, pow_two, mul_inv]
  ring

/-- Section 3.1, (3.5) and Section 6.5: the variation of the damped scaled equation at a graph `G`
of class `C²` in the direction `V`, at a point where the three denominators do not vanish. The
coefficients are those of the outer prescription with the base `G` and the trial field zero. -/
theorem seedLinearizedOuter_eq_sum (α L δ : ℝ) (he : e 0 = (y : Space))
    (hG : ContDiffAt ℝ 2 G (a, κ, (y : Space))) (hV : ContDiffAt ℝ 2 V (a, κ, (y : Space)))
    (hd : chartDenom α L κ ≠ 0)
    (hN : acousticOuterNumerator α L κ (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e)) ≠ 0)
    (hw : acousticOuterSlope α (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e)) ≠ 0) :
    let u := seedLinearizedFirst J G a κ y
    seedLinearizedOuter α L κ δ (acousticOuterFirst (scaledAcousticGraphJet J G a κ y e))
        (acousticOuterSecond (scaledAcousticGraphJet J G a κ y e))
          (acousticOuterFirst (scaledAcousticGraphJet J V a κ y e))
            (acousticOuterSecond (scaledAcousticGraphJet J V a κ y e)) =
      ∑ k, ∑ n, seedTrialOpC₂ α L κ u k n * seedLinearizedIterated J V a κ y k n +
        ∑ k, (seedTrialOpC₁ α L κ u 0 (seedLinearizedIterated J G a κ y) k +
          δ * seedLinearizedFarDamp α L κ u k) * seedLinearizedFirst J V a κ y k := by
  intro u
  set p := acousticOuterFirst (scaledAcousticGraphJet J G a κ y e) with hp
  set H := acousticOuterSecond (scaledAcousticGraphJet J G a κ y e) with hH
  set r := acousticOuterFirst (scaledAcousticGraphJet J V a κ y e) with hr
  -- the derivative in the first jet
  have hvar : fderiv ℝ (fun x => acousticOuterResidual α L κ δ x H) p r =
      seedTrialOpOuterVar α L κ δ p r H := by
    have h₁ : DifferentiableAt ℝ (fun x => acousticOuterResidual α L κ δ x H) p := by
      have h := (contDiffAt_acousticOuterResidual (δ := δ) (z := (p, H)) hd hN hw).differentiableAt
        (by simp)
      exact DifferentiableAt.comp (g := fun x : AcousticOuterFirstJet × AcousticOuterSecondJet =>
        acousticOuterResidual α L κ δ x.1 x.2) p h
          (differentiableAt_id.prodMk (differentiableAt_const H))
    have h₂ := hasDerivAt_acousticOuterResidual_line p r H δ hN hw
    have h₃ : HasDerivAt (fun s : ℝ => p + s • r) r 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const r).const_add p
    have h₀ : p + (0 : ℝ) • r = p := by rw [zero_smul, add_zero]
    have h₄ := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h₁.hasFDerivAt h₃ h₀.symm
    exact h₄.unique h₂
  have hsymm := hV.isSymmSndFDerivAt (by simp)
  have hK₀ (k : Frame) : seedLinearizedIterated J V a κ y none k =
      seedLinearizedIterated J V a κ y k none := by
    rcases k with _ | _ | k
    · rfl
    · exact congrArg (· + (0 : ℝ)) (hsymm.eq _ _)
    · exact congrArg (· + (0 : ℝ)) (hsymm.eq _ _)
  have hK₁ (k : Frame) : seedLinearizedIterated J V a κ y (some none) k =
      seedLinearizedIterated J V a κ y k (some none) := by
    rcases k with _ | _ | k
    · exact congrArg (· + (0 : ℝ)) (hsymm.eq _ _)
    · rfl
    · exact congrArg (· + (0 : ℝ)) (hsymm.eq _ _)
  have h₁ : acousticOuterPrincipal α L κ p (acousticOuterSecond (scaledAcousticGraphJet J V a κ y e)) =
      principalMap α L κ u (seedLinearizedIterated J V a κ y) :=
    acousticOuterPrincipal_eq_seedTrialOpPrincipal α L he hG hV
  have h₂ : seedTrialOpOuterVar α L κ 0 p r H =
      variationMap α L κ u (seedLinearizedIterated J G a κ y) (seedLinearizedFirst J V a κ y) :=
    seedTrialOpOuterVar_eq_seedTrialOpVariation α L he hG hV
  have h₃ : 1 / 2 * ((1 + 2 * α) * ((seedTrialOpNumeratorVar α L κ p r * acousticOuterSlope α p -
      acousticOuterNumerator α L κ p * (α * r.2.1)) *
        ((acousticOuterSlope α p)⁻¹ * (acousticOuterSlope α p)⁻¹))) =
          dampMap α L κ u (seedLinearizedFirst J V a κ y) := by
    obtain ⟨c₁, -⟩ := seedLinearized_contractions (J := J) (G := G) (V := V) he
    obtain ⟨c₂, -⟩ := seedLinearized_contractions (J := J) (G := G) (V := G) he
    have hs : ∑ i, u (some (some i)) * seedLinearizedFirst J V a κ y (some (some i)) = _ := c₁
    have hs' : ∑ i, u (some (some i)) * u (some (some i)) = _ := c₂
    change _ = 1 / 2 * ((1 + 2 * α) * _)
    simp only [seedTrialOpVarN, seedTrialOpArgOf, seedTrialOpInvOf, SeedTrialOpInv.slope,
      SeedTrialOpInv.numerator, hs, hs', seedTrialOpNumeratorVar, acousticOuterSlope,
      acousticOuterNumerator, ScaledAcousticJet.slope, numerator, gradSq, acousticOuterJet]
    simp only [hp, hr, acousticOuterFirst]
    have e₁ : 2 * u none = (scaledAcousticGraphJet J G a κ y e).R := rfl
    have e₂ : 2 * seedLinearizedFirst J V a κ y none = (scaledAcousticGraphJet J V a κ y e).R := rfl
    have e₃ : u (some none) = (scaledAcousticGraphJet J G a κ y e).Ga := rfl
    have e₄ : seedLinearizedFirst J V a κ y (some none) = (scaledAcousticGraphJet J V a κ y e).Ga :=
      rfl
    rw [e₁, e₂, e₃, e₄]
    ring
  rw [seedLinearizedOuter, hvar, outerVar_damp, h₁, h₂, h₃, principalMap_eq_sum α L κ u hK₀ hK₁,
    variationMap_eq_sum, dampMap_eq_sum]
  simp only [add_mul, sum_add_distrib, mul_sum, mul_assoc]

end Outer

end NLW
