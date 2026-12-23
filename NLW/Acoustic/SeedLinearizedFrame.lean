module

public import NLW.Acoustic.SeedLinearizedJet
public import NLW.Acoustic.SeedTrialOpGlobal
public import NLW.Acoustic.ShiftedWeakToClassical
import NLW.Acoustic.SeedTrialOpCoefficients
import NLW.Acoustic.ShiftedCloseInterior
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The true shifted linearization in the global frame of the ball

Section 6.5 and (2.12). The shifted linearization of the interior equation at a graph is an operator
of second order in the fields `X_none = ∂_τ` and `X_i = E_i`, the orthonormal frame of the ball. The
shift replaces `∂_τ` by `∂_τ - γ` on the argument. Its coefficients are the values of the variation
of the equation at the jets of the graph on unit jets.
-/

public section

open Finset Set
open scoped BigOperators ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space

section Linear

variable {n : ℕ}

/-- The variation of the interior equation at the graph jets `P, H`, as a linear map of the jets of
the argument. -/
@[expose] noncomputable def seedLinearizedMap (α δ : ℝ) (P : SeedFirstJet n) (H : SeedHessianJet n) :
    SeedFirstJet n × SeedHessianJet n →ₗ[ℝ] ℝ where
  toFun x := acousticInteriorVariation α δ P x.1 H x.2
  map_add' x y := by
    have h : seedSpacelikeVariation P (x.1 + y.1) =
        seedSpacelikeVariation P x.1 + seedSpacelikeVariation P y.1 := by
      simp only [seedSpacelikeVariation, Prod.snd_add, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
      ring
    simp only [acousticInteriorVariation, Prod.fst_add, Prod.snd_add, seedLinearized_contract_add,
      seedTensorVariation_add, map_add, h]
    ring
  map_smul' s x := by
    have h : seedSpacelikeVariation P (s • x.1) = s * seedSpacelikeVariation P x.1 := by
      simp only [seedSpacelikeVariation, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_neg,
        Finset.mul_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by ring)
    simp only [acousticInteriorVariation, Prod.smul_fst, Prod.smul_snd,
      seedLinearized_contract_smul, seedTensorVariation_smul, map_smul, h, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem seedLinearizedMap_apply (α δ : ℝ) (P : SeedFirstJet n) (H : SeedHessianJet n)
    (x : SeedFirstJet n × SeedHessianJet n) :
    seedLinearizedMap α δ P H x = acousticInteriorVariation α δ P x.1 H x.2 := rfl

end Linear

section Frame

variable (α δ γ : ℝ) (P : SeedFirstJet 3) (H : SeedHessianJet 3)

/-- The coefficient of `X_k X_l`. -/
@[expose] noncomputable def seedLinearizedCoeff₂ (k l : Option (Fin 3)) : ℝ :=
  acousticInteriorVariation α δ P 0 H (seedTrialOpUnitSecond k l)

/-- The coefficient of `X_k` without the shift, with the coordinates `y` of the connection. -/
@[expose] noncomputable def seedLinearizedCoeff₁ (y : Fin 3 → ℝ) (k : Option (Fin 3)) : ℝ :=
  acousticInteriorVariation α δ P (seedTrialOpUnitFirst k) H (seedTrialOpConnection y k)

/-- The jets of an argument with value `a`, with `∂_τ` replaced by `∂_τ - γ`. -/
theorem seedLinearizedMap_shift (a : ℝ) (v : SeedFirstJet 3) (K : SeedHessianJet 3) :
    seedLinearizedMap α δ P H ((v.1 - γ * a, v.2),
        K + (0, fun i => -γ * v.2 i, -2 * γ * v.1 + γ ^ 2 * a)) =
      seedLinearizedMap α δ P H (v, K) -
        ∑ k, γ * (seedLinearizedCoeff₂ α δ P H none k + seedLinearizedCoeff₂ α δ P H k none) *
          (k.elim v.1 v.2) +
        (γ ^ 2 * seedLinearizedCoeff₂ α δ P H none none -
          γ * seedLinearizedCoeff₁ α δ P H 0 none) * a := by
  have h : (((v.1 - γ * a, v.2), K + (0, fun i => -γ * v.2 i, -2 * γ * v.1 + γ ^ 2 * a)) :
      SeedFirstJet 3 × SeedHessianJet 3) = (v, K) -
        ∑ k : Option (Fin 3), (γ * (k.elim v.1 v.2)) •
          (((0 : SeedFirstJet 3), seedTrialOpUnitSecond none k) + (0, seedTrialOpUnitSecond k none)) +
        ((γ ^ 2 * a) • ((0 : SeedFirstJet 3), seedTrialOpUnitSecond none none) -
          (γ * a) • (seedTrialOpUnitFirst none, seedTrialOpConnection 0 none)) := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (Prod.ext (funext fun i => funext fun j => ?_)
      (Prod.ext (funext fun i => ?_) ?_))
    · simp [Prod.fst_sum, seedTrialOpUnitFirst]
      ring
    · simp [Prod.fst_sum, seedTrialOpUnitFirst]
    · simp [Prod.fst_sum, Prod.snd_sum, Fintype.sum_option, seedTrialOpUnitSecond,
        seedTrialOpConnection]
    · have h₁ (x : Fin 3) : (if i = x then (1 / 2 : ℝ) else 0) + (if i = x then 1 / 2 else 0) =
          if i = x then 1 else 0 := by
        split_ifs <;> norm_num
      simp only [Prod.snd_sub, Prod.snd_add, Prod.fst_add, Prod.fst_sub, Prod.snd_sum, Prod.fst_sum,
        Fintype.sum_option, Finset.sum_apply, seedTrialOpUnitSecond, seedTrialOpConnection,
        Pi.single_apply, Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Option.elim, h₁, Pi.zero_apply, Prod.snd_zero, Prod.fst_zero, mul_zero, zero_add,
        add_zero, sub_zero, mul_ite, mul_one, sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    · simp [Prod.snd_sum, Fintype.sum_option, seedTrialOpUnitSecond, seedTrialOpConnection]
      ring
  rw [h, map_add, map_sub, map_sub, map_sum]
  simp only [map_smul, map_add, smul_eq_mul, seedLinearizedMap_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun k _ => ?_)) ?_
  · change _ * (seedLinearizedCoeff₂ α δ P H none k + seedLinearizedCoeff₂ α δ P H k none) = _
    ring
  · change _ * seedLinearizedCoeff₂ α δ P H none none - _ * seedLinearizedCoeff₁ α δ P H 0 none = _
    ring

/-- The coefficient of `X_k` with the shift. -/
@[expose] noncomputable def seedLinearizedShift₁ (y : Fin 3 → ℝ) (k : Option (Fin 3)) : ℝ :=
  seedLinearizedCoeff₁ α δ P H y k -
    γ * (seedLinearizedCoeff₂ α δ P H none k + seedLinearizedCoeff₂ α δ P H k none)

/-- The coefficient of order zero, which comes from the shift. -/
@[expose] noncomputable def seedLinearizedShift₀ : ℝ :=
  γ ^ 2 * seedLinearizedCoeff₂ α δ P H none none - γ * seedLinearizedCoeff₁ α δ P H 0 none

end Frame

/-- (2.12) and Section 6.5: the shifted linearization at a graph `G`, applied to a function `u` of
class `C²`, as an operator of second order in the frame of the ball, for `α ≠ 0`. The graph enters
through its first and covariant second jets along the clock orbits. -/
theorem seedLinearized_shiftedOperator_eq_sum {α : ℝ} (hα : α ≠ 0) (δ γ ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (G : Slow → ℝ) {u : Slow → ℝ} (hu : ContDiff ℝ 2 u)
    (z : Slow) :
    shiftedInteriorChartOperator α δ γ (ε⁻¹ • Ω) b
        (fun η => graphTrialBallSlowSlice (ε⁻¹ • Ω) η G) u z =
      ∑ k, ∑ l, seedLinearizedCoeff₂ α δ (seedTrialOpBallFirst ε Ω b G z)
          (seedTrialOpBallSecond ε Ω b G z) k l *
            seedTrialOpDeriv ε Ω b k (seedTrialOpDeriv ε Ω b l u) z +
        ∑ k, seedLinearizedShift₁ α δ γ (seedTrialOpBallFirst ε Ω b G z)
          (seedTrialOpBallSecond ε Ω b G z) (fun j => seedTrialOpCoordinate b j z.2) k *
            seedTrialOpDeriv ε Ω b k u z +
          seedLinearizedShift₀ α δ γ (seedTrialOpBallFirst ε Ω b G z)
            (seedTrialOpBallSecond ε Ω b G z) * u z := by
  set P := seedTrialOpBallFirst ε Ω b G z with hP
  set H := seedTrialOpBallSecond ε Ω b G z with hH
  let v := seedTrialOpBallFirst ε Ω b u z
  let K := seedTrialOpBallSecond ε Ω b u z
  obtain ⟨y, hy⟩ : ∃ y, similarityToHyperboloid y = z.2 :=
    ⟨_, similarityToHyperboloid_acousticHyperboloidToSimilarity z.2⟩
  have hslice : ContDiffAt ℝ 2 (graphTrialBallSlowSlice (ε⁻¹ • Ω) z.1 u)
      (0, similarityToHyperboloid y) :=
    (hu.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk
      contDiff_snd)).contDiffAt
  have h₁ : shiftedInteriorChartOperator α δ γ (ε⁻¹ • Ω) b
      (fun η => graphTrialBallSlowSlice (ε⁻¹ • Ω) η G) u z =
        seedLinearizedMap α δ P H ((v.1 - γ * u z, v.2),
          K + (0, fun i => -γ * v.2 i, -2 * γ * v.1 + γ ^ 2 * u z)) := by
    have h₂ := shiftedInteriorChartOperator_eq_normalized (δ := δ) (γ := γ) hα one_ne_zero
      (ε⁻¹ • Ω) b (fun η => graphTrialBallSlowSlice (ε⁻¹ • Ω) η G) (η := z.1) (y := y)
        hu.contDiffAt
    have h₃ := shiftedInteriorNormalizedOperator_principalPart (δ := δ) (γ := γ) hα one_ne_zero b
      (graphTrialBallSlowSlice (ε⁻¹ • Ω) z.1 G) (graphTrialBallSlowSlice (ε⁻¹ • Ω) z.1 u) y hslice
    dsimp only at h₃
    rw [hy] at h₂ h₃
    have hu₀ : graphTrialBallSlowSlice (ε⁻¹ • Ω) z.1 u ((0 : ℝ), z.2) = u z := by
      simp [graphTrialBallSlowSlice]
    rw [hu₀] at h₃
    refine (h₂.trans h₃).trans ?_
    rw [seedLinearizedMap_apply, acousticInteriorVariation, acousticInteriorVariation,
      seedLinearized_contract_add]
    change seedContract K (seedTensor α P) + _ = _
    simp only [add_assoc]
    rfl
  have hjet := seedTrialOpBall_jets_eq ε Ω b hu z
  have hk (k : Option (Fin 3)) : k.elim v.1 v.2 = seedTrialOpDeriv ε Ω b k u z := by
    have h := seedTrialOpBallFirst_eq ε Ω b (hu.of_le one_le_two) z
    cases k with
    | none => exact congrArg Prod.fst h
    | some i => exact congrFun (congrArg Prod.snd h) i
  rw [h₁, seedLinearizedMap_shift]
  have h₄ : seedLinearizedMap α δ P H (v, K) =
      ∑ k, ∑ l, seedLinearizedCoeff₂ α δ P H k l *
          seedTrialOpDeriv ε Ω b k (seedTrialOpDeriv ε Ω b l u) z +
        ∑ k, seedLinearizedCoeff₁ α δ P H (fun j => seedTrialOpCoordinate b j z.2) k *
          seedTrialOpDeriv ε Ω b k u z := by
    refine (congrArg (seedLinearizedMap α δ P H) hjet).trans ?_
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun k _ => sum_congr rfl fun l _ => mul_comm _ _)
      (sum_congr rfl fun k _ => mul_comm _ _)
  rw [h₄]
  simp only [hk, seedLinearizedShift₁, seedLinearizedShift₀, sub_mul, Finset.sum_sub_distrib]
  ring

end NLW
