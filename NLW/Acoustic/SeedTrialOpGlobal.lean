module

public import NLW.Acoustic.SeedTrialOpFrameField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The ball operator of a trial field with coefficients in the global frame

Proof of Lemma 6.2 in the ball. At every point where the denominators are nondegenerate, the ball
prescription of a trial field `v` applied to `u` is `∑ a_{kl}(v) X_k X_l u + ∑ b_k(v) X_k u`, where
`X_none = ∂_τ` and `X_i = E_i` is the orthonormal frame of the ball. The coefficients are the values
of the operator on unit jets. They depend on `v` only through its first derivatives in the frame.
-/

public section

open Finset Set
open scoped BigOperators ContDiff RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

section Linear

variable {n : ℕ}

/-- The operator is additive in the jets of the argument. -/
theorem seedTrialOperator_add {α c : ℝ} {p v : SeedFirstJet n}
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α c p v t) (q q' : SeedFirstJet n)
    (H K K' : SeedHessianJet n) :
    seedTrialOperator α c p v (q + q') H (K + K') =
      seedTrialOperator α c p v q H K + seedTrialOperator α c p v q' H K' := by
  have h (q : SeedFirstJet n) (K : SeedHessianJet n) : seedTrialOperator α c p v q H K =
      seedContract K (seedTensor α (seedJetSegment p v c 1)) + seedTrialOpAveraged α c p v H q := rfl
  have hK : seedContract (K + K') (seedTensor α (seedJetSegment p v c 1)) =
      seedContract K (seedTensor α (seedJetSegment p v c 1)) +
        seedContract K' (seedTensor α (seedJetSegment p v c 1)) := by
    simp only [seedContract_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
      sum_add_distrib, mul_add]
    ring
  rw [h, h, h, hK, seedTrialOpAveraged_eq_sum hgap H (q + q'), seedTrialOpAveraged_eq_sum hgap H q,
    seedTrialOpAveraged_eq_sum hgap H q']
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
  ring

/-- The operator of a trial field as a linear map of the jets of the argument. -/
@[expose] noncomputable def seedTrialOpLinear {α c : ℝ} {p v : SeedFirstJet n}
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α c p v t) (H : SeedHessianJet n) :
    SeedFirstJet n × SeedHessianJet n →ₗ[ℝ] ℝ where
  toFun x := seedTrialOperator α c p v x.1 H x.2
  map_add' x y := seedTrialOperator_add hgap x.1 y.1 H x.2 y.2
  map_smul' s x := seedTrialOperator_smul α c s p v x.1 H x.2

theorem seedTrialOpLinear_apply {α c : ℝ} {p v : SeedFirstJet n}
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α c p v t) (H : SeedHessianJet n)
    (x : SeedFirstJet n × SeedHessianJet n) :
    seedTrialOpLinear hgap H x = seedTrialOperator α c p v x.1 H x.2 := rfl

end Linear

/-- The first jet with one derivative equal to one. -/
@[expose] noncomputable def seedTrialOpUnitFirst : Option (Fin 3) → SeedFirstJet 3
  | none => (1, 0)
  | some i => (0, Pi.single i 1)

/-- The second jet of the iterated derivative along two fields. The mixed derivative is
divided between the two orders. -/
@[expose] noncomputable def seedTrialOpUnitSecond : Option (Fin 3) → Option (Fin 3) → SeedHessianJet 3
  | none, none => (0, 0, 1)
  | none, some i => (0, Pi.single i (1 / 2), 0)
  | some i, none => (0, Pi.single i (1 / 2), 0)
  | some i, some j => (fun a c => if a = i then (if c = j then 1 else 0) else 0, 0, 0)

/-- The contribution of a first derivative to the covariant second jet through the
connection of the frame, with the coordinates `y`. -/
@[expose] noncomputable def seedTrialOpConnection (y : Fin 3 → ℝ) : Option (Fin 3) → SeedHessianJet 3
  | none => 0
  | some k => (fun i j => (if i = j then y k else 0) - (if i = k then y j else 0), 0, 0)

/-- The jets of a field in the global frame, as a combination of unit jets. -/
theorem seedTrialOpBall_jets_eq (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) (z : Slow) :
    ((seedTrialOpBallFirst ε Ω b u z, seedTrialOpBallSecond ε Ω b u z) :
        SeedFirstJet 3 × SeedHessianJet 3) =
      (∑ k, ∑ l, seedTrialOpDeriv ε Ω b k (seedTrialOpDeriv ε Ω b l u) z •
          ((0 : SeedFirstJet 3), seedTrialOpUnitSecond k l)) +
        ∑ k, seedTrialOpDeriv ε Ω b k u z • (seedTrialOpUnitFirst k,
          seedTrialOpConnection (fun j => seedTrialOpCoordinate b j z.2) k) := by
  rw [seedTrialOpBallFirst_eq ε Ω b (hu.of_le (by norm_num)), seedTrialOpBallSecond_eq ε Ω b hu]
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (Prod.ext (funext fun i => funext fun j => ?_)
    (Prod.ext (funext fun i => ?_) ?_))
  · simp [Prod.fst_sum, Fintype.sum_option, seedTrialOpUnitFirst]
  · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Fintype.sum_option, seedTrialOpUnitFirst,
      Pi.single_apply]
  · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Fintype.sum_option, seedTrialOpUnitSecond,
      seedTrialOpConnection, mul_sub, sum_sub_distrib]
    have h : ∑ k, seedTrialOpDeriv ε Ω b (some k) u z * seedTrialOpCoordinate b k z.2 =
        ∑ k, seedTrialOpCoordinate b k z.2 * seedTrialOpDeriv ε Ω b (some k) u z :=
      sum_congr rfl fun k _ => mul_comm _ _
    rw [h]
    ring
  · have h := seedTrialOpDeriv_none_comm ε Ω b hu i z
    simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Fintype.sum_option, seedTrialOpUnitSecond,
      seedTrialOpConnection, Pi.single_apply, h]
    ring
  · simp [Prod.snd_sum, Fintype.sum_option, seedTrialOpUnitSecond, seedTrialOpConnection]

/-- The coefficient of `X_k X_l` in the ball operator of the trial field `v`. -/
@[expose] noncomputable def seedTrialOpBallCoeff₂ (α ε : ℝ) (Ω : Angles) (g : ℝ → ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Slow → ℝ) (k l : Option (Fin 3)) (z : Slow) : ℝ :=
  seedTrialOperator α (α * ε / 2) (seedTrialOpBallBase g b z) (seedTrialOpBallFirst ε Ω b v z) 0
    (seedTrialOpBallHessian g b z) (seedTrialOpUnitSecond k l)

/-- The coefficient of `X_k` in the ball operator of the trial field `v`. -/
@[expose] noncomputable def seedTrialOpBallCoeff₁ (α ε : ℝ) (Ω : Angles) (g : ℝ → ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Slow → ℝ) (k : Option (Fin 3)) (z : Slow) : ℝ :=
  seedTrialOperator α (α * ε / 2) (seedTrialOpBallBase g b z) (seedTrialOpBallFirst ε Ω b v z)
    (seedTrialOpUnitFirst k) (seedTrialOpBallHessian g b z)
      (seedTrialOpConnection (fun j => seedTrialOpCoordinate b j z.2) k)

/-- Proof of Lemma 6.2 in the ball: the ball prescription of a trial field as a second-order
operator in the global frame, at every point where the denominators on the trial segment are
nondegenerate. -/
theorem seedInputsBallTrial_eq_sum {α ε : ℝ} {Ω : Angles} {g : ℝ → ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ Space} {v u : Slow → ℝ} {z : Slow}
    (hv : SeedTrialOpBallGap α ε Ω g b v z) (hu : ContDiff ℝ 2 u) :
    seedInputsBallTrial α ε 0 Ω g b v u z =
      (∑ k, ∑ l, seedTrialOpBallCoeff₂ α ε Ω g b v k l z *
          seedTrialOpDeriv ε Ω b k (seedTrialOpDeriv ε Ω b l u) z) +
        ∑ k, seedTrialOpBallCoeff₁ α ε Ω g b v k z * seedTrialOpDeriv ε Ω b k u z := by
  have h := congrArg (seedTrialOpLinear hv (seedTrialOpBallHessian g b z))
    (seedTrialOpBall_jets_eq ε Ω b hu z)
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at h
  rw [seedInputsBallTrial_zero]
  refine h.trans ?_
  congr 1
  · exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => mul_comm _ _
  · exact sum_congr rfl fun k _ => mul_comm _ _

end NLW
