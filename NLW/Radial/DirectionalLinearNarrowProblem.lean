module

public import NLW.Radial.DirectionalLinearNarrow

/-! # The commuted joined problem in the direction of time

Proposition 5.3(ii). From a commuted joined problem with the two torus derivatives and the rotations
as letters, with the property `IsTorusTime`, we obtain the one with the letters `∂_Ω = Ω · ∂_Θ` and
the rotations in both representations. The operators are the same, so the basic estimate is the same
statement. If the commuted pairs for the five letters are admissible and the admissible pairs form a
subspace, then the commuted pairs for the new letters are admissible, and the control by the energy
carries over.
-/

public section

open Finset

namespace NLW

local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedCommutedProblem

variable {A V : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module ℝ V]

/-- The letters on the ball: the combination of the torus derivatives which corresponds to `∂_Ω`,
and the scaled rotations. -/
@[expose] noncomputable def directionalBallLetter (p : JoinedCommutedProblem Letters A V) :
    Unit ⊕ Fin 3 → V →ₗ[ℝ] V :=
  Sum.elim (fun _ => p.time (Sum.inl 0) • p.Yb (Sum.inl 0) + p.time (Sum.inl 1) • p.Yb (Sum.inl 1))
    fun r => p.Yb (Sum.inr r)

theorem directionalBallLetter_time (p : JoinedCommutedProblem Letters A V) (f : V) :
    p.directionalBallLetter (Sum.inl ()) f =
      p.time (Sum.inl 0) • p.Yb (Sum.inl 0) f + p.time (Sum.inl 1) • p.Yb (Sum.inl 1) f := rfl

/-- The commuted joined problem with the letters `∂_Ω` and the scaled rotations. -/
@[expose] noncomputable def directional (p : JoinedCommutedProblem Letters A V)
    (h : p.toJoinedOuterCalculus.IsTorusTime) : JoinedCommutedProblem (Unit ⊕ Fin 3) A V where
  toJoinedOuterCalculus := p.toJoinedOuterCalculus.directional h
  Yb := p.directionalBallLetter
  Lb := p.Lb
  Ex := p.Ex
  Eb := p.Eb
  Yb_Lb j f := by
    rcases j with - | r
    · rw [directionalBallLetter_time, directionalBallLetter_time, p.Yb_Lb, p.Yb_Lb, map_add, map_smul,
        map_smul]
    · exact p.Yb_Lb (Sum.inr r) f

variable {p : JoinedCommutedProblem Letters A V} (h : p.toJoinedOuterCalculus.IsTorusTime)

/-- A pair of words in the new letters lies in every subspace which contains the pairs of words of the
same length in the old letters. -/
private theorem directional_words_mem (z : V × A) (b : List (Unit ⊕ Fin 3)) :
    ∀ M : Submodule ℝ (V × A), (∀ b' : List Letters, b'.length = b.length →
      (p.ballWord b' z.1, p.W b' z.2) ∈ M) →
        ((p.directional h).ballWord b z.1, (p.directional h).W b z.2) ∈ M := by
  induction b with
  | nil => exact fun M hM => hM [] rfl
  | cons j b ih =>
    intro M hM
    let T : V × A →ₗ[ℝ] V × A := LinearMap.prodMap (p.directionalBallLetter j)
      (p.toJoinedOuterCalculus.directionalLetter j).toLinearMap
    refine ih (M.comap T) fun b' hb' => ?_
    have hcons (i : Letters) : (p.Yb i (p.ballWord b' z.1), p.Y i (p.W b' z.2)) ∈ M :=
      hM (i :: b') (by rw [List.length_cons, List.length_cons, hb'])
    change (p.directionalBallLetter j (p.ballWord b' z.1),
      p.toJoinedOuterCalculus.directionalLetter j (p.W b' z.2)) ∈ M
    rcases j with - | r
    · rw [directionalBallLetter_time, JoinedOuterCalculus.directionalLetter_time]
      exact M.add_mem (M.smul_mem (p.time (Sum.inl 0)) (hcons (Sum.inl 0)))
        (M.smul_mem (p.time (Sum.inl 1)) (hcons (Sum.inl 1)))
    · exact hcons (Sum.inr r)

/-- The commuted pairs for the new letters lie in every subspace which contains the commuted pairs
for the old letters. -/
theorem directional_pair_mem (z : V × A) (l : ℕ) (b : List (Unit ⊕ Fin 3)) (M : Submodule ℝ (V × A))
    (hM : ∀ b' : List Letters, b'.length = b.length → p.pair z l b' ∈ M) :
    (p.directional h).pair z l b ∈ M := by
  cases l with
  | zero =>
    let T : V × A →ₗ[ℝ] V × A := LinearMap.prodMap LinearMap.id
      (LinearMap.mulLeft ℝ (p.θ ^ 0) ∘ₗ p.D 0)
    exact directional_words_mem h z b (M.comap T) hM
  | succ l =>
    let T : V × A →ₗ[ℝ] V × A := LinearMap.prodMap 0
      (LinearMap.mulLeft ℝ (p.θ ^ (l + 1)) ∘ₗ p.D (l + 1))
    exact directional_words_mem h z b (M.comap T) hM

variable {N : Seminorm ℝ A} {Nb : Seminorm ℝ V} {𝓑 : V × A → ℝ} {M : Submodule ℝ (V × A)}
  {ν Λ ε C₀ Cb : ℝ} {m : ℕ}

/-- The control by the energy for the letters `∂_Ω` and the rotations, if the admissible pairs form
a subspace. -/
theorem EnergyControl.directional (hE : p.EnergyControl N 𝓑 (M : Set (V × A)) ν Λ) :
    (p.directional h).EnergyControl N 𝓑 (M : Set (V × A)) ν Λ where
  nonneg := hE.nonneg
  radial := hE.radial
  angular z hz j hj := by
    rcases j with u | r
    · exact absurd rfl hj
    · exact hE.angular z hz (Sum.inr r) hj
  value := hE.value
  commuted z hz l b := directional_pair_mem h z l b M fun b' _ => hE.commuted z hz l b'

/-- The basic estimate is the same statement for the letters `∂_Ω` and the rotations. -/
theorem BasicEstimate.directional {adm : Set (V × A)} (hB : p.BasicEstimate N Nb 𝓑 adm m ε C₀ Cb) :
    (p.directional h).BasicEstimate N Nb 𝓑 adm m ε C₀ Cb := fun j hj z hz => by
  have h₁ := hB j hj z hz
  rw [← JoinedOuterCalculus.directional_L h, ← JoinedOuterCalculus.directional_T h] at h₁
  exact h₁

section Average

variable {J : Type*} [Fintype J] (p : JoinedCommutedProblem J A V) (av : A →ₗ[ℝ] A)
  (hdx : ∀ a, p.dx (av a) = av (p.dx a)) (hY : ∀ j a, p.Y j (av a) = av (p.Y j a))
  (Ex : V × A →ₗ[ℝ] A) (Eb : V × A →ₗ[ℝ] V)

/-- The same problem with another average and another small perturbation. -/
@[expose] def withAverage : JoinedCommutedProblem J A V where
  toJoinedOuterCalculus := p.toJoinedOuterCalculus.withAverage av hdx hY
  Yb := p.Yb
  Lb := p.Lb
  Ex := Ex
  Eb := Eb
  Yb_Lb := p.Yb_Lb

variable {p av hdx hY Ex Eb}

theorem withAverage_ballWord (b : List J) (f : V) :
    (p.withAverage av hdx hY Ex Eb).ballWord b f = p.ballWord b f := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    change p.Yb j ((p.withAverage av hdx hY Ex Eb).ballWord b f) = p.Yb j (p.ballWord b f)
    rw [ih]

/-- The commuted pairs do not depend on the average and the perturbation. -/
theorem withAverage_pair (z : V × A) (l : ℕ) (b : List J) :
    (p.withAverage av hdx hY Ex Eb).pair z l b = p.pair z l b := by
  refine Prod.ext ?_ (JoinedOuterCalculus.withAverage_field hdx hY z.2 l b)
  cases l with
  | zero => exact withAverage_ballWord b z.1
  | succ l => rfl

/-- The control by the energy does not depend on the average and the perturbation. -/
theorem EnergyControl.withAverage {adm : Set (V × A)} (hE : p.EnergyControl N 𝓑 adm ν Λ) :
    (p.withAverage av hdx hY Ex Eb).EnergyControl N 𝓑 adm ν Λ where
  nonneg := hE.nonneg
  radial := hE.radial
  angular := hE.angular
  value := hE.value
  commuted z hz l b := by
    rw [withAverage_pair]
    exact hE.commuted z hz l b

end Average

end JoinedCommutedProblem

end NLW
