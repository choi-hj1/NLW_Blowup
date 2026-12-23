module

public import NLW.Radial.JoinedHighOrderCloseEnergy
public import NLW.Radial.JoinedHighOrderCloseRadial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The commuted equations with the time derivative as the only torus derivative

Proposition 5.3(ii) and (5.42): the words are taken in `D₀ = Ω · ∂_Θ` and the three scaled
rotations. From a calculus with the two torus derivatives and the rotations as letters, whose time
derivative `D₀` is a combination of the torus derivatives and whose angular Laplacian contains only
rotations (`IsTorusTime`), we obtain the calculus with the letters `D₀` and the rotations. The outer
operators are the same. A word in the new letters is a combination of words of the same length in
the old ones, with coefficients of absolute sum at most one if `|Ω₁| + |Ω₂| ≤ 1`. Hence the
coefficient bounds of the estimate of order `m` carry over.
-/

public section

open Finset

namespace NLW

local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedOuterCalculus

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The time derivative of the calculus contains no rotation, and its angular Laplacian contains no
torus derivative. -/
structure IsTorusTime (d : JoinedOuterCalculus Letters A) : Prop where
  time_rotation : ∀ r, d.time (Sum.inr r) = 0
  rot_torus : ∀ k, d.rot (Sum.inl k) = 0

variable (d : JoinedOuterCalculus Letters A)

/-- The letters `D₀` and the scaled rotations. -/
@[expose] noncomputable def directionalLetter : Unit ⊕ Fin 3 → Derivation ℝ A A :=
  Sum.elim (fun _ => d.time (Sum.inl 0) • d.Y (Sum.inl 0) + d.time (Sum.inl 1) • d.Y (Sum.inl 1))
    fun r => d.Y (Sum.inr r)

theorem directionalLetter_time (a : A) : d.directionalLetter (Sum.inl ()) a =
    d.time (Sum.inl 0) • d.Y (Sum.inl 0) a + d.time (Sum.inl 1) • d.Y (Sum.inl 1) a := rfl

variable {d}

theorem IsTorusTime.D₀_eq (h : d.IsTorusTime) (a : A) :
    d.D₀ a = d.directionalLetter (Sum.inl ()) a := by
  rw [D₀_apply, Fintype.sum_sum_type, Fin.sum_univ_two, directionalLetter_time]
  simp only [h.time_rotation, zero_smul, sum_const_zero, add_zero]

theorem IsTorusTime.lap_eq (h : d.IsTorusTime) (a : A) :
    d.lap a = ∑ r, d.rot (Sum.inr r) • d.Y (Sum.inr r) (d.Y (Sum.inr r) a) := by
  rw [lap_apply, Fintype.sum_sum_type]
  simp only [h.rot_torus, zero_smul, sum_const_zero, zero_add]

private theorem letter_D₀ (j : Unit ⊕ Fin 3) (a : A) :
    d.directionalLetter j (d.D₀ a) = d.D₀ (d.directionalLetter j a) := by
  have hY (i : Letters) (a : A) : d.Y i (d.D₀ a) = d.D₀ (d.Y i a) := by
    simpa only [D₀_apply] using d.Y_time i a
  rcases j with - | r
  · rw [directionalLetter_time, directionalLetter_time, hY, hY, map_add, map_smul, map_smul]
  · exact hY (Sum.inr r) a

private theorem letter_lap (j : Unit ⊕ Fin 3) (a : A) :
    d.directionalLetter j (d.lap a) = d.lap (d.directionalLetter j a) := by
  have hY (i : Letters) (a : A) : d.Y i (d.lap a) = d.lap (d.Y i a) := by
    simpa only [lap_apply] using d.Y_lap i a
  rcases j with - | r
  · rw [directionalLetter_time, directionalLetter_time, hY, hY, map_add, map_smul, map_smul]
  · exact hY (Sum.inr r) a

private theorem letter_zero {p : A} (hp : ∀ i, d.Y i p = 0) (j : Unit ⊕ Fin 3) :
    d.directionalLetter j p = 0 := by
  rcases j with - | r
  · rw [directionalLetter_time, hp, hp, smul_zero, smul_zero, add_zero]
  · exact hp (Sum.inr r)

/-- The calculus with the letters `D₀` and the scaled rotations. -/
@[expose] noncomputable def directional (d : JoinedOuterCalculus Letters A) (h : d.IsTorusTime) :
    JoinedOuterCalculus (Unit ⊕ Fin 3) A where
  dx := d.dx
  Y := d.directionalLetter
  time := Sum.elim (fun _ => 1) fun _ => 0
  rot := Sum.elim (fun _ => 0) fun r => d.rot (Sum.inr r)
  av := d.av
  k := d.k
  e := d.e
  P := d.P
  b := d.b
  q := d.q
  P₁ := d.P₁
  θ := d.θ
  dx_Y j a := by
    rcases j with - | r
    · rw [directionalLetter_time, directionalLetter_time, map_add, Derivation.map_smul,
        Derivation.map_smul, d.dx_Y, d.dx_Y]
    · exact d.dx_Y (Sum.inr r) a
  Y_time j a := by
    simp only [Fintype.sum_sum_type, Finset.univ_unique, sum_singleton, Sum.elim_inl, Sum.elim_inr,
      zero_smul, sum_const_zero, add_zero, one_smul]
    rw [show (default : Unit) = () from rfl, ← h.D₀_eq, ← h.D₀_eq, letter_D₀]
  Y_lap j a := by
    simp only [Fintype.sum_sum_type, Finset.univ_unique, sum_singleton, Sum.elim_inl, Sum.elim_inr,
      zero_smul, zero_add]
    have h₁ := letter_lap (d := d) j a
    rw [h.lap_eq, h.lap_eq] at h₁
    exact h₁
  dx_av := d.dx_av
  Y_av j a := by
    rcases j with - | r
    · rw [directionalLetter_time, directionalLetter_time, d.Y_av, d.Y_av, map_add, map_smul, map_smul]
    · exact d.Y_av (Sum.inr r) a
  Y_P j := by exact letter_zero d.Y_P j
  Y_b j := by exact letter_zero d.Y_b j
  Y_q j := by exact letter_zero d.Y_q j
  Y_θ j := by exact letter_zero d.Y_θ j

variable (h : d.IsTorusTime)

theorem directional_D₀ (a : A) : (d.directional h).D₀ a = d.D₀ a := by
  rw [h.D₀_eq, D₀_apply, Fintype.sum_sum_type]
  change ∑ i : Unit, (1 : ℝ) • d.directionalLetter (Sum.inl i) a +
    ∑ r : Fin 3, (0 : ℝ) • d.directionalLetter (Sum.inr r) a = _
  simp only [zero_smul, sum_const_zero, add_zero, one_smul, Finset.univ_unique, sum_singleton]

theorem directional_lap (a : A) : (d.directional h).lap a = d.lap a := by
  rw [h.lap_eq, lap_apply, Fintype.sum_sum_type]
  change ∑ i : Unit, (0 : ℝ) • d.directionalLetter (Sum.inl i) (d.directionalLetter (Sum.inl i) a) +
    ∑ r : Fin 3, d.rot (Sum.inr r) • d.Y (Sum.inr r) (d.Y (Sum.inr r) a) = _
  simp only [zero_smul, sum_const_zero, zero_add]

/-- The unperturbed operator is the same. -/
theorem directional_L (F : A) : (d.directional h).L F = d.L F := by
  rw [L, L, directional_D₀, directional_lap]
  rfl

/-- The large term is the same. -/
theorem directional_T (j : ℕ) (F : A) : (d.directional h).T j F = d.T j F := by
  rw [T, T]
  rfl

theorem directional_D (n : ℕ) (F : A) : (d.directional h).D n F = d.D n F := rfl

/-- The first letter is the time derivative and the others are the rotations. -/
theorem directional_word_cons_time (b : List (Unit ⊕ Fin 3)) (F : A) :
    (d.directional h).W (Sum.inl () :: b) F = d.D₀ ((d.directional h).W b F) := (h.D₀_eq _).symm

theorem directional_word_cons_rotation (r : Fin 3) (b : List (Unit ⊕ Fin 3)) (F : A) :
    (d.directional h).W (Sum.inr r :: b) F = d.Y (Sum.inr r) ((d.directional h).W b F) := rfl

section Words

/-- A seminorm of a word in the new letters is at most a bound for the words of the same length in the
old letters, if `|Ω₁| + |Ω₂| ≤ 1`. -/
theorem directional_word_le (hΩ : |d.time (Sum.inl 0)| + |d.time (Sum.inl 1)| ≤ 1) (x : A)
    (a : List (Unit ⊕ Fin 3)) : ∀ (p : Seminorm ℝ A) {X : ℝ},
      (∀ a' : List Letters, a'.length = a.length → p (d.W a' x) ≤ X) →
        p ((d.directional h).W a x) ≤ X := by
  induction a with
  | nil => exact fun p X hX => hX [] rfl
  | cons j a ih =>
    intro p X hX
    refine ih (p.comp (d.directionalLetter j).toLinearMap) fun a' ha' => ?_
    have hcons (i : Letters) : p (d.Y i (d.W a' x)) ≤ X :=
      hX (i :: a') (by rw [List.length_cons, List.length_cons, ha'])
    have hX₀ : 0 ≤ X := (apply_nonneg p _).trans (hcons (Sum.inl 0))
    change p (d.directionalLetter j (d.W a' x)) ≤ X
    rcases j with - | r
    · rw [directionalLetter_time]
      refine (map_add_le_add p _ _).trans ?_
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h₁ := mul_le_mul_of_nonneg_left (hcons (Sum.inl 0)) (abs_nonneg (d.time (Sum.inl 0)))
      have h₂ := mul_le_mul_of_nonneg_left (hcons (Sum.inl 1)) (abs_nonneg (d.time (Sum.inl 1)))
      have h₃ := mul_le_mul_of_nonneg_right hΩ hX₀
      linarith only [h₁, h₂, h₃]
    · exact hcons (Sum.inr r)

/-- A word in the new letters lies in every subspace which contains the words of the same length in
the old letters. -/
theorem directional_word_mem (x : A) (a : List (Unit ⊕ Fin 3)) : ∀ M : Submodule ℝ A,
    (∀ a' : List Letters, a'.length = a.length → d.W a' x ∈ M) → (d.directional h).W a x ∈ M := by
  induction a with
  | nil => exact fun M hM => hM [] rfl
  | cons j a ih =>
    intro M hM
    refine ih (M.comap (d.directionalLetter j).toLinearMap) fun a' ha' => ?_
    have hcons (i : Letters) : d.Y i (d.W a' x) ∈ M :=
      hM (i :: a') (by rw [List.length_cons, List.length_cons, ha'])
    change d.directionalLetter j (d.W a' x) ∈ M
    rcases j with - | r
    · rw [directionalLetter_time]
      exact M.add_mem (M.smul_mem _ (hcons _)) (M.smul_mem _ (hcons _))
    · exact hcons (Sum.inr r)

end Words

section Bounds

variable {N N₁ N₂ : Seminorm ℝ A} {m : ℕ} {σ σθ β ν M₀ M ε₁ Λ : ℝ}

/-- The coefficient bounds of the estimate of order `m` for the letters `D₀` and the rotations, from
those for the five letters, if `|Ω₁| + |Ω₂| ≤ 1`. -/
theorem Bounds.directional (hd : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hΩ : |d.time (Sum.inl 0)| + |d.time (Sum.inl 1)| ≤ 1) :
    (d.directional h).Bounds N m σ σθ β ν M₀ M ε₁ where
  σ_nonneg := hd.σ_nonneg
  σ_le_one := hd.σ_le_one
  σθ_nonneg := hd.σθ_nonneg
  β_nonneg := hd.β_nonneg
  one_le_ν := hd.one_le_ν
  one_le_M₀ := hd.one_le_M₀
  one_le_M := hd.one_le_M
  ε₁_nonneg := hd.ε₁_nonneg
  ε₁_le_one := hd.ε₁_le_one
  mσθ := hd.mσθ
  σθν := hd.σθν
  βν := hd.βν
  θ_le := hd.θ_le
  dθ := hd.dθ
  ddθ := hd.ddθ
  dθ_sq := hd.dθ_sq
  P_le := hd.P_le
  dP := hd.dP
  DP := hd.DP
  Db := hd.Db
  Db_small := hd.Db_small
  Dq := hd.Dq
  k_le := hd.k_le
  e_le := hd.e_le
  time_le := by
    rw [Fintype.sum_sum_type]
    change ∑ _i : Unit, |(1 : ℝ)| + ∑ _r : Fin 3, |(0 : ℝ)| ≤ M₀
    simpa using hd.one_le_M₀
  rot_le := by
    refine le_trans (le_of_eq ?_) hd.rot_le
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    change ∑ _i : Unit, |(0 : ℝ)| + ∑ r : Fin 3, |d.rot (Sum.inr r)| = _
    simp [h.rot_torus]
  large a i hai v l := by
    refine directional_word_le h hΩ d.P₁ a
      (N.comp (d.av ∘ₗ LinearMap.mulRight ℝ (d.av v) ∘ₗ d.D i)) fun a' ha' => ?_
    exact hd.large a' i (by omega) v l
  av_θ a i v := by
    have hM := directional_word_mem h d.P₁ a (LinearMap.eqLocus
      (LinearMap.mulLeft ℝ d.θ ∘ₗ d.av ∘ₗ LinearMap.mulRight ℝ v ∘ₗ d.D i)
      (d.av ∘ₗ LinearMap.mulRight ℝ v ∘ₗ d.D i)) fun a' _ => hd.av_θ a' i v
    exact hM
  large_θ a i v := by
    have hM := directional_word_mem h d.P₁ a (LinearMap.eqLocus
      (d.av ∘ₗ LinearMap.mulRight ℝ (d.av (d.θ * v)) ∘ₗ d.D i)
      (d.av ∘ₗ LinearMap.mulRight ℝ (d.av v) ∘ₗ d.D i)) fun a' _ => hd.large_θ a' i v
    exact hM
  large_dθ a i v := by
    have hM := directional_word_mem h d.P₁ a (LinearMap.ker
      (d.av ∘ₗ LinearMap.mulRight ℝ (d.av (d.dx d.θ * v)) ∘ₗ d.D i)) fun a' _ => hd.large_dθ a' i v
    exact hM

/-- The bounds off the support of the large coefficient for the letters `D₀` and the rotations. -/
theorem RegionBounds.directional (hd : d.RegionBounds N N₁ N₂ m Λ) :
    (d.directional h).RegionBounds N N₁ N₂ m Λ where
  one_le := hd.one_le
  le_add := hd.le_add
  cutoff := hd.cutoff
  le := hd.le
  inv := hd.inv
  DP := hd.DP
  Db := hd.Db
  Dq := hd.Dq
  k_le := hd.k_le
  e_le := hd.e_le
  time_le := by
    rw [Fintype.sum_sum_type]
    change ∑ _i : Unit, |(1 : ℝ)| + ∑ _r : Fin 3, |(0 : ℝ)| ≤ Λ
    simpa using hd.one_le
  rot_le := by
    refine le_trans (le_of_eq ?_) hd.rot_le
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    change ∑ _i : Unit, |(0 : ℝ)| + ∑ r : Fin 3, |d.rot (Sum.inr r)| = _
    simp [h.rot_torus]
  large i b F := by
    refine le_antisymm ?_ (apply_nonneg _ _)
    let p : Seminorm ℝ A := N₂.comp (d.D i)
    have key : ∀ w : A, ∀ M : Submodule ℝ A, (∀ b' : List Letters, b'.length = b.length → d.W b' w ∈ M) →
        (d.directional h).W b w ∈ M := fun w M hM => directional_word_mem h w b M hM
    rw [directional_T]
    let K : Submodule ℝ A :=
      { carrier := {w | p w = 0}
        add_mem' := fun {a b} ha hb => le_antisymm ((map_add_le_add p a b).trans
          (by rw [show p a = 0 from ha, show p b = 0 from hb, add_zero])) (apply_nonneg _ _)
        zero_mem' := map_zero p
        smul_mem' := fun c w hw => by
          change p (c • w) = 0
          rw [map_smul_eq_mul, show p w = 0 from hw, mul_zero] }
    exact le_of_eq (key (d.T 0 F) K fun b' _ => hd.large i b' F)

end Bounds

section Average

variable {J : Type*} [Fintype J]

/-- The same calculus with another average, which commutes with `∂_x` and the letters. -/
@[expose] def withAverage (d : JoinedOuterCalculus J A) (av : A →ₗ[ℝ] A)
    (hdx : ∀ a, d.dx (av a) = av (d.dx a)) (hY : ∀ j a, d.Y j (av a) = av (d.Y j a)) :
    JoinedOuterCalculus J A :=
  { d with av := av, dx_av := hdx, Y_av := hY }

variable {d : JoinedOuterCalculus J A} {av : A →ₗ[ℝ] A} (hdx : ∀ a, d.dx (av a) = av (d.dx a))
  (hY : ∀ j a, d.Y j (av a) = av (d.Y j a))

/-- The unperturbed operator does not depend on the average. -/
theorem withAverage_L (F : A) : (d.withAverage av hdx hY).L F = d.L F := rfl

theorem withAverage_T (j : ℕ) (F : A) : (d.withAverage av hdx hY).T j F =
    d.dx (av (d.P₁ * av (d.dx F))) + j • av (d.dx d.P₁ * av (d.dx F)) := rfl

theorem withAverage_D (n : ℕ) (F : A) : (d.withAverage av hdx hY).D n F = d.D n F := rfl

theorem withAverage_W (b : List J) (F : A) : (d.withAverage av hdx hY).W b F = d.W b F := rfl

theorem withAverage_D₀ (F : A) : (d.withAverage av hdx hY).D₀ F = d.D₀ F := rfl

theorem withAverage_field (F : A) (l : ℕ) (b : List J) :
    (d.withAverage av hdx hY).field F l b = d.field F l b := rfl

theorem withAverage_orderNorm (N : Seminorm ℝ A) (m : ℕ) (F : A) :
    (d.withAverage av hdx hY).orderNorm N m F = d.orderNorm N m F := rfl

variable {N N₁ N₂ : Seminorm ℝ A} {m : ℕ} {σ σθ β ν M₀ M ε₁ ε₁' Λ : ℝ}

/-- The coefficient bounds with another average: only the bounds of the large coefficient change.
They are assumed for the new average. -/
theorem Bounds.withAverage (hd : d.Bounds N m σ σθ β ν M₀ M ε₁) (h₀ : 0 ≤ ε₁') (h₁ : ε₁' ≤ 1)
    (hlarge : ∀ (a : List J) (i : ℕ), a.length + i ≤ m + 1 → ∀ v l,
      N (av (d.D i (d.W a d.P₁) * av v)) ≤ ε₁' * N (d.θ ^ l * v))
    (hθ : ∀ (a : List J) (i : ℕ) v, d.θ * av (d.D i (d.W a d.P₁) * v) = av (d.D i (d.W a d.P₁) * v))
    (hθ' : ∀ (a : List J) (i : ℕ) v,
      av (d.D i (d.W a d.P₁) * av (d.θ * v)) = av (d.D i (d.W a d.P₁) * av v))
    (hdθ : ∀ (a : List J) (i : ℕ) v, av (d.D i (d.W a d.P₁) * av (d.dx d.θ * v)) = 0) :
    (d.withAverage av hdx hY).Bounds N m σ σθ β ν M₀ M ε₁' :=
  { hd with
    ε₁_nonneg := h₀
    ε₁_le_one := h₁
    large := hlarge
    av_θ := hθ
    large_θ := hθ'
    large_dθ := hdθ }

/-- The bounds off the support of the large coefficient with another average, assuming that the
large term with this average vanishes in the norm `N₂`. -/
theorem RegionBounds.withAverage (hd : d.RegionBounds N N₁ N₂ m Λ)
    (hlarge : ∀ i b F, N₂ (d.D i (d.W b ((d.withAverage av hdx hY).T 0 F))) = 0) :
    (d.withAverage av hdx hY).RegionBounds N N₁ N₂ m Λ :=
  { hd with large := hlarge }

end Average

end JoinedOuterCalculus

end NLW
