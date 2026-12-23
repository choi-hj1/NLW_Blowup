module

public import NLW.Acoustic.JoinedLinearLineChart
public import NLW.Acoustic.JoinedLinearShiftedPull
import NLW.Acoustic.SeedLinearizedCartesian
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.SmallProductBallSobolev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sequences of smooth functions with bounded derivatives on a compact set

Section 5.1. `SeedLinearizedJetBound` bounds the derivatives of a sequence of functions on a compact
set, uniformly along the sequence. This property is stable under sums, products, the fields of the
ball and compositions with smooth functions of one variable, and it passes to the physical
coordinates. It is used for the seeds of a bounded sequence of trial fields (the private lemma
`jetBound_seedBall` of `SeedLinearizedLineData`).
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Directions

/-- The directions of the Cartesian derivatives. -/
private noncomputable def cartesianStep : Letters → Cell
  | Sum.inl i => joinedLinearTorusUnit i
  | Sum.inr l => (0, ballFrame l)

private theorem cartesianLetter_apply (j : Letters) (u : Ball) (y : Cell) :
    (cartesianLetter j u : Cell → ℝ) y = fderiv ℝ (u : Cell → ℝ) y (cartesianStep j) := by
  rcases j with i | l
  · change fderiv ℝ (u : Cell → ℝ) y (joinedLinearTorusUnit i + 0) = _
    rw [add_zero]
    rfl
  · change fderiv ℝ (u : Cell → ℝ) y ((0, ballFrame l) + 0) = _
    rw [add_zero]
    rfl

private theorem point_mul (y : Cell) (a b : Ball) :
    joinedLinearPoint y (a * b) ≤ joinedLinearPoint y a * joinedLinearPoint y b := (abs_mul _ _).le

/-- The composition of a smooth function on the ball with a smooth function of one variable. -/
@[expose] noncomputable def seedLinearizedComp (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (f : Ball) : Ball :=
  ⟨fun y => θ ((f : Cell → ℝ) y), mem_joinedSmoothAlgebra (hθ.comp (joinedSmoothAlgebra_contDiff f))⟩

private theorem letter_comp {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ (deriv θ)) (f : Ball)
    (j : Letters) : cartesianLetter j (seedLinearizedComp θ hθ f) =
      seedLinearizedComp (deriv θ) hθ' f * cartesianLetter j f := by
  refine Subtype.ext (funext fun y => ?_)
  rw [cartesianLetter_apply]
  change fderiv ℝ (fun y => θ ((f : Cell → ℝ) y)) y (cartesianStep j) =
    deriv θ ((f : Cell → ℝ) y) * (cartesianLetter j f : Cell → ℝ) y
  have h₁ := ((hθ.differentiable (by simp) ((f : Cell → ℝ) y)).hasDerivAt).comp_hasFDerivAt y
    ((joinedSmoothAlgebra_contDiff f).differentiable (by simp) y).hasFDerivAt
  rw [cartesianLetter_apply]
  exact congrArg (fun L : Cell →L[ℝ] ℝ => L (cartesianStep j)) h₁.fderiv

end Directions

/-- The Cartesian derivatives of order at most `k` of a sequence of smooth functions are bounded on the set `Q`,
uniformly along the sequence. -/
@[expose] def SeedLinearizedJetBound (Q : Set Cell) (k : ℕ) (f : ℕ → Ball) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ y ∈ Q, smallJet (joinedLinearPoint y) cartesianLetter k (f n) ≤ C

namespace SeedLinearizedJetBound

variable {Q : Set Cell} {k : ℕ} {f g : ℕ → Ball}

theorem mono (h : SeedLinearizedJetBound Q k f) {k' : ℕ} (hk : k' ≤ k) : SeedLinearizedJetBound Q k' f := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun n y hy => (smallJet_mono _ _ hk _).trans (h n y hy)⟩

theorem value (h : SeedLinearizedJetBound Q k f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ y ∈ Q, |(f n : Cell → ℝ) y| ≤ C := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun n y hy => (le_smallJet (joinedLinearPoint y) cartesianLetter k (f n)).trans (h n y hy)⟩

/-- A fixed function on a compact set. -/
theorem const (hQ : IsCompact Q) (k : ℕ) (u : Ball) : SeedLinearizedJetBound Q k fun _ => u := by
  have hc : Continuous fun y : Cell => smallJet (joinedLinearPoint y) cartesianLetter k u := by
    have h : (cartesianLetter : Letters → Derivation ℝ Ball Ball) = smallBallField smallCoordinates :=
      seedLinearized_cartesianLetter_eq
    rw [h]
    exact continuous_smallJet smallCoordinates k u
  obtain ⟨C, hC⟩ := hQ.bddAbove_image hc.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun _ y hy => (hC (mem_image_of_mem _ hy)).trans (le_max_left _ _)⟩

theorem add (hf : SeedLinearizedJetBound Q k f) (hg : SeedLinearizedJetBound Q k g) :
    SeedLinearizedJetBound Q k fun n => f n + g n := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  exact ⟨C + D, add_nonneg hC hD, fun n y hy =>
    (smallJet_add_le _ _ _ _ _).trans (add_le_add (hf n y hy) (hg n y hy))⟩

theorem smul (c : ℝ) (hf : SeedLinearizedJetBound Q k f) : SeedLinearizedJetBound Q k fun n => c • f n := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨|c| * C, by positivity, fun n y hy => by
    rw [smallJet_smul]
    exact mul_le_mul_of_nonneg_left (hf n y hy) (abs_nonneg c)⟩

theorem mul (hf : SeedLinearizedJetBound Q k f) (hg : SeedLinearizedJetBound Q k g) :
    SeedLinearizedJetBound Q k fun n => f n * g n := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  exact ⟨(1 + 2 * Fintype.card Letters) ^ k * (C * D), by positivity, fun n y hy =>
    (smallJet_mul_le_of_bound (point_mul y) (hf n y hy) _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hg n y hy) hC) (by positivity))⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → Ball} (h : ∀ i ∈ s, SeedLinearizedJetBound Q k (F i)) :
    SeedLinearizedJetBound Q k fun n => ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun n y _ => by
      simp only [sum_empty]
      rw [smallJet_zero]⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem letter (hf : SeedLinearizedJetBound Q (k + 1) f) (j : Letters) :
    SeedLinearizedJetBound Q k fun n => cartesianLetter j (f n) := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun n y hy => (smallJet_field_le _ _ _ j _).trans (hf n y hy)⟩

private theorem comp_value {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hf : SeedLinearizedJetBound Q k f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ y ∈ Q, joinedLinearPoint y (seedLinearizedComp θ hθ (f n)) ≤ C := by
  obtain ⟨D, hD, h⟩ := hf.value
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -D) (b := D)).bddAbove_image (hθ.continuous.abs.continuousOn)
  refine ⟨max C 0, le_max_right _ _, fun n y hy => ?_⟩
  exact (hC (mem_image_of_mem (fun s => |θ s|) (abs_le.1 (h n y hy)))).trans (le_max_left _ _)

/-- The composition with a smooth function of one variable. -/
theorem comp {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hf : SeedLinearizedJetBound Q k f) :
    SeedLinearizedJetBound Q k fun n => seedLinearizedComp θ hθ (f n) := by
  induction k generalizing θ with
  | zero =>
    exact comp_value hθ hf
  | succ k ih =>
    have hθ' : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.1 hθ).2
    obtain ⟨C, hC, h⟩ := comp_value hθ hf
    have h₁ (j : Letters) : SeedLinearizedJetBound Q k fun n => cartesianLetter j (seedLinearizedComp θ hθ (f n)) := by
      simp only [letter_comp hθ hθ']
      exact (ih hθ' (hf.mono (Nat.le_succ k))).mul (hf.letter j)
    choose D hD h₂ using h₁
    refine ⟨C + ∑ j, D j, add_nonneg hC (sum_nonneg fun j _ => hD j), fun n y hy => ?_⟩
    exact add_le_add (h n y hy) (sum_le_sum fun j _ => h₂ j n y hy)

/-- The fields `∂_τ` and `E_i` of the ball. -/
theorem ballField (hQ : IsCompact Q) (hf : SeedLinearizedJetBound Q (k + 1) f) (q : JoinedParams)
    (i : Option (Fin 3)) : SeedLinearizedJetBound Q k fun n => q.ballField i (f n) := by
  rcases i with _ | i
  · have h (u : Ball) : q.ballField none u = (q.ε⁻¹ * q.Ω.1) • cartesianLetter (Sum.inl 0) u +
        (q.ε⁻¹ * q.Ω.2) • cartesianLetter (Sum.inl 1) u := by
      refine Subtype.ext (funext fun y => ?_)
      have h₁ : ((q.ε⁻¹ • q.Ω, 0) : Cell) = (q.ε⁻¹ * q.Ω.1) • joinedLinearTorusUnit 0 +
          (q.ε⁻¹ * q.Ω.2) • joinedLinearTorusUnit 1 := by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change q.ε⁻¹ * q.Ω.1 = q.ε⁻¹ * q.Ω.1 * 1 + q.ε⁻¹ * q.Ω.2 * 0
          ring
        · change q.ε⁻¹ * q.Ω.2 = q.ε⁻¹ * q.Ω.1 * 0 + q.ε⁻¹ * q.Ω.2 * 1
          ring
        · change (0 : Space) = _ • (0 : Space) + _ • (0 : Space)
          rw [smul_zero, smul_zero, add_zero]
      change fderiv ℝ (u : Cell → ℝ) y ((q.ε⁻¹ • q.Ω, 0) + 0) = _ * (cartesianLetter (Sum.inl 0) u : Cell → ℝ) y +
        _ * (cartesianLetter (Sum.inl 1) u : Cell → ℝ) y
      rw [add_zero, h₁, map_add, map_smul, map_smul, cartesianLetter_apply, cartesianLetter_apply]
      rfl
    simp only [h]
    exact ((hf.letter _).smul _).add ((hf.letter _).smul _)
  · let x (l : Fin 3) : Ball := ⟨fun y => y.2 l, mem_joinedSmoothAlgebra
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) l : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd)⟩
    have h (u : Ball) : q.ballField (some i) u = cartesianLetter (Sum.inr i) u +
        joinedLinearFrameCoefficient i * ∑ l, x l * cartesianLetter (Sum.inr l) u := by
      refine Subtype.ext (funext fun y => ?_)
      have h₁ : ((0, y.2) : Cell) = ∑ l, y.2 l • ((0, ballFrame l) : Cell) := by
        have h₂ := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y.2
        change ∑ l, y.2 l • ballFrame l = y.2 at h₂
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          simp
        · rw [Prod.snd_sum]
          exact h₂.symm
      have h₃ : fderiv ℝ (u : Cell → ℝ) y (0, y.2) =
          ∑ l, y.2 l * fderiv ℝ (u : Cell → ℝ) y (0, ballFrame l) := by
        conv_lhs => rw [h₁, map_sum]
        exact sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
      let ev : Ball →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ : Cell => ℝ) y).comp (joinedSmoothAlgebra Cell).val
      have h₄ (l : Fin 3) : ev (cartesianLetter (Sum.inr l) u) = fderiv ℝ (u : Cell → ℝ) y (0, ballFrame l) :=
        cartesianLetter_apply (Sum.inr l) u y
      have h₅ : ev (∑ l, x l * cartesianLetter (Sum.inr l) u) = fderiv ℝ (u : Cell → ℝ) y (0, y.2) := by
        rw [h₃, map_sum]
        exact sum_congr rfl fun l _ => by rw [map_mul, h₄]; rfl
      have h₆ : (q.ballField (some i) u : Cell → ℝ) y = (cartesianLetter (Sum.inr i) u : Cell → ℝ) y +
          (joinedLinearFrameCoefficient i : Cell → ℝ) y * fderiv ℝ (u : Cell → ℝ) y (0 + (0, y.2)) := rfl
      rw [h₆, zero_add, ← h₅]
      rfl
    simp only [h]
    exact (hf.letter _).add ((const hQ k _).mul (sum _ fun l _ => (const hQ k _).mul (hf.letter _)))

/-- The derivatives in the physical coordinates of functions whose pullbacks to the ball have bounded
derivatives. -/
theorem physical (hQ : IsCompact Q) (q : JoinedParams) (hf : SeedLinearizedJetBound Q k fun n => lineBallPull (f n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ y ∈ Q, smallJet (joinedLinearPoint (lineBallPoint y)) q.linePhys k (f n) ≤ C := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := hf.value
    have h₁ (j : Fin 4) : SeedLinearizedJetBound Q k fun n => lineBallPull (q.linePhys j (f n)) := by
      simp only [lineBallPull_phys, LineCoefficients.field_apply]
      exact sum _ fun i _ => (const hQ k _).mul (hf.ballField hQ q i)
    choose D hD h₂ using fun j => ih (h₁ j)
    refine ⟨C + ∑ j, D j, add_nonneg hC (sum_nonneg fun j _ => hD j), fun n y hy => ?_⟩
    exact add_le_add (h n y hy) (sum_le_sum fun j _ => h₂ j n y hy)

end SeedLinearizedJetBound

end NLW
