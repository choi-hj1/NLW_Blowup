module

public import NLW.Radial.JoinedHighOrderActualBounds
public import NLW.Radial.JoinedHighOrderActualFields
public import NLW.Radial.JoinedHighOrderCloseEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual joined problem and its energy

Section 5.1, (5.8), Section 5.5 and Section 5.2, (5.19). The joined problem consists of the actual
outer calculus, the letters in the ball, an operator `L_b` commuting with them and two components
`Ex, Eb` of a small perturbation. The regularization is by the radial average only; `L_b`, `Ex` and
`Eb` are arbitrary arguments, and the average of the paper, which also acts in time and over
rotations, is not instantiated. The energy is `ε^{-1/2} (𝓘_b + 𝓘_x)^{1/2}`. It controls the radial
derivative, the angular gradient at cost `λ^{-1/2}`, the time derivative and the value, and the
class of matched fields with zero values at `x_-` is stable under the commuted fields.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- (5.8): the joined problem with the actual outer coefficients and the large perturbation
regularized by the radial average only. The ball operator `L_b`, assumed to commute with the ball
letters, and the perturbation components `Ex, Eb` are arguments; no average is applied to them here.
-/
@[expose] noncomputable def joinedActualProblem (ε ℓ α : ℝ) (v : ℝ → ℝ)
    (hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)) (hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α))
    (hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)) (S : ℝ) (Ω : ℝ × ℝ) (P₁ : Smooth) (τ : ℝ)
    (Lb : Ball →ₗ[ℝ] Ball) (hLb : ∀ j f, joinedBallLetter S j (Lb f) = Lb (joinedBallLetter S j f))
    (Ex : Ball × Smooth →ₗ[ℝ] Smooth) (Eb : Ball × Smooth →ₗ[ℝ] Ball) :
    JoinedCommutedProblem (Fin 2 ⊕ Fin 3) Smooth Ball where
  toJoinedOuterCalculus := joinedActualCalculus ε ℓ α v hP hb hq S Ω P₁ τ
  Yb j := (joinedBallLetter S j).toLinearMap
  Lb := Lb
  Ex := Ex
  Eb := Eb
  Yb_Lb := hLb

/-- The energy `𝓑 = ε^{-1/2} (𝓘_b + 𝓘_x)^{1/2}` with `𝓘_x` from (5.19). The interior form `𝓘_b` of
the ball is an argument. -/
@[expose] noncomputable def joinedActualEnergy (d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) Smooth)
    (N : Seminorm ℝ Smooth) (Ib : Ball → ℝ) (ε : ℝ) (z : Ball × Smooth) : ℝ :=
  Real.sqrt (ε⁻¹ * Ib z.1 + (N (d.dx z.2) ^ 2 +
    ε ^ (3 / 64 : ℝ) / radialCut ε * N (d.D₀ z.2) ^ 2 +
    ε ^ (3 / 64 : ℝ) * ∑ i : Fin 3, N (d.Y (Sum.inr i) z.2) ^ 2))

/-- The normalization of the energy in the conclusion of the basic estimate (5.40). -/
theorem joinedActualEnergy_eq (d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) Smooth)
    (N : Seminorm ℝ Smooth) (Ib : Ball → ℝ) {ε : ℝ} (hε : 0 < ε) (z : Ball × Smooth) :
    joinedActualEnergy d N Ib ε z = (Real.sqrt ε)⁻¹ * Real.sqrt (Ib z.1 + ε * (N (d.dx z.2) ^ 2 +
      ε ^ (3 / 64 : ℝ) / radialCut ε * N (d.D₀ z.2) ^ 2 +
      ε ^ (3 / 64 : ℝ) * ∑ i : Fin 3, N (d.Y (Sum.inr i) z.2) ^ 2)) := by
  rw [joinedActualEnergy, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 hε.le), mul_add,
    ← mul_assoc ε⁻¹ ε, inv_mul_cancel₀ hε.ne', one_mul]

private theorem le_mul_sqrt {c c' n q : ℝ} (hn : 0 ≤ n) (hc' : 0 ≤ c') (hq : c * n ^ 2 ≤ q)
    (h : 1 ≤ c' ^ 2 * c) (hq₀ : 0 ≤ q) : n ≤ c' * Real.sqrt q := by
  refine (sq_le_sq₀ hn (mul_nonneg hc' (Real.sqrt_nonneg q))).1 ?_
  rw [mul_pow, Real.sq_sqrt hq₀]
  calc
    n ^ 2 ≤ c' ^ 2 * c * n ^ 2 := le_mul_of_one_le_left (sq_nonneg n) h
    _ = c' ^ 2 * (c * n ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (sq_nonneg _)

section Stability

variable {ε ℓ α : ℝ} {v : ℝ → ℝ}
  {hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)} {hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α)}
  {hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)} {S : ℝ} {Ω : ℝ × ℝ} {P₁ : Smooth} {τ : ℝ}
  {Lb : Ball →ₗ[ℝ] Ball} {hLb : ∀ j f, joinedBallLetter S j (Lb f) = Lb (joinedBallLetter S j f)}
  {Ex : Ball × Smooth →ₗ[ℝ] Smooth} {Eb : Ball × Smooth →ₗ[ℝ] Ball}
  {d s r : ℝ → ℝ} {hd : ContDiff ℝ ∞ d} {hs : ContDiff ℝ ∞ s} {hr : ContDiff ℝ ∞ r}

/-- The radial neighborhood `0.9 K < κ < 1.1 K` of the interface. -/
@[expose] noncomputable def joinedInterfaceSet (ε : ℝ) : Set ℝ :=
  Ioo ((9 / 10 * radialCut ε - 1) / ε) ((11 / 10 * radialCut ε - 1) / ε)

private theorem word_transition (b : List (Fin 2 ⊕ Fin 3)) (f : Ball) :
    derivationWord (joinedSmoothLetter S) b (joinedTransition hd hs hr Ω f) =
      joinedTransition hd hs hr Ω
        ((joinedActualProblem ε ℓ α v hP hb hq S Ω P₁ τ Lb hLb Ex Eb).ballWord b f) := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    rw [derivationWord_cons, ih, joinedSmoothLetter_transition]
    rfl

/-- Section 5.5, (5.42): the commuted fields are again matched fields with zero values at `x_-`. For
`l = 0` the tangential fields correspond in the two representations. For `l > 0` the cutoff vanishes
near the interface and near `x_-`. -/
theorem joinedAdmissible_pair (hε : 0 < ε) (hK : 1 ≤ radialCut ε) {z : Ball × Smooth}
    (hz : z ∈ joinedAdmissible (-3 * radialCut ε / ε) (joinedInterfaceSet ε)
      (joinedTransition hd hs hr Ω)) (l : ℕ) (b : List (Fin 2 ⊕ Fin 3)) :
    (joinedActualProblem ε ℓ α v hP hb hq S Ω P₁ τ Lb hLb Ex Eb).pair z l b ∈
      joinedAdmissible (-3 * radialCut ε / ε) (joinedInterfaceSet ε)
        (joinedTransition hd hs hr Ω) := by
  have hK₀ : 0 < radialCut ε := zero_lt_one.trans_le hK
  have hC : IsClosed (joinedInterfaceSet ε)ᶜ := isOpen_Ioo.isClosed_compl
  cases l with
  | zero =>
    refine ⟨fun y => ?_, ?_⟩
    · have h (b : List (Fin 2 ⊕ Fin 3)) (y : Cell) :
          (derivationWord (joinedSmoothLetter S) b z.2 : Outer → ℝ) (-3 * radialCut ε / ε, y) = 0 := by
        induction b generalizing y with
        | nil => exact hz.1 y
        | cons j b ih => exact joinedSmoothLetter_eq_zero_at ih S j y
      change ((joinedSmoothRadialFunction (joinedOuterTheta ε) (contDiff_joinedOuterTheta ε) ^ 0 *
        derivationWord (joinedSmoothLetter S) b z.2 : Smooth) : Outer → ℝ) _ = 0
      rw [pow_zero, one_mul]
      exact h b y
    · have h := hz.2.word hC S b
      rw [map_sub, word_transition (ε := ε) (ℓ := ℓ) (α := α) (v := v) (hP := hP) (hb := hb)
        (hq := hq) (P₁ := P₁) (τ := τ) (Lb := Lb) (hLb := hLb) (Ex := Ex) (Eb := Eb)] at h
      intro y hy
      have h₁ := h y hy
      change (((joinedSmoothRadialFunction (joinedOuterTheta ε) (contDiff_joinedOuterTheta ε) ^ 0 *
        derivationWord (joinedSmoothLetter S) b z.2 - joinedTransition hd hs hr Ω
          ((joinedActualProblem ε ℓ α v hP hb hq S Ω P₁ τ Lb hLb Ex Eb).ballWord b z.1) :
            Smooth)) : Outer → ℝ) y = 0
      rw [pow_zero, one_mul]
      exact h₁
  | succ l =>
    have hzero {y : Outer} (h : joinedOuterTheta ε y.1 = 0) (u : Smooth) :
        ((joinedSmoothRadialFunction (joinedOuterTheta ε) (contDiff_joinedOuterTheta ε) ^ (l + 1) *
          u : Smooth) : Outer → ℝ) y = 0 := by
      change joinedOuterTheta ε y.1 ^ (l + 1) * (u : Outer → ℝ) y = 0
      rw [h, zero_pow (Nat.succ_ne_zero l), zero_mul]
    refine ⟨fun y => hzero (joinedOuterTheta_eq_zero hK₀ (Or.inl ?_)) _, fun y hy => ?_⟩
    · change 1 + ε * (-3 * radialCut ε / ε) ≤ _
      rw [mul_div_cancel₀ _ hε.ne']
      linarith
    · have hy₁ : y.1 ∈ joinedInterfaceSet ε := not_not.1 hy
      have h₁ := (div_lt_iff₀ hε).1 hy₁.1
      have h₂ := hzero (y := y) (joinedOuterTheta_eq_zero hK₀ (Or.inr (by linarith)))
        (derivationPower joinedSmoothRadial (l + 1) (derivationWord (joinedSmoothLetter S) b z.2))
      have h₃ : (joinedTransition hd hs hr Ω 0 : Outer → ℝ) y = 0 := by rw [map_zero]; rfl
      change _ - (joinedTransition hd hs hr Ω 0 : Outer → ℝ) y = 0
      rw [h₃, sub_zero]
      exact h₂

/-- Section 5.2, (5.19), for the commuted estimates: the energy control for the actual joined
problem and a weight independent of `x`, together with the bound of the time derivative. -/
theorem joinedActualProblem_energyControl (hε : 0 < ε) (hε₁ : ε ≤ 1 / 4) {a : ℕ} (ha : 3 ≤ a)
    {ν : Measure Cell} [IsFiniteMeasure ν] {T : Set Cell} (hT : IsCompact T)
    (hν : ∀ᵐ y ∂ν, y ∈ T) {w : Cell → ℝ} (hw : Continuous w) {Ib : Ball → ℝ} (hIb : ∀ f, 0 ≤ Ib f) :
    let p := joinedActualProblem ε ℓ α v hP hb hq S Ω P₁ τ Lb hLb Ex Eb
    let N := joinedWeightedSeminorm (joinedOuterMeasure_memLp (a := -3 * radialCut ε / ε)
      (b := (radialCut ε - 1) / ε) hT hν (hw.comp continuous_snd))
    let 𝓑 := joinedActualEnergy p.toJoinedOuterCalculus N Ib ε
    let adm := joinedAdmissible (-3 * radialCut ε / ε) (joinedInterfaceSet ε)
      (joinedTransition hd hs hr Ω)
    p.EnergyControl N 𝓑 adm (ε ^ (-(3 / 128) : ℝ)) (ε⁻¹ ^ a) ∧
      ∀ z ∈ adm, N (p.D₀ z.2) ≤ ε⁻¹ ^ a * 𝓑 z := by
  intro p N 𝓑 adm
  have hε1 : ε ≤ 1 := hε₁.trans (by norm_num)
  have ht₁ : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
  have hta : ε⁻¹ ≤ ε⁻¹ ^ a := le_self_pow₀ ht₁ (by omega)
  have hK : 1 ≤ radialCut ε :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by norm_num)
  have hK₀ : 0 < radialCut ε := zero_lt_one.trans_le hK
  have hKε : radialCut ε ≤ ε⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
  have hlam : 0 < ε ^ (3 / 64 : ℝ) := Real.rpow_pos_of_pos hε _
  have hA (z : Ball × Smooth) : 0 ≤ ε⁻¹ * Ib z.1 := mul_nonneg (inv_nonneg.2 hε.le) (hIb _)
  have hU (z : Ball × Smooth) : 0 ≤ N (p.dx z.2) ^ 2 := sq_nonneg _
  have hV (z : Ball × Smooth) :
      0 ≤ ε ^ (3 / 64 : ℝ) / radialCut ε * N (p.D₀ z.2) ^ 2 := by positivity
  have hG (z : Ball × Smooth) :
      0 ≤ ε ^ (3 / 64 : ℝ) * ∑ i : Fin 3, N (p.Y (Sum.inr i) z.2) ^ 2 := by positivity
  have hq₀ (z : Ball × Smooth) : 0 ≤ ε⁻¹ * Ib z.1 + (N (p.dx z.2) ^ 2 +
      ε ^ (3 / 64 : ℝ) / radialCut ε * N (p.D₀ z.2) ^ 2 +
      ε ^ (3 / 64 : ℝ) * ∑ i : Fin 3, N (p.Y (Sum.inr i) z.2) ^ 2) :=
    add_nonneg (hA z) (add_nonneg (add_nonneg (hU z) (hV z)) (hG z))
  have hrad (z : Ball × Smooth) : N (p.dx z.2) ≤ 𝓑 z := by
    have h := le_mul_sqrt (c := 1) (c' := 1) (apply_nonneg N (p.dx z.2)) zero_le_one
      (q := ε⁻¹ * Ib z.1 + (N (p.dx z.2) ^ 2 +
        ε ^ (3 / 64 : ℝ) / radialCut ε * N (p.D₀ z.2) ^ 2 +
        ε ^ (3 / 64 : ℝ) * ∑ i : Fin 3, N (p.Y (Sum.inr i) z.2) ^ 2))
      (by linarith [hA z, hV z, hG z]) (by norm_num) (hq₀ z)
    rwa [one_mul] at h
  refine ⟨⟨fun z => Real.sqrt_nonneg _, fun z _ => hrad z, fun z _ j hj => ?_, fun z hz => ?_,
    fun z hz l b => joinedAdmissible_pair hε hK hz l b⟩, fun z _ => ?_⟩
  · cases j with
    | inl i => exact absurd rfl hj
    | inr i =>
      refine le_mul_sqrt (c := ε ^ (3 / 64 : ℝ)) (apply_nonneg N _)
        (Real.rpow_nonneg hε.le _) ?_ ?_ (hq₀ z)
      · have h₁ : N (p.Y (Sum.inr i) z.2) ^ 2 ≤ ∑ i : Fin 3, N (p.Y (Sum.inr i) z.2) ^ 2 :=
          single_le_sum (f := fun i : Fin 3 => N (p.Y (Sum.inr i) z.2) ^ 2)
            (fun i _ => sq_nonneg _) (mem_univ i)
        have h₂ := mul_le_mul_of_nonneg_left h₁ hlam.le
        linarith [hA z, hU z, hV z]
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
        norm_num
  · have hab : -3 * radialCut ε / ε ≤ (radialCut ε - 1) / ε :=
      div_le_div_of_nonneg_right (by linarith) hε.le
    have h := joinedWeightedSeminorm_le_radial hab hw
      (joinedOuterMeasure_memLp (a := -3 * radialCut ε / ε)
        (b := (radialCut ε - 1) / ε) hT hν (hw.comp continuous_snd)) hz.1
    have hlen : (radialCut ε - 1) / ε - -3 * radialCut ε / ε ≤ ε⁻¹ ^ a := by
      have h₄ : (4 : ℝ) ≤ ε⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hε]
        linarith
      calc
        _ = (4 * radialCut ε - 1) * ε⁻¹ := by
          field_simp
          ring
        _ ≤ (ε⁻¹ * ε⁻¹) * ε⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hε.le)
          have h₅ := mul_le_mul h₄ hKε hK₀.le (inv_nonneg.2 hε.le)
          linarith
        _ = ε⁻¹ ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ ht₁ ha
    exact h.trans (mul_le_mul hlen (hrad z) (apply_nonneg N _) (by positivity))
  · refine (le_mul_sqrt (c := ε ^ (3 / 64 : ℝ) / radialCut ε) (c' := ε⁻¹) (apply_nonneg N _)
      (inv_nonneg.2 hε.le) (by linarith [hA z, hU z, hG z]) ?_ (hq₀ z)).trans
        (mul_le_mul_of_nonneg_right hta (Real.sqrt_nonneg _))
    rw [radialCut, div_eq_mul_inv, ← Real.rpow_neg hε.le, ← Real.rpow_add hε, ← Real.rpow_neg_one,
      ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by norm_num)

end Stability

end NLW
