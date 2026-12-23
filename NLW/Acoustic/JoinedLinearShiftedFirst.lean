module

public import NLW.Acoustic.JoinedLinearShiftedBound
import all NLW.Acoustic.JoinedLinearShiftedPull
import NLW.Radial.JoinedLinearBridgeOuter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first derivatives of a joined field in `L²`

Sections 5.1 and 6.5. For the function of the ball coordinates of a smooth joined field, times a
fixed smooth function `a`, the file bounds the value, the derivative `∂_τ` and the space derivatives
in `L²` of a period cell and a ball `|Y| ≤ b`, which may reach beyond the interface, by the norm of
order zero of the field with weight one. The constant may depend on the whole parameter structure
`q` (including `Ω`), `a` and `b`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

/-- The size at a point of a function on the ball, of `∂_τ` and of the space derivatives. -/
@[expose] noncomputable def firstSize (u : Ball) (y : Cell) : ℝ :=
  |(u : Cell → ℝ) y| + |(ballTimeField q.ε q.Ω u : Cell → ℝ) y| +
    ∑ j, |(ballConstantField (ballFrame j) u : Cell → ℝ) y|

theorem firstSize_nonneg (u : Ball) (y : Cell) : 0 ≤ q.firstSize u y :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

section Point

variable {X : Type*} {Q : Set Cell} {N : Cell → X → ℝ}

/-- A bound at the points of a set, without derivatives. -/
private def Bounded (Q : Set Cell) (N : Cell → X → ℝ) (T : X → Ball) : Prop :=
  JoinedLinearBoundAt Q cartesianLetter 0 N T

private theorem Bounded.derivation (hQ : IsCompact Q) (D : Derivation ℝ Ball Ball) (a : Ball)
    {T : X → Ball} (h : Bounded Q N T) (h' : Bounded Q N fun x => D (T x)) :
    Bounded Q N fun x => D (a * T x) := by
  have he : (fun x => D (a * T x)) = fun x => a * D (T x) + D a * T x := by
    funext x
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (T x)]
  change JoinedLinearBoundAt Q cartesianLetter 0 N _
  rw [he]
  exact (JoinedLinearBoundAt.mul_left hQ a h').add (JoinedLinearBoundAt.mul_left hQ (D a) h)

/-- The bounds of the field and of its derivatives give the bound of the size. -/
private theorem exists_firstSize_le {T : X → Ball} (h₀ : Bounded Q N T)
    (h₁ : Bounded Q N fun x => ballTimeField q.ε q.Ω (T x))
    (h₂ : ∀ j, Bounded Q N fun x => ballConstantField (ballFrame j) (T x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Q, ∀ x, q.firstSize (T x) y ≤ C * N y x := by
  obtain ⟨C₀, hC₀, h₀⟩ := h₀
  obtain ⟨C₁, hC₁, h₁⟩ := h₁
  choose C₂ hC₂ h₂ using h₂
  refine ⟨C₀ + C₁ + ∑ j, C₂ j, add_nonneg (add_nonneg hC₀ hC₁)
    (Finset.sum_nonneg fun j _ => hC₂ j), fun y hy x => ?_⟩
  rw [add_mul, add_mul, Finset.sum_mul]
  exact add_le_add (add_le_add (h₀ y hy x) (h₁ y hy x)) (Finset.sum_le_sum fun j _ => h₂ j y hy x)

end Point

section Inner

variable {q}

private theorem inner_bounds {Q : Set Cell} (hQ : IsCompact Q) :
    Bounded Q (fun y (z : q.fieldSpace) => q.ballFieldJet 0 y z.1.1) (fun z => z.1.1) ∧
      Bounded Q (fun y (z : q.fieldSpace) => q.ballFieldJet 0 y z.1.1)
        (fun z => ballTimeField q.ε q.Ω z.1.1) ∧
        ∀ j, Bounded Q (fun y (z : q.fieldSpace) => q.ballFieldJet 0 y z.1.1)
          fun z => ballConstantField (ballFrame j) z.1.1 := by
  have h {T : Ball → Ball} (h : JoinedLinearTame Q joinedLinearBallLetter q.ballFieldJet 0 T) :
      Bounded Q (fun y (z : q.fieldSpace) => q.ballFieldJet 0 y z.1.1) fun z => T z.1.1 := by
    obtain ⟨C, hC, h⟩ := h 0
    exact ⟨C, hC, fun y hy z => h y hy z.1.1⟩
  exact ⟨h q.tame_ball_id, h (q.tame_ballField none), fun j => h (JoinedLinearTame.constant
    (T := fun f => f) hQ (fun i => q.tame_ballField (some i)) j)⟩

/-- On the ball region the first derivatives of the function of a joined field, times a fixed
smooth function, are bounded by the components of the function on the ball. -/
private theorem exists_firstSize_inner_le (a : Ball) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ q.ballSet,
    ∀ z : q.fieldSpace, q.firstSize (a * q.readBall z.1) y ≤ C * q.ballFieldJet 0 y z.1.1 := by
  have hQ := q.isCompact_ballSet
  obtain ⟨h₀, h₁, h₂⟩ := inner_bounds (q := q) hQ
  have hgerm : ∀ y ∈ q.ballSet, ∀ z : q.fieldSpace,
      (q.readBall z.1 : Cell → ℝ) =ᶠ[𝓝 y] (z.1.1 : Cell → ℝ) := fun y hy z => by
    have hlt : 9 / 10 * q.K < q.ballKappa y.2 := by
      linarith [q.K_le_of_mem_ballSet hy, q.K_pos]
    exact ((q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds hlt)).mono fun w hw => q.readBall_eq_ball z.2 hw
  have hr₀ : Bounded q.ballSet (fun y (z : q.fieldSpace) => q.ballFieldJet 0 y z.1.1)
      fun z => q.readBall z.1 := JoinedLinearBoundAt.congr h₀ hgerm
  have hr (D : Derivation ℝ Ball Ball) (h : Bounded q.ballSet
      (fun y (z : q.fieldSpace) => q.ballFieldJet 0 y z.1.1) fun z => D z.1.1) :
      Bounded q.ballSet (fun y (z : q.fieldSpace) => q.ballFieldJet 0 y z.1.1)
        fun z => D (q.readBall z.1) :=
    JoinedLinearBoundAt.congr h fun y hy z => joinedLinearDerivation_congr D (hgerm y hy z)
  exact q.exists_firstSize_le (JoinedLinearBoundAt.mul_left hQ a hr₀)
    (Bounded.derivation hQ _ a hr₀ (hr _ h₁)) fun j => Bounded.derivation hQ _ a hr₀ (hr _ (h₂ j))

end Inner

section Shell

variable {q}

private theorem outer_component_bound {Q : Set Cell}
    (hQ : ∀ y ∈ Q, q.ballKappa y.2 ≤ 3 / 2 * q.K) (c : Option (Option (Option (Fin 3)))) :
    Bounded Q (fun y (z : q.fieldSpace) => q.outerFieldJet 0 (q.readPoint y) z.1.2)
      fun z => q.outerPull (q.outerComponent c z.1.2) := by
  refine ⟨1, zero_le_one, fun y hy z => ?_⟩
  change |(q.outerPull _ : Cell → ℝ) y| ≤ _
  rw [q.outerPull_eq _ (hQ y hy), one_mul]
  exact single_le_sum (f := fun c => smallJet (joinedLinearPoint (q.readPoint y)) q.outerLetter 0
    (q.outerComponent c z.1.2)) (fun _ _ => smallJet_nonneg _ _ _ _) (Finset.mem_univ c)

private theorem time_outerPull (F : Smooth) : ballTimeField q.ε q.Ω (q.outerPull F) =
    q.ε⁻¹ • q.outerPull (q.outerField (some none) F) := by
  have h (i : Fin 2) : joinedAffineDerivation (joinedLinearTorusUnit i) 0 (q.outerPull F) =
      q.outerPull (joinedSmoothLetter q.S (Sum.inl i) F) := q.outerPull_torus i F
  have h₁ : ballTimeField q.ε q.Ω (q.outerPull F) =
      (q.ε⁻¹ * q.Ω.1) • joinedAffineDerivation (joinedLinearTorusUnit 0) 0 (q.outerPull F) +
        (q.ε⁻¹ * q.Ω.2) • joinedAffineDerivation (joinedLinearTorusUnit 1) 0 (q.outerPull F) :=
    ballTimeField_eq_letters q.ε q.Ω _
  rw [h₁, h, h]
  change _ = q.ε⁻¹ • q.outerPull (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) F +
    q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) F)
  rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]

private theorem phase_terms (j : Fin 3) (F : Smooth) :
    ∑ i : Fin 2, q.pullPhase j (if i = 0 then q.Ω.1 else q.Ω.2) *
        q.outerPull (joinedSmoothLetter q.S (Sum.inl i) F) =
      q.pullPhase j 1 * q.outerPull (q.outerField (some none) F) := by
  have h (a : ℝ) : q.pullPhase j a = a • q.pullPhase j 1 := by
    refine Subtype.ext <| funext fun y => ?_
    change (q.farCutoff : Cell → ℝ) y * -(_ * a) = a * ((q.farCutoff : Cell → ℝ) y * -(_ * 1))
    ring
  have h₁ : q.outerPull (q.outerField (some none) F) =
      q.Ω.1 • q.outerPull (joinedSmoothLetter q.S (Sum.inl 0) F) +
        q.Ω.2 • q.outerPull (joinedSmoothLetter q.S (Sum.inl 1) F) := by
    have h₂ : q.outerField (some none) F = q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) F +
        q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) F := rfl
    rw [h₂, map_add, map_smul q.outerPull, map_smul q.outerPull]
  rw [Fin.sum_univ_two, h₁, mul_add, h, h (if (1 : Fin 2) = 0 then q.Ω.1 else q.Ω.2)]
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, smul_mul_assoc, mul_smul_comm]

/-- In the shell the first derivatives of the function of a joined field, times a fixed smooth
function, are bounded by the components of the outer function at the corresponding point. -/
private theorem exists_firstSize_shell_le (a : Ball) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y ∈ q.shellSet b, ∀ z : q.fieldSpace,
      q.firstSize (a * q.readBall z.1) y ≤ C * q.outerFieldJet 0 (q.readPoint y) z.1.2 := by
  have hQ := q.isCompact_shellSet b
  have hK := q.K_pos
  have hκ : ∀ y ∈ q.shellSet b, q.ballKappa y.2 < 11 / 10 * q.K := fun y hy => by
    linarith [q.le_K_of_mem_shellSet hy]
  have hκ' : ∀ y ∈ q.shellSet b, q.ballKappa y.2 < 3 / 2 * q.K := fun y hy => by
    linarith [hκ y hy]
  let N := fun y (z : q.fieldSpace) => q.outerFieldJet 0 (q.readPoint y) z.1.2
  have hc (c) : Bounded (q.shellSet b) N fun z => q.outerPull (q.outerComponent c z.1.2) :=
    outer_component_bound (fun y hy => (hκ' y hy).le) c
  have hp₀ : Bounded (q.shellSet b) N fun z => q.outerPull z.1.2 := hc none
  have hp₁ : Bounded (q.shellSet b) N fun z => ballTimeField q.ε q.Ω (q.outerPull z.1.2) := by
    change JoinedLinearBoundAt _ _ _ _ _
    simp only [time_outerPull]
    exact JoinedLinearBoundAt.const_smul _ (hc (some (some none)))
  have hp₂ (j : Fin 3) : Bounded (q.shellSet b) N
      fun z => ballConstantField (ballFrame j) (q.outerPull z.1.2) := by
    refine JoinedLinearBoundAt.congr (T := fun z : q.fieldSpace =>
      q.pullRadial j * q.outerPull (joinedSmoothRadial z.1.2) +
        q.pullPhase j 1 * q.outerPull (q.outerField (some none) z.1.2) +
          ∑ k : Fin 3, q.pullAngular k * q.outerPull (joinedLinearAngular q.S (k, j) z.1.2)) ?_
            fun y hy z => ?_
    · refine ((JoinedLinearBoundAt.mul_left hQ _ (hc (some none))).add
        (JoinedLinearBoundAt.mul_left hQ _ (hc (some (some none))))).add
          (JoinedLinearBoundAt.sum _ fun k _ => JoinedLinearBoundAt.mul_left hQ _ ?_)
      obtain ⟨c, l, h⟩ := angular_eq_letter q.S k j
      simp only [h, map_smul]
      exact JoinedLinearBoundAt.const_smul c (hc (some (some (some l))))
    · have h := q.outerPull_space_eventuallyEq j z.1.2 (hκ' y hy)
      rwa [phase_terms] at h
  have hgerm : ∀ y ∈ q.shellSet b, ∀ z : q.fieldSpace, (q.readBall z.1 : Cell → ℝ) =ᶠ[𝓝 y]
      ((q.amplitudeInverse * q.outerPull z.1.2 : Ball) : Cell → ℝ) := fun y hy z =>
    ((q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (hκ y hy))).mono fun w hw => q.readBall_eq_outer z.1 (le_of_lt hw)
  have hr₀ : Bounded (q.shellSet b) N fun z => q.readBall z.1 :=
    JoinedLinearBoundAt.congr (JoinedLinearBoundAt.mul_left hQ q.amplitudeInverse hp₀) hgerm
  have hr (D : Derivation ℝ Ball Ball)
      (h : Bounded (q.shellSet b) N fun z => D (q.outerPull z.1.2)) :
      Bounded (q.shellSet b) N fun z => D (q.readBall z.1) :=
    JoinedLinearBoundAt.congr (Bounded.derivation hQ D q.amplitudeInverse hp₀ h)
      fun y hy z => joinedLinearDerivation_congr D (hgerm y hy z)
  exact q.exists_firstSize_le (JoinedLinearBoundAt.mul_left hQ a hr₀)
    (Bounded.derivation hQ _ a hr₀ (hr _ hp₁)) fun j => Bounded.derivation hQ _ a hr₀ (hr _ (hp₂ j))

end Shell

/-- The function of a smooth joined field, times a fixed smooth function, its derivative `∂_τ` and
its space derivatives have square integral over a period cell and the ball `|Y| ≤ b` at most a
constant times the squared norm of order zero of the field with weight one. -/
theorem exists_lintegral_firstSize_le (a : Ball) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : q.fieldSpace,
    ∫⁻ y in {y : Cell | ‖y.2‖ ≤ b}, ENNReal.ofReal (q.firstSize (a * q.readBall z.1) y ^ 2)
      ∂joinedCellVolume ≤ ENNReal.ofReal (C * ‖q.fieldJet 0 none z‖ ^ 2) :=
  q.exists_lintegral_le_of_bound (fun _ _ => q.firstSize_nonneg _ _) (exists_firstSize_inner_le a)
    (exists_firstSize_shell_le a b)

end JoinedParams

end NLW
