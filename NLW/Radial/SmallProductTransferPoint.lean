module

public import NLW.Radial.JoinedLinearOrderRates
public import NLW.Radial.JoinedLinearOrderTangent
public import NLW.Radial.JoinedLinearDefsTransition
public import NLW.Radial.JoinedLinearDefsBallField
public import NLW.Radial.SmallProductTransferJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial derivatives of the outer representation of a field

Proposition 5.8, step 2 of the proof (the two representations on the overlap). At a point `(x, Θ,
y)` with `|y| = 1` near the interface the derivatives of order at most `n` in `x` of the outer
representation of `f` are at most `C ε ^ (-c)` times the amplitude times the derivatives of order at
most `n` of `f` in the chart centered at the corresponding point of the ball. The derivative `∂_x`
of the representation of `f` is a combination of the representations of `f`, `∂_τ f` and `E_i f`, so
that one derivative in `x` more is bounded by the derivatives of order `n` of these fields. The
constants are chosen for a bound `m` of `n` and may depend on `m`, on the set of torus directions
and on `Ω₀`. The conditions at the point are `SmallTransferPoint`.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

/-- The derivatives of order at most `n` in `x` at the point `z`. -/
@[expose] noncomputable def smallRadialJet (z : Outer) (n : ℕ) (u : Smooth) : ℝ :=
  smallJet (joinedLinearPoint z) (fun _ : Unit => joinedSmoothRadial) n u

section Jets

variable {z : Outer} {n : ℕ}

theorem smallRadialJet_nonneg (z : Outer) (n : ℕ) (u : Smooth) : 0 ≤ smallRadialJet z n u :=
  smallJet_nonneg _ _ _ _

theorem smallRadialJet_succ (z : Outer) (n : ℕ) (u : Smooth) : smallRadialJet z (n + 1) u =
    |(u : Outer → ℝ) z| + smallRadialJet z n (joinedSmoothRadial u) := by
  change _ + ∑ _i : Unit, smallJet _ _ n _ = _
  rw [Finset.univ_unique, Finset.sum_singleton]
  rfl

theorem smallRadialJet_mul_le {a : Smooth} {Λ : ℝ} (ha : smallRadialJet z n a ≤ Λ) (u : Smooth) :
    smallRadialJet z n (a * u) ≤ 3 ^ n * Λ * smallRadialJet z n u := by
  have h := smallJet_mul_le_of_bound (p := joinedLinearPoint z)
    (D := fun _ : Unit => joinedSmoothRadial) (joinedLinearPoint_mul_le z) ha u
  have hc : (1 + 2 * (Fintype.card Unit : ℝ)) = 3 := by simp; norm_num
  rw [hc, ← mul_assoc] at h
  exact h

/-- The derivative of order `i`. -/
theorem abs_derivationPower_le {i : ℕ} (hi : i ≤ n) (u : Smooth) :
    |(derivationPower joinedSmoothRadial i u : Outer → ℝ) z| ≤ smallRadialJet z n u := by
  induction n generalizing i u with
  | zero =>
    obtain rfl := Nat.le_zero.1 hi
    exact le_rfl
  | succ n ih =>
    rw [smallRadialJet_succ]
    rcases i with - | i
    · exact le_add_of_nonneg_right (smallRadialJet_nonneg _ _ _)
    · rw [derivationPower_succ']
      exact (ih (by omega) _).trans (le_add_of_nonneg_left (abs_nonneg _))

/-- The derivatives in `x` are among the derivatives along all letters. -/
theorem smallRadialJet_le (S : ℝ) (z : Outer) (n : ℕ) (u : Smooth) : smallRadialJet z n u ≤
    smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n u := by
  induction n generalizing u with
  | zero => exact le_rfl
  | succ n ih =>
    rw [smallRadialJet_succ]
    refine add_le_add le_rfl ((ih _).trans ?_)
    exact single_le_sum (f := fun j => smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n
      (joinedLinearOrderLetter S j u)) (fun _ _ => smallJet_nonneg _ _ _ _) (mem_univ none)

/-- The derivatives in `x` at a point of the unit sphere over an open set depend only on the
values on the unit sphere over this set. -/
theorem smallRadialJet_congr {U : Set ℝ} (hU : IsOpen U) (hz : z ∈ joinedLinearOrderLocus U)
    {u u' : Smooth} (h : ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = (u' : Outer → ℝ) z) :
    smallRadialJet z n u = smallRadialJet z n u' := by
  induction n generalizing u u' with
  | zero => exact congrArg abs (h z hz)
  | succ n ih =>
    rw [smallRadialJet_succ, smallRadialJet_succ, h z hz]
    refine congrArg _ (ih fun w hw => ?_)
    have h₁ := joinedLinearOrder_letter_eq_zero (S := 1) hU (u := u - u')
      (fun z hz => sub_eq_zero.2 (h z hz)) none w hw
    change (joinedSmoothRadial (u - u') : Outer → ℝ) w = 0 at h₁
    rw [map_sub] at h₁
    exact sub_eq_zero.1 h₁

end Jets

namespace JoinedParams

variable (q : JoinedParams)

theorem contDiff_smallStep : ContDiff ℝ ∞ fun x => -(q.ε / (2 * q.kappa x)) :=
  (contDiff_const.div (contDiff_const.mul q.contDiff_kappa) fun x =>
    (mul_pos two_pos (q.kappa_pos x)).ne').neg

/-- The derivative `-ε / (2 κ)` of the hyperbolic radius. -/
@[expose] noncomputable def smallStep : Smooth :=
  joinedSmoothRadialFunction (fun x => -(q.ε / (2 * q.kappa x))) q.contDiff_smallStep

/-- The coefficients of the derivative in `x` of the outer representation. -/
@[expose] noncomputable def smallRate : Frame → Smooth
  | none => q.amplitudeRate
  | some none => q.phaseRate
  | some (some i) => q.smallStep * joinedLinearOrderCoordinate i

theorem outerPoint_time {z : Outer} (hy : ‖z.2.2‖ = 1) :
    joinedHyperboloidTime (q.outerPoint z).2 = Real.cosh (q.xi z.1) := by
  have hn : ‖(q.outerPoint z).2‖ = Real.sinh (q.xi z.1) := by
    change ‖q.radius z.1 • z.2.2‖ = _
    rw [norm_smul, hy, mul_one, Real.norm_of_nonneg (q.radius_pos z.1).le]
    rfl
  rw [joinedHyperboloidTime, hn, ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos _).le]

/-- The derivative in `x` of the outer representation, on the unit sphere. -/
theorem radial_transition_eq (f : Ball) {z : Outer} (hz : z ∈ joinedLinearOrderLocus q.clampInterval) :
    (joinedSmoothRadial (q.transition f) : Outer → ℝ) z =
      ((∑ k, q.smallRate k * q.transition (smallFieldFrame q.ε q.Ω k f) : Smooth) : Outer → ℝ) z := by
  rw [q.radial_transition_apply f hz.1, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    Fintype.sum_option, Fintype.sum_option, add_assoc]
  change (q.amplitudeRate * q.transition f : Outer → ℝ) z + ((q.phaseRate *
    q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) z + (q.radiusRate *
      q.transition (ballEulerField f) : Outer → ℝ) z) = _
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
  change -(q.ε / (2 * q.kappa z.1)) * (Real.cosh (q.xi z.1) / Real.sinh (q.xi z.1)) *
    (q.amplitude z.1 * (ballEulerField f : Cell → ℝ) (q.outerPoint z)) =
      ∑ i, -(q.ε / (2 * q.kappa z.1)) * z.2.2 i * (q.amplitude z.1 *
        (joinedLinearFrame i f : Cell → ℝ) (q.outerPoint z))
  rw [ballEulerField_eq_frame, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h₁ : ((joinedLinearEulerCoefficient i * joinedLinearFrame i f : Ball) : Cell → ℝ)
      (q.outerPoint z) = Real.sinh (q.xi z.1) * z.2.2 i / Real.cosh (q.xi z.1) *
        (joinedLinearFrame i f : Cell → ℝ) (q.outerPoint z) := by
    rw [← q.outerPoint_time hz.2]
    rfl
  rw [h₁]
  have h₂ := (Real.sinh_pos_iff.2 (q.xi_pos z.1)).ne'
  have h₃ := (Real.cosh_pos (q.xi z.1)).ne'
  field_simp

end JoinedParams

/-- The conditions of the comparison at the point `z`. -/
structure SmallTransferPoint (m : ℕ) (q : JoinedParams) (z : Outer) : Prop where
  good : JoinedLinearOrderGood (m + 1) q z.1
  norm : ‖z.2.2‖ = 1

theorem SmallTransferPoint.one_le {m : ℕ} {q : JoinedParams} {z : Outer}
    (h : SmallTransferPoint m q z) : 1 ≤ q.ε⁻¹ := h.good.range.one_le_inv

private theorem two_le {k : ℕ} : ∀ q x, JoinedLinearOrderGood k q x → 2 ≤ q.ε⁻¹ :=
  fun _ _ h => h.two_le_inv

private theorem poly_smallStep (n k : ℕ) : JoinedLinearOrderPoly n (JoinedLinearOrderGood k)
    fun q x => -(q.ε / (2 * q.kappa x)) := by
  have h₁ := ((joinedLinearOrderPoly_source n k).inv two_le (b := 1) fun q x h => by
    refine le_trans ?_ (le_abs_self _)
    have h₂ := h.kappa_bounds.1
    have h₃ : 0 < q.ε ^ 2 := pow_pos q.eps_pos 2
    rw [pow_one, le_div_iff₀ h₃]
    have h₄ : q.ε * q.ε ^ 2 ≤ 1 := by
      have := pow_le_one₀ (n := 3) q.eps_pos.le q.eps_lt_one.le
      linarith only [this, show q.ε * q.ε ^ 2 = q.ε ^ 3 by ring]
    linarith only [h₂, h₄]).mul two_le (JoinedLinearOrderPoly.const (c := fun q => -(2 * q.ε⁻¹))
      (a := 2) fun q x h => by
        have ht := h.two_le_inv
        rw [abs_neg, abs_of_nonneg (by linarith only [ht]), pow_two]
        exact mul_le_mul_of_nonneg_right ht (by linarith only [ht]))
  refine h₁.congr fun q x _ => Filter.Eventually.of_forall fun y => ?_
  have h₂ := (q.kappa_pos y).ne'
  have h₃ := q.eps_pos.ne'
  dsimp only
  field_simp
  ring

/-- The coefficients of the derivative in `x` are bounded by a power of `ε⁻¹`. -/
theorem exists_smallRate_le (m : ℕ) : ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (q : JoinedParams) (z : Outer),
    SmallTransferPoint m q z → ∀ k, smallRadialJet z m (q.smallRate k) ≤ C * q.ε⁻¹ ^ c := by
  obtain ⟨c₁, h₁⟩ := joinedLinearOrderPoly_amplitude m
  obtain ⟨c₂, h₂⟩ := joinedLinearOrderPoly_phase m
  obtain ⟨c₃, h₃⟩ := poly_smallStep m (m + 1)
  refine ⟨c₁ + c₂ + c₃, (m + 1) * (3 ^ m * 7 ^ m + 1), by positivity, fun q z hz k => ?_⟩
  have ht := hz.one_le
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht
  have hpow {c : ℕ} (hc : c ≤ c₁ + c₂ + c₃) : q.ε⁻¹ ^ c ≤ q.ε⁻¹ ^ (c₁ + c₂ + c₃) :=
    pow_le_pow_right₀ ht hc
  have hrad {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℕ} (hc : c ≤ c₁ + c₂ + c₃)
      (h : JoinedJetLe m g z.1 (q.ε⁻¹ ^ c)) :
      smallRadialJet z m (joinedSmoothRadialFunction g hg) ≤
        (m + 1) * q.ε⁻¹ ^ (c₁ + c₂ + c₃) :=
    ((smallRadialJet_le q.S z m _).trans (joinedLinearOrder_jet_radial hg h)).trans
      (mul_le_mul_of_nonneg_left (hpow hc) (by positivity))
  have hP : 0 ≤ q.ε⁻¹ ^ (c₁ + c₂ + c₃) := pow_nonneg ht₀ _
  have hone : (m + 1) * q.ε⁻¹ ^ (c₁ + c₂ + c₃) ≤
      (m + 1) * (3 ^ m * 7 ^ m + 1) * q.ε⁻¹ ^ (c₁ + c₂ + c₃) := by
    refine mul_le_mul_of_nonneg_right ?_ hP
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
  rcases k with - | - | i
  · exact (hrad q.contDiff_amplitudeRate (by omega) (h₁ q z.1 hz.good)).trans hone
  · exact (hrad q.contDiff_phaseRate (by omega) (h₂ q z.1 hz.good)).trans hone
  · have h₄ : smallRadialJet z m (joinedLinearOrderCoordinate i) ≤ 7 ^ m :=
      (smallRadialJet_le q.S z m _).trans
        (joinedLinearOrder_jet_coordinate hz.good.range.one_le_S m i hz.norm)
    refine (smallRadialJet_mul_le (hrad q.contDiff_smallStep (by omega) (h₃ q z.1 hz.good)) _).trans ?_
    calc
      _ ≤ 3 ^ m * ((m + 1) * q.ε⁻¹ ^ (c₁ + c₂ + c₃)) * 7 ^ m :=
        mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ = (m + 1) * (3 ^ m * 7 ^ m) * q.ε⁻¹ ^ (c₁ + c₂ + c₃) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hP
        linarith

/-- One more derivative in `x` of the representation of `f` is bounded by the derivatives of the
representations of `f`, `∂_τ f` and `E_i f`. -/
theorem exists_radial_transition_jet_le (m : ℕ) : ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (q : JoinedParams) (z : Outer), SmallTransferPoint m q z → ∀ n ≤ m, ∀ f : Ball,
      smallRadialJet z n (joinedSmoothRadial (q.transition f)) ≤ C * q.ε⁻¹ ^ c *
        ∑ k, smallRadialJet z n (q.transition (smallFieldFrame q.ε q.Ω k f)) := by
  obtain ⟨c, C, hC, h⟩ := exists_smallRate_le m
  refine ⟨c, 3 ^ m * C, by positivity, fun q z hz n hn f => ?_⟩
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans hz.one_le
  rw [smallRadialJet_congr q.isOpen_clampInterval ⟨hz.good.mem, hz.norm⟩
    fun w hw => q.radial_transition_eq f hw]
  refine (smallJet_sum_le _ _ _ n _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h₁ : smallRadialJet z n (q.smallRate k) ≤ C * q.ε⁻¹ ^ c :=
    (smallJet_mono _ _ hn _).trans (h q z hz k)
  refine (smallRadialJet_mul_le h₁ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (smallRadialJet_nonneg _ _ _)
  rw [mul_assoc (3 ^ m : ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)

/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap). The derivatives
of order at most `n ≤ m` in `x` of the outer representation of `f` at a point of the unit sphere
near the interface, in terms of the derivatives of `f` in the chart centered at the corresponding
point of the ball. -/
theorem exists_transition_jet_le (T : Type*) [Fintype T] (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (q : JoinedParams) (z : Outer), SmallTransferPoint m q z →
      ∀ {t : T → ℝ × ℝ}, SmallDirections t q.Ω Ω₀ → ∀ n ≤ m, ∀ f : Ball,
        smallRadialJet z n (q.transition f) ≤ C * q.ε⁻¹ ^ c *
          (q.amplitude z.1 * smallCenterJet t n f (q.outerPoint z)) := by
  obtain ⟨c, C, hC, h⟩ := exists_radial_transition_jet_le m
  have key : ∀ n, ∃ (c : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (q : JoinedParams) (z : Outer),
      SmallTransferPoint m q z → ∀ {t : T → ℝ × ℝ}, SmallDirections t q.Ω Ω₀ → n ≤ m → ∀ f : Ball,
        smallRadialJet z n (q.transition f) ≤ C * q.ε⁻¹ ^ c *
          (q.amplitude z.1 * smallCenterJet t n f (q.outerPoint z)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, 1, le_rfl, fun q z _ t _ _ f => ?_⟩
      rw [pow_zero, one_mul, one_mul]
      change |q.amplitude z.1 * (f : Cell → ℝ) (q.outerPoint z)| ≤ _
      rw [abs_mul, abs_of_pos (q.amplitude_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_le_smallCenterJet t 0 f _) (q.amplitude_pos _).le
    | succ n ih =>
      obtain ⟨c₁, C₁, hC₁, h₁⟩ := ih
      obtain ⟨C₂, hC₂, h₂⟩ := exists_smallCenterJet_field_le T n
      obtain ⟨C₃, hC₃, h₃⟩ := exists_smallCenterFrameJet_le T n hΩ₀
      have hC₁₀ : 0 ≤ C₁ := zero_le_one.trans hC₁
      refine ⟨c + c₁ + 1, 1 + 5 * (C * C₁ * (C₂ * C₃)), le_add_of_nonneg_right (by positivity),
        fun q z hz t hΩ hn f => ?_⟩
      have ht := hz.one_le
      have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht
      have ha := (q.amplitude_pos z.1).le
      set y := q.outerPoint z
      set X := smallCenterJet t (n + 1) f y with hX
      have hX₀ : 0 ≤ X := smallCenterJet_nonneg _ _ _ _
      have hfirst : |(q.transition f : Outer → ℝ) z| ≤ q.amplitude z.1 * X := by
        change |q.amplitude z.1 * (f : Cell → ℝ) y| ≤ _
        rw [abs_mul, abs_of_pos (q.amplitude_pos _)]
        exact mul_le_mul_of_nonneg_left (abs_le_smallCenterJet t (n + 1) f _) ha
      have hterm (k : Frame) : smallRadialJet z n (q.transition (smallFieldFrame q.ε q.Ω k f)) ≤
          C₁ * q.ε⁻¹ ^ c₁ * (q.amplitude z.1 * (C₂ * q.ε⁻¹ * (C₃ * X))) := by
        refine (h₁ q z hz hΩ (by omega) _).trans ?_
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha) (by positivity)
        exact (h₂ t q.Ω q.eps_pos q.eps_lt_one.le k f y).trans
          (mul_le_mul_of_nonneg_left (h₃ hΩ f y) (by positivity))
      have hsum : ∑ k, smallRadialJet z n (q.transition (smallFieldFrame q.ε q.Ω k f)) ≤
          5 * (C₁ * q.ε⁻¹ ^ c₁ * (q.amplitude z.1 * (C₂ * q.ε⁻¹ * (C₃ * X)))) := by
        refine (sum_le_card_nsmul univ _ _ fun k _ => hterm k).trans (le_of_eq ?_)
        rw [card_univ, nsmul_eq_mul]
        simp
      rw [smallRadialJet_succ]
      refine (add_le_add hfirst ((h q z hz n (by omega) f).trans
        (mul_le_mul_of_nonneg_left hsum (by positivity)))).trans ?_
      have hp : 1 ≤ q.ε⁻¹ ^ (c + c₁ + 1) := one_le_pow₀ ht
      have hq : 0 ≤ q.amplitude z.1 * X := mul_nonneg ha hX₀
      have h₅ := mul_le_mul_of_nonneg_right hp hq
      rw [one_mul] at h₅
      calc
        _ = q.amplitude z.1 * X + 5 * (C * C₁ * (C₂ * C₃)) *
            (q.ε⁻¹ ^ (c + c₁ + 1) * (q.amplitude z.1 * X)) := by ring
        _ ≤ q.ε⁻¹ ^ (c + c₁ + 1) * (q.amplitude z.1 * X) + 5 * (C * C₁ * (C₂ * C₃)) *
            (q.ε⁻¹ ^ (c + c₁ + 1) * (q.amplitude z.1 * X)) := add_le_add h₅ le_rfl
        _ = _ := by ring
  choose c' C' hC' h' using key
  refine ⟨∑ n ∈ range (m + 1), c' n, ∑ n ∈ range (m + 1), C' n,
    sum_nonneg fun n _ => zero_le_one.trans (hC' n), fun q z hz t hΩ n hn f => ?_⟩
  have ht := hz.one_le
  have hmem : n ∈ range (m + 1) := mem_range.2 (by omega)
  refine (h' n q z hz hΩ hn f).trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (q.amplitude_pos _).le (smallCenterJet_nonneg _ _ _ _)))
  refine mul_le_mul (single_le_sum (fun n _ => zero_le_one.trans (hC' n)) hmem)
    (pow_le_pow_right₀ ht (single_le_sum (fun n _ => Nat.zero_le _) hmem))
    (pow_nonneg (zero_le_one.trans ht) _) (sum_nonneg fun n _ => zero_le_one.trans (hC' n))

end NLW
