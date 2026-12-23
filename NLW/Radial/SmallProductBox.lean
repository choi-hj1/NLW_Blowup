module

public import NLW.Radial.SmallProductCell
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The value of a smooth function and its derivatives on the unit box

Proposition 5.8, (5.43). The bounds on a unit interval of the radial variable, on the two periods of
the torus and on the unit arc ball of the sphere are combined. Three variables cost one derivative
each and the sphere costs two, so five derivatives are used instead of the three required by the
sharp embedding in dimension five.
-/

public section

open MeasureTheory Set Finset
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

private theorem ofReal_sq (a : ℝ) : ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ (2 : ℝ) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem letter_power (S : ℝ) (j : Letters) (i : ℕ) (b : List Letters) (f : Smooth) :
    joinedSmoothLetter S j (derivationPower joinedSmoothRadial i
      (derivationWord (joinedSmoothLetter S) b f)) =
      derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) (j :: b) f) :=
  (derivationPower_comm (f := (joinedSmoothLetter S j).toLinearMap)
    (joinedSmoothRadial_letter S j) i _).symm

private theorem sphereLetter_slice (S t : ℝ) (Θ : ℝ × ℝ) (k : Fin 3) (h : Smooth) :
    sphereLetter S k (fun y => (h : Outer → ℝ) (t, Θ, y)) =
      fun y => (joinedSmoothLetter S (Sum.inr k) h : Outer → ℝ) (t, Θ, y) := by
  funext y
  have h₁ : HasFDerivAt (fun y : Space₃ => ((t, Θ, y) : Outer))
      ((ContinuousLinearMap.inr ℝ ℝ Cell).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space₃)) y :=
    (hasFDerivAt_prodMk_right t ((Θ, y) : Cell)).comp y (hasFDerivAt_prodMk_right Θ y)
  have h₂ := (((joinedSmoothAlgebra_contDiff h).differentiable (by simp)
    (t, Θ, y)).hasFDerivAt.comp y h₁).fderiv
  change fderiv ℝ ((h : Outer → ℝ) ∘ fun y : Space₃ => ((t, Θ, y) : Outer)) y
    (S⁻¹ • joinedRotation k y) = fderiv ℝ (h : Outer → ℝ) (t, Θ, y)
      (0 + joinedOuterRotation S k (t, Θ, y))
  rw [h₂, joinedOuterRotation_apply, zero_add]
  rfl

private theorem contDiff_slice (t : ℝ) (Θ : ℝ × ℝ) (h : Smooth) :
    ContDiff ℝ ∞ fun y : Space₃ => (h : Outer → ℝ) (t, Θ, y) :=
  (joinedSmoothAlgebra_contDiff h).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The bound on the arc ball for a derivative of order at most three. -/
private theorem sphere_step {S : ℝ} (hS : 4 ≤ S) (f : Smooth) (t : ℝ) (Θ : ℝ × ℝ)
    (w : UnitSphere) {i : ℕ} {b : List Letters} (hi : i ≤ 1) (hb : b.length ≤ 2) :
    ‖(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b f) :
      Outer → ℝ) (t, Θ, w)‖ₑ ^ (2 : ℝ) ≤
      71188 * ∫⁻ v in smallArcBall S w, smallDensity S f (t, Θ, v) ∂smallSphereMeasure S := by
  set h := derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b f) with hh
  have hm : Measurable fun v : Space₃ => smallDensity S f (t, Θ, v) :=
    (measurable_smallDensity S f).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hm' : Measurable fun v : UnitSphere => smallDensity S f (t, Θ, (v : Space₃)) :=
    hm.comp measurable_subtypeVal
  have h₁ := enorm_sq_le_sphere_arcBall hS (contDiff_slice t Θ h) w
  rw [setLIntegral_smallSphereMeasure S w hm]
  refine h₁.trans ?_
  rw [show (71188 : ℝ≥0∞) = (5476 : ℝ≥0) * 13 by norm_num, mul_assoc,
    ← lintegral_const_mul _ hm']
  refine mul_le_mul_right (lintegral_mono fun v => ?_) _
  have hd₀ : ‖(h : Outer → ℝ) (t, Θ, v)‖ₑ ^ (2 : ℝ) ≤ smallDensity S f (t, Θ, v) :=
    le_smallDensity S f _ hi (by omega)
  have hd₁ (k : Fin 3) : ‖(joinedSmoothLetter S (Sum.inr k) h : Outer → ℝ) (t, Θ, v)‖ₑ ^ (2 : ℝ) ≤
      smallDensity S f (t, Θ, v) := by
    rw [hh, letter_power]
    exact le_smallDensity S f _ hi (by simp only [List.length_cons]; omega)
  have hd₂ (k n : Fin 3) : ‖(joinedSmoothLetter S (Sum.inr k) (joinedSmoothLetter S (Sum.inr n) h) :
      Outer → ℝ) (t, Θ, v)‖ₑ ^ (2 : ℝ) ≤ smallDensity S f (t, Θ, v) := by
    rw [hh, letter_power, letter_power]
    exact le_smallDensity S f _ hi (by simp only [List.length_cons]; omega)
  unfold sphereDensity
  simp only [sphereLetter_slice]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _]
  simp only [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ofReal_sq]
  refine (add_le_add (add_le_add hd₀ (sum_le_sum fun k _ => hd₁ k))
    (sum_le_sum fun k _ => sum_le_sum fun n _ => hd₂ k n)).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The bound on an interval along a coordinate line. -/
private theorem line_step (h h' : Smooth) (γ : ℝ → Outer) (hγ : ContDiff ℝ ∞ γ)
    (hd : ∀ t, deriv (fun t => (h : Outer → ℝ) (γ t)) t = (h' : Outer → ℝ) (γ t)) {a t : ℝ}
    (ht : t ∈ Icc a (a + 1)) {I : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h₁ : ∀ s ∈ Icc a (a + 1), ‖(h : Outer → ℝ) (γ s)‖ₑ ^ (2 : ℝ) ≤ C * I s)
    (h₂ : ∀ s ∈ Icc a (a + 1), ‖(h' : Outer → ℝ) (γ s)‖ₑ ^ (2 : ℝ) ≤ C * I s) :
    ‖(h : Outer → ℝ) (γ t)‖ₑ ^ (2 : ℝ) ≤ 4 * C * ∫⁻ s in Icc a (a + 1), I s := by
  have hs : ContDiff ℝ 1 fun t => (h : Outer → ℝ) (γ t) :=
    ((joinedSmoothAlgebra_contDiff h).comp hγ).of_le (by simp)
  refine (enorm_sq_le_unit_interval hs ht).trans ?_
  simp only [hd]
  calc
    _ ≤ 2 * ∫⁻ s in Icc a (a + 1), 2 * C * I s := by
      refine mul_le_mul_right (setLIntegral_mono' measurableSet_Icc fun s hs => ?_) _
      refine (add_le_add (h₁ s hs) (h₂ s hs)).trans (le_of_eq ?_)
      ring
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) hC)]
      ring

private theorem deriv_line (h : Smooth) {γ : ℝ → Outer} {e : Outer} {t : ℝ}
    (hγ : HasDerivAt γ e t) : deriv (fun t => (h : Outer → ℝ) (γ t)) t =
      (joinedAffineDerivation e 0 h : Outer → ℝ) (γ t) := by
  have h₁ := (((joinedSmoothAlgebra_contDiff h).differentiable (by simp)
    (γ t)).hasFDerivAt.comp_hasDerivAt t hγ).deriv
  change deriv ((h : Outer → ℝ) ∘ γ) t = fderiv ℝ (h : Outer → ℝ) (γ t) (e + 0)
  rw [h₁, add_zero]

/-- Proposition 5.8, (5.43): the square of the value of a smooth function is at most a numerical
constant times the square integral over the unit box of its derivatives `∂_x^i Y^b` with `i ≤ 1` and
`|b| ≤ 4`, for `S ≥ 4`. -/
theorem enorm_sq_le_smallBox {S : ℝ} (hS : 4 ≤ S) (f : Smooth) {z : Outer}
    (hz : z.2 ∈ smallCellSet) :
    ‖(f : Outer → ℝ) z‖ₑ ^ (2 : ℝ) ≤ 4556032 *
      ∫⁻ y in {y | (z, y) ∈ smallBoxRelation S}, smallDensity S f y
        ∂(volume : Measure ℝ).prod (smallCellMeasure S) := by
  obtain ⟨x, ⟨r, s⟩, y⟩ := z
  obtain ⟨⟨hr, hs⟩, hy⟩ := hz
  set w : UnitSphere := ⟨y, hy⟩ with hw
  rw [setLIntegral_smallBox S x (r, s) y (measurable_smallDensity S f)]
  set I₄ : ℝ → ℝ → ℝ → ℝ≥0∞ := fun t r s =>
    ∫⁻ v in smallArcBall S y, smallDensity S f (t, (r, s), v) ∂smallSphereMeasure S with hI₄
  set D : ℕ → List Letters → Smooth := fun i b =>
    derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b f) with hD
  have s₄ (t r s : ℝ) {i : ℕ} {b : List Letters} (hi : i ≤ 1) (hb : b.length ≤ 2) :
      ‖(D i b : Outer → ℝ) (t, (r, s), y)‖ₑ ^ (2 : ℝ) ≤ 71188 * I₄ t r s :=
    sphere_step hS f t (r, s) w hi hb
  have h01 : Icc (0 : ℝ) 1 = Icc (0 : ℝ) (0 + 1) := by rw [zero_add]
  have s₃ (t r : ℝ) {i : ℕ} {b : List Letters} (hi : i ≤ 1) (hb : b.length ≤ 1) :
      ‖(D i b : Outer → ℝ) (t, (r, s), y)‖ₑ ^ (2 : ℝ) ≤
        284752 * ∫⁻ s in Icc (0 : ℝ) 1, I₄ t r s := by
    have hl : ∀ s, HasDerivAt (fun s : ℝ => ((t, (r, s), y) : Outer)) (0, (0, 1), 0) s := fun s =>
      (hasDerivAt_const s t).prodMk (((hasDerivAt_const s r).prodMk (hasDerivAt_id s)).prodMk
        (hasDerivAt_const s y))
    have h := line_step (D i b) (D i (Sum.inl 1 :: b)) (fun s => (t, (r, s), y)) (by fun_prop)
      (fun s => by
        rw [deriv_line _ (hl s), hD]
        simp only
        rw [← letter_power]
        rfl) (a := 0) (t := s) (by rwa [← h01]) (I := I₄ t r) (C := 71188) (by norm_num)
      (fun s _ => s₄ t r s hi (by omega))
      (fun s _ => s₄ t r s hi (by simp only [List.length_cons]; omega))
    rw [← h01] at h
    refine h.trans (le_of_eq ?_)
    norm_num
  have s₂ (t : ℝ) {i : ℕ} (hi : i ≤ 1) :
      ‖(D i [] : Outer → ℝ) (t, (r, s), y)‖ₑ ^ (2 : ℝ) ≤
        1139008 * ∫⁻ r in Icc (0 : ℝ) 1, ∫⁻ s in Icc (0 : ℝ) 1, I₄ t r s := by
    have hl : ∀ r, HasDerivAt (fun r : ℝ => ((t, (r, s), y) : Outer)) (0, (1, 0), 0) r := fun r =>
      (hasDerivAt_const r t).prodMk (((hasDerivAt_id r).prodMk (hasDerivAt_const r s)).prodMk
        (hasDerivAt_const r y))
    have h := line_step (D i []) (D i [Sum.inl 0]) (fun r => (t, (r, s), y)) (by fun_prop)
      (fun r => by
        rw [deriv_line _ (hl r), hD]
        simp only
        rw [← letter_power]
        rfl) (a := 0) (t := r) (by rwa [← h01]) (I := fun r => ∫⁻ s in Icc (0 : ℝ) 1, I₄ t r s)
      (C := 284752) (by norm_num) (fun r _ => s₃ t r hi (by simp)) (fun r _ => s₃ t r hi (by simp))
    rw [← h01] at h
    refine h.trans (le_of_eq ?_)
    norm_num
  have hl : ∀ t, HasDerivAt (fun t : ℝ => ((t, (r, s), y) : Outer)) (1, 0, 0) t := fun t =>
    (hasDerivAt_id t).prodMk (hasDerivAt_const t ((r, s), y))
  have h := line_step (D 0 []) (D 1 []) (fun t => (t, (r, s), y)) (by fun_prop)
    (fun t => by
      rw [deriv_line _ (hl t)]
      rfl) (a := x - 1) (t := x) (by constructor <;> linarith)
    (I := fun t => ∫⁻ r in Icc (0 : ℝ) 1, ∫⁻ s in Icc (0 : ℝ) 1, I₄ t r s)
    (C := 1139008) (by norm_num) (fun t _ => s₂ t (by norm_num)) (fun t _ => s₂ t le_rfl)
  rw [sub_add_cancel] at h
  refine h.trans (le_of_eq ?_)
  rw [show (4 : ℝ≥0∞) * 1139008 = 4556032 by norm_num]

end NLW
