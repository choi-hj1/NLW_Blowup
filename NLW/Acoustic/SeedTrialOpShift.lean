module

public import NLW.Acoustic.SeedTrialOpMild
public import NLW.Radial.JoinedHighOrderActualJets
import NLW.Radial.JoinedLinearOrderTangent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The translation of the angles by a function of `x`

The translation in (5.2), with (5.4), for Lemma 6.2. The two representations of the seed differ by
the translation `Θ ↦ Θ + s(x) Ω` of the angles, where `s` and its derivatives are small. The
translation costs a power of `ε⁻¹` in the derivatives of a function on the outer interval, and the
difference of the translated function and the function is bounded, with such a loss, by the size of
`s` times one more derivative.
-/

public section

open Finset Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The translation of the angles by `s x`. -/
@[expose] def seedTrialOpShiftPoint (Ω : ℝ × ℝ) (s : ℝ → ℝ) (z : Outer) : Outer :=
  (z.1, z.2.1 + s z.1 • Ω, z.2.2)

theorem contDiff_seedTrialOpShiftPoint (Ω : ℝ × ℝ) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (seedTrialOpShiftPoint Ω s) :=
  contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).add ((hs.comp contDiff_fst).smul contDiff_const)).prodMk
    (contDiff_snd.comp contDiff_snd))

/-- A smooth function after the translation of the angles. -/
@[expose] noncomputable def seedTrialOpShift (Ω : ℝ × ℝ) (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s) :
    Smooth →ₗ[ℝ] Smooth where
  toFun u := ⟨fun z => (u : Outer → ℝ) (seedTrialOpShiftPoint Ω s z), mem_joinedSmoothAlgebra
    ((joinedSmoothAlgebra_contDiff u).comp (contDiff_seedTrialOpShiftPoint Ω hs))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Derivatives

variable (Ω : ℝ × ℝ) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (u : Smooth)

private theorem fderiv_shift (z v : Outer) : fderiv ℝ (seedTrialOpShift Ω s hs u : Outer → ℝ) z v =
    fderiv ℝ (u : Outer → ℝ) (seedTrialOpShiftPoint Ω s z) (v + (deriv s z.1 * v.1) • (0, Ω, 0)) := by
  let L : Outer →L[ℝ] Outer := ContinuousLinearMap.id ℝ Outer +
    (deriv s z.1 • ContinuousLinearMap.fst ℝ ℝ Cell).smulRight ((0, Ω, 0) : Outer)
  have h₁ : HasFDerivAt (seedTrialOpShiftPoint Ω s) L z := by
    have h₂ : HasFDerivAt (fun z : Outer => s z.1) (deriv s z.1 • ContinuousLinearMap.fst ℝ ℝ Cell) z :=
      ((hs.differentiable (by simp)) z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst
    refine ((hasFDerivAt_id z).add (h₂.smul_const ((0, Ω, 0) : Outer))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change w.1 = w.1 + s w.1 • (0 : ℝ)
      rw [smul_zero, add_zero]
    · change w.2.2 = w.2.2 + s w.1 • (0 : Space)
      rw [smul_zero, add_zero]
  have h₂ := (((joinedSmoothAlgebra_contDiff u).differentiable (by simp)
    (seedTrialOpShiftPoint Ω s z)).hasFDerivAt.comp z h₁).fderiv
  change fderiv ℝ ((u : Outer → ℝ) ∘ seedTrialOpShiftPoint Ω s) z v = _
  rw [h₂]
  rfl

theorem seedTrialOpShift_letter (S : ℝ) (j : Letters) :
    joinedSmoothLetter S j (seedTrialOpShift Ω s hs u) = seedTrialOpShift Ω s hs (joinedSmoothLetter S j u) := by
  refine Subtype.ext (funext fun z => ?_)
  rcases j with i | i
  · change fderiv ℝ (seedTrialOpShift Ω s hs u : Outer → ℝ) z ((0, (if i = 0 then (1, 0) else (0, 1)), 0) + 0) =
      fderiv ℝ (u : Outer → ℝ) (seedTrialOpShiftPoint Ω s z) ((0, (if i = 0 then (1, 0) else (0, 1)), 0) + 0)
    rw [fderiv_shift]
    change fderiv ℝ (u : Outer → ℝ) _ (_ + (deriv s z.1 * (0 + 0)) • _) = _
    rw [add_zero (0 : ℝ), mul_zero, zero_smul, add_zero]
  · change fderiv ℝ (seedTrialOpShift Ω s hs u : Outer → ℝ) z (0 + joinedOuterRotation S i z) =
      fderiv ℝ (u : Outer → ℝ) (seedTrialOpShiftPoint Ω s z)
        (0 + joinedOuterRotation S i (seedTrialOpShiftPoint Ω s z))
    rw [fderiv_shift, zero_add, zero_add, joinedOuterRotation_apply, joinedOuterRotation_apply]
    change fderiv ℝ (u : Outer → ℝ) _ (_ + (deriv s z.1 * 0) • _) = _
    rw [mul_zero, zero_smul, add_zero]
    rfl

/-- The derivative in `x` after the translation. -/
theorem seedTrialOpShift_radial (S : ℝ) (hs' : ContDiff ℝ ∞ (deriv s)) :
    joinedSmoothRadial (seedTrialOpShift Ω s hs u) = seedTrialOpShift Ω s hs (joinedSmoothRadial u) +
      joinedSmoothRadialFunction (deriv s) hs' * seedTrialOpShift Ω s hs
        (Ω.1 • joinedSmoothLetter S (Sum.inl 0) u + Ω.2 • joinedSmoothLetter S (Sum.inl 1) u) := by
  refine Subtype.ext (funext fun z => ?_)
  change fderiv ℝ (seedTrialOpShift Ω s hs u : Outer → ℝ) z ((1, 0, 0) + 0) =
    fderiv ℝ (u : Outer → ℝ) (seedTrialOpShiftPoint Ω s z) ((1, 0, 0) + 0) + deriv s z.1 *
      (Ω.1 * fderiv ℝ (u : Outer → ℝ) (seedTrialOpShiftPoint Ω s z) ((0, (1, 0), 0) + 0) +
        Ω.2 * fderiv ℝ (u : Outer → ℝ) (seedTrialOpShiftPoint Ω s z) ((0, (0, 1), 0) + 0))
  have hv : ((0, Ω, 0) : Outer) = Ω.1 • ((0, (1, 0), 0) : Outer) + Ω.2 • ((0, (0, 1), 0) : Outer) := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp
  have e (v : Outer) : v + 0 = v := add_zero v
  rw [fderiv_shift, e, e, e, hv, map_add, map_smul, map_add, map_smul, map_smul]
  change _ + (deriv s z.1 * 1) • (Ω.1 • _ + Ω.2 • _) = _
  rw [mul_one]
  rfl

end Derivatives

variable {q : JoinedParams}

/-- The derivatives of `Ω · ∂_Θ u`. -/
private theorem clock_le {z : Outer} (h : |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹) (n : ℕ) (u : Smooth) :
    q.orderJet z n (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) u + q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) u) ≤
      q.ε⁻¹ * q.orderJet z (n + 1) u := by
  have h₁ (i : Letters) : q.orderJet z n (joinedSmoothLetter q.S i u) ≤ q.orderJet z (n + 1) u :=
    smallJet_field_le (joinedLinearPoint z) (joinedLinearOrderLetter q.S) n (some i) u
  have h₂ : 0 ≤ q.orderJet z (n + 1) u := smallJet_nonneg _ _ _ _
  refine (smallJet_add_le _ _ _ _ _).trans ?_
  rw [smallJet_smul, smallJet_smul]
  calc |q.Ω.1| * _ + |q.Ω.2| * _ ≤ |q.Ω.1| * q.orderJet z (n + 1) u + |q.Ω.2| * q.orderJet z (n + 1) u :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (h₁ _) (abs_nonneg _))
    _ = (|q.Ω.1| + |q.Ω.2|) * q.orderJet z (n + 1) u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h h₂

private theorem contDiff_deriv {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (deriv s) :=
  (contDiff_infty_iff_deriv.1 hs).2

private theorem deriv_le {n : ℕ} {s : ℝ → ℝ} {x η : ℝ} (hs : ContDiff ℝ ∞ s) (h : JoinedJetLe (n + 1) s x η) :
    JoinedJetLe n (deriv s) x η :=
  ⟨(contDiff_deriv hs).contDiffAt, fun i hi => by
    have h₁ := h.le (i + 1) (by omega)
    rwa [iteratedDeriv_succ'] at h₁⟩

/-- The term with the derivative of `s`. -/
private theorem turn_le {z : Outer} (hz : SeedTrialOpSpot q z) {n : ℕ} {s : ℝ → ℝ} {η : ℝ} (hs : ContDiff ℝ ∞ s)
    (h : JoinedJetLe (n + 1) s z.1 η) (v : Smooth) :
    q.orderJet z n (joinedSmoothRadialFunction (deriv s) (contDiff_deriv hs) * v) ≤
      q.ε⁻¹ ^ (3 * n + 1) * (η * q.orderJet z n v) := by
  have h₁ : q.orderJet z n (joinedSmoothRadialFunction (deriv s) (contDiff_deriv hs)) ≤ (n + 1) * η :=
    joinedLinearOrder_jet_radial (contDiff_deriv hs) (deriv_le hs h)
  have h₂ : ((n : ℝ) + 1) ≤ q.ε⁻¹ ^ (n + 1) := by exact_mod_cast hz.natCast_le (n + 1)
  have h₃ : 0 ≤ q.orderJet z n v := smallJet_nonneg _ _ _ _
  have h₀ := hz.inv_nonneg
  refine (hz.mul_le n h₁).trans ?_
  calc q.ε⁻¹ ^ (2 * n) * ((n + 1) * η * q.orderJet z n v) =
        q.ε⁻¹ ^ (2 * n) * ((n + 1) * (η * q.orderJet z n v)) := by ring
    _ ≤ q.ε⁻¹ ^ (2 * n) * (q.ε⁻¹ ^ (n + 1) * (η * q.orderJet z n v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (mul_nonneg h.nonneg h₃)) (pow_nonneg h₀ _)
    _ = _ := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega

private theorem jet_mono {n k : ℕ} (hk : k ≤ n) {s : ℝ → ℝ} {x η : ℝ} (h : JoinedJetLe n s x η) :
    JoinedJetLe k s x η := ⟨h.smooth, fun i hi => h.le i (hi.trans hk)⟩

/-- The translation in (5.2), with (5.4), for Lemma 6.2: the derivatives of the translated function
are bounded by those of the function at the translated point, with a polynomial loss. -/
theorem exists_orderJet_shift_le (n : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams} {z : Outer}, SeedTrialOpSpot q z →
    ∀ {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s), JoinedJetLe n s z.1 1 → ∀ u : Smooth,
      q.orderJet z n (seedTrialOpShift q.Ω s hs u) ≤
        q.ε⁻¹ ^ c * q.orderJet (seedTrialOpShiftPoint q.Ω s z) n u := by
  induction n with
  | zero => exact ⟨0, fun _ _ _ _ u => by rw [pow_zero, one_mul]; exact le_rfl⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨3 * n + 3 + c, fun {q z} hz {s} hs h u => ?_⟩
    set z' := seedTrialOpShiftPoint q.Ω s z with hz'
    have h₁ := hz.one_le
    have h₀ := hz.inv_nonneg
    have hsn := jet_mono (Nat.le_succ n) h
    let J := q.orderJet z' (n + 1) u
    have hJ : 0 ≤ J := smallJet_nonneg _ _ _ _
    have hsum : joinedLinearPoint z' u + (q.orderJet z' n (joinedSmoothRadial u) +
        ∑ j : Letters, q.orderJet z' n (joinedSmoothLetter q.S j u)) = J := by
      change _ = joinedLinearPoint z' u + ∑ j : Option Letters, _
      rw [Fintype.sum_option]
      rfl
    have hletter (j : Letters) : q.orderJet z n (joinedSmoothLetter q.S j (seedTrialOpShift q.Ω s hs u)) ≤
        q.ε⁻¹ ^ c * q.orderJet z' n (joinedSmoothLetter q.S j u) := by
      rw [seedTrialOpShift_letter]
      exact hc hz hs hsn _
    have hradial : q.orderJet z n (joinedSmoothRadial (seedTrialOpShift q.Ω s hs u)) ≤
        q.ε⁻¹ ^ c * q.orderJet z' n (joinedSmoothRadial u) + q.ε⁻¹ ^ (3 * n + 2 + c) * J := by
      rw [seedTrialOpShift_radial q.Ω hs u q.S (contDiff_deriv hs)]
      refine (smallJet_add_le _ _ _ _ _).trans (add_le_add (hc hz hs hsn _) ?_)
      refine (turn_le hz hs h _).trans ?_
      rw [one_mul]
      calc q.ε⁻¹ ^ (3 * n + 1) * _ ≤ q.ε⁻¹ ^ (3 * n + 1) * (q.ε⁻¹ ^ c * (q.ε⁻¹ * J)) :=
            mul_le_mul_of_nonneg_left ((hc hz hs hsn _).trans (mul_le_mul_of_nonneg_left
              (clock_le hz.omega n u) (pow_nonneg h₀ _))) (pow_nonneg h₀ _)
        _ = _ := by ring
    have hvalue : joinedLinearPoint z (seedTrialOpShift q.Ω s hs u) ≤ q.ε⁻¹ ^ c * joinedLinearPoint z' u :=
      (le_of_eq rfl).trans (le_mul_of_one_le_left (apply_nonneg _ _) (one_le_pow₀ h₁))
    change joinedLinearPoint z _ + ∑ j : Option Letters, _ ≤ _
    rw [Fintype.sum_option]
    calc _ ≤ q.ε⁻¹ ^ c * joinedLinearPoint z' u + (q.ε⁻¹ ^ c * q.orderJet z' n (joinedSmoothRadial u) +
            q.ε⁻¹ ^ (3 * n + 2 + c) * J + ∑ j : Letters, q.ε⁻¹ ^ c * q.orderJet z' n (joinedSmoothLetter q.S j u)) :=
          add_le_add hvalue (add_le_add hradial (sum_le_sum fun j _ => hletter j))
      _ = q.ε⁻¹ ^ c * J + q.ε⁻¹ ^ (3 * n + 2 + c) * J := by
          rw [← hsum, ← mul_sum]
          ring
      _ ≤ q.ε⁻¹ ^ (3 * n + 2 + c) * J + q.ε⁻¹ ^ (3 * n + 2 + c) * J :=
          add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by omega)) hJ) le_rfl
      _ = 2 * (q.ε⁻¹ ^ (3 * n + 2 + c) * J) := by ring
      _ ≤ q.ε⁻¹ * (q.ε⁻¹ ^ (3 * n + 2 + c) * J) :=
          mul_le_mul_of_nonneg_right (by linarith only [hz.four_le]) (mul_nonneg (pow_nonneg h₀ _) hJ)
      _ = _ := by ring

/-- The change of the value under a translation of the angles. -/
private theorem value_sub_le (hΩ : |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹) (u : Smooth) (x : ℝ) (Θ : ℝ × ℝ) (y : Space) (t : ℝ)
    {B : ℝ} (hB : ∀ Θ' : ℝ × ℝ, q.orderJet (x, Θ', y) 1 u ≤ B) :
    |(u : Outer → ℝ) (x, Θ + t • q.Ω, y) - (u : Outer → ℝ) (x, Θ, y)| ≤ q.ε⁻¹ * (|t| * B) := by
  have hd (τ : ℝ) : HasDerivAt (fun τ : ℝ => (u : Outer → ℝ) (x, Θ + τ • q.Ω, y))
      (fderiv ℝ (u : Outer → ℝ) (x, Θ + τ • q.Ω, y) (0, q.Ω, 0)) τ := by
    have h₁ : HasDerivAt (fun τ : ℝ => ((x, Θ + τ • q.Ω, y) : Outer)) (0, q.Ω, 0) τ := by
      refine (hasDerivAt_const τ x).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const τ y))
      simpa using ((hasDerivAt_id' τ).smul_const q.Ω).const_add Θ
    exact ((joinedSmoothAlgebra_contDiff u).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ h₁
  have hb (τ : ℝ) : ‖fderiv ℝ (u : Outer → ℝ) (x, Θ + τ • q.Ω, y) (0, q.Ω, 0)‖ ≤ q.ε⁻¹ * B := by
    have hv : ((0, q.Ω, 0) : Outer) = q.Ω.1 • (((0, (1, 0), 0) : Outer) + 0) +
        q.Ω.2 • (((0, (0, 1), 0) : Outer) + 0) := by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp
    rw [hv, map_add, map_smul, map_smul, Real.norm_eq_abs]
    exact (clock_le (z := (x, Θ + τ • q.Ω, y)) hΩ 0 u).trans
      (mul_le_mul_of_nonneg_left (hB _) (inv_nonneg.2 q.eps_pos.le))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (x := 0) (y := t)
    (fun τ _ => (hd τ).hasDerivWithinAt) (fun τ _ => hb τ) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  rw [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  ring

/-- The translation in (5.2), with (5.4), for Lemma 6.2: the change of a function under the
translation of the angles by `s(x) Ω` is bounded by `ε ^ (-c)` times the size `η` of the derivatives
of `s` times one more derivative of the function on the torus of all angles. The exponent depends
only on the order. -/
theorem exists_orderJet_shift_sub_le (n : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams} {z : Outer}, SeedTrialOpSpot q z →
    ∀ {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) {η : ℝ}, JoinedJetLe n s z.1 η → η ≤ 1 → ∀ (u : Smooth) {B : ℝ},
      (∀ Θ : ℝ × ℝ, q.orderJet (z.1, Θ, z.2.2) (n + 1) u ≤ B) →
        q.orderJet z n (seedTrialOpShift q.Ω s hs u - u) ≤ q.ε⁻¹ ^ c * (η * B) := by
  induction n with
  | zero =>
    refine ⟨1, fun {q z} hz {s} hs {η} h _ u {B} hB => ?_⟩
    have hB₀ : 0 ≤ B := (smallJet_nonneg _ _ _ _).trans (hB z.2.1)
    have h₁ := h.le 0 le_rfl
    rw [iteratedDeriv_zero] at h₁
    refine (value_sub_le hz.omega u z.1 z.2.1 z.2.2 (s z.1) hB).trans ?_
    rw [pow_one]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hB₀) hz.inv_nonneg
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨a, ha⟩ := exists_orderJet_shift_le n
    refine ⟨3 * n + 4 + a + c, fun {q z} hz {s} hs {η} h hη₁ u {B} hB => ?_⟩
    have h₁ := hz.one_le
    have h₀ := hz.inv_nonneg
    have hη := h.nonneg
    have hB₀ : 0 ≤ B := (smallJet_nonneg _ _ _ _).trans (hB z.2.1)
    have hX : 0 ≤ η * B := mul_nonneg hη hB₀
    have hsn := jet_mono (Nat.le_succ n) h
    let N := 3 * n + 2 + a + c
    have hup {b : ℕ} (hb : b ≤ N) : q.ε⁻¹ ^ b * (η * B) ≤ q.ε⁻¹ ^ N * (η * B) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ hb) hX
    have hN : 0 ≤ q.ε⁻¹ ^ N * (η * B) := mul_nonneg (pow_nonneg h₀ _) hX
    have hvalue : joinedLinearPoint z (seedTrialOpShift q.Ω s hs u - u) ≤ q.ε⁻¹ ^ N * (η * B) := by
      have h₂ := h.le 0 (Nat.zero_le _)
      rw [iteratedDeriv_zero] at h₂
      refine (value_sub_le hz.omega u z.1 z.2.1 z.2.2 (s z.1) fun Θ =>
        (smallJet_mono _ _ (by omega : 1 ≤ n + 1 + 1) u).trans (hB Θ)).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hB₀) h₀).trans ?_
      have := hup (b := 1) (by omega)
      rwa [pow_one] at this
    have hfield (j : Option Letters) : q.orderJet z n (seedTrialOpShift q.Ω s hs (joinedLinearOrderLetter q.S j u) -
        joinedLinearOrderLetter q.S j u) ≤ q.ε⁻¹ ^ N * (η * B) :=
      (hc hz hs hsn hη₁ _ fun Θ => (smallJet_field_le _ _ _ j u).trans (hB Θ)).trans (hup (by omega))
    have hletter (j : Letters) : q.orderJet z n (joinedSmoothLetter q.S j (seedTrialOpShift q.Ω s hs u - u)) ≤
        q.ε⁻¹ ^ N * (η * B) := by
      rw [map_sub, seedTrialOpShift_letter]
      exact hfield (some j)
    have hradial : q.orderJet z n (joinedSmoothRadial (seedTrialOpShift q.Ω s hs u - u)) ≤
        q.ε⁻¹ ^ N * (η * B) + q.ε⁻¹ ^ N * (η * B) := by
      rw [map_sub, seedTrialOpShift_radial q.Ω hs u q.S (contDiff_deriv hs), add_sub_right_comm]
      refine (smallJet_add_le _ _ _ _ _).trans (add_le_add (hfield none) ?_)
      refine (turn_le hz hs h _).trans ?_
      have h₂ : q.orderJet z n (seedTrialOpShift q.Ω s hs (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) u +
          q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) u)) ≤ q.ε⁻¹ ^ a * (q.ε⁻¹ * B) :=
        (ha hz hs ⟨hsn.smooth, fun i hi => (hsn.le i hi).trans hη₁⟩ _).trans (mul_le_mul_of_nonneg_left
          ((clock_le hz.omega n u).trans (mul_le_mul_of_nonneg_left
            ((smallJet_mono _ _ (Nat.le_succ _) u).trans (hB _)) h₀)) (pow_nonneg h₀ _))
      calc _ ≤ q.ε⁻¹ ^ (3 * n + 1) * (η * (q.ε⁻¹ ^ a * (q.ε⁻¹ * B))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hη) (pow_nonneg h₀ _)
        _ = q.ε⁻¹ ^ (3 * n + 2 + a) * (η * B) := by ring
        _ ≤ _ := hup (by omega)
    change joinedLinearPoint z _ + ∑ j : Option Letters, _ ≤ _
    rw [Fintype.sum_option]
    have h8 : (8 : ℝ) ≤ q.ε⁻¹ ^ 2 := by nlinarith only [hz.four_le]
    calc _ ≤ q.ε⁻¹ ^ N * (η * B) + ((q.ε⁻¹ ^ N * (η * B) + q.ε⁻¹ ^ N * (η * B)) +
            ∑ _j : Letters, q.ε⁻¹ ^ N * (η * B)) :=
          add_le_add hvalue (add_le_add hradial (sum_le_sum fun j _ => hletter j))
      _ = 8 * (q.ε⁻¹ ^ N * (η * B)) := by
          rw [sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_sum, Fintype.card_fin]
          push_cast
          ring
      _ ≤ q.ε⁻¹ ^ 2 * (q.ε⁻¹ ^ N * (η * B)) := mul_le_mul_of_nonneg_right h8 hN
      _ = _ := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega

end NLW
