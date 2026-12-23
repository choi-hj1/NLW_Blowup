module

public import NLW.Acoustic.GraphJoinFailureSequence
public import NLW.Acoustic.GraphJoinSignedComposition
public import NLW.Acoustic.GraphJoinSignedMixedDecay

import all NLW.Acoustic.GraphJoinSignedMixedDecay
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.WeylPairOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first Weyl correction of an ordered generator pairing

Lemmas 8.9 and 8.10: the commutator of the test with the drift and with the principal part. The
pairing of an order-zero test `Op(q)` against an order-one Hermitian generator `Op(F)` has the
Hamilton bracket of the two symbols as its first Weyl term, and the divided remainder tends to zero
along states which leave every bounded set of frequencies.

* `integrable_ordered_poisson`, `integrable_ordered_remainder`: absolute integrability of the
  first correction and of both remainders, at a fixed scale.
* `tendsto_ordered_pairing_sub_hamilton`: the reduction to the bracket, with every
  integrability condition discharged.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure

private theorem integrable_transport_bracket_pow {k : ℕ} (hk : k ≤ 7) :
    Integrable (fun z : Space ↦ (2 * J z) ^ k) νs := by
  refine integrable_highSignedShiftMeasure_moment.mono'
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2
      |>.pow_const k).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have h₁ : 1 ≤ 2 * J z := by linarith only [one_le_japaneseBracket z]
  have hpow : (6 : ℝ) + |(-1 : ℝ) - -1| + |-1| = (7 : ℕ) := by norm_num
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans h₁) _), weylPairMoment, hpow,
    Real.rpow_natCast]
  exact pow_le_pow_right₀ h₁ hk

/-- The Poisson amplitude through the two compositions and their Taylor remainders. -/
private theorem transport_poisson_eq (q f : Space → Space → ℂ) (p : Space × Space) (x : Space) :
    weylPairPoissonAmplitude q f p x = Complex.I *
      ((weylComposeAmplitude q f p.1 p.2 x - weylPairRemainderAmplitude q f p x) -
        (weylComposeAmplitude f q p.2 p.1 x - weylPairRemainderAmplitude f q p.swap x)) := by
  have h := (eq_div_iff Complex.I_ne_zero).mp (weyl_pair_taylor_sub_swap q f p x).2
  simp only [weylPairRemainderAmplitude, sub_sub_cancel, Prod.fst_swap, Prod.snd_swap]
  rw [← h]
  ring

/-- A pair amplitude with an integrable envelope has an absolutely convergent pairing. -/
private theorem integrable_transport_pair_kernel {σ : Measure (Space × Space)} [SFinite σ]
    {a : ℝ → Space × Space → Space → ℂ} {W : Space × Space → ℝ}
    (ham : Measurable (fun p : ℝ × (Space × Space) × Space ↦ a p.1 p.2.1 p.2.2))
    (hW : Integrable W σ) (haW : ∀ t z x, ‖a t z x‖ ≤ W z)
    {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    Integrable (highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2) a u v)
      (σ.prod MFT) := by
  have hs : Measurable (fun z : Space × Space ↦ z.1 + z.2) := measurable_fst.add measurable_snd
  have h := integrable_high_separated_shift_kernel hs ham hW haW hum hvm hu hv
  exact h

section Fixed

variable {q F : ℝ → Space → Space → ℂ} {A D : ℝ}
  (hq : ∀ t, WeylAmplitudeBounds (q t) 0) (hF : ∀ t, WeylAmplitudeBounds (F t) 1)
  (hqA : ∀ t, (hq t).C₀ ≤ A ∧ (hq t).C₁ ≤ A ∧ (hq t).C₂ ≤ A)
  (hFD : ∀ t, (hF t).C₀ ≤ D ∧ (hF t).C₁ ≤ D ∧ (hF t).C₂ ≤ D)
  (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
  (hFm : Measurable (fun p : ℝ × Space × Space ↦ F p.1 p.2.1 p.2.2))

private theorem transport_const_nonneg {j : ℝ} {q : ℝ → Space → Space → ℂ} {A : ℝ}
    (hq : ∀ t, WeylAmplitudeBounds (q t) j) (hqA : ∀ t, (hq t).C₀ ≤ A) : 0 ≤ A :=
  (nonneg_of_le_bracket ((hq 0).norm_le 0 0) (norm_nonneg _)).trans (hqA 0)

include hqA hFD in
private theorem transport_remainder_const (t : ℝ) :
    ((hq t).C₂ * (hF t).C₀ + (hq t).C₀ * (hF t).C₂) / 8 + (hq t).C₁ * (hF t).C₁ / 4 ≤ A * D := by
  have hA := transport_const_nonneg hq fun t ↦ (hqA t).1
  have hD := transport_const_nonneg hF fun t ↦ (hFD t).1
  have f₀ := nonneg_of_le_bracket ((hF t).norm_le 0 0) (norm_nonneg _)
  have f₁ := nonneg_of_le_bracket ((hF t).norm_fderiv_le 0 0) (norm_nonneg _)
  have f₂ := nonneg_of_le_bracket ((hF t).norm_second_fderiv_le 0 0)
    (norm_nonneg (fderiv ℝ (fderiv ℝ (F t 0)) 0))
  have h₁ := mul_le_mul (hqA t).2.2 (hFD t).1 f₀ hA
  have h₂ := mul_le_mul (hqA t).1 (hFD t).2.2 f₂ hA
  have h₃ := mul_le_mul (hqA t).2.1 (hFD t).2.1 f₁ hA
  linarith only [h₁, h₂, h₃, mul_nonneg hA hD]

include hq hF hqm hFm in
private theorem measurable_transport_remainder (reverse : Bool) :
    Measurable (fun p : ℝ × (Space × Space) × Space ↦
      if reverse then weylPairRemainderAmplitude (F p.1) (q p.1) p.2.1.swap p.2.2
      else weylPairRemainderAmplitude (q p.1) (F p.1) p.2.1 p.2.2) := by
  let ρ (w : (ℝ × Space) × Space) : ℝ × Space × Space := (w.1.1, w.1.2, w.2)
  have hρ : Measurable ρ := by fun_prop
  have hqd (t : ℝ) (z : Space) := ((hq t).contDiff z).differentiable (by norm_num)
  have hFd (t : ℝ) (z : Space) := ((hF t).contDiff z).differentiable (by norm_num)
  cases reverse
  · simpa only [Bool.false_eq_true, ite_false] using
      measurable_graph_join_weyl_pair_remainder (hqm.comp hρ) (hFm.comp hρ) hqd hFd
  · have h := measurable_graph_join_weyl_pair_remainder (hFm.comp hρ) (hqm.comp hρ) hFd hqd
    simpa only [ite_true, Function.comp_def] using
      h.comp (measurable_fst.prodMk ((measurable_swap.comp measurable_snd.fst).prodMk
        measurable_snd.snd))

include hq hF hqm hFm in
private theorem measurable_transport_poisson :
    Measurable (fun p : ℝ × (Space × Space) × Space ↦
      weylPairPoissonAmplitude (q p.1) (F p.1) p.2.1 p.2.2) := by
  have h₁ := (measurable_cross_compose hqm hFm).1
  have h₂ := (measurable_cross_compose hFm hqm).1.comp
    (measurable_fst.prodMk ((measurable_swap.comp measurable_snd.fst).prodMk measurable_snd.snd) :
      Measurable (fun p : ℝ × (Space × Space) × Space ↦ (p.1, p.2.1.swap, p.2.2)))
  have r₁ := measurable_transport_remainder hq hF hqm hFm false
  have r₂ := measurable_transport_remainder hq hF hqm hFm true
  simp only [Bool.false_eq_true, ite_false, ite_true] at r₁ r₂
  simp_rw [transport_poisson_eq]
  exact ((h₁.sub r₁).sub (h₂.sub r₂)).const_mul _

include hqA hFD in
private theorem norm_transport_poisson_le (t : ℝ) (z : Space × Space) (x : Space) :
    ‖weylPairPoissonAmplitude (q t) (F t) z x‖ ≤ (2 * (A * D)) * ((2 * J z.1) * (2 * J z.2)) := by
  have h := norm_signed_poisson_le (hq t) (hF t) z x
  rw [norm_div, Complex.norm_I, div_one] at h
  have hA := transport_const_nonneg hq fun t ↦ (hqA t).1
  have hD := transport_const_nonneg hF fun t ↦ (hFD t).1
  have f₀ := nonneg_of_le_bracket ((hF t).norm_le 0 0) (norm_nonneg _)
  have f₁ := nonneg_of_le_bracket ((hF t).norm_fderiv_le 0 0) (norm_nonneg _)
  have h₁ := mul_le_mul (hqA t).2.1 (hFD t).1 f₀ hA
  have h₂ := mul_le_mul (hqA t).1 (hFD t).2.1 f₁ hA
  have a₁ : 1 ≤ 2 * J z.1 := by linarith only [one_le_japaneseBracket z.1]
  have a₂ : 1 ≤ 2 * J z.2 := by linarith only [one_le_japaneseBracket z.2]
  have b₁ : ‖z.1‖ ≤ (2 * J z.1) * (2 * J z.2) :=
    ((norm_le_japaneseBracket z.1).trans (by linarith only [japaneseBracket_pos z.1])).trans
      (le_mul_of_one_le_right (zero_le_one.trans a₁) a₂)
  have b₂ : ‖z.2‖ ≤ (2 * J z.1) * (2 * J z.2) :=
    ((norm_le_japaneseBracket z.2).trans (by linarith only [japaneseBracket_pos z.2])).trans
      (le_mul_of_one_le_left (zero_le_one.trans a₂) a₁)
  refine h.trans ((add_le_add (mul_le_mul h₁ b₂ (norm_nonneg _) (mul_nonneg hA hD))
    (mul_le_mul h₂ b₁ (norm_nonneg _) (mul_nonneg hA hD))).trans_eq (by ring))

include hqA hFD in
private theorem norm_transport_remainder_le (reverse : Bool) (t : ℝ) (z : Space × Space)
    (x : Space) :
    ‖if reverse then weylPairRemainderAmplitude (F t) (q t) z.swap x
      else weylPairRemainderAmplitude (q t) (F t) z x‖ ≤
      (A * D) * ((2 * J z.1) ^ (6 : ℕ) * (2 * J z.2) ^ (6 : ℕ)) := by
  have hc := transport_remainder_const hq hF hqA hFD t
  have hA := transport_const_nonneg hq fun t ↦ (hqA t).1
  have hD := transport_const_nonneg hF fun t ↦ (hFD t).1
  have hw : 0 ≤ (2 * J z.1) ^ (6 : ℕ) * (2 * J z.2) ^ (6 : ℕ) := by
    positivity [japaneseBracket_pos z.1, japaneseBracket_pos z.2]
  have hx : J x ^ (-1 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by norm_num)
  have hx₀ : 0 ≤ J x ^ (-1 : ℝ) := Real.rpow_nonneg (japaneseBracket_pos x).le _
  have hfin {c : ℝ} (h : c ≤ A * D) :
      c * ((2 * J z.1) ^ (6 : ℕ) * (2 * J z.2) ^ (6 : ℕ)) * J x ^ (-1 : ℝ) ≤
        (A * D) * ((2 * J z.1) ^ (6 : ℕ) * (2 * J z.2) ^ (6 : ℕ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hw) hx₀).trans
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hA hD) hw) hx)
  cases reverse
  · have h := norm_weyl_pair_remainder_amplitude_le (hq t) (hF t) (by norm_num) (by norm_num) z x
    rw [show (0 : ℝ) + 1 - 2 = -1 by norm_num] at h
    simpa only [Bool.false_eq_true, ite_false] using h.trans (hfin hc)
  · have h := norm_weyl_pair_remainder_amplitude_le (hF t) (hq t) (by norm_num) (by norm_num)
      z.swap x
    rw [show (1 : ℝ) + 0 - 2 = -1 by norm_num, Prod.fst_swap, Prod.snd_swap,
      mul_comm ((2 * J z.2) ^ (6 : ℕ))] at h
    simp only [ite_true]
    exact h.trans (hfin (le_trans (le_of_eq (by ring)) hc))

include hqA hFD hqm hFm in
/-- Lemmas 8.9 and 8.10: at a fixed scale the pairing with the first Weyl correction converges
absolutely on square integrable states. -/
theorem integrable_ordered_poisson {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    Integrable (highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t ↦ weylPairPoissonAmplitude (q t) (F t)) u v) ((Measure.prod νs νs).prod MFT) := by
  have h₁ : Integrable (fun z : Space ↦ 2 * J z) νs := by
    simpa only [pow_one] using integrable_transport_bracket_pow (k := 1) (by norm_num)
  exact integrable_transport_pair_kernel (measurable_transport_poisson hq hF hqm hFm)
    ((h₁.mul_prod h₁).const_mul (2 * (A * D))) (norm_transport_poisson_le hq hF hqA hFD)
    hum hvm hu hv

include hqA hFD hqm hFm in
/-- Lemmas 8.9 and 8.10: at a fixed scale the pairings with both ordered remainders converge
absolutely on square integrable states. -/
theorem integrable_ordered_remainder (reverse : Bool) {u v : FT → ℂ} (hum : Measurable u)
    (hvm : Measurable v) (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    Integrable (highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t z x ↦ if reverse then weylPairRemainderAmplitude (F t) (q t) z.swap x
        else weylPairRemainderAmplitude (q t) (F t) z x) u v) ((Measure.prod νs νs).prod MFT) := by
  have h₆ := integrable_transport_bracket_pow (k := 6) (by norm_num)
  exact integrable_transport_pair_kernel (measurable_transport_remainder hq hF hqm hFm reverse)
    ((h₆.mul_prod h₆).const_mul (A * D)) (norm_transport_remainder_le hq hF hqA hFD reverse)
    hum hvm hu hv

include hqA hFD hqm hFm in
/-- The pairing with the first correction is the pairing with an amplitude `b` of the Hamilton
bracket of the two symbols, with the opposite sign. -/
private theorem integral_transport_poisson_eq {b : ℝ → Space → Space → ℂ}
    {Q P : ℝ → Space × Space → ℂ}
    (hbm : Measurable (fun p : ℝ × Space × Space ↦ b p.1 p.2.1 p.2.2))
    {B : Space → ℝ} (hB : Integrable B νs) (hbB : ∀ t z ξ, ‖b t z ξ‖ ≤ B z)
    (hQs : ∀ t y ξ, weylShiftSymbol νs (q t) y ξ = Q t (y, ξ))
    (hPs : ∀ t y ξ, weylShiftSymbol νs (F t) y ξ = P t (y, ξ))
    (hQ : ∀ t, Differentiable ℝ (Q t)) (hP : ∀ t, Differentiable ℝ (P t))
    (hbs : ∀ t y ξ, weylShiftSymbol νs (b t) y ξ = highSignedHamilton (P t) (Q t) (y, ξ))
    {u : FT → ℂ} (hum : Measurable u) (hu : MemLp u 2 MFT) :
    (∫ p, highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t ↦ weylPairPoissonAmplitude (q t) (F t)) u u p ∂((Measure.prod νs νs).prod MFT)) =
      -graphJoinMidpointPairing νs b u u := by
  have h₁ : Integrable (fun z : Space ↦ 2 * J z) νs := by
    simpa only [pow_one] using integrable_transport_bracket_pow (k := 1) (by norm_num)
  have hJ : Measurable (fun z : Space ↦ 2 * J z) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2
  have hs (t : ℝ) (y ξ : Space) :
      weylPairShiftSymbol νs νs (weylPairPoissonAmplitude (q t) (F t)) y ξ =
        weylShiftSymbol νs (fun z x ↦ -b t z x) y ξ := by
    have hjq e := signed_synthesis_jets (hq t) zero_le_one integrable_highSignedShiftMeasure_moment
      (hQ t) (hQs t) y ξ e
    have hjF e := signed_synthesis_jets (hF t) le_rfl integrable_highSignedShiftMeasure_moment
      (hP t) (hPs t) y ξ e
    rw [weyl_pair_poisson_eq_neg_highSignedHamilton y ξ
      (fun e ↦ (hjq e).1) (fun e ↦ (hjq e).2.1) (fun e ↦ (hjF e).1) (fun e ↦ (hjF e).2.1)
      (fun e ↦ (hjq e).2.2.1) (fun e ↦ (hjq e).2.2.2)
      (fun e ↦ (hjF e).2.2.1) (fun e ↦ (hjF e).2.2.2), ← hbs]
    simp only [weylShiftSymbol, mul_neg, integral_neg]
  rw [integral_high_physical_principal_synthesis (ρ := νs) (b := fun t z x ↦ -b t z x)
    (measurable_transport_poisson hq hF hqm hFm) hbm.neg
    (((hJ.comp measurable_fst).mul (hJ.comp measurable_snd)).const_mul (2 * (A * D)))
    ((h₁.mul_prod h₁).const_mul _) hB (norm_transport_poisson_le hq hF hqA hFD)
    (fun t z x ↦ (norm_neg _).trans_le (hbB t z x)) hs hum hum hu hu]
  rw [graphJoinMidpointPairing, ← integral_neg]
  exact integral_congr_ae (.of_forall fun p ↦ by
    simp only [highPhysicalMidpointKernel, neg_mul])

end Fixed

/-- Lemmas 8.9 and 8.10: the commutator of an order-zero test with an order-one Hermitian generator.
Its first Weyl term is the pairing with an amplitude `b` of the Hamilton bracket of the two symbols,
and the divided remainder tends to zero along states which leave every bounded set of frequencies.
The decay `(J ξ)⁻¹` of the test is only used at each fixed scale, for absolute convergence; its
constant may depend on `n`. -/
theorem tendsto_ordered_pairing_sub_hamilton
    {q F b : ℕ → ℝ → Space → Space → ℂ} {Q P : ℕ → ℝ → Space × Space → ℂ} {u : ℕ → FT → ℂ}
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 0) (hF : ∀ n t, WeylAmplitudeBounds (F n t) 1)
    {A D : ℝ} (hqA : ∀ n t, (hq n t).C₀ ≤ A ∧ (hq n t).C₁ ≤ A ∧ (hq n t).C₂ ≤ A)
    (hFD : ∀ n t, (hF n t).C₀ ≤ D ∧ (hF n t).C₁ ≤ D ∧ (hF n t).C₂ ≤ D)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hFm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ F n p.1 p.2.1 p.2.2))
    (hbm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ b n p.1 p.2.1 p.2.2))
    (hqR : ∀ n t z x, conj (q n t (-z) x) = q n t z x)
    (hFR : ∀ n t z x, conj (F n t (-z) x) = F n t z x)
    (hqd : ∀ n, ∃ C ≥ (0 : ℝ), ∀ t z ξ, ‖q n t z ξ‖ ≤ C * (J ξ)⁻¹)
    (hbB : ∀ n, ∃ B : Space → ℝ, Integrable B νs ∧ ∀ t z ξ, ‖b n t z ξ‖ ≤ B z)
    (hQs : ∀ n t y ξ, weylShiftSymbol νs (q n t) y ξ = Q n t (y, ξ))
    (hPs : ∀ n t y ξ, weylShiftSymbol νs (F n t) y ξ = P n t (y, ξ))
    (hQ : ∀ n t, Differentiable ℝ (Q n t)) (hP : ∀ n t, Differentiable ℝ (P n t))
    (hbs : ∀ n t y ξ, weylShiftSymbol νs (b n t) y ξ = highSignedHamilton (P n t) (Q n t) (y, ξ))
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u) :
    Tendsto (fun n ↦ 2 * (graphJoinMidpointPairing νs (q n)
        (graphJoinPhysicalApplyRow (F n) (u n)) (u n)).im -
      (graphJoinMidpointPairing νs (b n) (u n) (u n)).re) atTop (𝓝 0) := by
  have hA := transport_const_nonneg (hq 0) fun t ↦ (hqA 0 t).1
  have hD := transport_const_nonneg (hF 0) fun t ↦ (hFD 0 t).1
  let R (reverse : Bool) (n : ℕ) (t : ℝ) (z : Space × Space) (ξ : Space) :=
    if reverse then weylPairRemainderAmplitude (F n t) (q n t) z.swap ξ
    else weylPairRemainderAmplitude (q n t) (F n t) z ξ
  let I (reverse : Bool) (n : ℕ) := ∫ p, highPhysicalMidpointKernel
    (fun z : Space × Space ↦ z.1 + z.2) (R reverse n) (u n) (u n) p ∂((Measure.prod νs νs).prod MFT)
  have hI (reverse : Bool) : Tendsto (I reverse) atTop (𝓝 0) :=
    tendsto_graph_join_diagonal_poisson_remainder (τ := volume) hq hF (mul_nonneg hA hD)
      (fun n t ↦ transport_remainder_const (hq n) (hF n) (hqA n) (hFD n) t)
      (integrable_transport_bracket_pow le_rfl) (integrable_transport_bracket_pow le_rfl) hum hu
      (fun reverse n ↦ measurable_transport_remainder (hq n) (hF n) (hqm n) (hFm n) reverse) reverse
  have him (reverse : Bool) : Tendsto (fun n ↦ (I reverse n).im) atTop (𝓝 0) := by
    simpa only [Complex.zero_im, Function.comp_def] using
      (Complex.continuous_im.tendsto 0).comp (hI reverse)
  have hlim := (him false).sub (him true)
  rw [sub_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  obtain ⟨C, hC, hqC⟩ := hqd n
  obtain ⟨B, hB, hbn⟩ := hbB n
  obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := integrable_graph_join_signed_ordered_test (hqm n) (hFm n)
    MeasurableSet.univ (fun t ht ↦ (ht (mem_univ t)).elim) hC hD hqC
    (fun t _ z ξ ↦ ((hF n t).norm_le z ξ).trans (by
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (hFD n t).1 (japaneseBracket_pos ξ).le))
    (hum n) (hum n) (hu.1 n) (hu.1 n)
  have iP := integrable_ordered_poisson (hq n) (hF n) (hqA n) (hFD n) (hqm n) (hFm n)
    (hum n) (hum n) (hu.1 n) (hu.1 n)
  have iR (reverse : Bool) := integrable_ordered_remainder (hq n) (hF n) (hqA n) (hFD n) (hqm n)
    (hFm n) reverse (hum n) (hum n) (hu.1 n) (hu.1 n)
  have h := graph_join_diagonal_ordered_poisson (τ := volume) (q n) (F n) (u n)
    high_signed_shift_measure_map_neg high_signed_shift_measure_map_neg (hqR n) (hFR n)
    i₁ i₂ i₃ (by simpa only [Bool.false_eq_true, ite_false] using i₄)
    (by simpa only [ite_true] using i₅) iP
    (by simpa only [Bool.false_eq_true, ite_false] using iR false)
    (by simpa only [ite_true] using iR true)
  have hp := integral_transport_poisson_eq (hq n) (hF n) (hqA n) (hFD n) (hqm n) (hFm n)
    (hbm n) hB hbn (hQs n) (hPs n) (hQ n) (hP n) (hbs n) (hum n) (hu.1 n)
  rw [hp, Complex.neg_re, neg_neg] at h
  change 2 * (graphJoinMidpointPairing νs (q n)
    (graphJoinPhysicalApplyRow (F n) (u n)) (u n)).im = _ at h
  rw [h]
  simp only [I, R, Bool.false_eq_true, ite_false, ite_true]
  ring

end NLW
