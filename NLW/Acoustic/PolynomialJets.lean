module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import NLW.Acoustic.JetParameter

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Ring

/-! # Polynomial bounds on smooth jets

On a subset of an open smoothness domain, each derivative order has its own polynomial
bound in a common weight. A bound on the values of a reciprocal suffices for bounds on
all its derivatives.
-/

public section

open scoped ContDiff BigOperators

namespace NLW

variable {E : Type*} {U S : Set E} {B : E → ℝ}

/-- A uniform upper bound by a constant times a natural power of the weight on the set.
The constant can always be enlarged to at least one when the weight is at least one. -/
@[expose] def polynomial_bound (S : Set E) (B g : E → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ x ∈ S, g x ≤ C * (B x) ^ N

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smoothness on `U` and polynomial bounds on all jet orders on `S`, including order zero.
The closure lemmas use `S ⊆ U`, openness of `U`, and a weight at least one on `S`. -/
@[expose] def polynomial_jets (U S : Set E) (B : E → ℝ) (f : E → F) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∀ n : ℕ, polynomial_bound S B (fun x => ‖iteratedFDeriv ℝ n f x‖)

end

namespace polynomial_bound

/-- Turn an explicit power bound into a polynomial bound. -/
theorem of_le {g : E → ℝ} (hB : ∀ x ∈ S, 1 ≤ B x) (C : ℝ) (N : ℕ)
    (h : ∀ x ∈ S, g x ≤ C * (B x) ^ N) : polynomial_bound S B g :=
  ⟨max C 1, N, le_max_right _ _, fun x hx =>
    (h x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans (hB x hx)) _))⟩

private theorem enlarge {b C C' : ℝ} {N N' : ℕ} (hb : 1 ≤ b) (hC : 0 ≤ C)
    (hCC' : C ≤ C') (hNN' : N ≤ N') : C * b ^ N ≤ C' * b ^ N' :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hNN') hC).trans
    (mul_le_mul_of_nonneg_right hCC' (pow_nonneg (zero_le_one.trans hb) _))

private theorem uniform {g : ℕ → E → ℝ} (hB : ∀ x ∈ S, 1 ≤ B x) {n : ℕ}
    (h : ∀ i ≤ n, polynomial_bound S B (g i)) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ i ≤ n, ∀ x ∈ S, g i x ≤ C * (B x) ^ N := by
  induction n with
  | zero =>
      obtain ⟨C, N, hC, h0⟩ := h 0 le_rfl
      exact ⟨C, N, hC, fun i hi => Nat.le_zero.mp hi ▸ h0⟩
  | succ n ih =>
      obtain ⟨C, N, hC, hlow⟩ := ih (fun i hi => h i (Nat.le_succ_of_le hi))
      obtain ⟨D, M, hD, htop⟩ := h (n + 1) le_rfl
      refine ⟨max C D, max N M, hC.trans (le_max_left _ _), ?_⟩
      intro i hi x hx
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact (htop x hx).trans
          (enlarge (hB x hx) (zero_le_one.trans hD) (le_max_right _ _) (le_max_right _ _))
      · exact (hlow i (Nat.lt_succ_iff.mp hi) x hx).trans
          (enlarge (hB x hx) (zero_le_one.trans hC) (le_max_left _ _) (le_max_left _ _))

end polynomial_bound

namespace polynomial_jets

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The function is smooth on its smoothness domain. -/
theorem contDiffOn {f : E → F} (hf : polynomial_jets U S B f) : ContDiffOn ℝ ∞ f U := hf.1

/-- Each derivative order has a polynomial bound. -/
theorem bound {f : E → F} (hf : polynomial_jets U S B f) (n : ℕ) :
    polynomial_bound S B (fun x => ‖iteratedFDeriv ℝ n f x‖) := hf.2 n

/-- Order zero bounds the function values. -/
theorem norm_bound {f : E → F} (hf : polynomial_jets U S B f) :
    polynomial_bound S B (fun x => ‖f x‖) := by
  simpa only [norm_iteratedFDeriv_zero] using hf.bound 0

/-- Constant functions have polynomial jets with exponent zero. -/
theorem const (c : F) : polynomial_jets U S B (fun _ => c) := by
  refine ⟨contDiff_const.contDiffOn, fun n => ⟨max 1 ‖c‖, 0, le_max_left _ _, ?_⟩⟩
  intro x _
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using le_max_right 1 ‖c‖
  | succ n =>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero,
        pow_zero, mul_one]
      exact zero_le_one.trans (le_max_left _ _)

/-- A continuous linear map has polynomial jets wherever the weight bounds the input norm. -/
theorem of_clm (L : E →L[ℝ] F) (hB : ∀ x ∈ S, 1 ≤ B x) (hSize : ∀ x ∈ S, ‖x‖ ≤ B x) :
    polynomial_jets U S B (fun x => L x) := by
  refine ⟨L.contDiff.contDiffOn, ?_⟩
  have hL : fderiv ℝ (fun x => L x) = fun _ => L := funext fun _ => L.fderiv
  intro n
  cases n with
  | zero =>
      refine polynomial_bound.of_le hB ‖L‖ 1 fun x hx => ?_
      rw [norm_iteratedFDeriv_zero, pow_one]
      exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hSize x hx) (norm_nonneg _))
  | succ n =>
      refine polynomial_bound.of_le hB ‖L‖ 0 fun x _ => ?_
      rw [← norm_iteratedFDeriv_fderiv, hL, pow_zero, mul_one]
      cases n with
      | zero => rw [norm_iteratedFDeriv_zero]
      | succ n =>
          simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
          exact norm_nonneg _

/-- Applying a continuous linear map to the values preserves polynomial jets. -/
theorem clm_comp (L : F →L[ℝ] G) {f : E → F} (hf : polynomial_jets U S B f)
    (hU : IsOpen U) (hSU : S ⊆ U) (hB : ∀ x ∈ S, 1 ≤ B x) :
    polynomial_jets U S B (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.contDiffOn, fun n => ?_⟩
  obtain ⟨C, N, _, hC⟩ := hf.bound n
  refine polynomial_bound.of_le hB (‖L‖ * C) N fun x hx => ?_
  rw [mul_assoc]
  have hfAt := hf.contDiffOn.contDiffAt (hU.mem_nhds (hSU hx))
  exact (L.norm_iteratedFDeriv_comp_left hfAt (by simp : (n : ℕ∞ω) ≤ ∞)).trans
    (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _))

/-- Polynomial jets are closed under pointwise addition. -/
theorem add {f g : E → F} (hf : polynomial_jets U S B f) (hg : polynomial_jets U S B g)
    (hU : IsOpen U) (hSU : S ⊆ U) (hB : ∀ x ∈ S, 1 ≤ B x) :
    polynomial_jets U S B (fun x => f x + g x) := by
  refine ⟨hf.contDiffOn.add hg.contDiffOn, fun n => ?_⟩
  obtain ⟨C, N, hC, hfN⟩ := hf.bound n
  obtain ⟨D, M, hD, hgM⟩ := hg.bound n
  refine polynomial_bound.of_le hB (C + D) (max N M) fun x hx => ?_
  have hfAt := hf.contDiffOn.contDiffAt (hU.mem_nhds (hSU hx))
  have hgAt := hg.contDiffOn.contDiffAt (hU.mem_nhds (hSU hx))
  change ‖iteratedFDeriv ℝ n (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hfAt.of_le (by simp)) (hgAt.of_le (by simp)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hfN x hx).trans (polynomial_bound.enlarge (hB x hx) (zero_le_one.trans hC)
      le_rfl (le_max_left _ _)))
    ((hgM x hx).trans (polynomial_bound.enlarge (hB x hx) (zero_le_one.trans hD)
      le_rfl (le_max_right _ _))))

/-- Polynomial jets are closed under pointwise negation. -/
theorem neg {f : E → F} (hf : polynomial_jets U S B f) :
    polynomial_jets U S B (fun x => -f x) := by
  refine ⟨hf.contDiffOn.neg, fun n => ?_⟩
  change polynomial_bound S B (fun x => ‖iteratedFDeriv ℝ n (-f) x‖)
  simpa only [iteratedFDeriv_neg_apply, norm_neg] using hf.bound n

/-- Polynomial jets are closed under pointwise subtraction. -/
theorem sub {f g : E → F} (hf : polynomial_jets U S B f) (hg : polynomial_jets U S B g)
    (hU : IsOpen U) (hSU : S ⊆ U) (hB : ∀ x ∈ S, 1 ≤ B x) :
    polynomial_jets U S B (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hU hSU hB

/-- Polynomial jets of real-valued functions are closed under pointwise multiplication. -/
theorem mul {f g : E → ℝ} (hf : polynomial_jets U S B f) (hg : polynomial_jets U S B g)
    (hU : IsOpen U) (hSU : S ⊆ U) (hB : ∀ x ∈ S, 1 ≤ B x) :
    polynomial_jets U S B (fun x => f x * g x) := by
  refine ⟨hf.contDiffOn.mul hg.contDiffOn, fun n => ?_⟩
  obtain ⟨C, N, hC, hfN⟩ := polynomial_bound.uniform hB (n := n) (fun i _ => hf.bound i)
  obtain ⟨D, M, _, hgM⟩ := polynomial_bound.uniform hB (n := n) (fun i _ => hg.bound i)
  refine polynomial_bound.of_le hB
    ((∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (C * D)) (N + M) fun x hx => ?_
  have hxU := hSU hx
  have h := norm_iteratedFDerivWithin_mul_le hf.contDiffOn hg.contDiffOn hU.uniqueDiffOn hxU
    (by simp : (n : ℕ∞ω) ≤ ∞)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hxU] at h
  refine h.trans ?_
  rw [mul_assoc, pow_add, mul_mul_mul_comm C D]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hfN i hi' x hx) (hgM (n - i) (Nat.sub_le ..) x hx) (norm_nonneg _)
      (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans (hB x hx)) _)))
    (Nat.cast_nonneg _)

/-- Natural powers of a real-valued function preserve polynomial jets. -/
theorem pow {f : E → ℝ} (hf : polynomial_jets U S B f) (k : ℕ)
    (hU : IsOpen U) (hSU : S ⊆ U) (hB : ∀ x ∈ S, 1 ≤ B x) :
    polynomial_jets U S B (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (const 1 : polynomial_jets U S B (fun _ => (1 : ℝ)))
  | succ k ih => simpa only [pow_succ] using ih.mul hf hU hSU hB

/-- Composition preserves polynomial jets when the outer derivatives along the image obey
polynomial bounds in the same input weight. -/
theorem comp {f : E → F} {g : F → G} {V : Set F} (hf : polynomial_jets U S B f)
    (hg : ContDiffOn ℝ ∞ g V) (hUV : Set.MapsTo f U V)
    (hgB : ∀ i : ℕ, polynomial_bound S B (fun x => ‖iteratedFDeriv ℝ i g (f x)‖))
    (hU : IsOpen U) (hV : IsOpen V) (hSU : S ⊆ U) (hB : ∀ x ∈ S, 1 ≤ B x) :
    polynomial_jets U S B (g ∘ f) := by
  refine ⟨hg.comp hf.contDiffOn hUV, fun n => ?_⟩
  obtain ⟨C, N, _, hgN⟩ := polynomial_bound.uniform hB (n := n) (fun i _ => hgB i)
  obtain ⟨D, M, hD, hfM⟩ := polynomial_bound.uniform hB (n := n) (fun i _ => hf.bound i)
  refine polynomial_bound.of_le hB ((n.factorial : ℝ) * C * D ^ n) (N + M * n)
    fun x hx => ?_
  have hxU := hSU hx
  have hxV := hUV hxU
  have hbase : 1 ≤ D * (B x) ^ M :=
    one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (hB x hx))
  have h := norm_iteratedFDerivWithin_comp_le hg hf.contDiffOn
    (by simp : (n : ℕ∞ω) ≤ ∞) hV.uniqueDiffOn hU.uniqueDiffOn hUV hxU
    (C := C * (B x) ^ N) (D := D * (B x) ^ M)
    (fun i hi => by simpa only [iteratedFDerivWithin_of_isOpen _ hV hxV] using hgN i hi x hx)
    (fun i hi hin => by
      rw [iteratedFDerivWithin_of_isOpen _ hU hxU]
      exact (hfM i hin x hx).trans (by simpa only [pow_one] using pow_le_pow_right₀ hbase hi))
  rw [iteratedFDerivWithin_of_isOpen _ hU hxU] at h
  refine h.trans_eq ?_
  rw [mul_pow, pow_add, pow_mul]
  ring

private theorem norm_iteratedFDeriv_inv_real (n : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ n (Inv.inv : ℝ → ℝ) y‖ = (n.factorial : ℝ) * |y⁻¹| ^ (n + 1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv]
  have h : (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) := by omega
  rw [h, zpow_neg, zpow_natCast, ← inv_pow]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]

/-- A nowhere-zero real function has polynomial reciprocal jets if its reciprocal values
are polynomially bounded on the estimating set. -/
theorem inv {f : E → ℝ} (hf : polynomial_jets U S B f) (hne : ∀ x ∈ U, f x ≠ 0)
    (hinv : polynomial_bound S B (fun x => |(f x)⁻¹|))
    (hU : IsOpen U) (hSU : S ⊆ U) (hB : ∀ x ∈ S, 1 ≤ B x) :
    polynomial_jets U S B (fun x => (f x)⁻¹) := by
  refine hf.comp (g := Inv.inv) (V := ({0} : Set ℝ)ᶜ) (contDiffOn_inv ℝ)
    (fun x hx => hne x hx) ?_ hU isClosed_singleton.isOpen_compl hSU hB
  obtain ⟨C, N, _, hC⟩ := hinv
  intro i
  refine polynomial_bound.of_le hB ((i.factorial : ℝ) * C ^ (i + 1)) (N * (i + 1))
    fun x hx => ?_
  rw [norm_iteratedFDeriv_inv_real, pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hC x hx) _) (Nat.cast_nonneg _)

/-- Division preserves polynomial jets under the corresponding reciprocal-value bound. -/
theorem div {f g : E → ℝ} (hf : polynomial_jets U S B f) (hg : polynomial_jets U S B g)
    (hne : ∀ x ∈ U, g x ≠ 0) (hinv : polynomial_bound S B (fun x => |(g x)⁻¹|))
    (hU : IsOpen U) (hSU : S ⊆ U) (hB : ∀ x ∈ S, 1 ≤ B x) :
    polynomial_jets U S B (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne hinv hU hSU hB) hU hSU hB

end polynomial_jets

namespace AcousticJetParameters

-- Apply closure rules to the expression tree after unfolding the acoustic formulas.
local macro "jet_algebra" coord:ident : tactic =>
  `(tactic|
    repeat first
    | assumption
    | exact $coord _
    | apply polynomial_jets.const
    | apply polynomial_jets.add
    | apply polynomial_jets.sub
    | apply polynomial_jets.mul
    | apply polynomial_jets.pow
    | apply polynomial_jets.neg)

/-- The scaled and model right-hand sides have polynomial jets on any subset of their
common nondegenerate domain where the weight controls the parameter norm and the four
reciprocal denominators have polynomial bounds. -/
theorem polynomial_jets_rhs {S : Set AcousticJetParameters} {B : AcousticJetParameters → ℝ}
    (hSU : S ⊆ nondegenerateDomain) (hB : ∀ p ∈ S, 1 ≤ B p)
    (hSize : ∀ p ∈ S, ‖p‖ ≤ B p)
    (hR : polynomial_bound S B (fun p => |(p.1 0)⁻¹|))
    (hd : polynomial_bound S B
      (fun p => |(ScaledAcousticJet.chartDenom p.2.2.2.2 p.2.1 p.2.2.1)⁻¹|))
    (hw : polynomial_bound S B
      (fun p => |((ScaledAcousticJet.ofTuple p.1).slope p.2.2.2.2)⁻¹|))
    (hH : polynomial_bound S B
      (fun p => |((ScaledAcousticJet.ofTuple p.1).numerator p.2.2.2.2 p.2.1 p.2.2.1)⁻¹|)) :
    polynomial_jets nondegenerateDomain S B scaledRhs ∧
    polynomial_jets nondegenerateDomain S B modelRhs := by
  have hU := isOpen_nondegenerateDomain
  have hId : polynomial_jets nondegenerateDomain S B (fun p => p) :=
    polynomial_jets.of_clm (ContinuousLinearMap.id ℝ AcousticJetParameters) hB hSize
  have fst {A C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup C] [NormedSpace ℝ C] {f : AcousticJetParameters → A × C}
      (hf : polynomial_jets nondegenerateDomain S B f) :
      polynomial_jets nondegenerateDomain S B (fun p => (f p).1) :=
    hf.clm_comp (ContinuousLinearMap.fst ℝ A C) hU hSU hB
  have snd {A C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup C] [NormedSpace ℝ C] {f : AcousticJetParameters → A × C}
      (hf : polynomial_jets nondegenerateDomain S B f) :
      polynomial_jets nondegenerateDomain S B (fun p => (f p).2) :=
    hf.clm_comp (ContinuousLinearMap.snd ℝ A C) hU hSU hB
  have hLeft := fst hId
  have hcoord (i : Fin 14) : polynomial_jets nondegenerateDomain S B (fun p => p.1 i) :=
    hLeft.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 => ℝ) i) hU hSU hB
  have hL := fst (snd hId)
  have hκ := fst (snd (snd hId))
  have hδ := fst (snd (snd (snd hId)))
  have hα := snd (snd (snd (snd hId)))
  have hjR := (hcoord 0).inv (fun p hp => hp.1) hR hU hSU hB
  have hjd : polynomial_jets nondegenerateDomain S B
      (fun p => ScaledAcousticJet.chartDenom p.2.2.2.2 p.2.1 p.2.2.1) := by
    simp only [ScaledAcousticJet.chartDenom]
    jet_algebra hcoord
  have hjdInv := hjd.inv (fun p hp => hp.2.1) hd hU hSU hB
  have hjw : polynomial_jets nondegenerateDomain S B
      (fun p => (ScaledAcousticJet.ofTuple p.1).slope p.2.2.2.2) := by
    simp only [ScaledAcousticJet.slope, ScaledAcousticJet.ofTuple]
    jet_algebra hcoord
  have hjwInv := hjw.inv (fun p hp => hp.2.2.1) hw hU hSU hB
  have hjb : polynomial_jets nondegenerateDomain S B
      (fun p => ScaledAcousticJet.angularCoeff p.2.2.2.2 p.2.1 p.2.2.1) := by
    simp only [ScaledAcousticJet.angularCoeff, div_eq_mul_inv]
    jet_algebra hcoord
  have hjH : polynomial_jets nondegenerateDomain S B
      (fun p => (ScaledAcousticJet.ofTuple p.1).numerator p.2.2.2.2 p.2.1 p.2.2.1) := by
    simp only [ScaledAcousticJet.numerator, ScaledAcousticJet.gradSq, ScaledAcousticJet.ofTuple]
    jet_algebra hcoord
  have hjHInv := hjH.inv (fun p hp => hp.2.2.2) hH hU hSU hB
  constructor
  · unfold scaledRhs
    simp only [ScaledAcousticJet.scaledRhs, ScaledAcousticJet.numeratorκ,
      ScaledAcousticJet.numeratorA, ScaledAcousticJet.gradGNumerator, ScaledAcousticJet.angularCoeffκ,
      ScaledAcousticJet.gradSq, ScaledAcousticJet.gradGκ, ScaledAcousticJet.gradGa,
      ScaledAcousticJet.hessGG, ScaledAcousticJet.lapG, ScaledAcousticJet.ofTuple,
      div_eq_mul_inv, mul_inv, ← inv_pow]
    jet_algebra hcoord
  · unfold modelRhs
    simp only [ScaledAcousticJet.modelRhs, ScaledAcousticJet.lapG,
      ScaledAcousticJet.ofTuple, div_eq_mul_inv]
    jet_algebra hcoord

end AcousticJetParameters

end NLW
