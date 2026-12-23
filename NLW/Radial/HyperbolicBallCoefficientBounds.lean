module

public import NLW.Radial.InteriorEstimate
public import NLW.Radial.JoinedRegularizationCompact
public import NLW.Radial.PhysicalBallEllipticJets
public import Mathlib.Analysis.Calculus.DSlope

import all NLW.Radial.JoinedRegularizationCompact
import all NLW.Radial.UniformSlope
import NLW.Radial.ScaleLimit
import NLW.Oscillator.LowTransferSmooth
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed-order estimates for the acoustic ball coefficients

The reciprocal estimates use normalization at the point of differentiation.
-/

public section

open Filter InnerProductSpace Metric Set
open scoped ContDiff Pointwise RealInnerProductSpace Topology

namespace NLW

/-- Inversion at a function value of one preserves the order-dependent power in
a derivative bound. The constant is independent of the particular function. -/
theorem exists_abs_iteratedDeriv_inv_le_of_eq_one (n : ℕ) :
    ∃ C ≥ 0, ∀ {f : ℝ → ℝ} {r D : ℝ}, ContDiff ℝ ∞ f → f r = 1 →
      (∀ j, 1 ≤ j → j ≤ n → |iteratedDeriv j f r| ≤ D ^ j) →
      |iteratedDeriv n (fun s => (f s)⁻¹) r| ≤ C * D ^ n := by
  let t := Ioi (0 : ℝ)
  let g : ℝ → ℝ := Inv.inv
  let M := ∑ j ∈ Finset.range (n + 1), ‖iteratedFDerivWithin ℝ j g t 1‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ht : IsOpen t := isOpen_Ioi
  have hg : ContDiffOn ℝ ∞ g t := contDiffOn_id.inv fun _ hx => ne_of_gt hx
  refine ⟨n.factorial * M, mul_nonneg (Nat.cast_nonneg _) hM, ?_⟩
  intro f r D hf hr hD
  let s := f ⁻¹' t
  have hs : IsOpen s := ht.preimage hf.continuous
  have hrs : r ∈ s := by
    change 0 < f r
    rw [hr]
    exact zero_lt_one
  have hcomp : ContDiffOn ℝ ∞ (g ∘ f) s :=
    hg.comp hf.contDiffOn fun _ hx => hx
  have h := norm_iteratedFDerivWithin_comp_le (f := f) (g := g)
    hg hf.contDiffOn (by simp : (n : ℕ∞ω) ≤ ∞) ht.uniqueDiffOn hs.uniqueDiffOn
    (fun _ hx => hx) hrs (C := M) (D := D)
    (fun j hj => by
      rw [hr]
      exact Finset.single_le_sum (fun i _ => norm_nonneg (iteratedFDerivWithin ℝ i g t 1))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    (fun j hj hjn => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn (hf.contDiffAt.of_le (by simp)) hrs,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact hD j hj hjn)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
    ((hcomp.contDiffAt (hs.mem_nhds hrs)).of_le (by simp)) hrs,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  exact h

/-- If the positive derivatives of a denominator carry its pointwise size,
multiplying its reciprocal by a smaller constant cancels that size at every order. -/
theorem exists_abs_iteratedDeriv_const_div_le_of_relative_bounds (n : ℕ) :
    ∃ C ≥ 0, ∀ {a r D : ℝ} {f : ℝ → ℝ}, ContDiff ℝ ∞ f → 0 < f r →
      0 ≤ a → a ≤ f r → 0 ≤ D →
      (∀ j, 1 ≤ j → j ≤ n → |iteratedDeriv j f r| ≤ (f r) * D ^ j) →
      |iteratedDeriv n (fun s => a / f s) r| ≤ C * D ^ n := by
  obtain ⟨C, hC, h⟩ := exists_abs_iteratedDeriv_inv_le_of_eq_one n
  refine ⟨C, hC, ?_⟩
  intro a r D f hf hr ha haf hD hrel
  have hu : ContDiff ℝ ∞ (fun s => f s / f r) := hf.div_const _
  have hb := h hu (div_self hr.ne') (D := D) (r := r) (fun j hj hjn => by
    rw [iteratedDeriv_div_const, abs_div, abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hrel j hj hjn))
  have heq : (fun s => a / f s) = fun s => (a / f r) * (f s / f r)⁻¹ := by
    funext s
    rw [inv_div, div_mul_div_comm, mul_comm (f r)]
    rw [mul_div_mul_right _ _ hr.ne']
  rw [heq, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (div_nonneg ha hr.le)]
  exact (mul_le_mul_of_nonneg_left hb (div_nonneg ha hr.le)).trans
    (mul_le_of_le_one_left (mul_nonneg hC (pow_nonneg hD _)) ((div_le_one hr).mpr haf))

/-- Deficit cancellation for the radial acoustic denominator. The two
linear factors can each be normalized at the point where the jet is taken. -/
theorem exists_abs_iteratedDeriv_acoustic_ratio_le (n : ℕ) :
    ∃ C ≥ 0, ∀ {α r D : ℝ} {v : ℝ → ℝ}, ContDiff ℝ ∞ v →
      0 < α → 0 ≤ v r → v r ≤ 1 - α → 0 ≤ D →
      (∀ j, 1 ≤ j → j ≤ n → |iteratedDeriv j v r| ≤ (1 - v r) * D ^ j) →
      |iteratedDeriv n (fun s => α / (1 - v s ^ 2)) r| ≤ C * D ^ n := by
  obtain ⟨C, hC, h⟩ := exists_abs_iteratedDeriv_const_div_le_of_relative_bounds n
  refine ⟨C + C, add_nonneg hC hC, ?_⟩
  intro α r D v hv hα hv₀ hv₁ hD hrel
  have hm : 0 < 1 - v r := by linarith only [hα, hv₁]
  have hp : 0 < 1 + v r := by linarith only [hv₀]
  have hfm : ContDiff ℝ ∞ (fun s => 1 - v s) := contDiff_const.sub hv
  have hfp : ContDiff ℝ ∞ (fun s => 1 + v s) := contDiff_const.add hv
  have hminus := h (a := α / 2) hfm hm (by positivity) (by linarith only [hα, hv₁]) hD
    (fun j hj hjn => by
      rw [iteratedDeriv_const_sub (zero_lt_one.trans_le hj), iteratedDeriv_neg, abs_neg]
      exact hrel j hj hjn)
  have hplus := h (a := α / 2) hfp hp (by positivity)
    (by linarith only [hv₀, hv₁]) hD (fun j hj hjn => by
      rw [iteratedDeriv_const_add (zero_lt_one.trans_le hj)]
      exact (hrel j hj hjn).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hv₀]) (pow_nonneg hD _)))
  have hev : (fun s => α / (1 - v s ^ 2)) =ᶠ[𝓝 r]
      fun s => (α / 2) / (1 - v s) + (α / 2) / (1 + v s) := by
    filter_upwards [hfm.continuous.continuousAt.eventually_ne hm.ne',
      hfp.continuous.continuousAt.eventually_ne hp.ne'] with s hs ht
    change 1 - v s ≠ 0 at hs
    change 1 + v s ≠ 0 at ht
    rw [show 1 - v s ^ 2 = (1 - v s) * (1 + v s) by ring]
    field_simp
    ring
  have hdm : ContDiffAt ℝ n (fun s => (α / 2) / (1 - v s)) r :=
    contDiffAt_const.div (hfm.contDiffAt.of_le (by simp)) hm.ne'
  have hdp : ContDiffAt ℝ n (fun s => (α / 2) / (1 + v s)) r :=
    contDiffAt_const.div (hfp.contDiffAt.of_le (by simp)) hp.ne'
  rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_add hdm hdp]
  exact (abs_add_le _ _).trans ((add_le_add hminus hplus).trans_eq (add_mul _ _ _).symm)

/-- On the large-radius interval of the interior estimate, every fixed-order
jet of the acoustic ratio has a polynomial bound in the small parameter. -/
theorem eventually_abs_iteratedDeriv_acoustic_ratio_le (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, v 0 = 0 → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ r ∈ Icc 1 (radialXi α L K + 1),
            |iteratedDeriv n (fun s => α / (1 - v s ^ 2)) r| ≤ C / ε ^ (4 * n) := by
  choose C hC hbound using fun j : Fin n =>
    eventually_radial_interior_iteratedDeriv_le (j.val + 1) (Nat.succ_pos _) hℓ
  obtain ⟨B, hB, hratio⟩ := exists_abs_iteratedDeriv_acoustic_ratio_le n
  let M := 1 + ∑ j : Fin n, C j
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hC j)
  have hCM (i : Fin n) : C i ≤ M :=
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨B * M ^ n, mul_nonneg hB (pow_nonneg (zero_le_one.trans hM) _), ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    eventually_all.mpr hbound] with ε hε he
  intro L K α hα hα₁ hround hlog v hv₀ hv hode hcomp r hr
  have hε' : 0 < ε := hε
  have hp := hode r (zero_lt_one.trans_le hr.1)
  calc
    _ ≤ B * (M / ε ^ 4) ^ n := by
      apply hratio hv hα hp.2.1.le hp.2.2.1.le (by positivity)
      intro j hj hjn
      let i : Fin n := ⟨j - 1, by omega⟩
      have hi : i.val + 1 = j := by dsimp only [i]; omega
      have hb := he i α hα hα₁ hround hlog v hv₀ hv hode hcomp r hr
      rw [hi] at hb
      refine hb.trans ?_
      rw [div_pow, ← pow_mul, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hd : 0 ≤ 1 - v r := by linarith only [hp.2.2.1, hα]
      simpa only [mul_comm (M ^ j) (1 - v r)] using
        mul_le_mul_of_nonneg_right
          ((hCM i).trans (le_self_pow₀ hM (Nat.ne_of_gt (zero_lt_one.trans_le hj)))) hd
    _ = _ := by rw [div_pow, ← pow_mul, mul_div_assoc]

/-- Every positive-order radial principal-coefficient jet is twice the
corresponding acoustic ratio jet in absolute value. -/
theorem abs_iteratedDeriv_radialA_eq_acoustic_ratio
    {n : ℕ} (hn : 0 < n) {α r : ℝ} {v : ℝ → ℝ} (hv : ContinuousAt v r)
    (hden : 1 - v r ^ 2 ≠ 0) :
    |iteratedDeriv n (fun s => radialA α (v s)) r| =
      2 * |iteratedDeriv n (fun s => α / (1 - v s ^ 2)) r| := by
  have h := (continuousAt_const.sub (hv.pow 2)).eventually_ne hden
  have he : (fun s => radialA α (v s)) =ᶠ[𝓝 r]
      fun s => (1 + 2 * α) + (-2) * (α / (1 - v s ^ 2)) := by
    filter_upwards [h] with s hs
    change 1 - v s ^ 2 ≠ 0 at hs
    unfold radialA
    field_simp
    ring
  rw [he.iteratedDeriv_eq, iteratedDeriv_const_add hn, iteratedDeriv_const_mul_field,
    abs_mul, abs_neg, abs_of_nonneg zero_le_two]

/-- Every fixed positive-order principal-coefficient jet is polynomially
bounded on the large-radius interior interval. -/
theorem eventually_abs_iteratedDeriv_radialA_le (n : ℕ) (hn : 0 < n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, v 0 = 0 → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ r ∈ Icc 1 (radialXi α L K + 1),
            |iteratedDeriv n (fun s => radialA α (v s)) r| ≤ C / ε ^ (4 * n) := by
  obtain ⟨C, hC, hb⟩ := eventually_abs_iteratedDeriv_acoustic_ratio_le n hℓ
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hb] with ε he
  intro L K α hα hα₁ hround hlog v hv₀ hv hode hcomp r hr
  obtain ⟨_, hv₁, hv₂, _, _⟩ := hode r (zero_lt_one.trans_le hr.1)
  have hden : 0 < 1 - v r ^ 2 := by
    rw [show 1 - v r ^ 2 = (1 - v r) * (1 + v r) by ring]
    exact mul_pos (by linarith only [hv₂, hα]) (by linarith only [hv₁])
  rw [abs_iteratedDeriv_radialA_eq_acoustic_ratio hn hv.continuous.continuousAt hden.ne', mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (he α hα hα₁ hround hlog v hv₀ hv hode hcomp r hr) zero_le_two

/-- On a fixed positive annulus, the radial equation gives uniform relative
deficit jets down to arbitrarily small positive parameter. -/
theorem exists_bound_radial_annulus_deficit_iteratedDeriv (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C ≥ 0, ∀ {α : ℝ} {v : ℝ → ℝ}, 0 < α → α < 1 →
      (∀ t > 0, DifferentiableAt ℝ v t ∧ 0 ≤ v t ∧ v t ≤ 1 - α ∧
        radialA α (v t) * deriv v t =
          2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
      (∀ t > 0, v t ≤ radialReference t) →
      ∀ r ∈ Icc a b, |iteratedDeriv n (fun s => 1 - v s) r| ≤ C * (1 - v r) := by
  have href : ContinuousOn radialReference (Icc a b) := by
    have hsin : ∀ t ∈ Icc a b, Real.sinh t ≠ 0 :=
      fun _ ht => (Real.sinh_pos_iff.mpr (ha.trans_le ht.1)).ne'
    exact (Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn hsin).sub
      (continuousOn_id.div (Real.continuous_sinh.continuousOn.pow 2)
        fun t ht => pow_ne_zero _ (hsin t ht))
  obtain ⟨q, hq, hqmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) href
  let U₀ := radialReference q
  have hU₀ : U₀ < 1 := radialReference_lt_one (ha.trans_le hq.1)
  let N : ℝ × ℝ × ℝ → ℝ := fun p => 1 - (1 + 2 * p.1) * p.2.2 ^ 2
  have hN : ContDiff ℝ ∞ N := by dsimp [N]; fun_prop
  let U : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.1} ∩ {p | p.2.2 < 1} ∩ {p | 0 < N p}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)).inter
      (isOpen_lt continuous_const hN.continuous)
  let K : Set (ℝ × ℝ × ℝ) := (Icc 0 1 ×ˢ (Icc a b ×ˢ Icc 0 U₀)) ∩
    {p | p.1 + p.2.2 ≤ 1}
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le (continuous_fst.add (continuous_snd.comp continuous_snd)) continuous_const)
  have hKU : K ⊆ U := by
    rintro ⟨c, x, w⟩ ⟨⟨hc, hx, hw⟩, hcw⟩
    change c + w ≤ 1 at hcw
    have hw₁ := hw.2.trans_lt hU₀
    have hpos : 0 < (1 - w) ^ 2 * (1 + 2 * w) :=
      mul_pos (pow_pos (sub_pos.mpr hw₁) _) (by linarith only [hw.1])
    have hle : (1 + 2 * c) * w ^ 2 ≤ (1 + 2 * (1 - w)) * w ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hcw]) (sq_nonneg _)
    refine ⟨⟨ha.trans_le hx.1, hw₁⟩, ?_⟩
    change 0 < 1 - (1 + 2 * c) * w ^ 2
    linarith only [hle, hpos, show (1 - w) ^ 2 * (1 + 2 * w) =
      1 - (1 + 2 * (1 - w)) * w ^ 2 by ring]
  let H : ℝ × ℝ × ℝ → ℝ := fun p =>
    (2 * (1 - p.1) - 2 * p.2.2 * (Real.cosh p.2.1 / Real.sinh p.2.1)) *
      (1 - p.2.2 ^ 2) / N p
  have hsinh : ∀ p ∈ U, Real.sinh p.2.1 ≠ 0 :=
    fun _ hp => (Real.sinh_pos_iff.mpr hp.1.1).ne'
  have hcoth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      Real.cosh p.2.1 / Real.sinh p.2.1) U :=
    (Real.contDiff_cosh.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.div
      (Real.contDiff_sinh.comp (contDiff_fst.comp contDiff_snd)).contDiffOn hsinh
  have hH : ContDiffOn ℝ ∞ H U := by
    apply ContDiffOn.div _ (hN.contDiffOn (s := U)) (fun _ hp => ne_of_gt hp.2)
    apply ContDiffOn.mul
    · exact (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 2 * (1 - p.1))).contDiffOn.sub
        ((by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 2 * p.2.2)).contDiffOn.mul hcoth)
    · exact (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 1 - p.2.2 ^ 2)).contDiffOn
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (0, 1, H p)
  let G : ℝ × ℝ × ℝ → ℝ := fun p => -H p / (1 - p.2.2)
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_const.prodMk (contDiffOn_const.prodMk hH)
  have hG : ContDiffOn ℝ ∞ G U :=
    hH.neg.div (by fun_prop) (fun _ hp => (sub_pos.mpr hp.1.2).ne')
  obtain ⟨C, hC, hbound⟩ := exists_bound_weighted_iteratedDeriv_mul hU hK hKU hF hG n
  refine ⟨C, hC, ?_⟩
  intro α v hα hα₁ hode hcomp r hr
  let Y : ℝ → ℝ × ℝ × ℝ := fun s => (α, s, v s)
  let d : ℝ → ℝ := fun s => 1 - v s
  have hr₀ := ha.trans_le hr.1
  obtain ⟨_, hv₀, hv₁, _⟩ := hode r hr₀
  have hmem : Y r ∈ K :=
    ⟨⟨⟨hα.le, hα₁.le⟩, hr, hv₀, (hcomp r hr₀).trans (hqmax hr)⟩,
      show α + v r ≤ 1 by linarith only [hv₁]⟩
  have hbnd := hbound 1 r Y d hmem (by
    filter_upwards [isOpen_Ioi.mem_nhds hr₀] with s hs
    obtain ⟨hvd, hvs₀, hvs₁, heq⟩ := hode s hs
    have hdpos : 0 < d s := by dsimp only [d]; linarith only [hvs₁, hα]
    have hden : 0 < 1 - v s ^ 2 := by
      rw [show 1 - v s ^ 2 = d s * (1 + v s) by dsimp [d]; ring]
      exact mul_pos hdpos (by linarith only [hvs₀])
    have hnum : N (Y s) ≠ 0 := by
      have hpos : 0 < N (Y s) / (1 - v s ^ 2) :=
        (radial_coefficient_bounds hα hα₁ hvs₀ hvs₁).1
      exact ((div_pos_iff_of_pos_right hden).mp hpos).ne'
    have hhs : H (Y s) = deriv v s := by
      change _ * (1 - v s ^ 2) / N (Y s) = _
      rw [← heq, radialA]
      change (N (Y s) / (1 - v s ^ 2) * deriv v s) * (1 - v s ^ 2) / N (Y s) = _
      field_simp
    have hY : HasDerivAt Y (0, 1, deriv v s) s :=
      (hasDerivAt_const s α).prodMk ((hasDerivAt_id s).prodMk hvd.hasDerivAt)
    have hd := hvd.hasDerivAt.const_sub 1
    refine ⟨hY.differentiableAt, ?_, hd.differentiableAt, ?_⟩
    · rw [one_smul, hY.deriv]
      change (0, 1, deriv v s) = (0, 1, H (Y s))
      rw [hhs]
    · rw [one_mul, hd.deriv]
      change -deriv v s = d s * (-H (Y s) / d s)
      rw [hhs, mul_div_cancel₀ _ hdpos.ne'])
  simpa only [one_pow, one_mul, d,
    abs_of_nonneg (show 0 ≤ 1 - v r by linarith only [hv₁, hα])] using hbnd

/-- The regular axis family bounds the acoustic ratio jets on a fixed
neighborhood of the pole, uniformly in the small positive parameter. -/
theorem exists_uniform_abs_iteratedDeriv_acoustic_ratio_near_axis :
    ∃ ρ > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ {α : ℝ} {v : ℝ → ℝ}, 0 < α → α < 1 → α ≤ ρ →
      ContDiff ℝ ∞ v → Function.Odd v →
      (∀ t > 0, 0 ≤ v t ∧ v t ≤ 1 - α ∧ 0 ≤ deriv v t ∧
        radialA α (v t) * deriv v t =
          2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
      ∀ r ∈ Icc 0 ρ, |iteratedDeriv n (fun s => α / (1 - v s ^ 2)) r| ≤ C := by
  obtain ⟨d, hd, huniform⟩ := exists_uniform_iteratedDeriv_regular_radial_slope
  let ρ := min d (1 / 4)
  have hρd : ρ ≤ d := min_le_left _ _
  have hρq : ρ ≤ 1 / 4 := min_le_right _ _
  refine ⟨ρ, lt_min hd (by norm_num), fun n => ?_⟩
  choose C hC hB using fun j : Fin n => huniform (j.val + 1)
  obtain ⟨B, hB₀, hratio⟩ := exists_abs_iteratedDeriv_acoustic_ratio_le n
  let M := 1 + ∑ j : Fin n, C j
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hC j)
  refine ⟨B * (2 * M) ^ n, by positivity, ?_⟩
  intro α v hα hα₁ hαρ hv ho hode r hr
  have hderiv : ∀ t > 0, deriv v t ≤ 2 := by
    intro t ht
    obtain ⟨h₀, h₁, h₂, heq⟩ := hode t ht
    have hc : 1 ≤ Real.cosh t / Real.sinh t := by
      rw [← Real.coth_eq_cosh_div_sinh]
      exact (Real.coth_gt_one ht).le
    have h := (radial_derivative_bounds hα hα₁ h₀ h₁ hc h₂ heq).2.2
    linarith only [h, h₀]
  have hslope : 0 ≤ v r ∧ v r ≤ 1 - α := by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, ho.map_zero]
      exact ⟨le_rfl, sub_nonneg.mpr hα₁.le⟩
    · exact ⟨(hode r h).1, (hode r h).2.1⟩
  have hvsmall : v r ≤ 1 / 2 := by
    have h := radial_slope_le_two_mul hv ho.map_zero hderiv hr.1
    linarith only [h, hr.2, hρq]
  apply hratio hv hα hslope.1 hslope.2 (by positivity)
  intro j hj hjn
  let i : Fin n := ⟨j - 1, by omega⟩
  have hi : i.val + 1 = j := by dsimp only [i]; omega
  have ht := hB i hα hα₁ (hαρ.trans hρd) hv ho ho.map_zero
    (fun t ht => (hode t ht).1) hderiv (fun t ht => (hode t ht).2.2.2)
    (x := r) (by rw [abs_of_nonneg hr.1]; exact hr.2.trans hρd)
  rw [hi] at ht
  have hCM : C i ≤ M :=
    (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hpow : 2 * M ≤ (2 * M) ^ j :=
    le_self_pow₀ (by linarith only [hM]) (Nat.ne_of_gt (zero_lt_one.trans_le hj))
  calc
    _ ≤ C i := ht
    _ ≤ M := hCM
    _ = (1 / 2) * (2 * M) := by ring
    _ ≤ (1 - v r) * (2 * M) ^ j :=
      mul_le_mul (by linarith only [hvsmall]) hpow
        (mul_nonneg zero_le_two (zero_le_one.trans hM)) (by linarith only [hvsmall])

/-- The annulus and regular-axis estimates fill the interval below one in the
polynomial bound for the acoustic ratio, with constants independent of the
rounded parameter and of the radial solution. -/
theorem eventually_abs_iteratedDeriv_acoustic_ratio_le_on_ball (n : ℕ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, Function.Odd v → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ r ∈ Icc 0 (radialXi α L K + 1),
            |iteratedDeriv n (fun s => α / (1 - v s ^ 2)) r| ≤ C / ε ^ (4 * n) := by
  obtain ⟨ρ, hρ, hnear⟩ := exists_uniform_abs_iteratedDeriv_acoustic_ratio_near_axis
  obtain ⟨C₀, hC₀, hb₀⟩ := hnear n
  obtain ⟨C₁, hC₁, hb₁⟩ := eventually_abs_iteratedDeriv_acoustic_ratio_le n hℓ
  let a := min ρ 1
  have ha : 0 < a := lt_min hρ zero_lt_one
  have ha₁ : a ≤ 1 := min_le_right _ _
  have haρ : a ≤ ρ := min_le_left _ _
  choose D hD hbD using fun i : Fin n =>
    exists_bound_radial_annulus_deficit_iteratedDeriv (i.val + 1) ha ha₁
  obtain ⟨B, hB, hb⟩ := exists_abs_iteratedDeriv_acoustic_ratio_le n
  let M := 1 + ∑ i : Fin n, D i
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hD i)
  let C := max C₀ (max C₁ (B * M ^ n))
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hεa : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < a :=
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  filter_upwards [hεpos, hεa, hb₁, eventually_rounded_radial_scale_le_pow hℓ 1] with ε hε hεa' hb₁' hαε
  intro L K α hα hα₁ hround hlog v ho hv hode hcomp r hr
  have hαa : α ≤ a := by
    have he := hαε α hα hround
    rw [pow_one] at he
    exact he.trans hεa'.le
  have hpow : 0 < ε ^ (4 * n) := pow_pos hε _
  have hC' : C ≤ C / ε ^ (4 * n) := by
    apply (le_div_iff₀ hpow).mpr
    exact mul_le_of_le_one_right hC (pow_le_one₀ hε.le (hεa'.le.trans ha₁))
  have hαlt : α < 1 := by linarith only [hα₁]
  by_cases h₀ : r ≤ a
  · refine (hb₀ hα hαlt (hαa.trans haρ) hv ho ?_ r
      ⟨hr.1, h₀.trans haρ⟩).trans ((le_max_left _ _).trans hC')
    intro t ht
    obtain ⟨_, h₁, h₂, h₃, he⟩ := hode t ht
    exact ⟨h₁.le, h₂.le, h₃.le, he⟩
  by_cases h₁ : 1 ≤ r
  · refine (hb₁' α hα hα₁ hround hlog v ho.map_zero hv hode hcomp r ⟨h₁, hr.2⟩).trans ?_
    exact div_le_div_of_nonneg_right ((le_max_left C₁ (B * M ^ n)).trans (le_max_right C₀ _)) hpow.le
  have hr₀ : 0 < r := ha.trans (lt_of_not_ge h₀)
  obtain ⟨_, hv₀, hv₁, _, _⟩ := hode r hr₀
  have hrel : ∀ j, 1 ≤ j → j ≤ n → |iteratedDeriv j v r| ≤ (1 - v r) * M ^ j := by
    intro j hj hjn
    let i : Fin n := ⟨j - 1, by omega⟩
    have hi : i.val + 1 = j := by dsimp only [i]; omega
    have he := hbD i hα hαlt (v := v) (fun t ht => by
      obtain ⟨htd, ht₀, ht₁, _, htode⟩ := hode t ht
      exact ⟨htd, ht₀.le, ht₁.le, htode⟩) (fun t ht => (hcomp t ht).2)
      r ⟨le_of_not_ge h₀, le_of_not_ge h₁⟩
    rw [hi, iteratedDeriv_const_sub (zero_lt_one.trans_le hj), iteratedDeriv_neg, abs_neg] at he
    have hDM : D i ≤ M :=
      (Finset.single_le_sum (fun k _ => hD k) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    have hdpos : 0 ≤ 1 - v r := by linarith only [hv₁, hα]
    exact he.trans (by
      rw [mul_comm (D i)]
      exact mul_le_mul_of_nonneg_left
        (hDM.trans (le_self_pow₀ hM (Nat.ne_of_gt (zero_lt_one.trans_le hj)))) hdpos)
  exact (hb hv hα hv₀.le hv₁.le (zero_le_one.trans hM) hrel).trans
    (((le_max_right C₁ (B * M ^ n)).trans (le_max_right C₀ _)).trans hC')

/-- The smooth extension of the slope divided by radius is even and has
uniform fixed-order jets in the regular-axis family. The jet at zero uses the
derivative value of the divided difference. -/
theorem exists_uniform_abs_iteratedDeriv_radial_slope_dslope_near_axis :
    ∃ ρ > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ {α : ℝ} {v : ℝ → ℝ},
      0 < α → α < 1 → α ≤ ρ → ContDiff ℝ ∞ v → Function.Odd v →
      (∀ t > 0, 0 ≤ v t ∧ v t ≤ 1 - α ∧ 0 ≤ deriv v t ∧
        radialA α (v t) * deriv v t =
          2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
      Function.Even (dslope v 0) ∧ ContDiff ℝ ∞ (dslope v 0) ∧
        ∀ r : ℝ, |r| ≤ ρ → |iteratedDeriv n (dslope v 0) r| ≤ C := by
  obtain ⟨ρ, hρ, hbound⟩ := exists_uniform_iteratedDeriv_regular_radial_slope
  refine ⟨ρ, hρ, fun n => ?_⟩
  obtain ⟨C, hC, hb⟩ := hbound (n + 1)
  refine ⟨C, hC, ?_⟩
  intro α v hα hαlt hαρ hv ho hode
  have hderiv (t : ℝ) (ht : 0 < t) : deriv v t ≤ 2 := by
    obtain ⟨ht₀, ht₁, ht₂, htode⟩ := hode t ht
    have hc : 1 ≤ Real.cosh t / Real.sinh t := by
      rw [← Real.coth_eq_cosh_div_sinh]
      exact (Real.coth_gt_one ht).le
    have hh := (radial_derivative_bounds hα hαlt ht₀ ht₁ hc ht₂ htode).2.2
    linarith only [hh, ht₀]
  have heven : Function.Even (dslope v 0) := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [neg_zero]
    · rw [dslope_of_ne _ (neg_ne_zero.mpr ht), dslope_of_ne _ ht, slope_def_field,
        slope_def_field, sub_zero, sub_zero, ho.map_zero, sub_zero, sub_zero, ho t, neg_div_neg_eq]
  refine ⟨heven, contDiff_dslope_zero hv, fun r hr => ?_⟩
  rw [iteratedDeriv_dslope_zero_eq_intervalIntegral hv n]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := C)
    (f := fun t => t ^ n * iteratedDeriv (n + 1) v (t * r)) (by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1.le]; exact ht.2
      have htr : |t * r| ≤ ρ := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg r) ht').trans hr
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht')).trans ?_
      exact hb hα hαlt hαρ hv ho ho.map_zero (fun s hs => (hode s hs).1) hderiv
        (fun s hs => (hode s hs).2.2.2) (t * r) htr)
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

/-- Every radial slope jet has a polynomial bound on the full interior ball.
The order-zero estimate follows from the subcritical slope range. -/
theorem eventually_abs_iteratedDeriv_radial_slope_le_on_ball (n : ℕ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, Function.Odd v → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ r ∈ Icc 0 (radialXi α L K + 1),
            |iteratedDeriv n v r| ≤ C / ε ^ (4 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_le_one, Eventually.of_forall fun ε => ?_⟩
    intro L K α hα _ _ _ v ho _ hode _ r hr
    rw [Nat.mul_zero, pow_zero, div_one, iteratedDeriv_zero]
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, ho.map_zero, abs_zero]
      exact zero_le_one
    · obtain ⟨_, hv₀, hv₁, _, _⟩ := hode r h
      rw [abs_of_pos hv₀]
      linarith only [hα, hv₁]
  obtain ⟨ρ, hρ, hnear⟩ := exists_uniform_iteratedDeriv_regular_radial_slope
  obtain ⟨C₀, hC₀, hb₀⟩ := hnear n
  obtain ⟨C₁, hC₁, hb₁⟩ := eventually_radial_interior_iteratedDeriv_le n hn hℓ
  let a := min ρ 1
  have ha : 0 < a := lt_min hρ zero_lt_one
  have ha₁ : a ≤ 1 := min_le_right _ _
  have haρ : a ≤ ρ := min_le_left _ _
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_bound_radial_annulus_deficit_iteratedDeriv n ha ha₁
  let C := max C₀ (max C₁ C₂)
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hεa : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < a :=
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  filter_upwards [hεpos, hεa, hb₁, eventually_rounded_radial_scale_le_pow hℓ 1] with ε hε hεa' he hαε
  intro L K α hα hα₁ hround hlog v ho hv hode hcomp r hr
  have hαa : α ≤ a := by
    have he' := hαε α hα hround
    rw [pow_one] at he'
    exact he'.trans hεa'.le
  have hαlt : α < 1 := by linarith only [hα₁]
  have hpow : 0 < ε ^ (4 * n) := pow_pos hε _
  have hC' : C ≤ C / ε ^ (4 * n) :=
    (le_div_iff₀ hpow).mpr
      (mul_le_of_le_one_right hC (pow_le_one₀ hε.le (hεa'.le.trans ha₁)))
  by_cases h₀ : r ≤ a
  · have hderiv (t : ℝ) (ht : 0 < t) : deriv v t ≤ 2 := by
      obtain ⟨_, ht₀, ht₁, ht₂, htode⟩ := hode t ht
      have hc : 1 ≤ Real.cosh t / Real.sinh t := by
        rw [← Real.coth_eq_cosh_div_sinh]
        exact (Real.coth_gt_one ht).le
      have hh := (radial_derivative_bounds hα hαlt ht₀.le ht₁.le hc ht₂.le htode).2.2
      linarith only [hh, ht₀]
    have hbnd := hb₀ hα hαlt (hαa.trans haρ) hv ho ho.map_zero
      (fun t ht => (hode t ht).2.1.le) hderiv (fun t ht => (hode t ht).2.2.2.2)
      (x := r) (by rw [abs_of_nonneg hr.1]; exact h₀.trans haρ)
    exact hbnd.trans ((le_max_left _ _).trans hC')
  have hr₀ : 0 < r := ha.trans (lt_of_not_ge h₀)
  obtain ⟨_, hv₀, hv₁, _, _⟩ := hode r hr₀
  by_cases h₁ : 1 ≤ r
  · have hbnd := he α hα hα₁ hround hlog v ho.map_zero hv hode hcomp r ⟨h₁, hr.2⟩
    exact hbnd.trans (div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right hC₁ (show 1 - v r ≤ 1 by linarith only [hv₀])).trans
        ((le_max_left C₁ C₂).trans (le_max_right C₀ _))) hpow.le)
  · have hbnd := hb₂ hα hαlt (v := v) (fun t ht => by
      obtain ⟨hvd, ht₀, ht₁, _, htode⟩ := hode t ht
      exact ⟨hvd, ht₀.le, ht₁.le, htode⟩) (fun t ht => (hcomp t ht).2)
      r ⟨le_of_not_ge h₀, le_of_not_ge h₁⟩
    rw [iteratedDeriv_const_sub hn, iteratedDeriv_neg, abs_neg] at hbnd
    exact hbnd.trans ((mul_le_of_le_one_right hC₂ (by linarith only [hv₀])).trans
      (((le_max_right C₁ C₂).trans (le_max_right C₀ _)).trans hC'))

/-- Uniform slope jets bound the jets of the pure-time factor `1 - v²`. -/
theorem exists_abs_iteratedDeriv_one_sub_sq_le (n : ℕ) :
    ∃ C ≥ 0, ∀ {v : ℝ → ℝ} {r B : ℝ}, ContDiff ℝ ∞ v → |v r| ≤ 1 → 1 ≤ B →
      (∀ j ≤ n, |iteratedDeriv j v r| ≤ B) →
      ∀ j ≤ n, |iteratedDeriv j (fun t => 1 - v t ^ 2) r| ≤ C * B ^ 2 := by
  let S := fun j : ℕ => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)
  let C := 1 + ∑ j ∈ Finset.range (n + 1), S j
  have hS (j : ℕ) : 0 ≤ S j := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hS j)
  refine ⟨C, zero_le_one.trans hC, ?_⟩
  intro v r B hv hr hB hb j hj
  have hB₀ := zero_le_one.trans hB
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · have hsq : v r ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [iteratedDeriv_zero, abs_of_nonneg (sub_nonneg.mpr hsq)]
    exact (sub_le_self _ (sq_nonneg _)).trans
      ((one_le_pow₀ hB).trans (le_mul_of_one_le_left (sq_nonneg _) hC))
  have h := norm_iteratedFDeriv_mul_le hv hv r (n := j) (by simp)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, ← pow_two] at h
  rw [iteratedDeriv_const_sub hj₀, iteratedDeriv_neg, abs_neg]
  have hSC : S j ≤ C :=
    (Finset.single_le_sum (fun k _ => hS k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
      (le_add_of_nonneg_left zero_le_one)
  refine h.trans (?_ : _ ≤ C * B ^ 2)
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc, pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb i (hij.trans hj))
        (hb (j - i) ((Nat.sub_le j i).trans hj)) (abs_nonneg _) hB₀) (Nat.cast_nonneg _)
    _ = S j * B ^ 2 := by rw [Finset.sum_mul]
    _ ≤ C * B ^ 2 := mul_le_mul_of_nonneg_right hSC (sq_nonneg _)

/-- Recover the nonnegative radius from the cosh divided by the center's cosh.
The scale of the center now occurs only in an additive constant and a bounded
reciprocal parameter. -/
theorem hyperbolic_radius_eq_log_add_of_normalized_cosh {r T u : ℝ}
    (hr : 0 ≤ r) (hT : 0 < T) (hu : Real.cosh r = T * u) :
    r = Real.log T + Real.log (u + Real.sqrt (u ^ 2 - (T⁻¹) ^ 2)) := by
  have hu₀ : 0 < u := by
    have hp := Real.cosh_pos r
    rw [hu] at hp
    exact (mul_pos_iff_of_pos_left hT).mp hp
  have hsq : (Real.sinh r / T) ^ 2 = u ^ 2 - (T⁻¹) ^ 2 := by
      rw [div_pow, Real.sinh_sq, hu, mul_pow, inv_pow, sub_div,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hT.ne'), one_div]
  have hsqrt : Real.sqrt (u ^ 2 - (T⁻¹) ^ 2) = Real.sinh r / T := by
    rw [← hsq, Real.sqrt_sq (div_nonneg (Real.sinh_nonneg_iff.mpr hr) hT.le)]
  have heq : T * (u + Real.sqrt (u ^ 2 - (T⁻¹) ^ 2)) = Real.exp r := by
    rw [hsqrt, mul_add, ← hu, mul_div_cancel₀ _ hT.ne', Real.cosh_add_sinh]
  rw [← Real.log_mul hT.ne' (by positivity), heq, Real.log_exp]

/-- A jointly smooth function has uniformly bounded spatial slice jets on
each compact subset of its open smoothness domain. -/
theorem exists_norm_iteratedFDeriv_slice_le
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set (P × E)} {f : P × E → F} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ∃ C ≥ 0, ∀ a x, (a, x) ∈ K → ‖iteratedFDeriv ℝ n (fun y => f (a, y)) x‖ ≤ C := by
  have hc := hf.continuousOn_iteratedFDerivWithin (m := n) (by simp) hU.uniqueDiffOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  refine ⟨max C 0, le_max_right _ _, fun a x hx => ?_⟩
  let L := ContinuousLinearMap.inr ℝ P E
  let A : P × E → P × E := fun p => (a, 0) + p
  let s := A ⁻¹' U
  have hA : ContDiff ℝ ∞ A := contDiff_const.add contDiff_id
  have hs : IsOpen s := hU.preimage hA.continuous
  have hLs : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have hxs : L x ∈ s := by
    change (a, 0) + (0, x) ∈ U
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using hKU hx
  have hshift : ContDiffOn ℝ ∞ (f ∘ A) s := hf.comp hA.contDiffOn fun _ hp => hp
  have hslice : ContDiffOn ℝ ∞ ((f ∘ A) ∘ L) (L ⁻¹' s) :=
    hshift.comp_continuousLinearMap L
  have hslice_eq : ((f ∘ A) ∘ L) = fun y => f (a, y) := by
    funext y
    change f ((a, 0) + (0, y)) = f (a, y)
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [← hslice_eq, ← iteratedFDerivWithin_eq_iteratedFDeriv hLs.uniqueDiffOn
    ((hslice.contDiffAt (hLs.mem_nhds hxs)).of_le (by simp)) hxs,
    L.iteratedFDerivWithin_comp_right hshift hs.uniqueDiffOn hLs.uniqueDiffOn hxs
      (by simp : (n : ℕ∞ω) ≤ ∞)]
  have hshift_eq : iteratedFDerivWithin ℝ n (f ∘ A) s (L x) =
      iteratedFDerivWithin ℝ n f U (a, x) := by
    have hset : (a, (0 : E)) +ᵥ s = U := by
      change A '' (A ⁻¹' U) = U
      apply Function.Surjective.image_preimage _ U
      intro q
      exact ⟨-(a, (0 : E)) + q, by simp [A, ← add_assoc]⟩
    have he := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) n (a, (0 : E)) (L x)
      (f := f) (s := s)
    rw [hset] at he
    simpa only [Function.comp_def, A, L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
      using he
  rw [hshift_eq]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ((hC (a, x) hx).trans (le_max_left _ _))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ P E)

section NormalizedChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Lorentz product divided by the time component at the chart center.
The vector parameter is the spatial component at the center divided by the
same time component. -/
@[expose] noncomputable def normalizedHyperbolicCosh (b x : E) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2) - ⟪x, b⟫_ℝ

/-- The radius offset after removal of the logarithm of the center's time
component. Here `k` is the reciprocal of that component. -/
@[expose] noncomputable def normalizedHyperbolicRadius (b : E) (k : ℝ) (x : E) : ℝ :=
  Real.log (normalizedHyperbolicCosh b x +
    Real.sqrt (normalizedHyperbolicCosh b x ^ 2 - k ^ 2))

/-- The contravariant components of the radial unit field in the spatial
hyperboloid chart, expressed using the normalized Lorentz product. -/
@[expose] noncomputable def normalizedHyperbolicRadialField (b : E) (k : ℝ) (x : E) : E :=
  (Real.sqrt (normalizedHyperbolicCosh b x ^ 2 - k ^ 2))⁻¹ •
    (normalizedHyperbolicCosh b x • x - b)

/-- Differential of the normalized Lorentz product in the chart variable. -/
theorem hasFDerivAt_normalizedHyperbolicCosh (b x : E) :
    HasFDerivAt (normalizedHyperbolicCosh b)
      ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • innerSL ℝ x - innerSL ℝ b) x := by
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).sqrt hpos.ne'
  have hh : (1 / (2 * Real.sqrt (1 + ‖x‖ ^ 2))) • ((2 : ℕ) • innerSL ℝ x) =
      (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • innerSL ℝ x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul]
    congr 1
    field_simp
  have hb : HasFDerivAt (fun z : E => ⟪z, b⟫_ℝ) (innerSL ℝ b) x := by
    simpa only [coe_innerSL_apply, real_inner_comm b] using (innerSL ℝ b).hasFDerivAt
  exact (h.congr_fderiv hh).sub hb

/-- Pairing the radial field with a chart covector equals applying the inverse
hyperboloid metric to the differential of the normalized radius. -/
theorem inner_normalizedHyperbolicRadialField_eq (b x p : E) (k : ℝ)
    (hq : 0 < normalizedHyperbolicCosh b x)
    (hs : 0 < normalizedHyperbolicCosh b x ^ 2 - k ^ 2) :
    ⟪normalizedHyperbolicRadialField b k x, p⟫_ℝ =
      fderiv ℝ (normalizedHyperbolicRadius b k) x p +
        ⟪x, p⟫_ℝ * fderiv ℝ (normalizedHyperbolicRadius b k) x x := by
  let T := Real.sqrt (1 + ‖x‖ ^ 2)
  let q := normalizedHyperbolicCosh b x
  let w := Real.sqrt (q ^ 2 - k ^ 2)
  let D := T⁻¹ • innerSL ℝ x - innerSL ℝ b
  have hw : 0 < w := Real.sqrt_pos.2 hs
  have hqw : 0 < q + w := add_pos hq hw
  have hQ : HasFDerivAt (normalizedHyperbolicCosh b) D x :=
    hasFDerivAt_normalizedHyperbolicCosh b x
  have hS := ((hQ.pow 2).sub_const (k ^ 2)).sqrt hs.ne'
  have hlog := (hQ.add hS).log hqw.ne'
  have hR : HasFDerivAt (normalizedHyperbolicRadius b k) (w⁻¹ • D) x := by
    apply hlog.congr_fderiv
    ext z
    change (q + w)⁻¹ * (D z + (1 / (2 * w)) * (((2 : ℕ) • q ^ (2 - 1)) * D z)) =
      w⁻¹ * D z
    rw [show (2 : ℕ) - 1 = 1 by decide, pow_one, two_nsmul]
    field_simp [hw.ne', hqw.ne']
    ring
  have hT : T ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hT₀ : T ≠ 0 := (Real.sqrt_pos.2 (by positivity : 0 < 1 + ‖x‖ ^ 2)).ne'
  have hTx : T⁻¹ * (1 + ‖x‖ ^ 2) = T := by rw [← hT, pow_two, ← mul_assoc,
    inv_mul_cancel₀ hT₀, one_mul]
  have hqT : q = T⁻¹ + T⁻¹ * ‖x‖ ^ 2 - ⟪b, x⟫_ℝ := by
    change T - ⟪x, b⟫_ℝ = _
    rw [show T⁻¹ + T⁻¹ * ‖x‖ ^ 2 = T⁻¹ * (1 + ‖x‖ ^ 2) by ring,
      hTx, real_inner_comm x b]
  unfold normalizedHyperbolicRadialField
  rw [hR.fderiv]
  simp only [real_inner_smul_left, inner_sub_left]
  change w⁻¹ * (q * ⟪x, p⟫_ℝ - ⟪b, p⟫_ℝ) =
    w⁻¹ * (T⁻¹ * ⟪x, p⟫_ℝ - ⟪b, p⟫_ℝ) +
      ⟪x, p⟫_ℝ * (w⁻¹ * (T⁻¹ * ⟪x, x⟫_ℝ - ⟪b, x⟫_ℝ))
  rw [hqT, real_inner_self_eq_norm_sq]
  ring

/-- The normalized radial field has unit norm for the covariant hyperboloid
metric when the normalized center parameters lie on the unit sphere. -/
theorem norm_sq_sub_inner_sq_normalizedHyperbolicRadialField
    (b x : E) (k : ℝ) (hb : ‖b‖ ^ 2 + k ^ 2 = 1)
    (hs : 0 < normalizedHyperbolicCosh b x ^ 2 - k ^ 2) :
    let V := normalizedHyperbolicRadialField b k x
    ‖V‖ ^ 2 - ⟪V, x⟫_ℝ ^ 2 / (1 + ‖x‖ ^ 2) = 1 := by
  intro V
  let T := Real.sqrt (1 + ‖x‖ ^ 2)
  let q := normalizedHyperbolicCosh b x
  let w := Real.sqrt (q ^ 2 - k ^ 2)
  let U := q • x - b
  have ht : T ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ht₀ : T ≠ 0 := (Real.sqrt_pos.2 (by positivity : 0 < 1 + ‖x‖ ^ 2)).ne'
  have hw : w ^ 2 = q ^ 2 - k ^ 2 := Real.sq_sqrt hs.le
  have hw₀ : w ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hq : ⟪x, b⟫_ℝ = T - q := by
    change ⟪x, b⟫_ℝ = T - (T - ⟪x, b⟫_ℝ)
    ring
  have hx : ‖x‖ ^ 2 = T ^ 2 - 1 := by linarith only [ht]
  have hi : ⟪U, x⟫_ℝ = T * (q * T - 1) := by
    dsimp only [U]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show ⟪b, x⟫_ℝ = ⟪x, b⟫_ℝ from real_inner_comm _ _, hq, hx]
    ring
  have hu : ‖U‖ ^ 2 = q ^ 2 * (T ^ 2 + 1) - 2 * q * T + (1 - k ^ 2) := by
    dsimp only [U]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      hq, hx, show ‖b‖ ^ 2 = 1 - k ^ 2 by linarith only [hb]]
    ring
  change ‖w⁻¹ • U‖ ^ 2 - ⟪w⁻¹ • U, x⟫_ℝ ^ 2 / (1 + ‖x‖ ^ 2) = 1
  calc
    _ = (w⁻¹) ^ 2 * (‖U‖ ^ 2 - ⟪U, x⟫_ℝ ^ 2 / T ^ 2) := by
      rw [ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, mul_pow]
      ring
    _ = (w⁻¹) ^ 2 * (q ^ 2 - k ^ 2) := by
      rw [hu, hi, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ ht₀)]
      ring
    _ = 1 := by rw [← hw, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hw₀)]

/-- On the positive-root region of the normalized formula, the offset and
radial vector depend jointly smoothly on the center parameters and the chart point. -/
theorem contDiffOn_normalizedHyperbolicRadius_radialField :
    let U : Set ((E × ℝ) × E) :=
      {p | 0 < normalizedHyperbolicCosh p.1.1 p.2} ∩
      {p | 0 < normalizedHyperbolicCosh p.1.1 p.2 ^ 2 - p.1.2 ^ 2}
    ContDiffOn ℝ ∞ (fun p : (E × ℝ) × E => normalizedHyperbolicRadius p.1.1 p.1.2 p.2) U ∧
    ContDiffOn ℝ ∞ (fun p : (E × ℝ) × E => normalizedHyperbolicRadialField p.1.1 p.1.2 p.2) U := by
  intro U
  let Q : (E × ℝ) × E → ℝ := fun p => normalizedHyperbolicCosh p.1.1 p.2
  have hX : ContDiff ℝ ∞ (fun p : (E × ℝ) × E => 1 + ‖p.2‖ ^ 2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hQ : ContDiff ℝ ∞ Q :=
    (hX.sqrt (fun p => ne_of_gt (show 0 < 1 + ‖p.2‖ ^ 2 by positivity))).sub
      (contDiff_snd.inner ℝ (contDiff_fst.comp contDiff_fst))
  let S : (E × ℝ) × E → ℝ := fun p => Q p ^ 2 - p.1.2 ^ 2
  have hS : ContDiff ℝ ∞ S := (hQ.pow 2).sub ((contDiff_snd.comp contDiff_fst).pow 2)
  have hroot : ContDiffOn ℝ ∞ (fun p => Real.sqrt (S p)) U :=
    hS.contDiffOn.sqrt fun _ hp => ne_of_gt hp.2
  constructor
  · exact (hQ.contDiffOn.add hroot).log fun p hp =>
      ne_of_gt (add_pos_of_pos_of_nonneg hp.1 (Real.sqrt_nonneg (S p)))
  · exact (hroot.inv fun _ hp => (Real.sqrt_pos.2 hp.2).ne').smul
      ((hQ.contDiffOn.smul contDiffOn_snd).sub (contDiff_fst.comp contDiff_fst).contDiffOn)

/-- All spatial jets of the normalized radius offset and radial field are
uniform on unit charts with fixed positive lower bounds for the normalized
cosh and discriminant. The center parameters range over bounded sets. -/
theorem exists_norm_iteratedFDeriv_normalizedHyperbolicChart_le
    [FiniteDimensional ℝ E] (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ (b x : E) (k : ℝ), ‖b‖ ≤ 1 → ‖x‖ ≤ 1 → |k| ≤ 1 →
      δ ≤ normalizedHyperbolicCosh b x → δ ≤ normalizedHyperbolicCosh b x ^ 2 - k ^ 2 →
      ‖iteratedFDeriv ℝ n (normalizedHyperbolicRadius b k) x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ n (normalizedHyperbolicRadialField b k) x‖ ≤ C := by
  let Q : (E × ℝ) × E → ℝ := fun p => normalizedHyperbolicCosh p.1.1 p.2
  have hQ : Continuous Q :=
    ((continuous_const.add ((continuous_norm.comp continuous_snd).pow 2)).sqrt).sub
      (continuous_snd.inner (continuous_fst.comp continuous_fst))
  let S : (E × ℝ) × E → ℝ := fun p => Q p ^ 2 - p.1.2 ^ 2
  have hS : Continuous S := (hQ.pow 2).sub ((continuous_snd.comp continuous_fst).pow 2)
  let U : Set ((E × ℝ) × E) := {p | 0 < Q p} ∩ {p | 0 < S p}
  let K : Set ((E × ℝ) × E) :=
    ((closedBall 0 1 ×ˢ Icc (-1) 1) ×ˢ closedBall 0 1) ∩
      ({p | δ ≤ Q p} ∩ {p | δ ≤ S p})
  have hU : IsOpen U :=
    (isOpen_lt continuous_const hQ).inter (isOpen_lt continuous_const hS)
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).prod isCompact_Icc |>.prod (isCompact_closedBall _ _)).inter_right
      ((isClosed_le continuous_const hQ).inter (isClosed_le continuous_const hS))
  have hKU : K ⊆ U := fun _ hp => ⟨hδ.trans_le hp.2.1, hδ.trans_le hp.2.2⟩
  obtain ⟨hR, hV⟩ := contDiffOn_normalizedHyperbolicRadius_radialField (E := E)
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_norm_iteratedFDeriv_slice_le hU hK hKU hR n
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_norm_iteratedFDeriv_slice_le hU hK hKU hV n
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun b x k hb hx hk hq hs => ?_⟩
  have hmem : ((b, k), x) ∈ K :=
    ⟨⟨⟨mem_closedBall_zero_iff.mpr hb, abs_le.mp hk⟩, mem_closedBall_zero_iff.mpr hx⟩, hq, hs⟩
  exact ⟨(hb₁ (b, k) x hmem).trans (le_max_left _ _),
    (hb₂ (b, k) x hmem).trans (le_max_right _ _)⟩

end NormalizedChart

/-- The Lorentz product identity in the boost chart, divided by the time
component at its center. -/
theorem cosh_arsinh_norm_joinedHyperboloidBoost_eq_normalized (x y : Space) :
    Real.cosh (Real.arsinh ‖joinedHyperboloidBoost x y‖) =
      joinedHyperboloidTime y *
        normalizedHyperbolicCosh ((joinedHyperboloidTime y)⁻¹ • y) x := by
  have hT : 0 < joinedHyperboloidTime y := Real.sqrt_pos.2 (by positivity)
  rw [cosh_arsinh_norm_joinedHyperboloidBoost, normalizedHyperbolicCosh, real_inner_smul_right,
    mul_sub, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul, mul_comm]
  rfl

/-- The boost radius is the normalized radius plus the logarithm of the center
time. Spatial differentiation of positive order removes that last term. -/
theorem arsinh_norm_joinedHyperboloidBoost_eq_normalized (x y : Space) :
    Real.arsinh ‖joinedHyperboloidBoost x y‖ =
      Real.log (joinedHyperboloidTime y) +
        normalizedHyperbolicRadius ((joinedHyperboloidTime y)⁻¹ • y)
          (joinedHyperboloidTime y)⁻¹ x :=
  hyperbolic_radius_eq_log_add_of_normalized_cosh
    (Real.arsinh_nonneg_iff.mpr (norm_nonneg _)) (Real.sqrt_pos.2 (by positivity))
    (cosh_arsinh_norm_joinedHyperboloidBoost_eq_normalized x y)

/-- At a point away from the pole, the normalized boost field is the
hyperboloid-metric gradient of the actual radius and has unit metric norm. -/
theorem joinedHyperboloidBoost_radialField_gradient_unit (x y : Space)
    (hr : 0 < Real.arsinh ‖joinedHyperboloidBoost x y‖) :
    let f := fun z : Space => Real.arsinh ‖joinedHyperboloidBoost z y‖
    let T := joinedHyperboloidTime y
    let V := normalizedHyperbolicRadialField (T⁻¹ • y) T⁻¹ x
    (∀ p : Space, ⟪V, p⟫_ℝ = fderiv ℝ f x p + ⟪x, p⟫_ℝ * fderiv ℝ f x x) ∧
      ‖V‖ ^ 2 - ⟪V, x⟫_ℝ ^ 2 / (1 + ‖x‖ ^ 2) = 1 := by
  intro f T V
  let b := T⁻¹ • y
  let q := normalizedHyperbolicCosh b x
  have hT : 0 < T := Real.sqrt_pos.2 (by positivity)
  have hT₂ : T ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hq : q = Real.cosh (f x) / T := by
    rw [cosh_arsinh_norm_joinedHyperboloidBoost_eq_normalized x y]
    exact (mul_div_cancel_left₀ _ hT.ne').symm
  have hq₀ : 0 < q := hq.symm ▸ div_pos (Real.cosh_pos _) hT
  have hs : 0 < q ^ 2 - (T⁻¹) ^ 2 := by
    rw [hq, div_pow, inv_pow, ← one_div, ← sub_div, ← Real.sinh_sq]
    exact div_pos (pow_pos (Real.sinh_pos_iff.mpr hr) _) (pow_pos hT _)
  have hb : ‖b‖ ^ 2 + (T⁻¹) ^ 2 = 1 := by
    change ‖T⁻¹ • y‖ ^ 2 + (T⁻¹) ^ 2 = 1
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      show (T ^ 2)⁻¹ * ‖y‖ ^ 2 + (T ^ 2)⁻¹ = (T ^ 2)⁻¹ * (1 + ‖y‖ ^ 2) by ring,
      ← hT₂, inv_mul_cancel₀ (pow_ne_zero _ hT.ne')]
  have hf : f = fun z => Real.log T + normalizedHyperbolicRadius b T⁻¹ z :=
    funext (fun z => arsinh_norm_joinedHyperboloidBoost_eq_normalized z y)
  refine ⟨fun p => ?_, norm_sq_sub_inner_sq_normalizedHyperbolicRadialField b x T⁻¹ hb hs⟩
  rw [hf, fderiv_const_add]
  exact inner_normalizedHyperbolicRadialField_eq b x p T⁻¹ hq₀ hs

/-- The normalized cosh is bounded below absolutely throughout a unit chart. -/
theorem one_third_le_normalizedHyperbolicCosh {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b x : E} (hb : ‖b‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    1 / 3 ≤ normalizedHyperbolicCosh b x := by
  let t := Real.sqrt (1 + ‖x‖ ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs : t ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ht₀ : ‖x‖ ≤ t := Real.le_sqrt_of_sq_le (by linarith)
  have ht₁ : t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
    nlinarith only [hx, mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx)]⟩
  have h := real_inner_le_norm x b
  have hi := h.trans (mul_le_of_le_one_right (norm_nonneg x) hb)
  have hprod : (t - ‖x‖) * (t + ‖x‖) = 1 := by nlinarith only [hs]
  have hbound := mul_le_mul_of_nonneg_left (show t + ‖x‖ ≤ 3 by linarith only [ht₁, hx])
    (sub_nonneg.mpr ht₀)
  change 1 / 3 ≤ t - ⟪x, b⟫_ℝ
  linarith only [hprod, hbound, hi]

/-- Positive radius jets and all jets of the contravariant radial field are
uniform in the boost center on the unit chart away from the pole. -/
theorem exists_norm_iteratedFDeriv_joinedHyperboloidBoost_radius_radialField_le
    (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ x y : Space, ‖x‖ ≤ 1 →
      η ≤ Real.arsinh ‖joinedHyperboloidBoost x y‖ →
      ‖iteratedFDeriv ℝ n (fun z => Real.arsinh ‖joinedHyperboloidBoost z y‖) x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ n
        (normalizedHyperbolicRadialField ((joinedHyperboloidTime y)⁻¹ • y)
          (joinedHyperboloidTime y)⁻¹) x‖ ≤ C := by
  let d := 1 - (Real.cosh η)⁻¹ ^ 2
  have hηc := Real.one_lt_cosh.mpr hη.ne'
  have hd : 0 < d := by
    have h : (Real.cosh η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hηc
    have h' := pow_lt_pow_left₀ h (by positivity : 0 ≤ (Real.cosh η)⁻¹) (by decide : 2 ≠ 0)
    exact sub_pos.mpr (h'.trans_eq (one_pow 2))
  let δ := min (1 / 3) ((1 / 3) ^ 2 * d)
  have hδ : 0 < δ := lt_min (by norm_num) (mul_pos (by norm_num) hd)
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_normalizedHyperbolicChart_le
    (E := Space) n hδ
  refine ⟨C, hC, fun x y hx hr => ?_⟩
  let T := joinedHyperboloidTime y
  let b := T⁻¹ • y
  let Q := normalizedHyperbolicCosh b x
  let r := Real.arsinh ‖joinedHyperboloidBoost x y‖
  have hT : 1 ≤ T := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ‖y‖])
  have hT₀ := zero_lt_one.trans_le hT
  have hyT : ‖y‖ ≤ T := Real.le_sqrt_of_sq_le (by linarith)
  have hb : ‖b‖ ≤ 1 := by
    rw [show b = T⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT₀),
      ← div_eq_inv_mul]
    exact (div_le_one hT₀).mpr hyT
  have hTk : |T⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hT₀)]
    exact inv_le_one_of_one_le₀ hT
  have hQ := one_third_le_normalizedHyperbolicCosh hb hx
  have hcosh : Real.cosh r = T * Q := cosh_arsinh_norm_joinedHyperboloidBoost_eq_normalized x y
  have hmon : Real.cosh η ≤ Real.cosh r :=
    Real.cosh_strictMonoOn.monotoneOn hη.le (hη.le.trans hr) hr
  have hs : δ ≤ Q ^ 2 - (T⁻¹) ^ 2 := by
    have he : T⁻¹ = Q * (Real.cosh r)⁻¹ := by rw [hcosh, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (show Q ≠ 0 from ne_of_gt (by linarith only [hQ])), one_mul]
    have hle : (Real.cosh r)⁻¹ ≤ (Real.cosh η)⁻¹ :=
      inv_anti₀ (Real.cosh_pos η) hmon
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos r).le) hle 2
    have hQsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hQ 2
    calc
      δ ≤ (1 / 3) ^ 2 * d := min_le_right _ _
      _ ≤ Q ^ 2 * (1 - (Real.cosh r)⁻¹ ^ 2) :=
        mul_le_mul hQsq (sub_le_sub_left hsq 1) hd.le (sq_nonneg _)
      _ = _ := by rw [he, mul_pow]; ring
  obtain ⟨hR, hV⟩ := hbound b x T⁻¹ hb hx hTk ((min_le_left _ _).trans hQ) hs
  refine ⟨?_, hV⟩
  have heq : (fun z => Real.arsinh ‖joinedHyperboloidBoost z y‖) =
      fun z => normalizedHyperbolicRadius b T⁻¹ z + Real.log T := by
    funext z
    rw [add_comm]
    exact arsinh_norm_joinedHyperboloidBoost_eq_normalized z y
  rw [heq, iteratedFDeriv_add_const (Nat.succ_le_iff.mpr hn) (Real.log T)]
  exact hR

/-- Fixed-order radial jet bounds transfer to the boost chart with a constant
uniform in the chart center at fixed positive separation from the pole. -/
theorem exists_norm_iteratedFDeriv_comp_joinedHyperboloidBoost_radius_le
    (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ (g : ℝ → ℝ) (x y : Space) (B : ℝ), ContDiff ℝ ∞ g →
      ‖x‖ ≤ 1 → η ≤ Real.arsinh ‖joinedHyperboloidBoost x y‖ →
      (∀ j ≤ n, |iteratedDeriv j g (Real.arsinh ‖joinedHyperboloidBoost x y‖)| ≤ B) →
      ‖iteratedFDeriv ℝ n (fun z => g (Real.arsinh ‖joinedHyperboloidBoost z y‖)) x‖ ≤ C * B := by
  choose M hM hbound using fun j : Fin n =>
    exists_norm_iteratedFDeriv_joinedHyperboloidBoost_radius_radialField_le
      (j.val + 1) (Nat.succ_pos _) hη
  let D := 1 + ∑ j : Fin n, M j
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hM j)
  refine ⟨n.factorial * D ^ n, mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hD) _), ?_⟩
  intro g x y B hg hx hr hB
  let f : Space → ℝ := fun z => Real.arsinh ‖joinedHyperboloidBoost z y‖
  let U : Set Space := {z | 0 < f z}
  have hboost : ContDiff ℝ ∞ (fun z : Space => joinedHyperboloidBoost z y) :=
    contDiff_joinedHyperboloidBoost.comp (contDiff_id.prodMk contDiff_const)
  have hfc : Continuous f :=
    Real.continuous_arsinh.comp hboost.continuous.norm
  have hU : IsOpen U := isOpen_lt continuous_const hfc
  have hxU : x ∈ U := hη.trans_le hr
  have hf : ContDiffOn ℝ ∞ f U :=
    Real.contDiff_arsinh.comp_contDiffOn (hboost.contDiffOn.norm ℝ fun z hz =>
      norm_ne_zero_iff.mp ((Real.arsinh_pos_iff.mp hz).ne'))
  have hgf := hg.comp_contDiffOn hf
  have hbnd := norm_iteratedFDerivWithin_comp_le (s := U) (t := univ) hg.contDiffOn hf
    (by simp : (n : ℕ∞ω) ≤ ∞) uniqueDiffOn_univ hU.uniqueDiffOn
    (fun _ _ => mem_univ _) hxU (C := B) (D := D)
    (fun j hj => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact hB j hj)
    (fun j hj hjn => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        ((hf.contDiffAt (hU.mem_nhds hxU)).of_le (by simp)) hxU]
      let i : Fin n := ⟨j - 1, by omega⟩
      have hi : i.val + 1 = j := by dsimp only [i]; omega
      have hm := (hbound i x y hx hr).1
      rw [hi] at hm
      refine hm.trans ?_
      have hs : M i ≤ D :=
        (Finset.single_le_sum (fun k _ => hM k) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left zero_le_one)
      exact hs.trans (le_self_pow₀ hD (Nat.ne_of_gt (zero_lt_one.trans_le hj))))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
    ((hgf.contDiffAt (hU.mem_nhds hxU)).of_le (by simp)) hxU] at hbnd
  exact hbnd.trans_eq (by ring)

private theorem radial_slope_denominator_ne {α : ℝ} {v : ℝ → ℝ} (hα : 0 < α)
    (ho : Function.Odd v) (hv : ∀ t > 0, 0 < v t ∧ v t < 1 - α) (t : ℝ) :
    1 - v t ^ 2 ≠ 0 := by
  have hpos (r : ℝ) (hr : 0 < r) : 0 < 1 - v r ^ 2 := by
    obtain ⟨hv₀, hv₁⟩ := hv r hr
    rw [show 1 - v r ^ 2 = (1 - v r) * (1 + v r) by ring]
    exact mul_pos (by linarith only [hv₁, hα]) (by linarith only [hv₀])
  rcases lt_trichotomy t 0 with h | h | h
  · have h' := hpos (-t) (neg_pos.mpr h)
    rw [ho t, neg_sq] at h'
    exact h'.ne'
  · rw [h, ho.map_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact one_ne_zero
  · exact (hpos t h).ne'

private theorem abs_iteratedDeriv_radialA_le_of_acoustic_ratio_bound
    {α r B : ℝ} {v : ℝ → ℝ} {j : ℕ}
    (hα : 0 < α) (hαlt : α < 1) (hv : ContDiff ℝ ∞ v)
    (hv₀ : 0 ≤ v r) (hv₁ : v r ≤ 1 - α) (hden : 1 - v r ^ 2 ≠ 0)
    (hB : 1 ≤ B) (hR : |iteratedDeriv j (fun t => α / (1 - v t ^ 2)) r| ≤ B) :
    |iteratedDeriv j (fun t => radialA α (v t)) r| ≤ 2 * B := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨hA₀, hA₁⟩ := radial_coefficient_bounds hα hαlt hv₀ hv₁
    rw [iteratedDeriv_zero, abs_of_pos (show 0 < radialA α (v r) from hA₀)]
    exact hA₁.trans (by linarith only [hB])
  · rw [abs_iteratedDeriv_radialA_eq_acoustic_ratio hj hv.continuous.continuousAt hden]
    exact mul_le_mul_of_nonneg_left hR zero_le_two

private theorem chart_acoustic_ratio_radialA_bound
    {n : ℕ} {η B B₀ α : ℝ} {v : ℝ → ℝ} {x y : Space}
    (hη : 0 < η)
    (hb : ∀ (g : ℝ → ℝ) (x y : Space) (D : ℝ), ContDiff ℝ ∞ g →
      ‖x‖ ≤ 1 → η ≤ Real.arsinh ‖joinedHyperboloidBoost x y‖ →
      (∀ j ≤ n, |iteratedDeriv j g (Real.arsinh ‖joinedHyperboloidBoost x y‖)| ≤ D) →
      ‖iteratedFDeriv ℝ n (fun z => g (Real.arsinh ‖joinedHyperboloidBoost z y‖)) x‖ ≤ B * D)
    (hα : 0 < α) (hαlt : α < 1) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hode : ∀ t > 0, DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
      radialA α (v t) * deriv v t = 2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t))
    (hx : ‖x‖ ≤ 1) :
    let f := fun z : Space => Real.arsinh ‖joinedHyperboloidBoost z y‖
    η ≤ f x → 1 ≤ B₀ →
    (∀ j ≤ n, |iteratedDeriv j (fun t => α / (1 - v t ^ 2)) (f x)| ≤ B₀) →
    ‖iteratedFDeriv ℝ n (fun z => α / (1 - v (f z) ^ 2)) x‖ ≤ B * (2 * B₀) ∧
    ‖iteratedFDeriv ℝ n (fun z => radialA α (v (f z))) x‖ ≤ B * (2 * B₀) := by
  intro f hr hB₀ hRjets
  have hden := radial_slope_denominator_ne hα ho (fun t ht =>
    ⟨(hode t ht).2.1, (hode t ht).2.2.1⟩)
  let R : ℝ → ℝ := fun t => α / (1 - v t ^ 2)
  let A : ℝ → ℝ := fun t => radialA α (v t)
  have hR : ContDiff ℝ ∞ R :=
    contDiff_const.div (contDiff_const.sub (hv.pow 2)) hden
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_const.sub (contDiff_const.mul (hv.pow 2))).div
      (contDiff_const.sub (hv.pow 2)) hden
  obtain ⟨_, hv₀, hv₁, _, _⟩ := hode (f x) (hη.trans_le hr)
  have hR' (j : ℕ) (hj : j ≤ n) : |iteratedDeriv j R (f x)| ≤ 2 * B₀ :=
    (hRjets j hj).trans (by linarith only [hB₀])
  have hA' (j : ℕ) (hj : j ≤ n) : |iteratedDeriv j A (f x)| ≤ 2 * B₀ :=
    abs_iteratedDeriv_radialA_le_of_acoustic_ratio_bound hα hαlt hv
      hv₀.le hv₁.le (hden (f x)) hB₀ (hRjets j hj)
  exact ⟨hb R x y (2 * B₀) hR hx hr hR', hb A x y (2 * B₀) hA hx hr hA'⟩

/-- The acoustic ratio and radial principal eigenvalue have polynomial
spatial jet bounds in unit boost charts away from the pole. The evaluation
point can range through the entire radial interval of the interior estimate. -/
theorem eventually_norm_iteratedFDeriv_joinedBoost_acoustic_ratio_radialA_le
    (n : ℕ) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, Function.Odd v → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ x y : Space, ‖x‖ ≤ 1 →
            let f := fun z : Space => Real.arsinh ‖joinedHyperboloidBoost z y‖
            η ≤ f x → f x ≤ radialXi α L K + 1 →
            ‖iteratedFDeriv ℝ n (fun z => α / (1 - v (f z) ^ 2)) x‖ ≤ C / ε ^ (4 * n) ∧
            ‖iteratedFDeriv ℝ n (fun z => radialA α (v (f z))) x‖ ≤ C / ε ^ (4 * n) := by
  choose D hD hbound using fun j : Fin (n + 1) =>
    eventually_abs_iteratedDeriv_acoustic_ratio_le_on_ball j.val hℓ
  obtain ⟨B, hB, hb⟩ := exists_norm_iteratedFDeriv_comp_joinedHyperboloidBoost_radius_le n hη
  let M := 1 + ∑ j : Fin (n + 1), D j
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hD j)
  refine ⟨B * (2 * M), mul_nonneg hB (mul_nonneg zero_le_two (zero_le_one.trans hM)), ?_⟩
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hεone : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hεpos, hεone, eventually_all.mpr hbound] with ε hε hε₁ he
  intro L K α hα hα₁ hround hlog v ho hv hode hcomp x y hx f hr hr₁
  have hr₀ := hη.trans_le hr
  have hRjets (j : ℕ) (hj : j ≤ n) :
      |iteratedDeriv j (fun t => α / (1 - v t ^ 2)) (f x)| ≤ M / ε ^ (4 * n) := by
    let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hi := he i α hα hα₁ hround hlog v ho hv hode hcomp (f x) ⟨hr₀.le, hr₁⟩
    have hDM : D i ≤ M :=
      (Finset.single_le_sum (fun k _ => hD k) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact hi.trans ((div_le_div_of_nonneg_right hDM (pow_nonneg hε.le _)).trans
      (div_le_div_of_nonneg_left (zero_le_one.trans hM) (pow_pos hε _)
        (pow_le_pow_of_le_one hε.le hε₁.le (Nat.mul_le_mul_left 4 hj))))
  have h := chart_acoustic_ratio_radialA_bound hη hb hα (by linarith only [hα₁])
    hv ho hode hx hr (B₀ := M / ε ^ (4 * n))
    ((le_div_iff₀ (pow_pos hε _)).mpr (by
      simpa only [one_mul] using (pow_le_one₀ hε.le hε₁.le).trans hM))
    hRjets
  simpa only [mul_div_assoc] using h

/-- The radial drift scalar and both time scalars have polynomial spatial jets
in the boost chart away from the pole. The mixed-time scalar is the slope and
the pure-time scalar is one minus the squared slope. -/
theorem eventually_norm_iteratedFDeriv_joinedBoost_drift_time_scalars_le
    (n : ℕ) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, Function.Odd v → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ x y : Space, ‖x‖ ≤ 1 →
            let f := fun z : Space => Real.arsinh ‖joinedHyperboloidBoost z y‖
            η ≤ f x → f x ≤ radialXi α L K + 1 →
            ‖iteratedFDeriv ℝ n (fun z => deriv (fun t => radialA α (v t)) (f z)) x‖ ≤
              C / ε ^ (8 * (n + 1)) ∧
            ‖iteratedFDeriv ℝ n (fun z => v (f z)) x‖ ≤ C / ε ^ (8 * (n + 1)) ∧
            ‖iteratedFDeriv ℝ n (fun z => 1 - v (f z) ^ 2) x‖ ≤ C / ε ^ (8 * (n + 1)) := by
  choose D hD hbD using fun j : Fin (n + 1) =>
    eventually_abs_iteratedDeriv_acoustic_ratio_le_on_ball (j.val + 1) hℓ
  choose S hS hbS using fun j : Fin (n + 1) =>
    eventually_abs_iteratedDeriv_radial_slope_le_on_ball j.val hℓ
  obtain ⟨B, hB, hb⟩ := exists_norm_iteratedFDeriv_comp_joinedHyperboloidBoost_radius_le n hη
  obtain ⟨T, hT, ht⟩ := exists_abs_iteratedDeriv_one_sub_sq_le n
  let M := 1 + ∑ j : Fin (n + 1), (D j + S j)
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => add_nonneg (hD j) (hS j))
  have hDM (i : Fin (n + 1)) : D i ≤ M ∧ S i ≤ M := by
    have hSum : (∑ j : Fin (n + 1), (D j + S j)) ≤ M :=
      le_add_of_nonneg_left zero_le_one
    have h := (Finset.single_le_sum (fun j _ => add_nonneg (hD j) (hS j))
      (Finset.mem_univ i)).trans hSum
    exact ⟨(le_add_of_nonneg_right (hS i)).trans h, (le_add_of_nonneg_left (hD i)).trans h⟩
  refine ⟨B * ((T + 2) * M ^ 2), by positivity, ?_⟩
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hεone : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hεpos, hεone, eventually_all.mpr hbD, eventually_all.mpr hbS] with ε hε hε₁ heD heS
  intro L K α hα hα₁ hround hlog v ho hv hode hcomp x y hx f hr hr₁
  let r := f x
  let m := 4 * (n + 1)
  let P := M / ε ^ m
  have hp : 1 ≤ P :=
    (le_div_iff₀ (pow_pos hε _)).mpr (by
      rw [one_mul]; exact (pow_le_one₀ hε.le hε₁.le).trans hM)
  have hscale {c : ℝ} {j : ℕ} (hc : c ≤ M) (hj : j ≤ m) : c / ε ^ j ≤ P :=
    (div_le_div_of_nonneg_right hc (pow_nonneg hε.le _)).trans
      (div_le_div_of_nonneg_left (zero_le_one.trans hM) (pow_pos hε _)
        (pow_le_pow_of_le_one hε.le hε₁.le hj))
  have hr₀ : 0 < r := hη.trans_le hr
  have hrmem : r ∈ Icc 0 (radialXi α L K + 1) := ⟨hr₀.le, hr₁⟩
  have hs (j : ℕ) (hj : j ≤ n) : |iteratedDeriv j v r| ≤ P := by
    let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (heS i α hα hα₁ hround hlog v ho hv hode hcomp r hrmem).trans
      (hscale (hDM i).2 (Nat.mul_le_mul_left 4 (hj.trans (Nat.le_succ _))))
  have hd (j : ℕ) (hj : j ≤ n) :
      |iteratedDeriv j (deriv (fun t => radialA α (v t))) r| ≤ 2 * P := by
    let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hden := radial_slope_denominator_ne hα ho (fun t ht' =>
      ⟨(hode t ht').2.1, (hode t ht').2.2.1⟩)
    rw [← iteratedDeriv_succ', abs_iteratedDeriv_radialA_eq_acoustic_ratio
      (Nat.succ_pos _) hv.continuous.continuousAt (hden r)]
    exact mul_le_mul_of_nonneg_left
      ((heD i α hα hα₁ hround hlog v ho hv hode hcomp r hrmem).trans
        (hscale (hDM i).1 (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hj)))) zero_le_two
  let A : ℝ → ℝ := fun t => radialA α (v t)
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_const.sub (contDiff_const.mul (hv.pow 2))).div
      (contDiff_const.sub (hv.pow 2)) (radial_slope_denominator_ne hα ho (fun t ht' =>
        ⟨(hode t ht').2.1, (hode t ht').2.2.1⟩))
  have hAd : ContDiff ℝ ∞ (deriv A) := ContDiff.deriv' (n := ∞) (by simpa using hA)
  have hp₀ := zero_le_one.trans hp
  have hp₂ : P ≤ P ^ 2 := le_self_pow₀ hp (by decide)
  have hdom : 2 * P ≤ (T + 2) * P ^ 2 :=
    (mul_le_mul_of_nonneg_left hp₂ zero_le_two).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hT]) (sq_nonneg _))
  have hv₀ := (hode r hr₀).2.1
  have hv₁ := (hode r hr₀).2.2.1
  have hvr : |v r| ≤ 1 := by rw [abs_of_pos hv₀]; linarith only [hv₁, hα]
  have htime (j : ℕ) (hj : j ≤ n) :
      |iteratedDeriv j (fun t => 1 - v t ^ 2) r| ≤ (T + 2) * P ^ 2 :=
    (ht hv hvr hp hs j hj).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hfinal : B * ((T + 2) * P ^ 2) = (B * ((T + 2) * M ^ 2)) / ε ^ (8 * (n + 1)) := by
    dsimp only [P, m]
    rw [div_pow, ← pow_mul, ← mul_div_assoc, ← mul_div_assoc,
      show 4 * (n + 1) * 2 = 8 * (n + 1) by omega]
  rw [← hfinal]
  exact ⟨hb (deriv A) x y _ hAd hx hr (fun j hj => (hd j hj).trans hdom),
    hb v x y _ hv hx hr (fun j hj => (hs j hj).trans
      ((le_mul_of_one_le_left hp₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hdom)),
    hb (fun t => 1 - v t ^ 2) x y _ (contDiff_const.sub (hv.pow 2)) hx hr htime⟩

/-- The spatial symbol at a positive-radius point of a boost chart retains the
polynomial ellipticity constant in radial and tangential orthonormal components. -/
theorem eventually_acousticBallSpatialSymbol_joinedBoost_orthonormal_lower_bound
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, Function.Odd v → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              radialA α (v t) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ x y : Space,
            let z := joinedHyperboloidBoost x y
            let r := Real.arsinh ‖z‖
            0 < r → r ≤ radialXi α L K + 1 →
            let w := (r / ‖z‖) • z
            ∀ (p : Space) (s : ℝ), ⟪w, p⟫_ℝ = 0 →
              (Real.exp (-2) * L * K) * (s ^ 2 + ‖p‖ ^ 2) ≤
                acousticBallSpatialSymbol α v w ((s / r) • w + sinhc r • p) := by
  filter_upwards [eventually_radial_interior_coefficient hℓ] with ε he
  intro L K α hα hα₁ hround hlog v ho hv hode hcomp x y z r hr hr₁ w p s hp
  have hz : ‖z‖ ≠ 0 := by
    intro hz
    change 0 < Real.arsinh ‖z‖ at hr
    rw [hz, Real.arsinh_zero] at hr
    exact (lt_irrefl 0) hr
  have hw : ‖w‖ = r := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le (norm_nonneg z)),
      div_mul_cancel₀ _ hz]
  have hw₀ : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact hr.ne')
  have hA : Real.exp (-2) * L * K ≤ radialA α (v r) :=
    (he α hα hα₁ hround hlog v ho.map_zero hv hode hcomp).2 r ⟨hr.le, hr₁⟩
  obtain ⟨_, hv₀, hv₁, _, _⟩ := hode r hr
  have hell := hA.trans (radial_coefficient_bounds hα (by linarith only [hα₁]) hv₀.le hv₁.le).2
  have hden : 1 - v ‖w‖ ^ 2 ≠ 0 := by
    rw [hw, show 1 - v r ^ 2 = (1 - v r) * (1 + v r) by ring]
    exact (mul_pos (by linarith only [hv₁, hα]) (by linarith only [hv₀])).ne'
  have hAw : Real.exp (-2) * L * K ≤ radialA α (v ‖w‖) := by simpa only [hw] using hA
  simpa only [hw] using
    acousticBallSpatialSymbol_orthonormal_lower_bound hv ho hw₀ hden hp s hell hAw

end NLW
