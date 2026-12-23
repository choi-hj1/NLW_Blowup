module

public import NLW.Statement
public import NLW.Scalar.HighLightQuotient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring

/-! # Physical null arcs with constant covector

The first coordinate of physical spacetime is `t`, so the paper's remaining physical time is `T =
-t`. A covector `(τ, ξ)` is raised to `(τ, -ξ)`, with `ξ` identified with a vector by the Euclidean
inner product.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace NLW

private theorem eqOn_uIcc_of_ae_eq_real {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b))
    (h : ∀ᵐ s ∂volume, s ∈ uIcc a b → f s = g s) : EqOn f g (uIcc a b) :=
  Measure.eqOn_Icc_of_ae_eq volume ((inf_lt_sup.mpr hab).ne) ((ae_restrict_iff' measurableSet_uIcc).mpr h)
    hf hg

/-- An absolutely continuous physical covector with derivative zero almost everywhere is
constant on the whole closed interval, including both endpoints. -/
theorem physical_covector_eqOn_of_ae_hasDerivAt_zero {π : ℝ → ℝ × Space} {a b : ℝ}
    (hπ : AbsolutelyContinuousOnInterval π a b)
    (hzero : ∀ᵐ s ∂volume, s ∈ uIcc a b → HasDerivAt π 0 s) :
    EqOn π (fun _ ↦ π a) (uIcc a b) := by
  obtain ⟨p, hp⟩ := hπ.const_of_ae_hasDerivAt_zero hzero
  intro s hs
  exact (hp s hs).trans (hp a left_mem_uIcc).symm

/-- An absolutely continuous null arc with constant covector on a nondegenerate closed
interval has spatial position affine in remaining physical time. The direction is
normalized by the time component of the covector. The scalar factor in the velocity
may vary or vanish along the interval. -/
theorem physical_null_arc_eq_line {z π : ℝ → ℝ × Space} {factor : ℝ → ℝ} {a b : ℝ}
    (hab : a ≠ b) (hz : AbsolutelyContinuousOnInterval z a b)
    (hπ : AbsolutelyContinuousOnInterval π a b) (hτ : (π a).1 ≠ 0)
    (hzero : ∀ᵐ s ∂volume, s ∈ uIcc a b → HasDerivAt π 0 s)
    (hnull : ∀ᵐ s ∂volume, s ∈ uIcc a b → (π s).1 ^ 2 = ‖(π s).2‖ ^ 2)
    (hvel : ∀ᵐ s ∂volume, s ∈ uIcc a b →
      HasDerivAt z (factor s • ((π s).1, -(π s).2)) s) :
    ∃ e : Space, ‖e‖ = 1 ∧ EqOn π (fun _ ↦ ((π a).1, (π a).1 • e)) (uIcc a b) ∧
      ∀ r ∈ uIcc a b, ∀ s ∈ uIcc a b,
        (z s).2 = (z r).2 + ((z r).1 - (z s).1) • e := by
  have hconst := physical_covector_eqOn_of_ae_hasDerivAt_zero hπ hzero
  have hπc := hπ.continuousOn
  have hτc : ContinuousOn (fun s ↦ (π s).1 ^ 2) (uIcc a b) := hπc.fst.pow 2
  have hξc : ContinuousOn (fun s ↦ ‖(π s).2‖ ^ 2) (uIcc a b) := hπc.snd.norm.pow 2
  have hn := eqOn_uIcc_of_ae_eq_real hab hτc hξc hnull left_mem_uIcc
  have habs : |(π a).1| = ‖(π a).2‖ := by
    simpa only [abs_of_nonneg (norm_nonneg _)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hn
  let e : Space := (π a).1⁻¹ • (π a).2
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, ← habs, inv_mul_cancel₀ (abs_ne_zero.mpr hτ)]
  have hξ : (π a).1 • e = (π a).2 := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ hτ, one_smul]
  refine ⟨e, he, ?_, ?_⟩
  · intro s hs
    rw [hconst hs, hξ]
  have htAC : AbsolutelyContinuousOnInterval (fun s ↦ (z s).1) a b :=
    LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval hz
  have hxAC : AbsolutelyContinuousOnInterval (fun s ↦ (z s).2) a b :=
    LipschitzWith.prod_snd.comp_absolutelyContinuousOnInterval hz
  have hlineAC : AbsolutelyContinuousOnInterval (fun s ↦ (z s).1 • e) a b :=
    LipschitzWith.comp_absolutelyContinuousOnInterval
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e).lipschitzWith htAC
  have hlineZero : ∀ᵐ s ∂volume, s ∈ uIcc a b →
      HasDerivAt (fun u ↦ (z u).2 + (z u).1 • e) 0 s := by
    filter_upwards [hvel] with s hs hmem
    have hd := hs hmem
    rw [hconst hmem, ← hξ] at hd
    have ht : HasDerivAt (fun u ↦ (z u).1) (factor s * (π a).1) s :=
      (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt s hd
    have hx : HasDerivAt (fun u ↦ (z u).2) (-((factor s * (π a).1) • e)) s := by
      have hproj :=
        (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt s hd
      change HasDerivAt (fun u ↦ (z u).2) (factor s • -((π a).1 • e)) s at hproj
      simpa only [smul_neg, smul_smul] using hproj
    simpa only [neg_add_cancel] using hx.fun_add (ht.smul_const e)
  obtain ⟨C, hC⟩ := (hxAC.add hlineAC).const_of_ae_hasDerivAt_zero hlineZero
  intro r hr s hs
  have hsum := (hC s hs).trans (hC r hr).symm
  rw [sub_smul, ← add_sub_assoc, eq_sub_iff_add_eq]
  exact hsum

/-- The magnitude obtained by pairing a constant null covector with the normalized phase
normal is the magnitude used in `HighLightQuotient`. -/
theorem highLightMagnitude_eq_of_covector {p : ℝ × Space} {δ a b : ℝ} {e g : Space}
    (hp : p.2 = p.1 • e) :
    Real.exp (-δ * a) * (|p.1 * b - ⟪p.2, g⟫_ℝ| / (b ^ 2 - ‖g‖ ^ 2)) =
      highLightMagnitude δ a |p.1| b e g := by
  rw [hp, real_inner_smul_left, ← mul_sub, abs_mul, highLightMagnitude, highLightQuotient,
    mul_div_assoc, ← mul_assoc]

/-- On a nondegenerate closed arc with timelike phase gradient, an almost-everywhere
physical pairing formula for a continuous magnitude holds at every point. In particular,
the two endpoint values can be used in the logarithmic ratio estimate. -/
theorem eqOn_highLightMagnitude_of_ae_physical_pairing
    {π : ℝ → ℝ × Space} {phase b l : ℝ → ℝ} {g : ℝ → Space} {e : Space} {a c δ : ℝ}
    (hac : a ≠ c) (hπ : EqOn π (fun _ ↦ ((π a).1, (π a).1 • e)) (uIcc a c))
    (hphase : ContinuousOn phase (uIcc a c)) (hb : ContinuousOn b (uIcc a c))
    (hg : ContinuousOn g (uIcc a c)) (hl : ContinuousOn l (uIcc a c))
    (htimelike : ∀ s ∈ uIcc a c, ‖g s‖ < b s)
    (hpair : ∀ᵐ s ∂volume, s ∈ uIcc a c →
      l s = Real.exp (-δ * phase s) *
        (|(π s).1 * b s - ⟪(π s).2, g s⟫_ℝ| / (b s ^ 2 - ‖g s‖ ^ 2))) :
    EqOn l (fun s ↦ highLightMagnitude δ (phase s) |(π a).1| (b s) e (g s)) (uIcc a c) := by
  have hi : ContinuousOn (fun s ↦ ⟪e, g s⟫_ℝ) (uIcc a c) :=
    continuous_const.continuousOn.inner hg
  have hden (s : ℝ) (hs : s ∈ uIcc a c) : b s ^ 2 - ‖g s‖ ^ 2 ≠ 0 := by
    have h := htimelike s hs
    have hplus : 0 < b s + ‖g s‖ := add_pos_of_pos_of_nonneg ((norm_nonneg _).trans_lt h) (norm_nonneg _)
    have hfactor : b s ^ 2 - ‖g s‖ ^ 2 = (b s - ‖g s‖) * (b s + ‖g s‖) := by ring
    rw [hfactor]
    exact (mul_pos (sub_pos.mpr h) hplus).ne'
  have hmag : ContinuousOn (fun s ↦ highLightMagnitude δ (phase s) |(π a).1| (b s) e (g s))
      (uIcc a c) := by
    unfold highLightMagnitude highLightQuotient
    have hexp : ContinuousOn (fun s ↦ Real.exp (-δ * phase s)) (uIcc a c) :=
      Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := -δ)).mul hphase)
    exact (hexp.mul continuousOn_const).mul
      ((hb.sub hi).abs.div ((hb.pow 2).sub (hg.norm.pow 2)) hden)
  apply eqOn_uIcc_of_ae_eq_real hac hl hmag
  filter_upwards [hpair] with s hs hmem
  have hp : (π s).2 = (π s).1 • e := by rw [hπ hmem]
  rw [hs hmem, highLightMagnitude_eq_of_covector hp, hπ hmem]

end NLW

end
