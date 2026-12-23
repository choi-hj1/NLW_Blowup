module

public import NLW.Acoustic.PolynomialJets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import all NLW.Acoustic.PolynomialComparison
import NLW.Acoustic.ParameterRange
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial bounds for the coefficients of the outgoing comparison

Section 6.2, (6.9): the derivatives of the coefficient functions cost powers of `ε⁻¹` only. The
secant coefficients of the difference of two solutions are averages over a segment, so the calculus
of polynomial jets is completed here by products, finite families, derivatives and integrals over a
parameter. The derivatives of the scaled right-hand side of the outgoing equation are bounded by a
power of `M` on the quantitative boxes `‖p‖ ≤ M`, `M⁻¹ ≤ |p.1 0|`, `|α| ≤ (16 M⁴)⁻¹` (`α` the last
parameter).
-/

public section

open Set MeasureTheory
open scoped ContDiff BigOperators Topology

namespace NLW

namespace polynomial_jets

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U S : Set E} {B : E → ℝ}

/-- Polynomial jets on smaller sets. -/
theorem mono {f : E → F} {U' S' : Set E} (hf : polynomial_jets U S B f) (hU : U' ⊆ U)
    (hS : S' ⊆ S) : polynomial_jets U' S' B f := by
  refine ⟨hf.contDiffOn.mono hU, fun n => ?_⟩
  obtain ⟨C, N, hC, h⟩ := hf.bound n
  exact ⟨C, N, hC, fun x hx => h x (hS hx)⟩

/-- Polynomial jets depend only on the values on the smoothness domain. -/
theorem congr {f g : E → F} (hf : polynomial_jets U S B f) (h : ∀ x ∈ U, g x = f x)
    (hU : IsOpen U) (hSU : S ⊆ U) : polynomial_jets U S B g := by
  refine ⟨hf.contDiffOn.congr h, fun n => ?_⟩
  obtain ⟨C, N, hC, hb⟩ := hf.bound n
  refine ⟨C, N, hC, fun x hx => ?_⟩
  have he : g =ᶠ[𝓝 x] f := by
    filter_upwards [hU.mem_nhds (hSU hx)] with y hy using h y hy
  change ‖iteratedFDeriv ℝ n g x‖ ≤ _
  rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
  exact hb x hx

/-- Pairs of functions with polynomial jets. -/
theorem prodMk {f : E → F} {g : E → G} (hf : polynomial_jets U S B f)
    (hg : polynomial_jets U S B g) (hU : IsOpen U) (hSU : S ⊆ U) (hB : ∀ x ∈ S, 1 ≤ B x) :
    polynomial_jets U S B (fun x => (f x, g x)) := by
  refine ((hf.clm_comp (ContinuousLinearMap.inl ℝ F G) hU hSU hB).add
    (hg.clm_comp (ContinuousLinearMap.inr ℝ F G) hU hSU hB) hU hSU hB).congr
    (fun x _ => ?_) hU hSU
  exact Prod.ext (add_zero _).symm (zero_add _).symm

/-- Finite sums of functions with polynomial jets. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, polynomial_jets U S B (f i)) (hU : IsOpen U) (hSU : S ⊆ U)
    (hB : ∀ x ∈ S, 1 ≤ B x) : polynomial_jets U S B (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using (const 0 : polynomial_jets U S B (fun _ => (0 : F)))
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) hU hSU hB

/-- Finite families of functions with polynomial jets. -/
theorem pi {ι : Type} [Fintype ι] {f : E → ι → G}
    (hf : ∀ i, polynomial_jets U S B (fun x => f x i)) (hU : IsOpen U) (hSU : S ⊆ U)
    (hB : ∀ x ∈ S, 1 ≤ B x) : polynomial_jets U S B f := by
  classical
  refine (sum Finset.univ (f := fun i x => ContinuousLinearMap.single ℝ (fun _ : ι => G) i (f x i))
    (fun i _ => (hf i).clm_comp _ hU hSU hB) hU hSU hB).congr (fun x _ => ?_) hU hSU
  exact (Finset.univ_sum_single (f x)).symm

/-- The derivative of a function with polynomial jets. -/
theorem fderiv {f : E → F} (hf : polynomial_jets U S B f) (hU : IsOpen U) :
    polynomial_jets U S B (_root_.fderiv ℝ f) := by
  refine ⟨hf.contDiffOn.fderiv_of_isOpen hU (by simp), fun n => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using hf.bound (n + 1)

end polynomial_jets

/-- The derivatives of an average over a parameter in the unit interval are at
most the largest derivatives of the integrand in all variables. -/
theorem norm_iteratedFDeriv_setIntegral_unit_le {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E × ℝ → F} {W : Set (E × ℝ)}
      {U : Set E}, IsOpen W → ContDiffOn ℝ ∞ Φ W → IsOpen U → U ×ˢ Icc (0 : ℝ) 1 ⊆ W →
      ∀ {z : E} {D : ℝ}, z ∈ U → (∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n Φ (z, s)‖ ≤ D) →
      ‖iteratedFDeriv ℝ n (fun y => ∫ s in Ioc (0 : ℝ) 1, Φ (y, s)) z‖ ≤ D := by
  have hfin : volume (Ioc (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  induction n with
  | zero =>
      intro F _ _ Φ W U hW hΦ hU hUW z D hz hD
      rw [norm_iteratedFDeriv_zero]
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun s => Φ (z, s))
        (C := D) hfin (fun s hs => by
          simpa only [norm_iteratedFDeriv_zero] using hD s (Ioc_subset_Icc_self hs))
      simpa using h
  | succ n ih =>
      intro F _ _ Φ W U hW hΦ hU hUW z D hz hD
      let T : (E × ℝ →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
        (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
      have hT : ‖T‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
        rw [one_mul]
        change ‖A.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ ‖A‖
        exact (A.opNorm_comp_le _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ))
      have hd : ContDiffOn ℝ ∞ (fderiv ℝ Φ) W := hΦ.fderiv_of_isOpen hW (by simp)
      have hΨ : ContDiffOn ℝ ∞ (fun q => T (fderiv ℝ Φ q)) W := T.contDiff.comp_contDiffOn hd
      have hslice (y : E) (hy : y ∈ U) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          HasFDerivAt (fun x => Φ (x, s)) (T (fderiv ℝ Φ (y, s))) y := by
        have hm : (y, s) ∈ W := hUW (mk_mem_prod hy hs)
        have h := ((hΦ.contDiffAt (hW.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
        exact h.comp y (hasFDerivAt_prodMk_left y s)
      have hder (y : E) (hy : y ∈ U) :
          fderiv ℝ (fun x => ∫ s in Ioc (0 : ℝ) 1, Φ (x, s)) y =
            ∫ s in Ioc (0 : ℝ) 1, T (fderiv ℝ Φ (y, s)) := by
        have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume)
          (F := fun x s => Φ (x, s)) (hU.mem_nhds hy) isCompact_Icc measurableSet_Ioc hfin.ne
          Ioc_subset_Icc_self (hΦ.continuousOn.mono hUW)
          (fun s hs x hx => (hslice x hx s hs).differentiableAt.differentiableWithinAt)
          ((hΨ.continuousOn.mono hUW).congr fun q hq => (hslice q.1 hq.1 q.2 hq.2).fderiv)
        rw [h.fderiv]
        exact setIntegral_congr_fun measurableSet_Ioc
          (fun s hs => (hslice y hy s (Ioc_subset_Icc_self hs)).fderiv)
      have he : fderiv ℝ (fun x => ∫ s in Ioc (0 : ℝ) 1, Φ (x, s)) =ᶠ[𝓝 z]
          fun y => ∫ s in Ioc (0 : ℝ) 1, T (fderiv ℝ Φ (y, s)) := by
        filter_upwards [hU.mem_nhds hz] with y hy using hder y hy
      rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
      refine ih (Φ := fun q => T (fderiv ℝ Φ q)) hW hΨ hU hUW hz fun s hs => ?_
      have hm : (z, s) ∈ W := hUW (mk_mem_prod hz hs)
      have hAt := hd.contDiffAt (hW.mem_nhds hm)
      refine (T.norm_iteratedFDeriv_comp_left hAt (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      exact (mul_le_of_le_one_left (norm_nonneg _) hT).trans (hD s hs)

/-- Section 6.2, (6.9): an average over the unit interval of a function with polynomial jets,
uniformly in the parameter. -/
theorem polynomial_jets.unit_integral {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U S : Set E} {B : E → ℝ} {Φ : E × ℝ → F}
    {W : Set (E × ℝ)} (hΦ : polynomial_jets W (S ×ˢ Icc (0 : ℝ) 1) (fun q => B q.1) Φ)
    (hW : IsOpen W) (hU : IsOpen U) (hUW : U ×ˢ Icc (0 : ℝ) 1 ⊆ W) (hSU : S ⊆ U) :
    polynomial_jets U S B (fun z => ∫ s in (0 : ℝ)..1, Φ (z, s)) := by
  have h : polynomial_jets U S B (fun z => ∫ s in Ioc (0 : ℝ) 1, Φ (z, s)) := by
    refine ⟨?_, fun n => ?_⟩
    · have hu : ContDiffOn ℝ ∞ (Function.uncurry fun (z : E) (s : ℝ) => Φ (z, s))
          (U ×ˢ Icc (0 : ℝ) 1) := hΦ.contDiffOn.mono hUW
      exact hu.parametric_integral (μ := volume) hU isCompact_Icc
        (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · obtain ⟨C, N, hC, hb⟩ := hΦ.bound n
      exact ⟨C, N, hC, fun z hz => norm_iteratedFDeriv_setIntegral_unit_le n hW hΦ.contDiffOn hU
        hUW (hSU hz) fun s hs => hb (z, s) ⟨hz, hs⟩⟩
  simpa only [intervalIntegral.integral_of_le zero_le_one] using h

namespace AcousticJetParameters

/-- Every derivative of the scaled right-hand side, in the jet and all
parameters, is bounded by a power of the box size `M` on the boxes `‖p‖ ≤ M`,
`M⁻¹ ≤ |p.1 0|`, `|p.2.2.2.2| ≤ (16 M⁴)⁻¹`. -/
theorem exists_norm_iteratedFDeriv_scaledRhs_le (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (p : AcousticJetParameters) (M : ℝ), 1 ≤ M → ‖p‖ ≤ M →
      M⁻¹ ≤ |p.1 0| → |p.2.2.2.2| ≤ (16 * M ^ 4)⁻¹ →
      ‖iteratedFDeriv ℝ n scaledRhs p‖ ≤ C * M ^ N := by
  have hB : ∀ p ∈ comparisonDomain, 1 ≤ weight p := fun p _ => one_le_weight p
  have hSize : ∀ p ∈ comparisonDomain, ‖p‖ ≤ weight p := fun p _ =>
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hR := polynomial_bound.of_le hB 1 1
    (g := fun p => |(p.1 0)⁻¹|) (fun p _ => by
      rw [pow_one, one_mul]
      exact le_add_of_nonneg_left (add_nonneg zero_le_one (norm_nonneg _)))
  have hd := polynomial_bound.of_le hB 2 0
    (fun _ hp => by simpa only [pow_zero, mul_one] using (intrinsic_denominator_bounds hp).1)
  have hw := polynomial_bound.of_le hB 2 0
    (fun _ hp => by simpa only [pow_zero, mul_one] using (intrinsic_denominator_bounds hp).2.1)
  have hH := polynomial_bound.of_le hB 1 1
    (fun _ hp => by simpa only [pow_one, one_mul] using (intrinsic_denominator_bounds hp).2.2)
  obtain ⟨C, N, hC, hb⟩ :=
    (polynomial_jets_rhs comparisonDomain_subset hB hSize hR hd hw hH).1.bound n
  refine ⟨C * 3 ^ N, N, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num)), ?_⟩
  intro p M hM hp hR' hα
  have hmem : p ∈ comparisonDomain := ⟨M, hM, hp, hR', hα⟩
  have hW : weight p ≤ 3 * M := by
    obtain ⟨_, hRi, _⟩ := reciprocal_denominator_bounds hM hp hR' hα
    change 1 + ‖p‖ + |(p.1 0)⁻¹| ≤ 3 * M
    linarith only [hM, hp, hRi]
  refine (hb p hmem).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_weight p)) hW N) (zero_le_one.trans hC)

end AcousticJetParameters

end NLW
