module

public import NLW.Scalar.AbsoluteConvolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Time derivatives of a convolution with a fixed kernel

An integrable kernel commutes with time differentiation on an open time set
where the time derivatives of the profile are continuous and uniformly bounded.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped Topology

/-- A real scalar multiplying the second profile factors out of complex convolution. -/
@[simp] theorem complexConvolution_smul_right (r : ℝ) (K p : Space → ℂ) :
    complexConvolution K (r • p) = r • complexConvolution K p := by
  funext x
  simp only [complexConvolution, Pi.smul_apply, mul_smul_comm, integral_smul]

/-- At every time in an open set and every spatial point, iterated time derivatives
pass through convolution with a fixed integrable kernel. The uniform bounds may
depend on the differentiation order. -/
theorem iteratedDeriv_complexConvolution {s : Set ℝ} (hs : IsOpen s)
    {K : Space → ℂ} (hK : Integrable K) {p : ℝ → Space → ℂ}
    (hp : ∀ y, ContDiffOn ℝ ⊤ (fun b => p b y) s)
    (hcont : ∀ i : ℕ, ContinuousOn
      (fun z : ℝ × Space => iteratedDeriv i (fun b => p b z.2) z.1) (s ×ˢ univ))
    (hbound : ∀ i : ℕ, ∃ C : ℝ, ∀ a ∈ s, ∀ y, ‖iteratedDeriv i (fun b => p b y) a‖ ≤ C)
    (i : ℕ) {a : ℝ} (ha : a ∈ s) (x : Space) :
    iteratedDeriv i (fun b => complexConvolution K (p b) x) a =
      complexConvolution K (fun y => iteratedDeriv i (fun b => p b y) a) x := by
  let d (j : ℕ) (b : ℝ) (y : Space) := iteratedDeriv j (fun t => p t y) b
  have hmeas (j : ℕ) (b : ℝ) (hb : b ∈ s) :
      AEStronglyMeasurable (fun y => K y * d j b (x - y)) volume := by
    have hslice : Continuous (fun y : Space => d j b (x - y)) := by
      rw [← continuousOn_univ]
      exact (hcont j).comp (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn
        (fun y _ => ⟨hb, mem_univ (x - y)⟩)
    exact hK.aestronglyMeasurable.mul hslice.aestronglyMeasurable
  have hstep (j : ℕ) (b : ℝ) (hb : b ∈ s) :
      HasDerivAt (fun t => complexConvolution K (d j t) x)
        (complexConvolution K (d (j + 1) b) x) b := by
    obtain ⟨C, hC⟩ := hbound j
    obtain ⟨D, hD⟩ := hbound (j + 1)
    have hnorm {k : ℕ} {B : ℝ} {t : ℝ}
        (hB : ∀ y, ‖d k t y‖ ≤ B) (y : Space) :
        ‖K y * d k t (x - y)‖ ≤ ‖K y‖ * B := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB (x - y)) (norm_nonneg _)
    have hint : Integrable (fun y => K y * d j b (x - y)) :=
      (hK.norm.mul_const C).mono' (hmeas j b hb)
        (Eventually.of_forall (hnorm (hC b hb)))
    have hnear : ∀ᶠ t in 𝓝 b, t ∈ s := hs.mem_nhds hb
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hs.mem_nhds hb)
      (hnear.mono (fun t ht => hmeas j t ht)) hint (hmeas (j + 1) b hb)
      (Eventually.of_forall (fun y t ht => hnorm (hD t ht) y)) (hK.norm.mul_const D)
      (Eventually.of_forall fun y t ht => by
        have hd := (hp (x - y)).differentiableOn_iteratedDerivWithin
          (m := j) (by simp) hs.uniqueDiffOn
        have hd' := (hd.congr (iteratedDerivWithin_of_isOpen hs).symm t ht).differentiableAt
          (hs.mem_nhds ht)
        have hderiv : HasDerivAt (fun r => d j r (x - y)) (d (j + 1) t (x - y)) t := by
          simpa only [d, iteratedDeriv_succ] using hd'.hasDerivAt
        exact hderiv.const_mul (K y))).2
  change iteratedDeriv i (fun b => complexConvolution K (p b) x) a = complexConvolution K (d i a) x
  induction i generalizing a with
  | zero =>
    simp only [d, iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun t => complexConvolution K (p t) x)
        =ᶠ[𝓝 a] fun t => complexConvolution K (d j t) x :=
      (show ∀ᶠ t in 𝓝 a, t ∈ s from hs.mem_nhds ha).mono (fun t ht => ih ht)
    exact ((hstep j a ha).congr_of_eventuallyEq heq).deriv

end NLW
