module

public import NLW.Radial.PhysicalBallEllipticJets

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local Sobolev estimates in Cartesian ball charts

Apply the frozen principal-part estimate to a smooth cutoff product. Nested
balls then recover spatial jets of smooth solutions, and integration by parts
identifies their strong local limits as weak derivatives.
-/

public section

open Filter MeasureTheory Metric Set
open Function
open scoped ContDiff ENNReal InnerProductSpace LineDeriv RealInnerProductSpace SchwartzMap Topology

namespace NLW

/-- The derivative in a constant chart direction, acting on functions. -/
@[expose] noncomputable def ballChartDerivative {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : X) (u : X → F) : X → F :=
  fun x ↦ fderiv ℝ u x v

/-- Constant chart directions preserve smoothness. -/
theorem contDiff_ballChartDerivative {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : X) {u : X → F} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (ballChartDerivative v u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

/-- Differentiation in a chart direction preserves a closed support bound. -/
theorem tsupport_ballChartDerivative_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : Space) (u : Space → F) :
    tsupport (ballChartDerivative v u) ⊆ tsupport u :=
  tsupport_fderiv_apply_subset ℝ v

private theorem ballChartDerivative_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : X) {u v : X → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ballChartDerivative p (u * v) = u * ballChartDerivative p v + ballChartDerivative p u * v := by
  funext x
  have hu' := hu.differentiable (by simp) x
  have hv' := hv.differentiable (by simp) x
  change fderiv ℝ (u * v) x p = _
  rw [fderiv_mul hu' hv']
  simp only [ballChartDerivative, add_apply, smul_apply,
    Pi.add_apply, Pi.mul_apply, smul_eq_mul]
  rw [mul_comm (v x)]

/-- The cutoff commutator of a pair of constant chart derivatives has only
first derivatives of the field. -/
theorem ballChartDerivative_cutoff_commutator (p q : Space) {χ u : Space → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u) :
    ballChartDerivative p (ballChartDerivative q (χ * u)) =
      χ * ballChartDerivative p (ballChartDerivative q u) +
        (ballChartDerivative p χ * ballChartDerivative q u +
          ballChartDerivative q χ * ballChartDerivative p u +
          ballChartDerivative p (ballChartDerivative q χ) * u) := by
  have hχq := contDiff_ballChartDerivative q hχ
  have huq := contDiff_ballChartDerivative q hu
  rw [ballChartDerivative_mul q hχ hu]
  have hs : ballChartDerivative p
      (χ * ballChartDerivative q u + ballChartDerivative q χ * u) =
      ballChartDerivative p (χ * ballChartDerivative q u) +
        ballChartDerivative p (ballChartDerivative q χ * u) := by
    funext x
    change fderiv ℝ (_ + _) x p = _
    have ha : DifferentiableAt ℝ (χ * ballChartDerivative q u) x :=
      (hχ.mul huq).differentiable (by simp) x
    have hb : DifferentiableAt ℝ (ballChartDerivative q χ * u) x :=
      (hχq.mul hu).differentiable (by simp) x
    rw [fderiv_add ha hb]
    rfl
  rw [hs, ballChartDerivative_mul p hχ huq, ballChartDerivative_mul p hχq hu]
  abel

/-- The variable-coefficient spatial principal part in a constant frame. -/
@[expose] noncomputable def ballChartPrincipal {ι : Type*} [Fintype ι]
    (b : ι → Space → ℝ) (e d : ι → Space) (u : Space → ℂ) (x : Space) : ℂ :=
  ∑ i, (b i x : ℂ) * ballChartDerivative (e i) (ballChartDerivative (d i) u) x

/-- Expanding the cutoff commutator for the whole spatial principal part gives
the cut-off source and terms with at most one spatial derivative of the field. -/
theorem ballChartPrincipal_cutoff_eq {ι : Type*} [Fintype ι]
    (b : ι → Space → ℝ) (e d : ι → Space) {χ u : Space → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u) (x : Space) :
    ballChartPrincipal b e d (χ * u) x =
      χ x * ballChartPrincipal b e d u x +
        ∑ i, (b i x : ℂ) *
          (ballChartDerivative (e i) χ x * ballChartDerivative (d i) u x +
            ballChartDerivative (d i) χ x * ballChartDerivative (e i) u x +
            ballChartDerivative (e i) (ballChartDerivative (d i) χ) x * u x) := by
  simp only [ballChartPrincipal, ballChartDerivative_cutoff_commutator _ _ hχ hu, Pi.add_apply,
    Pi.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem memLp_ballChartPrincipal {ι : Type*} [Fintype ι]
    (b : ι → Space → ℝ) (e d : ι → Space) (hb : ∀ i, Continuous (b i))
    {u : Space → ℂ} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    MemLp (ballChartPrincipal b e d u) 2 (volume : Measure Space) := by
  unfold ballChartPrincipal
  apply memLp_finsetSum Finset.univ
  intro i _
  have hD := contDiff_ballChartDerivative (e i) (contDiff_ballChartDerivative (d i) hu)
  have hS : HasCompactSupport (ballChartDerivative (e i) (ballChartDerivative (d i) u)) :=
    (hs.fderiv_apply ℝ (d i)).fderiv_apply ℝ (e i)
  exact (Complex.continuous_ofReal.comp (hb i)).mul hD.continuous
    |>.memLp_of_hasCompactSupport hS.mul_left

/-- Apply the frozen-chart estimate to the product of a smooth cutoff and a
smooth field. The right side is the localized principal part of the field plus
the explicitly expanded first-order commutator. -/
theorem sum_localized_second_ballChartDerivative_le {ι : Type*} [Fintype ι]
    (b : ι → Space → ℝ) (e d : ι → Space) (z : Space) {R B ell : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hell : 0 < ell)
    (hpos : ∀ ξ : Space, ell * ‖ξ‖ ^ 2 ≤ ∑ i, b i z * ⟪ξ, e i⟫ * ⟪ξ, d i⟫)
    (he : ∀ i, ‖e i‖ ≤ 1) (hd : ∀ i, ‖d i‖ ≤ 1)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hb' : ∀ i, ∀ x ∈ closedBall z R, ‖fderiv ℝ (b i) x‖ ≤ B)
    {χ u : Space → ℂ} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u)
    (hs : tsupport χ ⊆
      closedBall z (min R (ell / (2 * ((Fintype.card ι : ℝ) + 1) * B)))) :
    (∑ i, (eLpNorm (ballChartDerivative (e i) (ballChartDerivative (d i) (χ * u)))
      2 (volume : Measure Space)).toReal) ≤
      (2 * (Fintype.card ι : ℝ) / ell) *
        (eLpNorm (fun x ↦ χ x * ballChartPrincipal b e d u x +
          ∑ i, (b i x : ℂ) *
            (ballChartDerivative (e i) χ x * ballChartDerivative (d i) u x +
              ballChartDerivative (d i) χ x * ballChartDerivative (e i) u x +
              ballChartDerivative (e i) (ballChartDerivative (d i) χ) x * u x))
          2 (volume : Measure Space)).toReal := by
  have hcs : HasCompactSupport χ :=
    (isCompact_closedBall z _).of_isClosed_subset (isClosed_tsupport _) hs
  let f := hcs.mul_right.toSchwartzMap (hχ.mul hu)
  have hf : (f : Space → ℂ) = χ * u := rfl
  let P := ballChartPrincipal b e d (χ * u)
  have hP : MemLp P 2 (volume : Measure Space) :=
    memLp_ballChartPrincipal b e d (fun i ↦ (hb i).continuous) (hχ.mul hu) hcs.mul_right
  have hDD (i : ι) :
      ⇑(∂_{e i} (∂_{d i} f) : 𝓢(Space, ℂ)) =
        ballChartDerivative (e i) (ballChartDerivative (d i) (χ * u)) := by
    have hD : ⇑(∂_{d i} f : 𝓢(Space, ℂ)) = ballChartDerivative (d i) (χ * u) := by
      funext x
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hf]
      rfl
    funext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hD]
    rfl
  have h := sum_norm_second_lineDeriv_le_on_frozen_chart b e d z hR hB hell hpos he hd
    (fun i x _ ↦ (hb i).differentiable (by simp) x) hb' f (hP.toLp P) (by
      filter_upwards [hP.coeFn_toLp] with x hx
      simpa only [P, ballChartPrincipal, ← hDD] using hx) (by
      intro x i hx
      apply hs
      apply tsupport_mul_subset_left (g := u)
      change x ∈ tsupport (χ * u)
      rw [← hf]
      apply (SchwartzMap.tsupport_lineDerivOp_subset (d i) f)
      apply (SchwartzMap.tsupport_lineDerivOp_subset (e i) (∂_{d i} f))
      exact subset_tsupport _ hx)
  rw [Lp.norm_toLp] at h
  have hn (i : ι) :
      ‖(∂_{e i} (∂_{d i} f)).toLp 2 (volume : Measure Space)‖ =
        (eLpNorm (ballChartDerivative (e i) (ballChartDerivative (d i) (χ * u)))
          2 (volume : Measure Space)).toReal := by
    rw [SchwartzMap.norm_toLp, hDD]
  simp_rw [hn] at h
  have hPeq : P = _ := funext (ballChartPrincipal_cutoff_eq b e d hχ hu)
  rw [← hPeq]
  exact h

/-- The unweighted spatial L² norm on a Cartesian chart subset. -/
@[expose] noncomputable def ballChartL2Norm (S : Set Space) (u : Space → ℂ) : ℝ :=
  (eLpNorm u 2 ((volume : Measure Space).restrict S)).toReal

private theorem memLp_ballChart_of_isCompact {S : Set Space} (hS : IsCompact S)
    {u : Space → ℂ} (hu : Continuous u) :
    MemLp u 2 ((volume : Measure Space).restrict S) := by
  let : IsFiniteMeasure ((volume : Measure Space).restrict S) :=
    isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hu.continuousOn
  exact MemLp.of_bound hu.aestronglyMeasurable C ((ae_restrict_mem hS.measurableSet).mono hC)

private theorem toReal_eLpNorm_add_le {μ : Measure Space} {u v : Space → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (eLpNorm (u + v) 2 μ).toReal ≤ (eLpNorm u 2 μ).toReal + (eLpNorm v 2 μ).toReal := by
  rw [← ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

private theorem toReal_eLpNorm_sum_le {ι : Type*} {μ : Measure Space} (s : Finset ι)
    (f : ι → Space → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    (eLpNorm (∑ i ∈ s, f i) 2 μ).toReal ≤ ∑ i ∈ s, (eLpNorm (f i) 2 μ).toReal := by
  have hn : ∀ i ∈ s, eLpNorm (f i) 2 μ ≠ ⊤ := fun i hi ↦ (hf i hi).eLpNorm_ne_top
  rw [← ENNReal.toReal_sum hn]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hn) (eLpNorm_sum_le (by norm_num))

private theorem toReal_eLpNorm_mul_le_of_tsupport_subset {S : Set Space} (hS : IsCompact S)
    {a u : Space → ℂ} (ha : Continuous a) (hu : Continuous u)
    (hs : tsupport a ⊆ S) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ S, ‖a x‖ ≤ M) :
    (eLpNorm (a * u) 2 (volume : Measure Space)).toReal ≤ M * ballChartL2Norm S u := by
  have hp := memLp_ballChart_of_isCompact hS hu
  have hh : eLpNorm (a * u) 2 (volume : Measure Space) ≤
      ENNReal.ofReal M * eLpNorm (S.indicator u) 2 (volume : Measure Space) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ha.mul hu).aestronglyMeasurable _ 2
    filter_upwards with x
    by_cases hx : x ∈ S
    · rw [Pi.mul_apply, norm_mul, indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    · have hax : a x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))
      simp only [Pi.mul_apply, hax, zero_mul, norm_zero, indicator_of_notMem hx, mul_zero, le_rfl]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.measurableSet.nullMeasurableSet] at hh
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.eLpNorm_ne_top) hh
  simpa only [ballChartL2Norm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] using this

private theorem ballChartDerivative_eventuallyEq {u v : Space → ℂ} {x : Space}
    (h : u =ᶠ[𝓝 x] v) (p : Space) :
    ballChartDerivative p u =ᶠ[𝓝 x] ballChartDerivative p v :=
  h.fderiv.mono fun _ hy ↦ congrArg (fun L : Space →L[ℝ] ℂ ↦ L p) hy

/-- On an open set where the cutoff is one, the uncut field has the same
second derivatives as the cutoff product, and its local norms are bounded
by the global norms of those cutoff derivatives. -/
theorem ballChartL2Norm_second_le_cutoff {U : Set Space} (hU : IsOpen U)
    {χ u : Space → ℂ} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport χ) (hone : ∀ x ∈ U, χ x = 1) (p q : Space) :
    ballChartL2Norm U (ballChartDerivative p (ballChartDerivative q u)) ≤
      (eLpNorm (ballChartDerivative p (ballChartDerivative q (χ * u)))
        2 (volume : Measure Space)).toReal := by
  let v := ballChartDerivative p (ballChartDerivative q (χ * u))
  have hv : MemLp v 2 (volume : Measure Space) :=
    (contDiff_ballChartDerivative p (contDiff_ballChartDerivative q (hχ.mul hu))).continuous
      |>.memLp_of_hasCompactSupport ((hs.mul_right.fderiv_apply ℝ q).fderiv_apply ℝ p)
  have heq : v =ᵐ[(volume : Measure Space).restrict U]
      ballChartDerivative p (ballChartDerivative q u) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have hUx : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
    have hh : χ * u =ᶠ[𝓝 x] u := hUx.mono fun y hy ↦ by
      simp only [Pi.mul_apply, hone y hy, one_mul]
    exact (ballChartDerivative_eventuallyEq (ballChartDerivative_eventuallyEq hh q) p).eq_of_nhds
  unfold ballChartL2Norm
  rw [← eLpNorm_congr_ae heq]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_measure v Measure.restrict_le_self)

private theorem memLp_mul_of_tsupport_subset {S : Set Space} (hS : IsCompact S)
    {a u : Space → ℂ} (ha : Continuous a) (hu : Continuous u) (hs : tsupport a ⊆ S) :
    MemLp (a * u) 2 (volume : Measure Space) := by
  have hc : HasCompactSupport a := hS.of_isClosed_subset (isClosed_tsupport _) hs
  exact (ha.mul hu).memLp_of_hasCompactSupport hc.mul_right

/-- On nested chart domains, the interior Hessian is controlled by the
principal part on the outer domain and the field and its first derivatives
there. The coefficient and cutoff bounds are taken only on the outer domain. -/
theorem sum_ballChartL2Norm_second_le {ι : Type*} [Fintype ι]
    (b : ι → Space → ℝ) (e d : ι → Space) (z : Space) {R B ell : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hell : 0 < ell)
    (hpos : ∀ ξ : Space, ell * ‖ξ‖ ^ 2 ≤ ∑ i, b i z * ⟪ξ, e i⟫ * ⟪ξ, d i⟫)
    (he : ∀ i, ‖e i‖ ≤ 1) (hd : ∀ i, ‖d i‖ ≤ 1)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hb' : ∀ i, ∀ x ∈ closedBall z R, ‖fderiv ℝ (b i) x‖ ≤ B)
    {S U : Set Space} (hS : IsCompact S) (hU : IsOpen U)
    {χ u : Space → ℂ} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u)
    (hs : tsupport χ ⊆ S)
    (hsR : S ⊆ closedBall z (min R (ell / (2 * ((Fintype.card ι : ℝ) + 1) * B))))
    (hone : ∀ x ∈ U, χ x = 1)
    {M : ℝ} (hM : 0 ≤ M) (hχM : ∀ x ∈ S, ‖χ x‖ ≤ M)
    (hbc : ∀ i, ∀ x ∈ S, |b i x| ≤ M)
    (hχe : ∀ i, ∀ x ∈ S, ‖ballChartDerivative (e i) χ x‖ ≤ M)
    (hχd : ∀ i, ∀ x ∈ S, ‖ballChartDerivative (d i) χ x‖ ≤ M)
    (hχed : ∀ i, ∀ x ∈ S,
      ‖ballChartDerivative (e i) (ballChartDerivative (d i) χ) x‖ ≤ M) :
    (∑ i, ballChartL2Norm U (ballChartDerivative (e i) (ballChartDerivative (d i) u))) ≤
      (2 * (Fintype.card ι : ℝ) / ell) *
        (M * ballChartL2Norm S (ballChartPrincipal b e d u) +
          ∑ i : ι, (M * M * ballChartL2Norm S (ballChartDerivative (d i) u) +
            M * M * ballChartL2Norm S (ballChartDerivative (e i) u) +
            M * M * ballChartL2Norm S u)) := by
  let c (i : ι) (x : Space) : ℂ := b i x
  have hc (i : ι) : Continuous (c i) := Complex.continuous_ofReal.comp (hb i).continuous
  have hP : Continuous (ballChartPrincipal b e d u) := by
    unfold ballChartPrincipal
    exact continuous_finsetSum _ fun i _ ↦ (hc i).mul
      (contDiff_ballChartDerivative (e i) (contDiff_ballChartDerivative (d i) hu)).continuous
  have hL (i : ι) {a v : Space → ℂ}
      (ha : Continuous a) (hv : Continuous v) (hsa : tsupport a ⊆ S)
      (haM : ∀ x ∈ S, ‖a x‖ ≤ M) :
      MemLp ((c i * a) * v) 2 (volume : Measure Space) ∧
        (eLpNorm ((c i * a) * v) 2 (volume : Measure Space)).toReal ≤
          M * M * ballChartL2Norm S v := by
    have hs' : tsupport (c i * a) ⊆ S := tsupport_mul_subset_right.trans hsa
    refine ⟨memLp_mul_of_tsupport_subset hS ((hc i).mul ha) hv hs', ?_⟩
    apply toReal_eLpNorm_mul_le_of_tsupport_subset hS ((hc i).mul ha) hv hs' (mul_nonneg hM hM)
    intro x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (by simpa only [c, Complex.norm_real, Real.norm_eq_abs] using hbc i x hx)
      (haM x hx) (norm_nonneg _) hM
  let T₁ (i : ι) := (c i * ballChartDerivative (e i) χ) * ballChartDerivative (d i) u
  let T₂ (i : ι) := (c i * ballChartDerivative (d i) χ) * ballChartDerivative (e i) u
  let T₃ (i : ι) := (c i * ballChartDerivative (e i) (ballChartDerivative (d i) χ)) * u
  have h₁ (i : ι) := hL i (contDiff_ballChartDerivative (e i) hχ).continuous
    (contDiff_ballChartDerivative (d i) hu).continuous
    ((tsupport_ballChartDerivative_subset (e i) χ).trans hs) (hχe i)
  have h₂ (i : ι) := hL i (contDiff_ballChartDerivative (d i) hχ).continuous
    (contDiff_ballChartDerivative (e i) hu).continuous
    ((tsupport_ballChartDerivative_subset (d i) χ).trans hs) (hχd i)
  have h₃ (i : ι) := hL i
    (contDiff_ballChartDerivative (e i) (contDiff_ballChartDerivative (d i) hχ)).continuous
    hu.continuous ((tsupport_ballChartDerivative_subset (e i) (ballChartDerivative (d i) χ)).trans
      ((tsupport_ballChartDerivative_subset (d i) χ).trans hs)) (hχed i)
  have hT (i : ι) : MemLp (T₁ i + T₂ i + T₃ i) 2 (volume : Measure Space) :=
    ((h₁ i).1.add (h₂ i).1).add (h₃ i).1
  have hbound (i : ι) :
      (eLpNorm (T₁ i + T₂ i + T₃ i) 2 (volume : Measure Space)).toReal ≤
        M * M * ballChartL2Norm S (ballChartDerivative (d i) u) +
          M * M * ballChartL2Norm S (ballChartDerivative (e i) u) +
          M * M * ballChartL2Norm S u :=
    (toReal_eLpNorm_add_le ((h₁ i).1.add (h₂ i).1) (h₃ i).1).trans
      (add_le_add ((toReal_eLpNorm_add_le (h₁ i).1 (h₂ i).1).trans
        (add_le_add (h₁ i).2 (h₂ i).2)) (h₃ i).2)
  have heq :
      (fun x ↦ χ x * ballChartPrincipal b e d u x +
        ∑ i, (b i x : ℂ) *
          (ballChartDerivative (e i) χ x * ballChartDerivative (d i) u x +
            ballChartDerivative (d i) χ x * ballChartDerivative (e i) u x +
            ballChartDerivative (e i) (ballChartDerivative (d i) χ) x * u x)) =
        χ * ballChartPrincipal b e d u + ∑ i, (T₁ i + T₂ i + T₃ i) := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, T₁, T₂, T₃, c]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcut := sum_localized_second_ballChartDerivative_le b e d z hR hB hell hpos he hd
    hb hb' hχ hu (hs.trans hsR)
  rw [heq] at hcut
  calc
    _ ≤ ∑ i, (eLpNorm (ballChartDerivative (e i) (ballChartDerivative (d i) (χ * u)))
        2 (volume : Measure Space)).toReal := Finset.sum_le_sum fun i _ ↦
          ballChartL2Norm_second_le_cutoff hU hχ hu
            (hS.of_isClosed_subset (isClosed_tsupport _) hs) hone (e i) (d i)
    _ ≤ _ := hcut.trans (mul_le_mul_of_nonneg_left
      ((toReal_eLpNorm_add_le (memLp_mul_of_tsupport_subset hS hχ.continuous hP hs)
        (memLp_finsetSum' Finset.univ fun i _ ↦ hT i)).trans (add_le_add
        (toReal_eLpNorm_mul_le_of_tsupport_subset hS hχ.continuous hP hs hM hχM)
        ((toReal_eLpNorm_sum_le Finset.univ _ fun i _ ↦ hT i).trans
          (Finset.sum_le_sum fun i _ ↦ hbound i))))
      (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hell.le))

section DirectionalJets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Constant chart directions commute on smooth functions, including when one
direction is spatial and the other is an angle direction on a product chart. -/
theorem ballChartDerivative_comm (p q : X) {u : X → ℂ} (hu : ContDiff ℝ ∞ u) :
    ballChartDerivative p (ballChartDerivative q u) =
      ballChartDerivative q (ballChartDerivative p u) := by
  funext x
  have hDu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hcalc (v w : X) :
      ballChartDerivative v (ballChartDerivative w u) x = fderiv ℝ (fderiv ℝ u) x v w := by
    unfold ballChartDerivative
    rw [fderiv_clm_apply hDu (differentiableAt_const w)]
    simp
  rw [hcalc, hcalc]
  exact hu.contDiffAt.isSymmSndFDerivAt (by simp) p q

/-- A word of constant directional derivatives, with the outermost derivative
at the head of the word. -/
@[expose] noncomputable def ballChartJet : List X → (X → ℂ) → (X → ℂ)
  | [], u => u
  | p :: ps, u => ballChartDerivative p (ballChartJet ps u)

/-- Each directional jet of a smooth field is smooth. -/
theorem contDiff_ballChartJet (ps : List X) {u : X → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (ballChartJet ps u) := by
  induction ps with
  | nil => exact hu
  | cons p ps ih => exact contDiff_ballChartDerivative p ih

/-- A distinguished angle or time derivative can be taken before a whole
spatial word. -/
theorem ballChartJet_derivative_comm (ps : List X) (p : X) {u : X → ℂ}
    (hu : ContDiff ℝ ∞ u) :
    ballChartJet ps (ballChartDerivative p u) = ballChartDerivative p (ballChartJet ps u) := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    change ballChartDerivative q (ballChartJet qs (ballChartDerivative p u)) =
      ballChartDerivative p (ballChartDerivative q (ballChartJet qs u))
    rw [ih, ballChartDerivative_comm q p (contDiff_ballChartJet qs hu)]

/-- Mixed terms use one angle derivative of a spatial derivative, and the
pure time term uses one angle derivative of the distinguished time derivative. -/
theorem ballChartJet_mixed_pure_time (ps : List X) (a q : X) {u : X → ℂ}
    (hu : ContDiff ℝ ∞ u) :
    ballChartJet ps (ballChartDerivative q (ballChartDerivative a u)) =
      ballChartJet (ps ++ [a]) (ballChartDerivative q u) ∧
    ballChartJet ps (ballChartDerivative a (ballChartDerivative a u)) =
      ballChartJet (ps ++ [a]) (ballChartDerivative a u) := by
  have happ (v : X → ℂ) : ballChartJet (ps ++ [a]) v =
      ballChartJet ps (ballChartDerivative a v) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      exact congrArg (ballChartDerivative p) ih
  rw [happ, happ, ballChartDerivative_comm q a hu]
  exact ⟨rfl, rfl⟩

end DirectionalJets

/-- The L² realization of a continuous field on a compact chart subset. -/
noncomputable def ballChartToL2 {S : Set Space} (hS : IsCompact S)
    (u : Space → ℂ) (hu : Continuous u) : Lp ℂ 2 ((volume : Measure Space).restrict S) :=
  (memLp_ballChart_of_isCompact hS hu).toLp u

/-- The distance between two chart realizations is the local norm of their
pointwise difference. -/
theorem dist_ballChartToL2 {S : Set Space} (hS : IsCompact S)
    {u v : Space → ℂ} (hu : Continuous u) (hv : Continuous v) :
    dist (ballChartToL2 hS u hu) (ballChartToL2 hS v hv) = ballChartL2Norm S (u - v) := by
  rw [dist_eq_norm, ballChartToL2, ballChartToL2, ← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

private theorem ballChartToL2_inner {S : Set Space} (hS : IsCompact S)
    {u v : Space → ℂ} (hu : Continuous u) (hv : Continuous v) :
    inner ℂ (ballChartToL2 hS u hu) (ballChartToL2 hS v hv) =
      ∫ x in S, inner ℂ (u x) (v x) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_ballChart_of_isCompact hS hu).coeFn_toLp,
    (memLp_ballChart_of_isCompact hS hv).coeFn_toLp] with x hx hy
  change (ballChartToL2 hS u hu) x = u x at hx
  change (ballChartToL2 hS v hv) x = v x at hy
  rw [hx, hy]

/-- Local integration by parts for smooth fields tested by functions supported
in the compact chart subset. -/
theorem ballChartToL2_inner_derivative {S : Set Space} (hS : IsCompact S)
    (p : Space) {u φ : Space → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ S) :
    inner ℂ (ballChartToL2 hS φ hφ.continuous)
      (ballChartToL2 hS (ballChartDerivative p u) (contDiff_ballChartDerivative p hu).continuous) =
    -inner ℂ
      (ballChartToL2 hS (ballChartDerivative p φ) (contDiff_ballChartDerivative p hφ).continuous)
      (ballChartToL2 hS u hu.continuous) := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have hB (x y : ℂ) : B x y = inner ℂ x y := by
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, ContinuousLinearMap.mul_apply', RCLike.inner_apply']
  have hc {a b : Space → ℂ} (ha : Continuous a) (hb : Continuous b)
      (hs' : tsupport a ⊆ S) : Integrable (fun x ↦ B (a x) (b x)) (volume : Measure Space) := by
    have ha' : HasCompactSupport a := hS.of_isClosed_subset (isClosed_tsupport _) hs'
    apply ((B.continuous.comp ha).clm_apply hb).integrable_of_hasCompactSupport
    apply ha'.mono'
    intro x hx
    apply subset_tsupport _
    intro hax
    exact hx (by simp [hax])
  have he {a b : Space → ℂ} (hs' : tsupport a ⊆ S) :
      ∫ x in S, inner ℂ (a x) (b x) = ∫ x, inner ℂ (a x) (b x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs' h)), inner_zero_left]
  have hDφ := contDiff_ballChartDerivative p hφ
  have hDu := contDiff_ballChartDerivative p hu
  have hDs := (tsupport_ballChartDerivative_subset p φ).trans hs
  rw [ballChartToL2_inner, ballChartToL2_inner, he hs, he hDs]
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := B) (v := p) (hc hDφ.continuous hu.continuous hDs)
    (hc hφ.continuous hDu.continuous hs) (hc hφ.continuous hu.continuous hs)
    (fun x _ ↦ hφ.differentiable (by simp) x) (fun x _ ↦ hu.differentiable (by simp) x)
  simpa only [hB, ballChartDerivative] using h

/-- Testing identifies the limit of smooth directional jets with the
distributional derivative of the preceding L² limit on the chart. -/
theorem ballChartToL2_inner_of_tendsto_derivative {S : Set Space} (hS : IsCompact S)
    (p : Space) {u : ℕ → Space → ℂ} (hu : ∀ n, ContDiff ℝ ∞ (u n))
    {U V : Lp ℂ 2 ((volume : Measure Space).restrict S)}
    (huL : Tendsto (fun n ↦ ballChartToL2 hS (u n) (hu n).continuous) atTop (𝓝 U))
    (hvL : Tendsto (fun n ↦ ballChartToL2 hS (ballChartDerivative p (u n))
      (contDiff_ballChartDerivative p (hu n)).continuous) atTop (𝓝 V))
    {φ : Space → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ S) :
    inner ℂ (ballChartToL2 hS φ hφ.continuous) V =
      -inner ℂ
        (ballChartToL2 hS (ballChartDerivative p φ) (contDiff_ballChartDerivative p hφ).continuous)
        U := by
  exact tendsto_nhds_unique
    ((tendsto_const_nhds.inner hvL).congr fun n ↦ ballChartToL2_inner_derivative hS p (hu n) hφ hs)
    (tendsto_const_nhds.inner huL).neg

/-- The constant directional derivative is linear on differences of smooth fields. -/
theorem ballChartDerivative_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : X) {u v : X → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ballChartDerivative p (u - v) = ballChartDerivative p u - ballChartDerivative p v := by
  funext x
  change fderiv ℝ (u - v) x p = _
  rw [fderiv_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  rfl

/-- The spatial principal part is linear on differences of smooth fields. -/
theorem ballChartPrincipal_sub {ι : Type*} [Fintype ι]
    (b : ι → Space → ℝ) (e d : ι → Space) {u v : Space → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ballChartPrincipal b e d (u - v) =
      ballChartPrincipal b e d u - ballChartPrincipal b e d v := by
  funext x
  simp only [ballChartPrincipal, ballChartDerivative_sub _ hu hv,
    ballChartDerivative_sub _ (contDiff_ballChartDerivative _ hu)
      (contDiff_ballChartDerivative _ hv), Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem ballChartL2Norm_mono {K U S : Set Space} (hS : IsCompact S)
    (hKU : K ⊆ U) (hUS : U ⊆ S) {u : Space → ℂ} (hu : Continuous u) :
    ballChartL2Norm K u ≤ ballChartL2Norm U u := by
  unfold ballChartL2Norm
  exact ENNReal.toReal_mono
    ((memLp_ballChart_of_isCompact hS hu).mono_measure
      (Measure.restrict_mono hUS le_rfl)).eLpNorm_ne_top
    (eLpNorm_mono_measure u (Measure.restrict_mono hKU le_rfl))

/-- Applying the nested-cutoff estimate to differences produces strongly
converging second spatial derivatives on each compact inner chart. The
inputs are Cauchy data for the full spatial right side and for zeroth and
first derivatives on the outer chart. -/
theorem exists_ballChartToL2_second_limit {ι : Type*} [Fintype ι]
    (b : ι → Space → ℝ) (e d : ι → Space) (z : Space) {R B ell : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hell : 0 < ell)
    (hpos : ∀ ξ : Space, ell * ‖ξ‖ ^ 2 ≤ ∑ i, b i z * ⟪ξ, e i⟫ * ⟪ξ, d i⟫)
    (he : ∀ i, ‖e i‖ ≤ 1) (hd : ∀ i, ‖d i‖ ≤ 1)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hb' : ∀ i, ∀ x ∈ closedBall z R, ‖fderiv ℝ (b i) x‖ ≤ B)
    {S U K : Set Space} (hS : IsCompact S) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {χ : Space → ℂ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ S)
    (hsR : S ⊆ closedBall z (min R (ell / (2 * ((Fintype.card ι : ℝ) + 1) * B))))
    (hone : ∀ x ∈ U, χ x = 1)
    {M : ℝ} (hM : 0 ≤ M) (hχM : ∀ x ∈ S, ‖χ x‖ ≤ M)
    (hbc : ∀ i, ∀ x ∈ S, |b i x| ≤ M)
    (hχe : ∀ i, ∀ x ∈ S, ‖ballChartDerivative (e i) χ x‖ ≤ M)
    (hχd : ∀ i, ∀ x ∈ S, ‖ballChartDerivative (d i) χ x‖ ≤ M)
    (hχed : ∀ i, ∀ x ∈ S,
      ‖ballChartDerivative (e i) (ballChartDerivative (d i) χ) x‖ ≤ M)
    {u : ℕ → Space → ℂ} (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (h₀ : CauchySeq fun n ↦ ballChartToL2 hS (u n) (hu n).continuous)
    (h₁e : ∀ i, CauchySeq fun n ↦ ballChartToL2 hS (ballChartDerivative (e i) (u n))
      (contDiff_ballChartDerivative (e i) (hu n)).continuous)
    (h₁d : ∀ i, CauchySeq fun n ↦ ballChartToL2 hS (ballChartDerivative (d i) (u n))
      (contDiff_ballChartDerivative (d i) (hu n)).continuous)
    (hP : Tendsto (fun n : ℕ × ℕ ↦
      ballChartL2Norm S (ballChartPrincipal b e d (u n.1) - ballChartPrincipal b e d (u n.2)))
      atTop (𝓝 0)) :
    ∀ i, ∃ V : Lp ℂ 2 ((volume : Measure Space).restrict K),
      Tendsto (fun n ↦ ballChartToL2 hK (ballChartDerivative (e i) (ballChartDerivative (d i) (u n)))
        (contDiff_ballChartDerivative (e i) (contDiff_ballChartDerivative (d i) (hu n))).continuous)
        atTop (𝓝 V) := by
  have hUS : U ⊆ S := fun x hx ↦ hs (subset_tsupport _ (by
    change χ x ≠ 0
    rw [hone x hx]
    exact one_ne_zero))
  have hdiff {v : ℕ → Space → ℂ} (hv : ∀ n, Continuous (v n))
      (h : CauchySeq fun n ↦ ballChartToL2 hS (v n) (hv n)) :
      Tendsto (fun n : ℕ × ℕ ↦ ballChartL2Norm S (v n.1 - v n.2)) atTop (𝓝 0) := by
    simpa only [dist_ballChartToL2 hS] using cauchySeq_iff_tendsto_dist_atTop_0.mp h
  have hA := hdiff (fun n ↦ (hu n).continuous) h₀
  have hE (i : ι) := hdiff (fun n ↦ (contDiff_ballChartDerivative (e i) (hu n)).continuous) (h₁e i)
  have hD (i : ι) := hdiff (fun n ↦ (contDiff_ballChartDerivative (d i) (hu n)).continuous) (h₁d i)
  have hlim := (hP.const_mul M).add (tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    (((hD i).const_mul (M * M)).add ((hE i).const_mul (M * M))).add (hA.const_mul (M * M)))
  simp only [mul_zero, add_zero, Finset.sum_const_zero] at hlim
  have hlim' := hlim.const_mul (2 * (Fintype.card ι : ℝ) / ell)
  rw [mul_zero] at hlim'
  intro i
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  apply squeeze_zero (fun _ ↦ dist_nonneg) _ hlim'
  intro n
  have hwn : ContDiff ℝ ∞ (u n.1 - u n.2) := (hu n.1).sub (hu n.2)
  have hest := sum_ballChartL2Norm_second_le b e d z hR hB hell hpos he hd hb hb'
    hS hU hχ hwn hs hsR hone hM hχM hbc hχe hχd hχed
  rw [dist_ballChartToL2 hK]
  rw [← ballChartDerivative_sub _ (contDiff_ballChartDerivative _ (hu n.1))
    (contDiff_ballChartDerivative _ (hu n.2)), ← ballChartDerivative_sub _ (hu n.1) (hu n.2)]
  refine (ballChartL2Norm_mono hS hKU hUS
    (contDiff_ballChartDerivative (e i) (contDiff_ballChartDerivative (d i) hwn)).continuous).trans ?_
  refine (Finset.single_le_sum (f := fun j ↦
    ballChartL2Norm U (ballChartDerivative (e j) (ballChartDerivative (d j) (u n.1 - u n.2))))
    (fun j _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans ?_
  simpa only [ballChartPrincipal_sub b e d (hu n.1) (hu n.2),
    ballChartDerivative_sub _ (hu n.1) (hu n.2), Finset.sum_apply, Pi.add_apply] using hest

section DifferentiatedEquation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem ballChartDerivative_add (p : X) {u v : X → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ballChartDerivative p (u + v) = ballChartDerivative p u + ballChartDerivative p v := by
  funext x
  change fderiv ℝ (u + v) x p = _
  rw [fderiv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  rfl

private theorem contDiff_ballChart_listSum (vs : List (X → ℂ))
    (hv : ∀ v ∈ vs, ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ vs.sum := by
  induction vs with
  | nil => exact contDiff_const
  | cons v vs ih =>
    exact (hv v List.mem_cons_self).add (ih fun w hw ↦ hv w (List.mem_cons_of_mem _ hw))

private theorem ballChartDerivative_listSum (p : X) (vs : List (X → ℂ))
    (hv : ∀ v ∈ vs, ContDiff ℝ ∞ v) :
    ballChartDerivative p vs.sum = (vs.map (ballChartDerivative p)).sum := by
  induction vs with
  | nil =>
    funext x
    change fderiv ℝ (Function.const X (0 : ℂ)) x p = 0
    rw [fderiv_const]
    rfl
  | cons v vs ih =>
    have hv' (w : X → ℂ) (hw : w ∈ vs) := hv w (List.mem_cons_of_mem _ hw)
    change ballChartDerivative p (v + vs.sum) =
      ballChartDerivative p v + (vs.map (ballChartDerivative p)).sum
    rw [ballChartDerivative_add p (hv v List.mem_cons_self) (contDiff_ballChart_listSum vs hv'), ih hv']

/-- Splittings of a directional word in the Leibniz rule in which at least one
derivative acts on the first factor. Repeated directions retain their multiplicity. -/
@[expose] def ballChartLeibnizRemainder : List X → List (List X × List X)
  | [] => []
  | p :: ps => ([p], ps) ::
      ((ballChartLeibnizRemainder ps).map (fun w ↦ (p :: w.1, w.2)) ++
        (ballChartLeibnizRemainder ps).map (fun w ↦ (w.1, p :: w.2)))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Each commutator term uses strictly fewer derivatives of the differentiated
factor. The derivative orders of the two factors add up to the original order. -/
theorem ballChartLeibnizRemainder_orders {ps : List X} {w : List X × List X}
    (hw : w ∈ ballChartLeibnizRemainder ps) :
    0 < w.1.length ∧ w.1.length + w.2.length = ps.length := by
  induction ps generalizing w with
  | nil => exact False.elim (List.not_mem_nil hw)
  | cons p ps ih =>
    simp only [ballChartLeibnizRemainder, List.mem_cons, List.mem_append, List.mem_map] at hw
    rcases hw with rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · simp [Nat.add_comm]
    · obtain ⟨_, h⟩ := ih hw
      simp only [List.length_cons]
      omega
    · obtain ⟨h₁, h₂⟩ := ih hw
      simp only [List.length_cons]
      omega

/-- The word Leibniz rule separates the sole term with an undifferentiated
coefficient from the terms with fewer derivatives of the second factor. -/
theorem ballChartJet_mul (ps : List X) {a u : X → ℂ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) :
    ballChartJet ps (a * u) =
      a * ballChartJet ps u +
        ((ballChartLeibnizRemainder ps).map
          (fun w ↦ ballChartJet w.1 a * ballChartJet w.2 u)).sum := by
  let f (w : List X × List X) := ballChartJet w.1 a * ballChartJet w.2 u
  have hf (w : List X × List X) : ContDiff ℝ ∞ (f w) :=
    (contDiff_ballChartJet _ ha).mul (contDiff_ballChartJet _ hu)
  induction ps with
  | nil => simp [ballChartJet, ballChartLeibnizRemainder]
  | cons p ps ih =>
    change ballChartDerivative p (ballChartJet ps (a * u)) = a * _ + _
    rw [ih]
    change ballChartDerivative p (a * ballChartJet ps u +
      ((ballChartLeibnizRemainder ps).map f).sum) = _
    have hfg (g : X → ℂ) (hg : g ∈ (ballChartLeibnizRemainder ps).map f) :
        ContDiff ℝ ∞ g := by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
      exact hf w
    have hat : ContDiff ℝ ∞ (a * ballChartJet ps u) := ha.mul (contDiff_ballChartJet ps hu)
    rw [ballChartDerivative_add p hat (contDiff_ballChart_listSum _ hfg),
      ballChartDerivative_mul p ha (contDiff_ballChartJet ps hu),
      ballChartDerivative_listSum p _ hfg]
    simp only [List.map_map, Function.comp_def, ballChartLeibnizRemainder, List.map_cons,
      List.map_append, List.sum_cons, List.sum_append, ballChartJet]
    let A (w : List X × List X) := ballChartDerivative p (ballChartJet w.1 a) * ballChartJet w.2 u
    let U (w : List X × List X) := ballChartJet w.1 a * ballChartDerivative p (ballChartJet w.2 u)
    have hsum (ws : List (List X × List X)) :
        (ws.map (fun w ↦ ballChartDerivative p (f w))).sum =
          (ws.map A).sum + (ws.map U).sum := by
      induction ws with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, ih, f, A, U]
        rw [ballChartDerivative_mul p (contDiff_ballChartJet w.1 ha) (contDiff_ballChartJet w.2 hu)]
        abel
    rw [hsum]
    abel

end DifferentiatedEquation

private theorem ballChartJet_sum {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (ps : List X) (u : ι → X → ℂ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    ballChartJet ps (∑ i, u i) = ∑ i, ballChartJet ps (u i) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change ballChartDerivative p (ballChartJet ps (∑ i, u i)) =
      ∑ i, ballChartDerivative p (ballChartJet ps (u i))
    rw [ih]
    funext x
    change fderiv ℝ (∑ i, ballChartJet ps (u i)) x p = _
    rw [fderiv_sum (fun i _ ↦ (contDiff_ballChartJet ps (hu i)).differentiable (by simp) x)]
    simp only [Finset.sum_apply, ballChartDerivative, sum_apply]

/-- Differentiating the principal part leaves a principal part with the same
coefficients plus products having a differentiated coefficient. Each field
factor of a product uses at most one more spatial derivative than the applied
word. -/
theorem ballChartJet_principal_eq {ι : Type*} [Fintype ι]
    (b : ι → Space → ℝ) (e d : ι → Space) (ps : List Space)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) {u : Space → ℂ} (hu : ContDiff ℝ ∞ u) :
    ballChartJet ps (ballChartPrincipal b e d u) =
      ballChartPrincipal b e d (ballChartJet ps u) +
        ∑ i, ((ballChartLeibnizRemainder ps).map (fun w ↦
          ballChartJet w.1 (fun x ↦ (b i x : ℂ)) *
            ballChartJet w.2 (ballChartDerivative (e i) (ballChartDerivative (d i) u)))).sum := by
  let c (i : ι) (x : Space) : ℂ := b i x
  let f (i : ι) := ballChartDerivative (e i) (ballChartDerivative (d i) u)
  have hc (i : ι) : ContDiff ℝ ∞ (c i) := Complex.ofRealCLM.contDiff.comp (hb i)
  have hf (i : ι) : ContDiff ℝ ∞ (f i) :=
    contDiff_ballChartDerivative _ (contDiff_ballChartDerivative _ hu)
  have h₀ : ballChartPrincipal b e d u = ∑ i, c i * f i := by
    funext x
    simp only [ballChartPrincipal, Finset.sum_apply, Pi.mul_apply, c, f]
  have h₁ : ballChartPrincipal b e d (ballChartJet ps u) = ∑ i, c i * ballChartJet ps (f i) := by
    funext x
    simp only [ballChartPrincipal, Finset.sum_apply, Pi.mul_apply, c, f]
    simp_rw [ballChartJet_derivative_comm ps (e _) (contDiff_ballChartDerivative _ hu),
      ballChartJet_derivative_comm ps (d _) hu]
  have hcf (i : ι) : ContDiff ℝ ∞ (c i * f i) := (hc i).mul (hf i)
  rw [h₀, h₁, ballChartJet_sum ps _ hcf]
  have hmul (i : ι) := ballChartJet_mul ps (hc i) (hf i)
  simp_rw [hmul, Finset.sum_add_distrib]
  rfl

/-- Compactly supported cutoffs exist for any two strictly nested positive
radii in a translated Cartesian chart. -/
theorem exists_ballChartCutoff (z : Space) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ χ : Space → ℂ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ closedBall z s ∧
      ∀ x ∈ closedBall z r, χ x = 1 := by
  let f : ContDiffBump z := ⟨r, s, hr, hrs⟩
  refine ⟨fun x ↦ (f x : ℂ), Complex.ofRealCLM.contDiff.comp f.contDiff, ?_, ?_⟩
  · have hf : support (fun x ↦ (f x : ℂ)) = support (f : Space → ℝ) := by
      ext x
      simp only [mem_support, Complex.ofReal_ne_zero]
    change closure (support (fun x ↦ (f x : ℂ))) ⊆ _
    rw [hf]
    exact f.tsupport_eq.subset
  · intro x hx
    have h : f x = 1 := f.one_of_mem_closedBall hx
    change (f x : ℂ) = 1
    rw [h, Complex.ofReal_one]

/-- The local L² Cauchy condition in terms of pointwise differences. -/
@[expose] def ballChartL2Cauchy (S : Set Space) (u : ℕ → Space → ℂ) : Prop :=
  Tendsto (fun nm : ℕ × ℕ ↦ ballChartL2Norm S (u nm.1 - u nm.2)) atTop (𝓝 0)

/-- On a compact chart subset the norm-based Cauchy condition agrees with
Cauchy convergence in the actual L² space. -/
theorem ballChartL2Cauchy_iff {S : Set Space} (hS : IsCompact S)
    {u : ℕ → Space → ℂ} (hu : ∀ n, Continuous (u n)) :
    ballChartL2Cauchy S u ↔ CauchySeq (fun n ↦ ballChartToL2 hS (u n) (hu n)) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simp only [ballChartL2Cauchy, dist_ballChartToL2 hS]

/-- Restricting the chart preserves L² Cauchy convergence. -/
theorem ballChartL2Cauchy_mono {S K : Set Space} (hS : IsCompact S) (hKS : K ⊆ S)
    {u : ℕ → Space → ℂ} (hu : ∀ n, Continuous (u n)) (h : ballChartL2Cauchy S u) :
    ballChartL2Cauchy K u :=
  squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (fun nm ↦ ballChartL2Norm_mono hS hKS Subset.rfl ((hu nm.1).sub (hu nm.2))) h

private theorem ballChartToL2_add {S : Set Space} (hS : IsCompact S) {u v : Space → ℂ}
    (hu : Continuous u) (hv : Continuous v) :
    ballChartToL2 hS (u + v) (hu.add hv) = ballChartToL2 hS u hu + ballChartToL2 hS v hv :=
  MemLp.toLp_add _ _

private theorem ballChartToL2_sub {S : Set Space} (hS : IsCompact S) {u v : Space → ℂ}
    (hu : Continuous u) (hv : Continuous v) :
    ballChartToL2 hS (u - v) (hu.sub hv) = ballChartToL2 hS u hu - ballChartToL2 hS v hv :=
  MemLp.toLp_sub _ _

/-- Addition preserves the Cauchy condition on a compact chart subset. -/
theorem ballChartL2Cauchy_add {S : Set Space} (hS : IsCompact S) {u v : ℕ → Space → ℂ}
    (hu : ∀ n, Continuous (u n)) (hv : ∀ n, Continuous (v n))
    (h₁ : ballChartL2Cauchy S u) (h₂ : ballChartL2Cauchy S v) :
    ballChartL2Cauchy S (fun n ↦ u n + v n) := by
  apply (ballChartL2Cauchy_iff hS (fun n ↦ (hu n).add (hv n))).mpr
  have he : (fun n ↦ ballChartToL2 hS (u n + v n) ((hu n).add (hv n))) =
      (fun n ↦ ballChartToL2 hS (u n) (hu n) + ballChartToL2 hS (v n) (hv n)) :=
    funext fun n ↦ ballChartToL2_add hS (hu n) (hv n)
  exact he.symm ▸ (((ballChartL2Cauchy_iff hS hu).mp h₁).add ((ballChartL2Cauchy_iff hS hv).mp h₂))

/-- Subtraction preserves the Cauchy condition on a compact chart subset. -/
theorem ballChartL2Cauchy_sub {S : Set Space} (hS : IsCompact S) {u v : ℕ → Space → ℂ}
    (hu : ∀ n, Continuous (u n)) (hv : ∀ n, Continuous (v n))
    (h₁ : ballChartL2Cauchy S u) (h₂ : ballChartL2Cauchy S v) :
    ballChartL2Cauchy S (fun n ↦ u n - v n) := by
  apply (ballChartL2Cauchy_iff hS (fun n ↦ (hu n).sub (hv n))).mpr
  have he : (fun n ↦ ballChartToL2 hS (u n - v n) ((hu n).sub (hv n))) =
      (fun n ↦ ballChartToL2 hS (u n) (hu n) - ballChartToL2 hS (v n) (hv n)) :=
    funext fun n ↦ ballChartToL2_sub hS (hu n) (hv n)
  obtain ⟨_, hU⟩ := cauchySeq_tendsto_of_complete ((ballChartL2Cauchy_iff hS hu).mp h₁)
  obtain ⟨_, hV⟩ := cauchySeq_tendsto_of_complete ((ballChartL2Cauchy_iff hS hv).mp h₂)
  exact he.symm ▸ (hU.sub hV).cauchySeq

/-- Multiplication by a fixed continuous coefficient preserves the local
L² Cauchy condition. -/
theorem ballChartL2Cauchy_mul {S : Set Space} (hS : IsCompact S) {a : Space → ℂ}
    (ha : Continuous a) {u : ℕ → Space → ℂ} (hu : ∀ n, Continuous (u n))
    (h : ballChartL2Cauchy S u) : ballChartL2Cauchy S (fun n ↦ a * u n) := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn ha.continuousOn
  have hmul (v : Space → ℂ) (hv : Continuous v) :
      ballChartL2Norm S (a * v) ≤ max 0 M * ballChartL2Norm S v := by
    have hg := memLp_ballChart_of_isCompact hS hv
    have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := (volume : Measure Space).restrict S)
      (ha.mul hv).aestronglyMeasurable (c := max 0 M) (g := v) (by
        filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_right _ _)) (norm_nonneg _)) 2
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) he
    simpa only [ballChartL2Norm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_left _ _)] using this
  have ht := Tendsto.const_mul (max 0 M) h
  rw [mul_zero] at ht
  apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ ht
  intro nm
  have he : a * u nm.1 - a * u nm.2 = a * (u nm.1 - u nm.2) := (mul_sub _ _ _).symm
  change ballChartL2Norm S (a * u nm.1 - a * u nm.2) ≤ _
  rw [he]
  exact hmul _ ((hu nm.1).sub (hu nm.2))

private theorem ballChartL2Cauchy_listSum {α : Type*} {S : Set Space} (hS : IsCompact S)
    (ws : List α) (u : α → ℕ → Space → ℂ)
    (hu : ∀ w ∈ ws, ∀ n, Continuous (u w n))
    (hc : ∀ w ∈ ws, ballChartL2Cauchy S (u w)) :
    ballChartL2Cauchy S (fun n ↦ (ws.map (fun w ↦ u w n)).sum) := by
  induction ws with
  | nil =>
    simp [ballChartL2Cauchy, ballChartL2Norm]
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    have hcont (n : ℕ) : Continuous ((ws.map (fun v ↦ u v n)).sum) := by
      have htmp (vs : List α) (hvs : ∀ v ∈ vs, Continuous (u v n)) :
          Continuous ((vs.map (fun v ↦ u v n)).sum) := by
        induction vs with
        | nil => exact continuous_const
        | cons v vs ihv =>
          exact (hvs v List.mem_cons_self).add (ihv (fun k hk ↦ hvs k (List.mem_cons_of_mem _ hk)))
      exact htmp ws (fun v hv ↦ hu v (List.mem_cons_of_mem _ hv) n)
    exact ballChartL2Cauchy_add hS (hu w List.mem_cons_self) hcont
      (hc w List.mem_cons_self) (ih (fun v hv ↦ hu v (List.mem_cons_of_mem _ hv))
      (fun v hv ↦ hc v (List.mem_cons_of_mem _ hv)))

/-- Direction words compose by concatenation. -/
theorem ballChartJet_append {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ps qs : List X) (u : X → ℂ) :
    ballChartJet (ps ++ qs) u = ballChartJet ps (ballChartJet qs u) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (ballChartDerivative p) ih

/-- All directions occurring on either side of a Leibniz splitting belong
to the original word. -/
theorem ballChartLeibnizRemainder_directions {X : Type*} {ps : List X} {w : List X × List X}
    (hw : w ∈ ballChartLeibnizRemainder ps) :
    (∀ p ∈ w.1, p ∈ ps) ∧ (∀ p ∈ w.2, p ∈ ps) := by
  induction ps generalizing w with
  | nil => exact False.elim (List.not_mem_nil hw)
  | cons p ps ih =>
    simp only [ballChartLeibnizRemainder, List.mem_cons, List.mem_append, List.mem_map] at hw
    rcases hw with rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · refine ⟨?_, fun q hq ↦ List.mem_cons_of_mem _ hq⟩
      intro q hq
      exact List.mem_cons.mpr (Or.inl (by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using hq))
    · obtain ⟨h₁, h₂⟩ := ih hw
      refine ⟨?_, fun q hq ↦ List.mem_cons_of_mem _ (h₂ q hq)⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h₁ q hq)
    · obtain ⟨h₁, h₂⟩ := ih hw
      refine ⟨fun q hq ↦ List.mem_cons_of_mem _ (h₁ q hq), ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h₂ q hq)

private theorem ballChartL2Cauchy_finsetSum {ι : Type*} {S : Set Space} (hS : IsCompact S)
    (s : Finset ι) (u : ι → ℕ → Space → ℂ)
    (hu : ∀ i ∈ s, ∀ n, Continuous (u i n)) (hc : ∀ i ∈ s, ballChartL2Cauchy S (u i)) :
    ballChartL2Cauchy S (fun n ↦ ∑ i ∈ s, u i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [ballChartL2Cauchy, ballChartL2Norm]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ballChartL2Cauchy_add hS (hu i (Finset.mem_insert_self i s))
      (fun n ↦ by
        simpa only [← Finset.sum_apply] using
          (continuous_finsetSum s fun j hj ↦ hu j (Finset.mem_insert_of_mem hj) n))
      (hc i (Finset.mem_insert_self i s)) (ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)))

private theorem exists_ballChartCutoff_bound {ι : Type*} [Fintype ι]
    (b : ι → Space → ℝ) (e d : ι → Space) (z : Space) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hb : ∀ i, Continuous (b i)) :
    ∃ (χ : Space → ℂ) (M : ℝ), ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ closedBall z s ∧
      (∀ x ∈ closedBall z r, χ x = 1) ∧ 0 ≤ M ∧
      (∀ x ∈ closedBall z s, ‖χ x‖ ≤ M) ∧
      (∀ i, ∀ x ∈ closedBall z s, |b i x| ≤ M) ∧
      (∀ i, ∀ x ∈ closedBall z s, ‖ballChartDerivative (e i) χ x‖ ≤ M) ∧
      (∀ i, ∀ x ∈ closedBall z s, ‖ballChartDerivative (d i) χ x‖ ≤ M) ∧
      (∀ i, ∀ x ∈ closedBall z s,
        ‖ballChartDerivative (e i) (ballChartDerivative (d i) χ) x‖ ≤ M) := by
  obtain ⟨χ, hχ, hs, hone⟩ := exists_ballChartCutoff z hr hrs
  let W (i : ι) (x : Space) := |b i x| + ‖ballChartDerivative (e i) χ x‖ +
    ‖ballChartDerivative (d i) χ x‖ + ‖ballChartDerivative (e i) (ballChartDerivative (d i) χ) x‖
  have hW (i : ι) : Continuous (W i) := ((hb i).abs.add
      (contDiff_ballChartDerivative _ hχ).continuous.norm).add
      (contDiff_ballChartDerivative _ hχ).continuous.norm |>.add
      (contDiff_ballChartDerivative _ (contDiff_ballChartDerivative _ hχ)).continuous.norm
  have hWn (i : ι) (x : Space) : 0 ≤ W i x := by
    dsimp [W]
    positivity
  let T (x : Space) := ‖χ x‖ + ∑ i, W i x
  have hT : Continuous T := hχ.continuous.norm.add (continuous_finsetSum _ fun i _ ↦ hW i)
  obtain ⟨M, hM⟩ := (isCompact_closedBall z s).exists_bound_of_continuousOn hT.continuousOn
  have hTn (x : Space) : 0 ≤ T x := add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun i _ ↦ hWn i x))
  have hχM (x : Space) (hx : x ∈ closedBall z s) : ‖χ x‖ ≤ max 0 M := by
    have hsum := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ hWn i x)
    have hbnd := hM x hx
    rw [Real.norm_of_nonneg (hTn x)] at hbnd
    exact (le_add_of_nonneg_right hsum).trans (hbnd.trans (le_max_right _ _))
  have hwM (i : ι) (x : Space) (hx : x ∈ closedBall z s) : W i x ≤ max 0 M := by
    have hbnd := hM x hx
    rw [Real.norm_of_nonneg (hTn x)] at hbnd
    have hsingle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hWn j x) (Finset.mem_univ i)
    exact hsingle.trans ((le_add_of_nonneg_left (norm_nonneg (χ x))).trans
      (hbnd.trans (le_max_right _ _)))
  refine ⟨χ, max 0 M, hχ, hs, hone, le_max_left _ _, hχM, ?_, ?_, ?_, ?_⟩
  all_goals
    intro i x hx
    have hbound := hwM i x hx
    dsimp only [W] at hbound
    linarith only [hbound, abs_nonneg (b i x), norm_nonneg (ballChartDerivative (e i) χ x),
      norm_nonneg (ballChartDerivative (d i) χ x),
      norm_nonneg (ballChartDerivative (e i) (ballChartDerivative (d i) χ) x)]

private theorem ballChartL2Cauchy_principal_jet {J : Type*} [Fintype J]
    (b : J × J → Space → ℝ) (e : J → Space) {S : Set Space} (hS : IsCompact S)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    {u f : ℕ → Space → ℂ} (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (heq : ∀ n, ballChartPrincipal b (e ∘ Prod.fst) (e ∘ Prod.snd) (u n) = f n)
    (ps : List Space) (hps : ∀ p ∈ ps, p ∈ Set.range e)
    (hsource : ballChartL2Cauchy S (fun n ↦ ballChartJet ps (f n)))
    (hfield : ∀ qs : List Space, qs.length ≤ ps.length + 1 → (∀ q ∈ qs, q ∈ Set.range e) →
      ballChartL2Cauchy S (fun n ↦ ballChartJet qs (u n))) :
    ballChartL2Cauchy S (fun n ↦
      ballChartPrincipal b (e ∘ Prod.fst) (e ∘ Prod.snd) (ballChartJet ps (u n))) := by
  let V (i : J × J) (w : List Space × List Space) (n : ℕ) :=
    ballChartJet w.1 (fun x ↦ (b i x : ℂ)) *
      ballChartJet w.2 (ballChartDerivative (e i.1) (ballChartDerivative (e i.2) (u n)))
  have hV (i : J × J) (w : List Space × List Space) (n : ℕ) : ContDiff ℝ ∞ (V i w n) :=
    (contDiff_ballChartJet _ (Complex.ofRealCLM.contDiff.comp (hb i))).mul
      (contDiff_ballChartJet _ (contDiff_ballChartDerivative _ (contDiff_ballChartDerivative _ (hu n))))
  let F (i : J × J) (n : ℕ) := ((ballChartLeibnizRemainder ps).map (fun w ↦ V i w n)).sum
  have hFs (i : J × J) (n : ℕ) : ContDiff ℝ ∞ (F i n) := by
    apply contDiff_ballChart_listSum
    intro v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact hV i w n
  have hF (i : J × J) (n : ℕ) : Continuous (F i n) := (hFs i n).continuous
  have hFc (i : J × J) : ballChartL2Cauchy S (F i) := by
    apply ballChartL2Cauchy_listSum hS _ (V i) (fun w _ n ↦ (hV i w n).continuous)
    intro w hw
    apply ballChartL2Cauchy_mul hS
      (contDiff_ballChartJet w.1 (Complex.ofRealCLM.contDiff.comp (hb i))).continuous
      (fun n ↦ (contDiff_ballChartJet w.2 (contDiff_ballChartDerivative (e i.1)
        (contDiff_ballChartDerivative (e i.2) (hu n)))).continuous)
    obtain ⟨h₁, h₂⟩ := ballChartLeibnizRemainder_orders hw
    have hle : (w.2 ++ [e i.1, e i.2]).length ≤ ps.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hdirs (q : Space) (hq : q ∈ (w.2 ++ [e i.1, e i.2])) : q ∈ Set.range e := by
      rcases List.mem_append.mp hq with hq | hq
      · exact hps q ((ballChartLeibnizRemainder_directions hw).2 q hq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨i.1, rfl⟩
        · exact ⟨i.2, rfl⟩
    simpa only [ballChartJet_append, ballChartJet] using hfield _ hle hdirs
  have hcomm : ballChartL2Cauchy S (fun n ↦ ∑ i, F i n) :=
    ballChartL2Cauchy_finsetSum hS Finset.univ F (fun i _ ↦ hF i) (fun i _ ↦ hFc i)
  have hsum (n : ℕ) : Continuous (∑ i, F i n) := by
    simpa only [← Finset.sum_apply] using (continuous_finsetSum Finset.univ fun i _ ↦ hF i n)
  have h := ballChartL2Cauchy_sub hS (fun n ↦ (contDiff_ballChartJet ps (hf n)).continuous)
    hsum hsource hcomm
  have hdiff (n : ℕ) :
      ballChartJet ps (f n) - ∑ i, F i n =
        ballChartPrincipal b (e ∘ Prod.fst) (e ∘ Prod.snd) (ballChartJet ps (u n)) := by
    rw [← heq n, ballChartJet_principal_eq _ _ _ _ hb (hu n)]
    exact add_sub_cancel_right _ _
  simpa only [hdiff] using h

/-- Interior elliptic bootstrap for the differences of smooth fields on
nested translated balls. Cauchy convergence of the first derivatives and
of forcing derivatives through order (m-1) yields Cauchy convergence
of every spatial word through order (m+1). -/
theorem ballChartL2Cauchy_spatialJet {J : Type*} [Fintype J]
    (b : J × J → Space → ℝ) (e : J → Space) (z : Space) {R B ell : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hell : 0 < ell)
    (hpos : ∀ ξ : Space, ell * ‖ξ‖ ^ 2 ≤ ∑ i : J × J, b i z * ⟪ξ, e i.1⟫ * ⟪ξ, e i.2⟫)
    (he : ∀ i, ‖e i‖ ≤ 1) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hb' : ∀ i, ∀ x ∈ closedBall z R, ‖fderiv ℝ (b i) x‖ ≤ B)
    (m : ℕ) (r : ℕ → ℝ) (hr : ∀ k ≤ m, 0 < r k)
    (hrs : ∀ k < m, r (k + 1) < r k)
    (hr₀ : r 0 ≤ min R (ell / (2 * ((Fintype.card (J × J) : ℝ) + 1) * B)))
    {u f : ℕ → Space → ℂ} (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (heq : ∀ n, ballChartPrincipal b (e ∘ Prod.fst) (e ∘ Prod.snd) (u n) = f n)
    (h₀ : ballChartL2Cauchy (closedBall z (r 0)) u)
    (h₁ : ∀ i, ballChartL2Cauchy (closedBall z (r 0)) (fun n ↦ ballChartDerivative (e i) (u n)))
    (hsource : ∀ ps : List Space, ps.length < m → (∀ p ∈ ps, p ∈ Set.range e) →
      ballChartL2Cauchy (closedBall z (r 0)) (fun n ↦ ballChartJet ps (f n))) :
    ∀ ps : List Space, ps.length ≤ m + 1 → (∀ p ∈ ps, p ∈ Set.range e) →
      ballChartL2Cauchy (closedBall z (r m)) (fun n ↦ ballChartJet ps (u n)) := by
  have hrad (k : ℕ) (hk : k ≤ m) : r k ≤ r 0 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hrs k (by omega)).le.trans (ih (by omega))
  suffices hstep : ∀ k ≤ m, ∀ ps : List Space, ps.length ≤ k + 1 →
      (∀ p ∈ ps, p ∈ Set.range e) →
      ballChartL2Cauchy (closedBall z (r k)) (fun n ↦ ballChartJet ps (u n)) from hstep m le_rfl
  intro k
  induction k with
  | zero =>
    intro _ ps hps hdirs
    rcases ps with _ | ⟨p, ps⟩
    · exact h₀
    · have hempty : ps = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hps; omega)
      obtain ⟨i, rfl⟩ := hdirs p List.mem_cons_self
      subst ps
      exact h₁ i
  | succ k ih =>
    intro hk ps hps hdirs
    have hks : k < m := hk
    have hdown := hrs k hks
    by_cases hlow : ps.length ≤ k + 1
    · exact ballChartL2Cauchy_mono (isCompact_closedBall z (r k))
        (closedBall_subset_closedBall hdown.le) (fun n ↦ (contDiff_ballChartJet ps (hu n)).continuous)
        (ih (by omega) ps hlow hdirs)
    rcases ps with _ | ⟨p, _ | ⟨q, qs⟩⟩
    · simp at hlow
    · simp at hlow
    obtain ⟨i, rfl⟩ := hdirs p List.mem_cons_self
    obtain ⟨j, rfl⟩ := hdirs q (List.mem_cons_of_mem _ List.mem_cons_self)
    have hqs : qs.length ≤ k := by simp only [List.length_cons] at hps; omega
    have hqdir (v : Space) (hv : v ∈ qs) : v ∈ Set.range e :=
      hdirs v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
    let S := closedBall z (r k)
    let K := closedBall z (r (k + 1))
    let t := (r (k + 1) + r k) / 2
    have htK : r (k + 1) < t := by dsimp [t]; linarith only [hdown]
    have htS : t < r k := by dsimp [t]; linarith only [hdown]
    have ht : 0 < t := (hr (k + 1) hk).trans htK
    have hSc : IsCompact S := isCompact_closedBall _ _
    have hKc : IsCompact K := isCompact_closedBall _ _
    let v (n : ℕ) := ballChartJet qs (u n)
    have hv (n : ℕ) : ContDiff ℝ ∞ (v n) := contDiff_ballChartJet qs (hu n)
    have hc₀ : ballChartL2Cauchy S v := ih (by omega) qs (by omega) hqdir
    have hc₁ (a : J) : ballChartL2Cauchy S (fun n ↦ ballChartDerivative (e a) (v n)) := by
      apply ih (by omega) (e a :: qs) (by simp only [List.length_cons]; omega)
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨a, rfl⟩
      · exact hqdir w hw
    have hcP := ballChartL2Cauchy_principal_jet b e hSc hb hu hf heq qs hqdir
      (ballChartL2Cauchy_mono (isCompact_closedBall z (r 0))
        (closedBall_subset_closedBall (hrad k (by omega)))
        (fun n ↦ (contDiff_ballChartJet qs (hf n)).continuous)
        (hsource qs (by omega) hqdir))
      (fun ws hw hwd ↦ ih (by omega) ws (by omega) hwd)
    obtain ⟨χ, M, hχ, hχS, hone, hM, hχM, hbc, hχe, hχd, hχed⟩ :=
      exists_ballChartCutoff_bound b (e ∘ Prod.fst) (e ∘ Prod.snd) z ht htS
        (fun a ↦ (hb a).continuous)
    obtain ⟨V, hV⟩ := exists_ballChartToL2_second_limit b (e ∘ Prod.fst) (e ∘ Prod.snd) z
      hR hB hell hpos (fun a ↦ he a.1) (fun a ↦ he a.2) hb hb'
      hSc isOpen_ball hKc (closedBall_subset_ball htK) hχ hχS
      (closedBall_subset_closedBall ((hrad k (by omega)).trans hr₀))
      (fun x hx ↦ hone x (ball_subset_closedBall hx)) hM hχM hbc hχe hχd hχed hv
      ((ballChartL2Cauchy_iff hSc (fun n ↦ (hv n).continuous)).mp hc₀)
      (fun a ↦ (ballChartL2Cauchy_iff hSc (fun n ↦
        (contDiff_ballChartDerivative (e a.1) (hv n)).continuous)).mp (hc₁ a.1))
      (fun a ↦ (ballChartL2Cauchy_iff hSc (fun n ↦
        (contDiff_ballChartDerivative (e a.2) (hv n)).continuous)).mp (hc₁ a.2)) hcP (i, j)
    exact (ballChartL2Cauchy_iff hKc (fun n ↦
      (contDiff_ballChartJet (e i :: e j :: qs) (hu n)).continuous)).mpr hV.cauchySeq

/-- Strong limits of smooth spatial words form a compatible family of weak
derivatives. Each derivative is tested within the chart, including tests
whose support contains the axis. -/
theorem exists_ballChartL2_weakJets {S : Set Space} (hS : IsCompact S) (k : ℕ) (D : Set Space)
    {u : ℕ → Space → ℂ} (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hc : ∀ ps : List Space, ps.length ≤ k → (∀ p ∈ ps, p ∈ D) →
      ballChartL2Cauchy S (fun n ↦ ballChartJet ps (u n))) :
    let W := {ps : List Space // ps.length ≤ k ∧ ∀ p ∈ ps, p ∈ D}
    ∃ L : W → Lp ℂ 2 ((volume : Measure Space).restrict S),
      (∀ ps : W, Tendsto (fun n ↦ ballChartToL2 hS (ballChartJet ps.val (u n))
        (contDiff_ballChartJet ps.val (hu n)).continuous) atTop (𝓝 (L ps))) ∧
      ∀ (ps : W) (p : Space) (hp : (p :: ps.val).length ≤ k ∧ ∀ q ∈ p :: ps.val, q ∈ D)
        (φ : Space → ℂ) (hφ : ContDiff ℝ ∞ φ), tsupport φ ⊆ S →
          inner ℂ (ballChartToL2 hS φ hφ.continuous) (L ⟨p :: ps.val, hp⟩) =
            -inner ℂ (ballChartToL2 hS (ballChartDerivative p φ)
              (contDiff_ballChartDerivative p hφ).continuous) (L ps) := by
  classical
  dsimp only
  have hlim (ps : {ps : List Space // ps.length ≤ k ∧ ∀ p ∈ ps, p ∈ D}) :
      ∃ U : Lp ℂ 2 ((volume : Measure Space).restrict S),
        Tendsto (fun n ↦ ballChartToL2 hS (ballChartJet ps.val (u n))
          (contDiff_ballChartJet ps.val (hu n)).continuous) atTop (𝓝 U) :=
    cauchySeq_tendsto_of_complete ((ballChartL2Cauchy_iff hS
      (fun n ↦ (contDiff_ballChartJet ps.val (hu n)).continuous)).mp (hc _ ps.prop.1 ps.prop.2))
  choose L hL using hlim
  refine ⟨L, hL, fun ps p hp φ hφ hφS ↦ ?_⟩
  exact ballChartToL2_inner_of_tendsto_derivative hS p
    (fun n ↦ contDiff_ballChartJet ps.val (hu n)) (hL ps) (hL ⟨p :: ps.val, hp⟩) hφ hφS

/-- In a fixed angle slice, the mixed and pure time terms in a differentiated
equation are Cauchy when the gradient and the distinguished time derivative
are Cauchy with one extra angle derivative. -/
theorem ballChartL2Cauchy_mixed_pure_time {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {S : Set Space} (hS : IsCompact S) (θ : A) (ps : List (A × Space)) (a : A) (q : Space)
    {u : ℕ → A × Space → ℂ} (hu : ∀ n, ContDiff ℝ ∞ (u n))
    {c d : Space → ℂ} (hc : Continuous c) (hd : Continuous d)
    (hgrad : ballChartL2Cauchy S (fun n x ↦
      ballChartJet (ps ++ [(a, 0)]) (ballChartDerivative (0, q) (u n)) (θ, x)))
    (htime : ballChartL2Cauchy S (fun n x ↦
      ballChartJet (ps ++ [(a, 0)]) (ballChartDerivative (a, 0) (u n)) (θ, x))) :
    ballChartL2Cauchy S (fun n x ↦
      c x * ballChartJet ps (ballChartDerivative (0, q) (ballChartDerivative (a, 0) (u n))) (θ, x) +
      d x * ballChartJet ps (ballChartDerivative (a, 0) (ballChartDerivative (a, 0) (u n))) (θ, x)) := by
  have hslice (p : A × Space) (n : ℕ) : Continuous (fun x : Space ↦
      ballChartJet (ps ++ [(a, 0)]) (ballChartDerivative p (u n)) (θ, x)) :=
    (contDiff_ballChartJet _ (contDiff_ballChartDerivative p (hu n))).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hG := ballChartL2Cauchy_mul hS hc (hslice (0, q)) hgrad
  have hT := ballChartL2Cauchy_mul hS hd (hslice (a, 0)) htime
  have hh := ballChartL2Cauchy_add hS (fun n ↦ hc.mul (hslice (0, q) n))
    (fun n ↦ hd.mul (hslice (a, 0) n)) hG hT
  have hmix (n : ℕ) := (ballChartJet_mixed_pure_time ps (a, 0) (0, q) (hu n)).1
  have hpure (n : ℕ) := (ballChartJet_mixed_pure_time ps (a, 0) (0, q) (hu n)).2
  simp_rw [← hmix, ← hpure] at hh
  exact hh

end NLW
