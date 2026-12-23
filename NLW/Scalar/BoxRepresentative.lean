module

public import NLW.Scalar.BoxCommute
public import NLW.Scalar.BoxFTC

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Cauchy

/-! # Continuous representatives from mixed weak derivatives

The box fundamental theorem of calculus bounds differences of mollifications by
differences of the mollified mixed weak derivatives in integral norm.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution Pointwise Topology

private theorem boxPartialWord_reverse_eq_foldl (w : List (Fin 4)) (u : (Fin 4 → ℝ) → ℝ) :
    boxPartialWord w.reverse u = w.foldl (fun v i ↦ coordinateDerivative i v) u := by
  rw [List.foldl_eq_foldr_reverse]
  generalize w.reverse = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    change boxPartial i (boxPartialWord l u) =
      coordinateDerivative i (l.foldr coordinateDerivative u)
    rw [ih]
    rfl

/-- The head of a partial-derivative word acts last, so the box derivative
corresponds to the reverse of the increasing list of coordinate indices. -/
theorem boxDerivative_eq_boxPartialWord (u : (Fin 4 → ℝ) → ℝ) :
    boxDerivative u = boxPartialWord (List.finRange 4).reverse u :=
  (boxPartialWord_reverse_eq_foldl (List.finRange 4) u).symm

private theorem boxPartialWord_sub (w : List (Fin 4)) {u v : (Fin 4 → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    boxPartialWord w (u - v) = boxPartialWord w u - boxPartialWord w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change boxPartial i (boxPartialWord w (u - v)) =
      boxPartial i (boxPartialWord w u) - boxPartial i (boxPartialWord w v)
    rw [ih]
    funext x
    simp only [boxPartial, Pi.sub_apply,
      fderiv_sub ((contDiff_boxPartialWord w hu).differentiable (by simp) x)
        ((contDiff_boxPartialWord w hv).differentiable (by simp) x)]
    rfl

/-- The uniform error between two smooth compactly supported mollifications
is controlled with constant one by the integral error between the corresponding
mollifications of the mixed weak derivative. -/
theorem abs_box_convolution_sub_le_of_weak
    (f : List (Fin 4) → (Fin 4 → ℝ) → ℝ)
    (h : ∀ i s, List.IsSuffix (i :: s) (List.finRange 4).reverse →
      HasWeakPartialOn univ i (f s) (f (i :: s)))
    (hi : Integrable (f [])) (hc : HasCompactSupport (f []))
    {ρ σ : (Fin 4 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hσ : ContDiff ℝ ∞ σ)
    (hcρ : HasCompactSupport ρ) (hcσ : HasCompactSupport σ) (x : Fin 4 → ℝ) :
    |(ρ ⋆ f []) x - (σ ⋆ f []) x| ≤
      ∫ y, ‖(ρ ⋆ f (List.finRange 4).reverse) y - (σ ⋆ f (List.finRange 4).reverse) y‖ := by
  have hρf := contDiff_box_convolution hρ hcρ hi.locallyIntegrable
  have hσf := contDiff_box_convolution hσ hcσ hi.locallyIntegrable
  have hcρf : HasCompactSupport (ρ ⋆ f []) :=
    hcρ.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc
  have hcσf : HasCompactSupport (σ ⋆ f []) :=
    hcσ.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc
  have hb := abs_le_integral_abs_boxDerivative (u := (ρ ⋆ f []) - (σ ⋆ f []))
    (hρf.sub hσf) (hcρf.sub hcσf) x
  rw [boxDerivative_eq_boxPartialWord, boxPartialWord_sub _ hρf hσf,
    boxPartialWord_convolution_eq_of_weak _ f h hρ hcρ,
    boxPartialWord_convolution_eq_of_weak _ f h hσ hcσ] at hb
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using hb

private theorem ae_eq_of_uniform_and_integral_norm_limit
    {g : ℕ → (Fin 4 → ℝ) → ℝ} {u v : (Fin 4 → ℝ) → ℝ}
    (hi : ∀ j, Integrable (g j - u))
    (h₁ : Tendsto (fun j ↦ ∫ x, ‖g j x - u x‖) atTop (𝓝 0))
    (hU : TendstoUniformly g v atTop) : v =ᵐ[volume] u := by
  have he (j : ℕ) : eLpNorm (g j - u) 1 volume = ENNReal.ofReal (∫ x, ‖g j x - u x‖) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hi j).aestronglyMeasurable]
    simpa only [Pi.sub_apply] using (ofReal_integral_norm_eq_lintegral_eNorm (hi j)).symm
  have he₁ : Tendsto (fun j ↦ eLpNorm (g j - u) 1 volume) atTop (𝓝 0) := by
    simpa only [he, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h₁
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero he₁).exists_seq_tendsto_ae
  filter_upwards [hae] with x hx
  exact tendsto_nhds_unique ((hU.tendsto_at x).comp hns.tendsto_atTop) hx

/-- A global weak partial family along the mixed coordinate word yields a continuous
representative of its root. For every shrinking sequence of smooth probability
kernels, the mollifications converge to that representative uniformly on the
whole coordinate space. -/
theorem exists_continuous_box_representative_of_weak
    (f : List (Fin 4) → (Fin 4 → ℝ) → ℝ)
    (h : ∀ i s, List.IsSuffix (i :: s) (List.finRange 4).reverse →
      HasWeakPartialOn univ i (f s) (f (i :: s)))
    (hf : ∀ s, List.IsSuffix s (List.finRange 4).reverse →
      Integrable (f s) ∧ HasCompactSupport (f s))
    {ρ : ℕ → (Fin 4 → ℝ) → ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hρ : ∀ j, ContDiff ℝ ∞ (ρ j)) (hcρ : ∀ j, HasCompactSupport (ρ j))
    (hn : ∀ j x, 0 ≤ ρ j x) (hm : ∀ j, (∫ x, ρ j x) = 1)
    (hs : ∀ j, support (ρ j) ⊆ Metric.ball 0 (r j)) :
    ∃ v : (Fin 4 → ℝ) → ℝ, Continuous v ∧ v =ᵐ[volume] f [] ∧
      TendstoUniformly (fun j ↦ ρ j ⋆ f []) v atTop := by
  let w := (List.finRange 4).reverse
  have hf₀ : Integrable (f []) ∧ HasCompactSupport (f []) := hf [] List.nil_suffix
  have hfw : Integrable (f w) := (hf w ⟨[], rfl⟩).1
  let g := fun j ↦ ρ j ⋆ f []
  let d := fun j ↦ ρ j ⋆ f w
  have hi (j : ℕ) : Integrable (d j) :=
    (integrable_of_integral_eq_one (hm j)).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hfw
  have hd : Tendsto (fun j ↦ ∫ x, ‖d j x - f w x‖) atTop (𝓝 0) :=
    tendsto_integral_norm_box_convolution_sub hr hcρ hρ hn hm hs hfw
  have hC : UniformCauchySeqOn g atTop univ := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hd.eventually_lt_const (half_pos hε))
    refine ⟨N, fun m hm' n hn' x _ ↦ ?_⟩
    have hb : dist (g m x) (g n x) ≤ ∫ y, ‖d m y - d n y‖ := by
      rw [Real.dist_eq]
      exact abs_box_convolution_sub_le_of_weak f h hf₀.1 hf₀.2
        (hρ m) (hρ n) (hcρ m) (hcρ n) x
    have herror (j : ℕ) : Integrable (fun y ↦ ‖d j y - f w y‖) :=
      ((hi j).sub hfw).norm
    have ht : (∫ y, ‖d m y - d n y‖) ≤
        (∫ y, ‖d m y - f w y‖) + (∫ y, ‖d n y - f w y‖) := by
      rw [← integral_add (herror m) (herror n)]
      apply integral_mono ((hi m).sub (hi n)).norm ((herror m).add (herror n))
      intro y
      simpa only [Pi.add_apply, Pi.sub_apply, Real.dist_eq, abs_sub_comm (f w y) (d n y),
        ← Real.norm_eq_abs] using dist_triangle (d m y) (f w y) (d n y)
    exact hb.trans_lt (ht.trans_lt ((add_lt_add (hN m hm') (hN n hn')).trans_eq (add_halves ε)))
  have hlim (x : Fin 4 → ℝ) : ∃ t : ℝ, Tendsto (fun j ↦ g j x) atTop (𝓝 t) :=
    cauchySeq_tendsto_of_complete (hC.cauchySeq (mem_univ x))
  choose v hv using hlim
  have hU : TendstoUniformly g v atTop :=
    tendstoUniformlyOn_univ.mp (hC.tendstoUniformlyOn_of_tendsto fun x _ ↦ hv x)
  refine ⟨v, hU.continuous ((Eventually.of_forall fun j ↦
    (contDiff_box_convolution (hρ j) (hcρ j) hf₀.1.locallyIntegrable).continuous).frequently), ?_, hU⟩
  apply ae_eq_of_uniform_and_integral_norm_limit _ _ hU
  · intro j
    exact ((integrable_of_integral_eq_one (hm j)).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hf₀.1).sub hf₀.1
  · exact tendsto_integral_norm_box_convolution_sub hr hcρ hρ hn hm hs hf₀.1

/-- Every global compactly supported integrable weak family along the mixed
coordinate word has a continuous representative obtained by smooth probability
mollification at radii `1 / (j + 2)`. -/
theorem exists_box_representative_mollification_of_weak
    (f : List (Fin 4) → (Fin 4 → ℝ) → ℝ)
    (h : ∀ i s, List.IsSuffix (i :: s) (List.finRange 4).reverse →
      HasWeakPartialOn univ i (f s) (f (i :: s)))
    (hf : ∀ s, List.IsSuffix s (List.finRange 4).reverse →
      Integrable (f s) ∧ HasCompactSupport (f s)) :
    ∃ (ρ : ℕ → (Fin 4 → ℝ) → ℝ) (v : (Fin 4 → ℝ) → ℝ),
      (∀ j, ContDiff ℝ ∞ (ρ j) ∧ HasCompactSupport (ρ j) ∧ (∀ x, 0 ≤ ρ j x) ∧
        (∫ x, ρ j x) = 1 ∧ tsupport (ρ j) ⊆ Metric.ball 0 (1 / ((j : ℝ) + 2))) ∧
      Continuous v ∧ v =ᵐ[volume] f [] ∧ TendstoUniformly (fun j ↦ ρ j ⋆ f []) v atTop := by
  obtain ⟨ρ, hρ⟩ := exists_shrinking_mollifiers 4
  obtain ⟨v, hv, hae, hU⟩ := exists_continuous_box_representative_of_weak f h hf
    tendsto_shrinking_mollifier_radii (fun j ↦ (hρ j).1) (fun j ↦ (hρ j).2.1)
    (fun j ↦ (hρ j).2.2.1) (fun j ↦ (hρ j).2.2.2.1)
    (fun j ↦ subset_closure.trans (hρ j).2.2.2.2)
  exact ⟨ρ, v, hρ, hv, hae, hU⟩

end NLW
