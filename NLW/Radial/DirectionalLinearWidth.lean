module

public import NLW.Radial.DirectionalLinearKernel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages with a variable width

Section 5.6 (`τ → 0`). The points of an average depend smoothly on the parameters `p`, on the width
`s` and on the point `w`. If the derivatives of `u (Ψ (p, s, w))` in the width and along given
fields of the variable `w` are combinations of the derivatives of `u` along these fields at the
point `Ψ (p, s, w)`, then the derivative of an average is a sum of averages of `u` and of its
derivatives. Here this formula is proved, and the derivative in the width is integrated.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

variable {E P J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [Fintype J]

/-- The derivative of `u (Ψ (p, x))`, `x = (s, w)`, along the smooth field `r` of the variable `x` is a
combination, with smooth coefficients, of the derivatives `X j u` at the point `Ψ (p, x)`. -/
@[expose] def LineWidthField (Ψ : P × (ℝ × E) → E)
    (X : J → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) (r : ℝ × E → ℝ × E) : Prop :=
  ContDiff ℝ ∞ r ∧ ∃ c : J → P × (ℝ × E) → ℝ, (∀ j, ContDiff ℝ ∞ (c j)) ∧
    ∀ (u : joinedSmoothAlgebra E) (p : P) (x : ℝ × E),
      fderiv ℝ (fun q => (u : E → ℝ) (Ψ q)) (p, x) (0, r x) =
        ∑ j, c j (p, x) * (X j u : E → ℝ) (Ψ (p, x))

variable [MeasurableSpace P] [BorelSpace P] (π : Measure P)
  [IsFiniteMeasureOnCompacts π] {Ψ : P × (ℝ × E) → E} (hΨ : ContDiff ℝ ∞ Ψ) {K : Set P}
  (hK : IsCompact K) {n : P × (ℝ × E) → ℝ} (hn : ContDiff ℝ ∞ n)

omit [Fintype J] [MeasurableSpace P] [BorelSpace P] in
private theorem contDiff_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : P × (ℝ × E) → G} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    ContDiff ℝ ∞ fun q : P × E => f (q.1, (s, q.2)) :=
  hf.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

/-- The average of width `s` along the family `Ψ` with the kernel `n`, over the parameters in `K`. -/
@[expose] noncomputable def lineWidthOp (s : ℝ) : joinedSmoothAlgebra E →ₗ[ℝ] joinedSmoothAlgebra E :=
  joinedLinearKernelOp π (Φ := fun q : P × E => Ψ (q.1, (s, q.2)))
    (hΨ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))) hK
      (m := fun q => n (q.1, (s, q.2)))
        (hn.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))

theorem lineWidthOp_apply (s : ℝ) (u : joinedSmoothAlgebra E) (w : E) :
    (lineWidthOp π hΨ hK hn s u : E → ℝ) w =
      ∫ p in K, n (p, (s, w)) * (u : E → ℝ) (Ψ (p, (s, w))) ∂π := rfl

omit [Fintype J] in
/-- The derivative of an integral over a compact set of parameters. -/
private theorem fderiv_integral {G : P × (ℝ × E) → ℝ} (hG : ContDiff ℝ ∞ G) (hK : IsCompact K)
    (x r : ℝ × E) : DifferentiableAt ℝ (fun x => ∫ p in K, G (p, x) ∂π) x ∧
      fderiv ℝ (fun x => ∫ p in K, G (p, x) ∂π) x r = ∫ p in K, fderiv ℝ G (p, x) (0, r) ∂π := by
  have hd : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have hs (p : P) (x : ℝ × E) : fderiv ℝ (fun x => G (p, x)) x =
      (fderiv ℝ G (p, x)).comp (ContinuousLinearMap.inr ℝ P (ℝ × E)) :=
    (((hG.differentiable (by simp)) (p, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := π)
    (x₀ := x) (u := Set.univ) (k := K) (s := K)
    (F := fun x p => G (p, x)) univ_mem hK hK.measurableSet hK.measure_lt_top.ne Set.Subset.rfl
    (hG.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    (fun p _ => ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).differentiableOn) (by
      simp only [hs]
      exact ((hd.comp (continuous_snd.prodMk continuous_fst)).clm_comp continuous_const).continuousOn)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, ContinuousLinearMap.integral_apply]
  · exact integral_congr_ae (Eventually.of_forall fun p => congrArg (fun L => L r) (hs p x))
  · simp only [hs]
    exact ((hd.comp (continuous_id.prodMk continuous_const)).clm_comp
      continuous_const).continuousOn.integrableOn_compact hK

/-- The kernels in the derivative of an average along a field: for `none` the derivative of the kernel,
for `some j` the kernel of the average of `X j u`. -/
theorem exists_lineWidth_fderiv {X : J → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
    {r : ℝ × E → ℝ × E} (hr : LineWidthField Ψ X r) :
    ∃ n' : Option J → P × (ℝ × E) → ℝ, ∃ hn' : ∀ j, ContDiff ℝ ∞ (n' j),
      ∀ (u : joinedSmoothAlgebra E) (x : ℝ × E),
        DifferentiableAt ℝ (fun x : ℝ × E => (lineWidthOp π hΨ hK hn x.1 u : E → ℝ) x.2) x ∧
        fderiv ℝ (fun x : ℝ × E => (lineWidthOp π hΨ hK hn x.1 u : E → ℝ) x.2) x (r x) =
          ∑ j : Option J, (lineWidthOp π hΨ hK (hn' j) x.1 (j.elim u fun j => X j u) : E → ℝ) x.2 := by
  obtain ⟨hr₀, c, hc, hd⟩ := hr
  have hdn : ContDiff ℝ ∞ (fderiv ℝ n) := hn.fderiv_right (m := ∞) (by simp)
  have hr' : ContDiff ℝ ∞ fun q : P × (ℝ × E) => ((0, r q.2) : P × (ℝ × E)) :=
    contDiff_const.prodMk (hr₀.comp contDiff_snd)
  let n' : Option J → P × (ℝ × E) → ℝ := fun j =>
    j.elim (fun q => fderiv ℝ n q (0, r q.2)) fun j q => n q * c j q
  have hn' : ∀ j, ContDiff ℝ ∞ (n' j) := fun j => by
    rcases j with - | j
    · exact hdn.clm_apply hr'
    · exact hn.mul (hc j)
  refine ⟨n', hn', fun u x => ?_⟩
  have hu : ContDiff ℝ ∞ fun q => (u : E → ℝ) (Ψ q) := (joinedSmoothAlgebra_contDiff u).comp hΨ
  obtain ⟨h₀, h₁⟩ := fderiv_integral π (hn.mul hu) hK x (r x)
  refine ⟨h₀, h₁.trans ?_⟩
  have hi {G : P × (ℝ × E) → ℝ} (hG : ContDiff ℝ ∞ G) : IntegrableOn (fun p => G (p, x)) K π :=
    (hG.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hK
  have h₂ (p : P) : fderiv ℝ (fun q => n q * (u : E → ℝ) (Ψ q)) (p, x) (0, r x) =
      ∑ j : Option J, n' j (p, x) * ((j.elim u fun j => X j u : joinedSmoothAlgebra E) : E → ℝ)
        (Ψ (p, x)) := by
    have d₁ := (hn.differentiable (by simp)) (p, x)
    have d₂ := (hu.differentiable (by simp)) (p, x)
    have d₃ : fderiv ℝ (fun q => n q * (u : E → ℝ) (Ψ q)) (p, x) (0, r x) =
        n (p, x) * fderiv ℝ (fun q => (u : E → ℝ) (Ψ q)) (p, x) (0, r x) +
          (u : E → ℝ) (Ψ (p, x)) * fderiv ℝ n (p, x) (0, r x) :=
      congrArg (fun L => L (0, r x)) (fderiv_mul d₁ d₂)
    rw [d₃, hd, mul_sum, add_comm, mul_comm ((u : E → ℝ) _), Fintype.sum_option]
    exact congrArg _ (sum_congr rfl fun j _ => (mul_assoc _ _ _).symm)
  have h₃ : ∫ p in K, fderiv ℝ (fun q => n q * (u : E → ℝ) (Ψ q)) (p, x) (0, r x) ∂π =
      ∫ p in K, ∑ j : Option J, n' j (p, x) *
        ((j.elim u fun j => X j u : joinedSmoothAlgebra E) : E → ℝ) (Ψ (p, x)) ∂π :=
    integral_congr_ae (Eventually.of_forall h₂)
  refine h₃.trans ?_
  have h₄ (j : Option J) : IntegrableOn (fun p => n' j (p, x) *
      ((j.elim u fun j => X j u : joinedSmoothAlgebra E) : E → ℝ) (Ψ (p, x))) K π :=
    hi ((hn' j).mul ((joinedSmoothAlgebra_contDiff _).comp hΨ))
  exact integral_finsetSum _ fun j _ => h₄ j

/-- The difference of the averages of widths `τ ≥ 0` and zero with the same kernel is bounded, at the
points of a compact set, by the integral over the widths `0 ≤ s ≤ τ` and the parameters of the absolute
values of `u` and of its derivatives. -/
theorem exists_lineWidth_sub_le [FiniteDimensional ℝ P] [SFinite π]
    {X : J → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
    (hr : LineWidthField Ψ X fun _ => (1, 0)) {Q : Set E} (hQ : IsCompact Q) (s₀ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : joinedSmoothAlgebra E, ∀ τ ∈ Set.Icc 0 s₀, ∀ w ∈ Q,
      ‖((lineWidthOp π hΨ hK hn τ u - lineWidthOp π hΨ hK hn 0 u : joinedSmoothAlgebra E) : E → ℝ) w‖ₑ ≤
        ENNReal.ofReal M * ∑ j : Option J, ∫⁻ q in Set.Icc 0 τ ×ˢ K,
          ‖((j.elim u fun j => X j u : joinedSmoothAlgebra E) : E → ℝ) (Ψ (q.2, (q.1, w)))‖ₑ
            ∂(volume : Measure ℝ).prod π := by
  obtain ⟨n', hn', h⟩ := exists_lineWidth_fderiv π hΨ hK hn hr
  choose M hM using fun j => (hK.prod ((isCompact_Icc (a := (0 : ℝ)) (b := s₀)).prod
    hQ)).exists_bound_of_continuousOn (hn' j).continuous.continuousOn
  have hsum : 0 ≤ ∑ j, |M j| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ j, |M j|, hsum, fun u τ hτ w hw => ?_⟩
  let f : ℝ → ℝ := fun s => (lineWidthOp π hΨ hK hn s u : E → ℝ) w
  let g : Option J → ℝ → ℝ := fun j s =>
    (lineWidthOp π hΨ hK (hn' j) s (j.elim u fun j => X j u) : E → ℝ) w
  have hf (s : ℝ) : HasDerivAt f (∑ j, g j s) s := by
    obtain ⟨h₁, h₂⟩ := h u (s, w)
    have h₃ : HasDerivAt (fun s : ℝ => ((s, w) : ℝ × E)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s w)
    exact (h₁.hasFDerivAt.comp_hasDerivAt s h₃).congr_deriv h₂
  have hgc (j : Option J) : Continuous (g j) := by
    have hG : ContDiff ℝ ∞ (Function.uncurry fun (s : ℝ) (p : P) => n' j (p, (s, w)) *
        ((j.elim u fun j => X j u : joinedSmoothAlgebra E) : E → ℝ) (Ψ (p, (s, w)))) := by
      have hin : ContDiff ℝ ∞ fun x : ℝ × P => ((x.2, (x.1, w)) : P × (ℝ × E)) :=
        contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)
      exact ((hn' j).comp hin).mul ((joinedSmoothAlgebra_contDiff _).comp (hΨ.comp hin))
    exact (hG.parametric_integral hK Set.Subset.rfl hK.measure_lt_top.ne).continuous
  have hint : ∫ s in (0 : ℝ)..τ, ∑ j, g j s = f τ - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
      ((continuous_finsetSum _ fun j _ => hgc j).intervalIntegrable 0 τ)
  change ‖f τ - f 0‖ₑ ≤ _
  rw [← hint, intervalIntegral.integral_of_le hτ.1, ← integral_Icc_eq_integral_Ioc]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hslice (j : Option J) (s : ℝ) (hs : s ∈ Set.Icc 0 τ) : ‖g j s‖ₑ ≤ ENNReal.ofReal (∑ j, |M j|) *
      ∫⁻ p in K, ‖((j.elim u fun j => X j u : joinedSmoothAlgebra E) : E → ℝ) (Ψ (p, (s, w)))‖ₑ ∂π :=
    lineKernel_enorm_le (contDiff_slice hΨ s) hK (contDiff_slice (hn' j) s) (Q := {w})
      (fun p hp w' hw' => by
        rw [Set.mem_singleton_iff.1 hw']
        exact ((hM j (p, (s, w)) ⟨hp, ⟨hs.1, hs.2.trans hτ.2⟩, hw⟩).trans (le_abs_self _)).trans
          (single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _) (mem_univ j))) _ rfl
  have hmeas (j : Option J) : Measurable fun q : ℝ × P =>
      ‖((j.elim u fun j => X j u : joinedSmoothAlgebra E) : E → ℝ) (Ψ (q.2, (q.1, w)))‖ₑ :=
    ((joinedSmoothAlgebra_contDiff _).continuous.comp (hΨ.continuous.comp (continuous_snd.prodMk
      (continuous_fst.prodMk continuous_const)))).measurable.eNorm
  calc
    _ ≤ ∫⁻ s in Set.Icc 0 τ, ∑ j : Option J, ENNReal.ofReal (∑ j, |M j|) * ∫⁻ p in K,
        ‖((j.elim u fun j => X j u : joinedSmoothAlgebra E) : E → ℝ) (Ψ (p, (s, w)))‖ₑ ∂π := by
      refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
      exact (eNorm_sum_le _ _).trans (sum_le_sum fun j _ => hslice j s hs)
    _ = _ := by
      rw [lintegral_finsetSum _ fun j _ => ((hmeas j).lintegral_prod_right').const_mul _, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [lintegral_const_mul _ (hmeas j).lintegral_prod_right', ← Measure.prod_restrict,
        lintegral_prod _ (hmeas j).aemeasurable]

end NLW
