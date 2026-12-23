module

public import NLW.Radial.JoinedLinearDefsTame
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages with smooth kernels are smoothing

Lemma B.1(i) (a derivative costs a power of `1 / τ` by differentiation of the kernel). Let `Φ (p,
w)` be a smooth family of maps with parameter `p` and let `A u (w) = ∫ m (p, w) u (Φ (p, w)) dp` for
a smooth kernel `m` supported in a compact set `K` of parameters. If a field on the variable `w`
lifts to a field on the parameters, then its composition with `A` is an operator of the same form,
by integration by parts in the parameter. Hence all derivatives of `A u` are bounded by the supremum
of `u` on the points `Φ (p, w)`, `p ∈ K`.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

/-- The derivation `D` is given by a smooth vector field `X`, and along `Φ` it is the derivative in
the parameter along a smooth field `V`. -/
@[expose] def JoinedLinearLift (Φ : P × E → E)
    (D : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) : Prop :=
  ∃ (X : E → E) (V : P × E → P), ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ V ∧
    (∀ (u : joinedSmoothAlgebra E) (w : E), (D u : E → ℝ) w = fderiv ℝ (u : E → ℝ) w (X w)) ∧
      ∀ (p : P) (w : E), fderiv ℝ Φ (p, w) (0, X w) = fderiv ℝ Φ (p, w) (V (p, w), 0)

section Operator

variable (μ : Measure P) [IsFiniteMeasureOnCompacts μ] {Φ : P × E → E} (hΦ : ContDiff ℝ ∞ Φ)
  {K : Set P} (hK : IsCompact K) {m : P × E → ℝ} (hm : ContDiff ℝ ∞ m)

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
include hΦ hm in
private theorem contDiff_integrand (u : joinedSmoothAlgebra E) :
    ContDiff ℝ ∞ (Function.uncurry fun (w : E) (p : P) => m (p, w) * (u : E → ℝ) (Φ (p, w))) :=
  (hm.comp (contDiff_snd.prodMk contDiff_fst)).mul
    ((joinedSmoothAlgebra_contDiff u).comp (hΦ.comp (contDiff_snd.prodMk contDiff_fst)))

omit [FiniteDimensional ℝ P] in
include hΦ hK hm in
theorem contDiff_joinedLinearKernelOp (u : joinedSmoothAlgebra E) :
    ContDiff ℝ ∞ fun w => ∫ p in K, m (p, w) * (u : E → ℝ) (Φ (p, w)) ∂μ :=
  (contDiff_integrand hΦ hm u).parametric_integral hK Set.Subset.rfl hK.measure_lt_top.ne

/-- The operator with kernel `m` along the family `Φ`, with parameters in `K`. -/
@[expose] noncomputable def joinedLinearKernelOp :
    joinedSmoothAlgebra E →ₗ[ℝ] joinedSmoothAlgebra E where
  toFun u := ⟨fun w => ∫ p in K, m (p, w) * (u : E → ℝ) (Φ (p, w)) ∂μ,
    mem_joinedSmoothAlgebra (contDiff_joinedLinearKernelOp μ hΦ hK hm u)⟩
  map_add' u v := Subtype.ext <| funext fun w => by
    have hi (u : joinedSmoothAlgebra E) :
        IntegrableOn (fun p => m (p, w) * (u : E → ℝ) (Φ (p, w))) K μ :=
      ((contDiff_integrand hΦ hm u).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
      (integral_add (hi u) (hi v))
    exact mul_add _ _ _
  map_smul' c u := Subtype.ext <| funext fun w => by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) (integral_const_mul c _)
    exact mul_left_comm _ _ _

theorem joinedLinearKernelOp_apply (u : joinedSmoothAlgebra E) (w : E) :
    (joinedLinearKernelOp μ hΦ hK hm u : E → ℝ) w =
      ∫ p in K, m (p, w) * (u : E → ℝ) (Φ (p, w)) ∂μ := rfl

/-- The operator is bounded by the supremum of the function on the family. -/
theorem exists_joinedLinearKernelOp_le {Q : Set E} (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : joinedSmoothAlgebra E), ∀ w ∈ Q, ∀ B : ℝ, 0 ≤ B →
      (∀ p ∈ K, |(u : E → ℝ) (Φ (p, w))| ≤ B) →
        |(joinedLinearKernelOp μ hΦ hK hm u : E → ℝ) w| ≤ C * B := by
  obtain ⟨C, hC⟩ := (hK.prod hQ).exists_bound_of_continuousOn hm.continuous.continuousOn
  refine ⟨max C 0 * μ.real K, mul_nonneg (le_max_right _ _) measureReal_nonneg,
    fun u w hw B hB h => ?_⟩
  have h₁ := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := K) (C := max C 0 * B)
    (f := fun p => m (p, w) * (u : E → ℝ) (Φ (p, w))) hK.measure_lt_top fun p hp => by
      rw [norm_mul]
      exact mul_le_mul ((hC (p, w) ⟨hp, hw⟩).trans (le_max_left _ _)) (h p hp) (norm_nonneg _)
        (le_max_right _ _)
  refine h₁.trans_eq ?_
  ring

end Operator

section Derivative

variable {μ : Measure P} [μ.IsAddHaarMeasure] {Φ : P × E → E} (hΦ : ContDiff ℝ ∞ Φ)
  {K : Set P} (hK : IsCompact K) {m : P × E → ℝ} (hm : ContDiff ℝ ∞ m)
  {D : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
private theorem fderiv_slice_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : P × E → G}
    (hf : ContDiff ℝ ∞ f) (p : P) (w : E) (q : P) :
    fderiv ℝ (fun p => f (p, w)) p q = fderiv ℝ f (p, w) (q, 0) := by
  have h := ((hf.differentiable (by simp)) (p, w)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left p w)
  exact congrArg (fun L : P →L[ℝ] G => L q) h.fderiv

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
private theorem fderiv_slice_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : P × E → G}
    (hf : ContDiff ℝ ∞ f) (p : P) (w e : E) :
    fderiv ℝ (fun w => f (p, w)) w e = fderiv ℝ f (p, w) (0, e) := by
  have h := ((hf.differentiable (by simp)) (p, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right p w)
  exact congrArg (fun L : E →L[ℝ] G => L e) h.fderiv

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
private theorem fderiv_eq_zero_of_notMem {f : P × E → ℝ} (hK : IsClosed K)
    (h : ∀ p ∉ K, ∀ w, f (p, w) = 0) {p : P} (hp : p ∉ K) (w : E) (r : P × E) :
    fderiv ℝ f (p, w) r = 0 := by
  have h₁ : f =ᶠ[𝓝 (p, w)] fun _ => 0 :=
    (continuousAt_fst.eventually (hK.isOpen_compl.mem_nhds hp)).mono fun q hq => h q.1 hq q.2
  rw [h₁.fderiv_eq, fderiv_fun_const]
  rfl

/-- The composition of a field, which lifts to the parameters, with an operator with smooth kernel
is an operator with smooth kernel. -/
theorem JoinedLinearLift.exists_kernel (hD : JoinedLinearLift Φ D)
    (hmK : ∀ p ∉ K, ∀ w, m (p, w) = 0) : ∃ (m' : P × E → ℝ) (hm' : ContDiff ℝ ∞ m'),
      (∀ p ∉ K, ∀ w, m' (p, w) = 0) ∧ ∀ u : joinedSmoothAlgebra E,
        D (joinedLinearKernelOp μ hΦ hK hm u) = joinedLinearKernelOp μ hΦ hK hm' u := by
  obtain ⟨X, V, hX, hV, hDX, hlift⟩ := hD
  let b := Module.finBasis ℝ P
  let c (i) : P →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  let g (i) : P × E → ℝ := fun q => m q * c i (V q)
  have hg (i) : ContDiff ℝ ∞ (g i) := hm.mul ((c i).contDiff.comp hV)
  have hgK (i) (p) (hp : p ∉ K) (w : E) : g i (p, w) = 0 := by
    change m (p, w) * _ = 0
    rw [hmK p hp, zero_mul]
  have hd {f : P × E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
    hf.fderiv_right (m := ∞) (by simp)
  let m' : P × E → ℝ := fun q => fderiv ℝ m q (0, X q.2) - ∑ i, fderiv ℝ (g i) q (b i, 0)
  have hm' : ContDiff ℝ ∞ m' := ((hd hm).clm_apply (contDiff_const.prodMk
    (hX.comp contDiff_snd))).sub (ContDiff.sum fun i _ => (hd (hg i)).clm_apply contDiff_const)
  refine ⟨m', hm', fun p hp w => ?_, fun u => Subtype.ext <| funext fun w => ?_⟩
  · change fderiv ℝ m (p, w) _ - ∑ i, fderiv ℝ (g i) (p, w) _ = 0
    simp only [fderiv_eq_zero_of_notMem hK.isClosed hmK hp,
      fun i => fderiv_eq_zero_of_notMem hK.isClosed (hgK i) hp, sum_const_zero, sub_zero]
  have hu := joinedSmoothAlgebra_contDiff u
  let f : P × E → ℝ := fun q => (u : E → ℝ) (Φ q)
  have hf : ContDiff ℝ ∞ f := hu.comp hΦ
  have hfd (q r : P × E) : fderiv ℝ f q r = fderiv ℝ (u : E → ℝ) (Φ q) (fderiv ℝ Φ q r) :=
    congrArg (fun L : P × E →L[ℝ] ℝ => L r)
      (((hu.differentiable (by simp)) (Φ q)).hasFDerivAt.comp q
        ((hΦ.differentiable (by simp)) q).hasFDerivAt).fderiv
  have hF : ContDiff ℝ ∞ fun q : P × E => m q * f q := hm.mul hf
  -- differentiation under the integral
  have h₁ : (D (joinedLinearKernelOp μ hΦ hK hm u) : E → ℝ) w =
      ∫ p in K, fderiv ℝ (fun q : P × E => m q * f q) (p, w) (0, X w) ∂μ := by
    have hint := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := μ) (x₀ := w)
      (u := Set.univ) (k := K) (s := K) (F := fun w p => m (p, w) * f (p, w)) univ_mem hK
      hK.measurableSet hK.measure_lt_top.ne Set.Subset.rfl
      (hF.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
      (fun p _ => ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)).differentiableOn) (by
        have h₂ : (fun x : E × P => fderiv ℝ (fun w => m (x.2, w) * f (x.2, w)) x.1) =
            fun x => (fderiv ℝ (fun q : P × E => m q * f q) (x.2, x.1)).comp
              (ContinuousLinearMap.inr ℝ P E) := funext fun x => ContinuousLinearMap.ext fun e =>
          fderiv_slice_right hF x.2 x.1 e
        rw [h₂]
        exact (((hd hF).continuous.comp (continuous_snd.prodMk continuous_fst)).clm_comp
          continuous_const).continuousOn)
    rw [hDX]
    have h₃ := congrArg (fun L : E →L[ℝ] ℝ => L (X w)) hint.fderiv
    refine h₃.trans ?_
    change (∫ p in K, _ ∂μ : E →L[ℝ] ℝ) (X w) = _
    rw [ContinuousLinearMap.integral_apply]
    · exact integral_congr_ae (Eventually.of_forall fun p => fderiv_slice_right hF p w (X w))
    · have h₂ : (fun p : P => fderiv ℝ (fun w => m (p, w) * f (p, w)) w) =
          fun p => (fderiv ℝ (fun q : P × E => m q * f q) (p, w)).comp
            (ContinuousLinearMap.inr ℝ P E) := funext fun p => ContinuousLinearMap.ext fun e =>
        fderiv_slice_right hF p w e
      rw [h₂]
      exact (((hd hF).continuous.comp (continuous_id.prodMk continuous_const)).clm_comp
        continuous_const).continuousOn.integrableOn_compact hK
  -- the derivative of the integrand along the lifted field
  have h₂ (p : P) : fderiv ℝ (fun q : P × E => m q * f q) (p, w) (0, X w) =
      fderiv ℝ m (p, w) (0, X w) * f (p, w) + ∑ i, g i (p, w) * fderiv ℝ (fun p => f (p, w)) p (b i) := by
    have hm₁ := (hm.differentiable (by simp)) (p, w)
    have hf₁ := (hf.differentiable (by simp)) (p, w)
    have e₁ : fderiv ℝ (fun q : P × E => m q * f q) (p, w) (0, X w) =
        m (p, w) * fderiv ℝ f (p, w) (0, X w) + f (p, w) * fderiv ℝ m (p, w) (0, X w) := by
      rw [fderiv_fun_mul hm₁ hf₁]
      rfl
    have e₂ : fderiv ℝ f (p, w) (0, X w) = fderiv ℝ (fun p => f (p, w)) p (V (p, w)) := by
      rw [fderiv_slice_left hf, hfd, hfd, hlift]
    have e₃ : V (p, w) = ∑ i, c i (V (p, w)) • b i := (b.sum_repr (V (p, w))).symm
    rw [e₁, e₂]
    conv_lhs => rw [e₃, map_sum]
    rw [mul_sum, add_comm, mul_comm (f (p, w))]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [map_smul, smul_eq_mul, ← mul_assoc]
  -- integration by parts in the parameter
  have hc₁ (p : P) : Continuous fun p => f (p, w) := hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hgs (i) : HasCompactSupport fun p => g i (p, w) :=
    HasCompactSupport.intro hK fun p hp => hgK i p hp w
  have hslice {G : P × E → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ fun p => G (p, w) :=
    hG.comp (contDiff_id.prodMk contDiff_const)
  have h₃ (i) : ∫ p, g i (p, w) * fderiv ℝ (fun p => f (p, w)) p (b i) ∂μ =
      -∫ p, fderiv ℝ (g i) (p, w) (b i, 0) * f (p, w) ∂μ := by
    have hds : HasCompactSupport fun p => fderiv ℝ (fun p => g i (p, w)) p (b i) :=
      (hgs i).fderiv_apply (𝕜 := ℝ) (b i)
    have hcf : Continuous fun p => fderiv ℝ (fun p => f (p, w)) p (b i) :=
      ((hslice hf).continuous_fderiv (by simp)).clm_apply continuous_const
    have hcg : Continuous fun p => fderiv ℝ (fun p => g i (p, w)) p (b i) :=
      ((hslice (hg i)).continuous_fderiv (by simp)).clm_apply continuous_const
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (v := b i)
      (f := fun p => g i (p, w)) (g := fun p => f (p, w))
      ((hcg.mul (hslice hf).continuous).integrable_of_hasCompactSupport hds.mul_right)
      (((hslice (hg i)).continuous.mul hcf).integrable_of_hasCompactSupport (hgs i).mul_right)
      (((hslice (hg i)).continuous.mul (hslice hf).continuous).integrable_of_hasCompactSupport
        (hgs i).mul_right)
      (fun p _ => (hslice (hg i)).differentiable (by simp) p)
      (fun p _ => (hslice hf).differentiable (by simp) p)
    refine h.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun p => ?_)))
    exact congrArg (· * f (p, w)) (fderiv_slice_left (hg i) p w (b i))
  have hfull (h : P → ℝ) (hh : ∀ p ∉ K, h p = 0) : ∫ p in K, h p ∂μ = ∫ p, h p ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hh
  have hz₁ (p) (hp : p ∉ K) : fderiv ℝ m (p, w) (0, X w) * f (p, w) = 0 := by
    rw [fderiv_eq_zero_of_notMem hK.isClosed hmK hp, zero_mul]
  have hz₂ (i) (p) (hp : p ∉ K) : fderiv ℝ (g i) (p, w) (b i, 0) * f (p, w) = 0 := by
    rw [fderiv_eq_zero_of_notMem hK.isClosed (hgK i) hp, zero_mul]
  have hc₀ : Continuous fun p => fderiv ℝ m (p, w) (0, X w) * f (p, w) :=
    (((hd hm).continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const).mul (hslice hf).continuous
  have hi₀ : IntegrableOn (fun p => fderiv ℝ m (p, w) (0, X w) * f (p, w)) K μ :=
    hc₀.continuousOn.integrableOn_compact hK
  have hi₁ (i) : IntegrableOn (fun p => g i (p, w) * fderiv ℝ (fun p => f (p, w)) p (b i)) K μ :=
    ((hslice (hg i)).continuous.mul (((hslice hf).continuous_fderiv
      (by simp)).clm_apply continuous_const)).continuousOn.integrableOn_compact hK
  have hi₂ (i) : IntegrableOn (fun p => fderiv ℝ (g i) (p, w) (b i, 0) * f (p, w)) K μ :=
    ((((hd (hg i)).continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const).mul (hslice hf).continuous).continuousOn.integrableOn_compact hK
  rw [h₁, joinedLinearKernelOp_apply]
  simp only [h₂]
  rw [integral_add hi₀ (integrable_finsetSum _ fun i _ => hi₁ i), integral_finsetSum _ fun i _ => hi₁ i]
  have h₄ (i) : ∫ p in K, g i (p, w) * fderiv ℝ (fun p => f (p, w)) p (b i) ∂μ =
      -∫ p in K, fderiv ℝ (g i) (p, w) (b i, 0) * f (p, w) ∂μ := by
    rw [hfull _ fun p hp => by rw [hgK i p hp, zero_mul], h₃, hfull _ (hz₂ i)]
  simp only [h₄]
  rw [sum_neg_distrib, ← sub_eq_add_neg, ← integral_finsetSum _ fun i _ => hi₂ i,
    ← integral_sub hi₀ (integrable_finsetSum _ fun i _ => hi₂ i)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change _ - ∑ i, _ = (fderiv ℝ m (p, w) (0, X w) - ∑ i, fderiv ℝ (g i) (p, w) (b i, 0)) * f (p, w)
  rw [sub_mul, sum_mul]

/-- Lemma B.1(i): all derivatives of an average with smooth kernel are bounded by the supremum of
the function. -/
theorem exists_joinedLinearKernelOp_jet_le {I : Type*} [Fintype I]
    {D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
    (hD : ∀ i, JoinedLinearLift Φ (D i)) {Q : Set E} (hQ : IsCompact Q) (k : ℕ)
    (hmK : ∀ p ∉ K, ∀ w, m (p, w) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : joinedSmoothAlgebra E), ∀ w ∈ Q, ∀ B : ℝ, 0 ≤ B →
      (∀ p ∈ K, |(u : E → ℝ) (Φ (p, w))| ≤ B) →
        smallJet (joinedLinearPoint w) D k (joinedLinearKernelOp μ hΦ hK hm u) ≤ C * B := by
  induction k generalizing m with
  | zero => exact exists_joinedLinearKernelOp_le μ hΦ hK hm hQ
  | succ k ih =>
    obtain ⟨C₀, hC₀, h₀⟩ := exists_joinedLinearKernelOp_le μ hΦ hK hm hQ
    choose m' hm' hmK' hD' using fun i => (hD i).exists_kernel (μ := μ) hΦ hK hm hmK
    choose C hC h using fun i => ih (hm' i) (hmK' i)
    refine ⟨C₀ + ∑ i, C i, add_nonneg hC₀ (sum_nonneg fun i _ => hC i), fun u w hw B hB hu => ?_⟩
    rw [add_mul, sum_mul]
    refine add_le_add (h₀ u w hw B hB hu) (sum_le_sum fun i _ => ?_)
    rw [hD']
    exact h i u w hw B hB hu

end Derivative

end NLW
