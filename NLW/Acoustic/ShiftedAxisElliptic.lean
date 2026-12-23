module

public import NLW.Acoustic.ShiftedNormalRegularity
public import NLW.Acoustic.AcousticMultiplierAveraging
import NLW.Acoustic.AcousticTubeLimit
import NLW.Radial.WeakPairing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cartesian energy estimates for axis regularity

The spatial block of the shifted chart operator is coercive near the axis.
The difference-quotient energy calculation is made on a spatial energy
space, with the angles acting as parameters in its scalar product.

This file proves the cutoff identity, Caccioppoli estimate, and the
full-space weak-gradient bootstrap with given scalar and flux sources.
It does not localize the shifted weak equation to this graph, and it does not iterate
on nested balls with the angular and mixed terms of that equation as sources.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace NLW

section Energy

variable {V H G : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The forward quotient associated to one translation. -/
noncomputable def axisDifferenceQuotient {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℝ) (T : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := t⁻¹ • (T - LinearMap.id)

private theorem axisDifferenceQuotient_pair {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (T S : E →ₗᵢ[ℝ] E) (hinv : ∀ a, T (S a) = a) (a b : E) :
    ⟪a, axisDifferenceQuotient (-t) S.toLinearMap b⟫_ℝ =
      -⟪axisDifferenceQuotient t T.toLinearMap a, b⟫_ℝ := by
  have h : ⟪a, S b⟫_ℝ = ⟪T a, b⟫_ℝ := by
    rw [← T.inner_map_map a (S b), hinv]
  simp only [axisDifferenceQuotient, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearIsometry.coe_toLinearMap, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, inv_neg, h, neg_mul]

/-- **Difference-quotient Caccioppoli estimate** (Theorem 3(i) and Section 5.5). Here `J` is
inclusion into scalar `L²` and `D` is spatial gradient. `R` and `S` are respectively the backward
and forward translations on the test space. `A'` is the translated principal coefficient. The scalar
source is not differentiated; a divergence source `q` costs one spatial difference quotient. The
equation is tested with `-δ₋δ₊u`. -/
theorem norm_axisDifferenceQuotient_gradient_le
    (J : V →ₗ[ℝ] H) (D : V →ₗ[ℝ] G) (u : V)
    (R S : V →ₗ[ℝ] V) (T₀ : H →ₗᵢ[ℝ] H) (T U : G →ₗᵢ[ℝ] G)
    (hJ : ∀ v, J (R v) = T₀ (J v)) (hDR' : ∀ v, D (R v) = U (D v))
    (hDS' : ∀ v, D (S v) = T (D v)) (hinv : ∀ a, T (U a) = a)
    (A A' : G →ₗ[ℝ] G) (hA : ∀ a, T (A a) = A' (T a))
    (f : H) (q : G) {t lam C B : ℝ} (ht : t ≠ 0) (hlam : 0 < lam) (hC₀ : 0 ≤ C)
    (hell : ∀ a, lam * ‖a‖ ^ 2 ≤ ⟪A' a, a⟫_ℝ)
    (hbound : ∀ v, ‖axisDifferenceQuotient (-t) T₀.toLinearMap (J v)‖ ≤ C * ‖D v‖)
    (hLip : ‖(A' - A) (D u)‖ ≤ ‖t‖ * B)
    (heq : ∀ v, ⟪A (D u), D v⟫_ℝ = ⟪f, J v⟫_ℝ + ⟪q, D v⟫_ℝ) :
    ‖axisDifferenceQuotient t T.toLinearMap (D u)‖ ≤
      (‖f‖ * C + ‖axisDifferenceQuotient t T.toLinearMap q‖ + B) / lam := by
  let v := axisDifferenceQuotient t S u
  let w := D v
  have hw : w = axisDifferenceQuotient t T.toLinearMap (D u) := by
    simp only [w, v, axisDifferenceQuotient, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hDS', LinearIsometry.coe_toLinearMap]
  rw [← hw]
  have hDR : D (axisDifferenceQuotient (-t) R v) = axisDifferenceQuotient (-t) U.toLinearMap w := by
    simp only [axisDifferenceQuotient, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hDR', w, LinearIsometry.coe_toLinearMap]
  have hJR : J (axisDifferenceQuotient (-t) R v) = axisDifferenceQuotient (-t) T₀.toLinearMap (J v) := by
    simp only [axisDifferenceQuotient, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hJ, LinearIsometry.coe_toLinearMap]
  have he := heq (axisDifferenceQuotient (-t) R v)
  rw [hDR, hJR, axisDifferenceQuotient_pair t T U hinv,
    axisDifferenceQuotient_pair t T U hinv] at he
  have hcomm : axisDifferenceQuotient t T.toLinearMap (A (D u)) =
      A' w + t⁻¹ • (A' - A) (D u) := by
    rw [hw]
    simp only [axisDifferenceQuotient, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearIsometry.coe_toLinearMap, hA, map_smul, map_sub,
      ← smul_add, sub_add_sub_cancel]
  rw [hcomm, inner_add_left] at he
  have hLip' : ‖t⁻¹ • (A' - A) (D u)‖ ≤ B := by
    rw [norm_smul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ (norm_pos_iff.mpr ht)).2 (by simpa only [mul_comm B] using hLip)
  have h₁ := real_inner_le_norm (-f) (axisDifferenceQuotient (-t) T₀.toLinearMap (J v))
  have h₂ := real_inner_le_norm (axisDifferenceQuotient t T.toLinearMap q) w
  have h₃ := real_inner_le_norm (-(t⁻¹ • (A' - A) (D u))) w
  simp only [inner_neg_left, norm_neg] at h₁ h₃
  have hC := mul_le_mul_of_nonneg_left (hbound v) (norm_nonneg f)
  have hL := mul_le_mul_of_nonneg_right hLip' (norm_nonneg w)
  have hest : lam * ‖w‖ ^ 2 ≤ (‖f‖ * C + ‖axisDifferenceQuotient t T.toLinearMap q‖ + B) * ‖w‖ := by
    rw [add_mul, add_mul, mul_assoc]
    linarith only [hell w, he, h₁, h₂, h₃, hC, hL]
  apply (le_div_iff₀ hlam).2
  rcases eq_or_lt_of_le (norm_nonneg w) with hz | hz
  · rw [← hz, zero_mul]
    exact add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) hC₀) (norm_nonneg _))
      ((norm_nonneg _).trans hLip')
  · apply le_of_mul_le_mul_right _ hz
    convert hest using 1
    ring

/-- Norm-differentiable isometric orbits satisfy the first-order translation
bound, by the mean-value estimate on the segment joining `0` to `t`. -/
theorem norm_axisDifferenceQuotient_le_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → E →ₗᵢ[ℝ] E) (hzero : ∀ a, T 0 a = a)
    {a b : E} (hd : ∀ s, HasDerivAt (fun r : ℝ ↦ T r a) (T s b) s) (t : ℝ) :
    ‖axisDifferenceQuotient t (T t).toLinearMap a‖ ≤ ‖b‖ := by
  by_cases ht : t = 0
  · simp [axisDifferenceQuotient, ht]
  have hd' (s : ℝ) : HasDerivAt (fun r : ℝ ↦ T (t * r) a) (t • T (t * s) b) s := by
    simpa only [Function.comp_def, id_eq, mul_one] using (hd (t * s)).scomp s ((hasDerivAt_id s).const_mul t)
  have hnorm := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ ↦ (hd' s).hasDerivWithinAt)
    (C := ‖t‖ * ‖b‖) (fun s _ ↦ by rw [norm_smul, LinearIsometry.norm_map])
  simp only [mul_zero, mul_one, hzero] at hnorm
  simpa only [axisDifferenceQuotient, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearIsometry.coe_toLinearMap, norm_smul, norm_inv, ← div_eq_inv_mul]
    using (div_le_iff₀ (norm_pos_iff.mpr ht)).2 (hnorm.trans_eq (mul_comm _ _))

/-- The norm bound on spatial quotients of a gradient gives a weak second
spatial derivative, tested on norm-differentiable translation orbits. -/
theorem exists_weak_axisDeriv_of_norm_differenceQuotient_le
    [CompleteSpace G] (T : ℝ → G →ₗᵢ[ℝ] G)
    (hzero : ∀ a, T 0 a = a) (hinv : ∀ t a, T t (T (-t) a) = a)
    {a : G} {M : ℝ} (hM : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖axisDifferenceQuotient t (T t).toLinearMap a‖ ≤ M) :
    ∃ b : G, ‖b‖ ≤ M ∧ ∀ φ ψ : G,
      HasDerivAt (fun t : ℝ ↦ T t φ) ψ 0 → ⟪φ, b⟫_ℝ = -⟪ψ, a⟫_ℝ := by
  obtain ⟨l, b, hl, hle, hb, hw⟩ := exists_weak_limit_of_eventually_norm_le hM
  have : l.NeBot := hl
  refine ⟨b, hb, fun φ ψ hd ↦ ?_⟩
  have hrev : HasDerivAt (fun t : ℝ ↦ T (-t) φ) (-ψ) 0 := by
    simpa only [Function.comp_def, neg_one_smul] using
      hd.scomp_of_eq 0 (hasDerivAt_neg' (0 : ℝ)) (by rw [neg_zero])
  have hq : Tendsto (fun t : ℝ ↦ t⁻¹ • (T (-t) φ - φ)) l (𝓝 (-ψ)) := by
    apply Tendsto.mono_left _ hle
    simpa only [sub_zero, zero_add, neg_zero, hzero] using hrev.tendsto_slope_zero
  have hp : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (T (-t) φ - φ), a⟫_ℝ) l
      (𝓝 ⟪-ψ, a⟫_ℝ) := hq.inner tendsto_const_nhds
  have he (t : ℝ) :
      ⟪t⁻¹ • (T (-t) φ - φ), a⟫_ℝ = ⟪φ, axisDifferenceQuotient t (T t).toLinearMap a⟫_ℝ := by
    have h := axisDifferenceQuotient_pair t (T t) (T (-t)) (hinv t) a φ
    rw [real_inner_comm _ a, real_inner_comm φ _] at h
    simpa only [axisDifferenceQuotient, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearIsometry.coe_toLinearMap, inv_neg, neg_smul, LinearMap.neg_apply,
      inner_neg_left,
      neg_inj] using h
  simpa only [inner_neg_left] using
    tendsto_nhds_unique (tendsto_weakSpace_iff_inner.mp hw φ) (hp.congr he)

/-- Cutoff of a divergence-form equation. The localized equation has a new
scalar source and a new flux source. `b` is multiplication by the gradient
of the cutoff and `b'` its adjoint. `A₁` can be a globally elliptic extension
of `A` since it acts only on the gradient of the localized solution. -/
theorem axis_cutoff_weakEquation
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (J : V →ₗ[ℝ] H) (D : V →ₗ[ℝ] G) (j : W →ₗ[ℝ] H) (d : W →ₗ[ℝ] G)
    (c : V →ₗ[ℝ] W) (c' : W →ₗ[ℝ] V) (m : H →ₗ[ℝ] H) (n : G →ₗ[ℝ] G)
    (b : H →ₗ[ℝ] G) (b' : G →ₗ[ℝ] H) (A A₁ : G →ₗ[ℝ] G)
    (hm : ∀ x y, ⟪x, m y⟫_ℝ = ⟪m x, y⟫_ℝ)
    (hn : ∀ x y, ⟪x, n y⟫_ℝ = ⟪n x, y⟫_ℝ)
    (hb : ∀ x y, ⟪x, b y⟫_ℝ = ⟪b' x, y⟫_ℝ)
    (hj : ∀ v, J (c' v) = m (j v))
    (hd : ∀ v, D (c' v) = n (d v) + b (j v))
    (hc : ∀ u, d (c u) = n (D u) + b (J u))
    (hA : ∀ x, A₁ (n x) = n (A x))
    (u : V) (f : H) (q : G)
    (heq : ∀ v, ⟪A (D u), D v⟫_ℝ = ⟪f, J v⟫_ℝ + ⟪q, D v⟫_ℝ) :
    ∀ v, ⟪A₁ (d (c u)), d v⟫_ℝ =
      ⟪m f + b' (q - A (D u)), j v⟫_ℝ + ⟪n q + A₁ (b (J u)), d v⟫_ℝ := by
  intro v
  have hv := heq (c' v)
  rw [hj, hd, inner_add_right, inner_add_right, hm, hn, hn, hb, hb] at hv
  simp only [hc, map_add, hA, map_sub, inner_add_left, inner_sub_left]
  linarith only [hv]

/-- The full-space second spatial derivative step after localization (Theorem 3(i)). `X` translates
the scalar space, `T` the gradient space, and `R` the spatial energy space. The source `q` is
allowed to be a flux with one bounded spatial difference quotient, as is needed for cutoff and
coefficient commutator terms. -/
theorem exists_weak_axisDeriv_gradient
    [CompleteSpace G] (J : V →ₗ[ℝ] H) (D : V →ₗ[ℝ] G) (u : V)
    (R : ℝ → V →ₗ[ℝ] V) (X : ℝ → H →ₗᵢ[ℝ] H) (T : ℝ → G →ₗᵢ[ℝ] G)
    (hJ : ∀ t v, J (R t v) = X t (J v)) (hD : ∀ t v, D (R t v) = T t (D v))
    (hX : ∀ a, X 0 a = a) (hzero : ∀ a, T 0 a = a)
    (hinv : ∀ t a, T t (T (-t) a) = a)
    (A : G →ₗ[ℝ] G) (f : H) (q : G) {lam C B Q : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C)
    (hell : ∀ a, lam * ‖a‖ ^ 2 ≤ ⟪A a, a⟫_ℝ)
    (horbit : ∀ v, ∃ jv : H, ‖jv‖ ≤ C * ‖D v‖ ∧
      ∀ s, HasDerivAt (fun r : ℝ ↦ X r (J v)) (X s jv) s)
    (hcomm : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖T t (A (T (-t) (D u))) - A (D u)‖ ≤ ‖t‖ * B)
    (hq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖axisDifferenceQuotient t (T t).toLinearMap q‖ ≤ Q)
    (heq : ∀ v, ⟪A (D u), D v⟫_ℝ = ⟪f, J v⟫_ℝ + ⟪q, D v⟫_ℝ) :
    ∃ g : G, ‖g‖ ≤ (‖f‖ * C + Q + B) / lam ∧ ∀ φ ψ : G,
      HasDerivAt (fun t : ℝ ↦ T t φ) ψ 0 → ⟪φ, g⟫_ℝ = -⟪ψ, D u⟫_ℝ := by
  apply exists_weak_axisDeriv_of_norm_differenceQuotient_le T hzero hinv
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hn, hcomm, hq] with t ht hcomm' hq'
  have hinv' (a : G) : T (-t) (T t a) = a := by simpa only [neg_neg] using hinv (-t) a
  let A' := (T t).toLinearMap.comp (A.comp (T (-t)).toLinearMap)
  have hA' (a : G) : A' (T t a) = T t (A a) := by
    change T t (A (T (-t) (T t a))) = T t (A a)
    rw [hinv']
  have hAell (a : G) : lam * ‖a‖ ^ 2 ≤ ⟪A' a, a⟫_ℝ := by
    rw [← hinv t a, hA', LinearIsometry.inner_map_map, LinearIsometry.norm_map]
    exact hell _
  have hbound (v : V) : ‖axisDifferenceQuotient (-t) (X (-t)).toLinearMap (J v)‖ ≤ C * ‖D v‖ := by
    obtain ⟨jv, hjv, hd⟩ := horbit v
    exact (norm_axisDifferenceQuotient_le_of_hasDerivAt X hX hd (-t)).trans hjv
  refine (norm_axisDifferenceQuotient_gradient_le J D u (R (-t)) (R t)
    (X (-t)) (T t) (T (-t)) (hJ (-t)) (hD (-t)) (hD t) (hinv t) A A'
    (fun a ↦ (hA' a).symm) f q ht hlam hC hAell hbound hcomm' heq).trans ?_
  exact div_le_div_of_nonneg_right (add_le_add_left (add_le_add_right hq' _) _) hlam.le

private theorem norm_le_of_dense_inner_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E} (hS : Dense S)
    {a : E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ y ∈ S, ‖⟪y, a⟫_ℝ‖ ≤ C * ‖y‖) :
    ‖a‖ ≤ C := by
  have hclosed : IsClosed {y : E | ‖⟪y, a⟫_ℝ‖ ≤ C * ‖y‖} :=
    isClosed_le ((continuous_id.inner continuous_const).norm) (continuous_const.mul continuous_norm)
  have ha : a ∈ closure S := hS a
  have h' : ‖⟪a, a⟫_ℝ‖ ≤ C * ‖a‖ := closure_minimal (fun _ hy ↦ h _ hy) hclosed ha
  rw [ real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), pow_two] at h'
  rcases (norm_nonneg a).eq_or_lt with h₀ | h₀
  · rwa [← h₀]
  · exact le_of_mul_le_mul_right h' h₀

/-- For a strongly continuous isometric translation flow, a weak derivative
identified on a dense set of differentiable tests is also a norm derivative.
This allows the recovered gradient to be used in further translation
commutators without assuming its differentiability in advance. -/
theorem hasDerivAt_of_weak_axisDeriv
    (T : AcousticTranslationFlow G) {a b : G} {S : Set G} (hS : Dense S)
    (hd : ∀ φ ∈ S, ∃ ψ, HasDerivAt (fun t : ℝ ↦ T.act t φ) ψ 0)
    (hw : ∀ φ ψ : G, HasDerivAt (fun t : ℝ ↦ T.act t φ) ψ 0 →
      ⟪φ, b⟫_ℝ = -⟪ψ, a⟫_ℝ) :
    HasDerivAt (fun t : ℝ ↦ T.act t a) b 0 := by
  have hinv (t : ℝ) (z : G) : T.act t (T.act (-t) z) = z := by
    rw [← T.act_add, add_neg_cancel, T.act_zero]
  have hpair (t : ℝ) (φ z : G) : ⟪T.act (-t) φ, z⟫_ℝ = ⟪φ, T.act t z⟫_ℝ := by
    rw [← (T.act t).inner_map_map, hinv]
  have hcurve (φ : G) (hφ : φ ∈ S) (s : ℝ) :
      HasDerivAt (fun t : ℝ ↦ ⟪φ, T.act t a⟫_ℝ) ⟪φ, T.act s b⟫_ℝ s := by
    obtain ⟨ψ, hψ⟩ := hd φ hφ
    have hφ' : HasDerivAt (fun r : ℝ ↦ T.act r (T.act (-s) φ)) (T.act (-s) ψ) 0 := by
      have h := (T.act (-s)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hψ
      convert h using 1
      · ext r
        change T.act r (T.act (-s) φ) = T.act (-s) (T.act r φ)
        rw [← T.act_add, ← T.act_add, add_comm r]
      · rfl
    have hh : HasDerivAt (fun t : ℝ ↦ T.act (-t) φ) (-(T.act (-s) ψ)) s := by
      have h := hφ'.scomp_of_eq s ((hasDerivAt_neg' s).add_const s) (by simp)
      convert h using 1
      · ext r
        change T.act (-r) φ = T.act (-r + s) (T.act (-s) φ)
        rw [← T.act_add, add_assoc, add_neg_cancel, add_zero]
      · exact (neg_one_smul ℝ _).symm
    have he := hh.inner (hasDerivAt_const s a) (𝕜 := ℝ)
    rw [inner_zero_right, zero_add, inner_neg_left, ← hw _ _ hφ', hpair] at he
    exact he.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hpair t φ a |>.symm)
  have hbnow : ContinuousAt (fun t : ℝ ↦ T.act t b) 0 :=
    (T.continuous_act.comp (continuous_id.prodMk continuous_const)).continuousAt
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbδ⟩ := Metric.continuousAt_iff.mp hbnow (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  have herr : ‖T.act t a - a - t • b‖ ≤ (ε / 2 * ‖t‖) := by
    apply norm_le_of_dense_inner_bound hS (mul_nonneg (half_pos hε).le (norm_nonneg t))
    intro φ hφ
    let F : ℝ → ℝ := fun s ↦ ⟪φ, T.act (t * s) a - a - (t * s) • b⟫_ℝ
    have hF (s : ℝ) : HasDerivAt F (t * ⟪φ, T.act (t * s) b - b⟫_ℝ) s := by
      have h := (hcurve φ hφ (t * s)).comp s ((hasDerivAt_id s).const_mul t)
      have h' := (h.sub_const ⟪φ, a⟫_ℝ).sub (((hasDerivAt_id s).const_mul t).mul_const ⟪φ, b⟫_ℝ)
      simp only [id_eq, mul_one, Function.comp_def] at h'
      simp only [F, inner_sub_right, real_inner_smul_right]
      convert h' using 1
      ring
    have hbound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
        ‖t * ⟪φ, T.act (t * s) b - b⟫_ℝ‖ ≤ (ε / 2 * ‖t‖) * ‖φ‖ := by
      have hts : dist (t * s) 0 < δ := by
        rw [dist_zero_right, norm_mul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_right (norm_nonneg t) hs.2.le).trans_lt (by
          simpa only [Metric.mem_ball, dist_zero_right] using ht)
      have hh : ‖T.act (t * s) b - b‖ ≤ ε / 2 := by
        simpa only [dist_eq_norm, T.act_zero] using (hbδ hts).le
      rw [norm_mul, show ε / 2 * ‖t‖ * ‖φ‖ = ‖t‖ * (‖φ‖ * (ε / 2)) by ring]
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg φ)))
        (norm_nonneg t)
    simpa only [F, mul_one, mul_zero, T.act_zero, zero_smul, sub_self, sub_zero, inner_zero_right]
      using norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ ↦ (hF s).hasDerivWithinAt) hbound
  rw [dist_zero_right, sub_zero, T.act_zero, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ‖t‖⁻¹ * (ε / 2 * ‖t‖) := mul_le_mul_of_nonneg_left herr (by positivity)
    _ ≤ ε / 2 := by
      by_cases h : ‖t‖ = 0
      · simpa only [h, inv_zero, zero_mul] using (half_pos hε).le
      · rw [show ‖t‖⁻¹ * (ε / 2 * ‖t‖) = (‖t‖⁻¹ * ‖t‖) * (ε / 2) by ring,
          inv_mul_cancel₀ h, one_mul]
    _ < ε := half_lt_self hε

/-- Strong differentiation of the two component orbits takes place in the
same energy space when the graph of the spatial gradient is closed. -/
theorem exists_axisEnergy_deriv_of_isClosed_range
    (J : V →ₗ[ℝ] H) (D : V →ₗ[ℝ] G)
    (hclosed : IsClosed (Set.range fun v : V ↦ (J v, D v)))
    (R : ℝ → V →ₗ[ℝ] V) (X : ℝ → H →ₗᵢ[ℝ] H) (T : ℝ → G →ₗᵢ[ℝ] G)
    (hJ : ∀ t v, J (R t v) = X t (J v)) (hD : ∀ t v, D (R t v) = T t (D v))
    (hX : ∀ a, X 0 a = a) (hT : ∀ a, T 0 a = a)
    {u : V} {a : H} {b : G}
    (ha : HasDerivAt (fun t : ℝ ↦ X t (J u)) a 0)
    (hb : HasDerivAt (fun t : ℝ ↦ T t (D u)) b 0) :
    ∃ v : V, J v = a ∧ D v = b := by
  have h := ha.tendsto_slope_zero.prodMk_nhds hb.tendsto_slope_zero
  have he (t : ℝ) :
      (t⁻¹ • (X t (J u) - X 0 (J u)), t⁻¹ • (T t (D u) - T 0 (D u))) =
        (J (axisDifferenceQuotient t (R t) u), D (axisDifferenceQuotient t (R t) u)) := by
    simp only [axisDifferenceQuotient, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hJ, hD, hX, hT]
  simp only [zero_add] at h
  obtain ⟨v, hv⟩ := hclosed.mem_of_tendsto (h.congr he)
    (Eventually.of_forall (fun t ↦ ⟨axisDifferenceQuotient t (R t) u, rfl⟩))
  exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩

private theorem axis_inner_translate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Y : AcousticTranslationFlow E) (t : ℝ) (a b : E) :
    ⟪a, Y.act (-t) b⟫_ℝ = ⟪Y.act t a, b⟫_ℝ := by
  rw [← (Y.act t).inner_map_map, ← Y.act_add, add_neg_cancel, Y.act_zero]

/-- Commuting a spatial derivative through the divergence equation costs only
one derivative of the principal coefficient, as a flux source. The weak
equation at the next order is proved by translating the original tests and
differentiating the translated identity. -/
theorem axis_weakEquation_deriv
    (J : V →ₗ[ℝ] H) (D : V →ₗ[ℝ] G) (u u' : V)
    (R : ℝ → V →ₗ[ℝ] V) (X : AcousticTranslationFlow H) (T : AcousticTranslationFlow G)
    (hJ : ∀ t v, J (R t v) = X.act t (J v)) (hD : ∀ t v, D (R t v) = T.act t (D v))
    (A : G →L[ℝ] G) (A' : G →L[ℝ] G) (f f' : H) (q q' : G)
    (hA : HasDerivAt (fun t : ℝ ↦ (T.act t).toContinuousLinearMap.comp
      (A.comp (T.act (-t)).toContinuousLinearMap)) A' 0)
    (hu : HasDerivAt (fun t : ℝ ↦ T.act t (D u)) (D u') 0)
    (hf : HasDerivAt (fun t : ℝ ↦ X.act t f) f' 0)
    (hq : HasDerivAt (fun t : ℝ ↦ T.act t q) q' 0)
    (heq : ∀ v, ⟪A (D u), D v⟫_ℝ = ⟪f, J v⟫_ℝ + ⟪q, D v⟫_ℝ) :
    ∀ v, ⟪A (D u'), D v⟫_ℝ = ⟪f', J v⟫_ℝ + ⟪q' - A' (D u), D v⟫_ℝ := by
  intro v
  let B (t : ℝ) := (T.act t).toContinuousLinearMap.comp (A.comp (T.act (-t)).toContinuousLinearMap)
  have hb (t : ℝ) : B t (T.act t (D u)) = T.act t (A (D u)) := by
    change T.act t (A (T.act (-t) (T.act t (D u)))) = _
    rw [← T.act_add, neg_add_cancel, T.act_zero]
  have he (t : ℝ) : ⟪B t (T.act t (D u)), D v⟫_ℝ =
      ⟪X.act t f, J v⟫_ℝ + ⟪T.act t q, D v⟫_ℝ := by
    have h := heq (R (-t) v)
    rw [hJ, hD, axis_inner_translate T t, axis_inner_translate X t,
      axis_inner_translate T t] at h
    rw [hb]
    exact h
  have hd₁ := (hA.clm_apply hu).inner (hasDerivAt_const (0 : ℝ) (D v)) (𝕜 := ℝ)
  have hd₂ := (hf.inner (hasDerivAt_const (0 : ℝ) (J v)) (𝕜 := ℝ)).add
    (hq.inner (hasDerivAt_const (0 : ℝ) (D v)) (𝕜 := ℝ))
  have hd := hd₁.unique (hd₂.congr_of_eventuallyEq (Eventually.of_forall he))
  simp only [T.act_zero, neg_zero, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, inner_zero_right, zero_add, inner_add_left] at hd
  rw [inner_sub_left]
  linarith only [hd]

/-- The differentiable vectors of a strongly continuous translation flow are
 dense. Short interval averages have a derivative by the endpoint formula. -/
theorem dense_axisOrbit_differentiable [CompleteSpace G] (T : AcousticTranslationFlow G) :
    Dense {φ : G | ∃ ψ, HasDerivAt (fun t : ℝ ↦ T.act t φ) ψ 0} := by
  intro a
  rw [Metric.mem_closure_iff]
  intro ε hε
  let F : ℝ → G := fun t ↦ T.act t a
  have hc : Continuous F := T.continuous_act.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  let s := δ / 2
  have hs : 0 < s := half_pos hδ
  let w := s⁻¹ • ∫ t in (0 : ℝ)..s, F t
  refine ⟨w, ⟨s⁻¹ • (F s - F 0), ?_⟩, ?_⟩
  · let I (x : ℝ) := ∫ t in (0 : ℝ)..x, F t
    have hI (x : ℝ) : HasDerivAt I (F x) x :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hIs : HasDerivAt I (F s) (0 + s) := by simpa only [zero_add] using hI s
    have h := ((hIs.comp_add_const 0 s).sub (hI 0)).const_smul s⁻¹
    apply h.congr_of_eventuallyEq
    filter_upwards with t
    change T.act t w = s⁻¹ • (I (t + s) - I t)
    symm
    rw [show I (t + s) - I t = ∫ x in t..t+s, F x by
      dsimp only [I]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
        (hc.intervalIntegrable t (t+s)), add_sub_cancel_left]]
    dsimp only [w]
    rw [map_smul, ← LinearIsometry.intervalIntegral_comp_comm]
    congr 1
    simpa only [F, Function.comp_def, ← T.act_add t, add_comm t s, add_comm t, zero_add]
      using (intervalIntegral.integral_comp_add_right F (a := 0) (b := s) t).symm
  · have hw : w - a = s⁻¹ • ∫ t in (0 : ℝ)..s, (F t - a) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (intervalIntegrable_const),
        intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [dist_comm, dist_eq_norm, hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    have hb (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) s) : ‖F t - a‖ ≤ ε / 2 := by
      have ht' : t ∈ Ioc (0 : ℝ) s := by simpa only [Set.uIoc_of_le hs.le] using ht
      have hd : dist t 0 < δ := by
        rw [dist_zero_right, Real.norm_of_nonneg ht'.1.le]
        exact ht'.2.trans_lt (half_lt_self hδ)
      simpa only [dist_eq_norm, F, T.act_zero] using (hball hd).le
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos hs] at hi
    calc
      _ ≤ s⁻¹ * (ε / 2 * s) := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hs.le)
      _ = ε / 2 := by rw [mul_comm (ε / 2) s, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      _ < ε := half_lt_self hε

/-- An energy-space derivative of the localized solution, obtained by
cutoff difference quotients rather than by differentiating the weak equation
first. The scalar source is merely square-integrable in this step. -/
theorem exists_axisEnergy_deriv_of_weakEquation
    [CompleteSpace G] (J : V →ₗ[ℝ] H) (D : V →ₗ[ℝ] G) (u : V)
    (hclosed : IsClosed (Set.range fun v : V ↦ (J v, D v)))
    (R : ℝ → V →ₗ[ℝ] V) (X : AcousticTranslationFlow H) (T : AcousticTranslationFlow G)
    (hJ : ∀ t v, J (R t v) = X.act t (J v)) (hD : ∀ t v, D (R t v) = T.act t (D v))
    (A : G →ₗ[ℝ] G) (f : H) (q : G) {lam C B Q : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C)
    (hell : ∀ a, lam * ‖a‖ ^ 2 ≤ ⟪A a, a⟫_ℝ)
    (horbit : ∀ v, ∃ jv : H, ‖jv‖ ≤ C * ‖D v‖ ∧
      ∀ s, HasDerivAt (fun r : ℝ ↦ X.act r (J v)) (X.act s jv) s)
    (hcomm : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖T.act t (A (T.act (-t) (D u))) - A (D u)‖ ≤ ‖t‖ * B)
    (hq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖axisDifferenceQuotient t (T.act t).toLinearMap q‖ ≤ Q)
    (heq : ∀ v, ⟪A (D u), D v⟫_ℝ = ⟪f, J v⟫_ℝ + ⟪q, D v⟫_ℝ)
    {S : Set G} (hS : Dense S)
    (hd : ∀ φ ∈ S, ∃ ψ, HasDerivAt (fun t : ℝ ↦ T.act t φ) ψ 0) :
    ∃ u' : V, ‖D u'‖ ≤ (‖f‖ * C + Q + B) / lam ∧
      HasDerivAt (fun t : ℝ ↦ X.act t (J u)) (J u') 0 ∧
      HasDerivAt (fun t : ℝ ↦ T.act t (D u)) (D u') 0 := by
  have hinv (t : ℝ) (a : G) : T.act t (T.act (-t) a) = a := by
    rw [← T.act_add, add_neg_cancel, T.act_zero]
  obtain ⟨b, hb, hw⟩ := exists_weak_axisDeriv_gradient J D u R X.act T.act hJ hD
    X.act_zero T.act_zero hinv A f q hlam hC hell horbit hcomm hq heq
  have hdg := hasDerivAt_of_weak_axisDeriv T hS hd hw
  obtain ⟨a, _, hda⟩ := horbit u
  have hda₀ : HasDerivAt (fun r : ℝ ↦ X.act r (J u)) a 0 := by
    simpa only [X.act_zero] using hda 0
  obtain ⟨u', hj, hd⟩ := exists_axisEnergy_deriv_of_isClosed_range J D hclosed R X.act T.act
    hJ hD X.act_zero T.act_zero hda₀ hdg
  refine ⟨u', ?_, ?_, ?_⟩
  · simpa only [hd] using hb
  · simpa only [hj] using hda₀
  · simpa only [hd] using hdg

end Energy

section GradientGraph

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The full-space weak gradient graph. `P i` extracts the gradient component
in direction `i`; the identity tests against differentiable scalar orbits. -/
def axisWeakGradientGraph (X : ι → AcousticTranslationFlow H) (P : ι → G →L[ℝ] H) :
    Submodule ℝ (H × G) where
  carrier := {w | ∀ i φ ψ, HasDerivAt (fun t : ℝ ↦ (X i).act t φ) ψ 0 →
    ⟪φ, P i w.2⟫_ℝ = -⟪ψ, w.1⟫_ℝ}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i φ ψ h
    change ⟪φ, P i (u.2 + v.2)⟫_ℝ = -⟪ψ, u.1 + v.1⟫_ℝ
    rw [map_add, inner_add_right, inner_add_right, hu i φ ψ h, hv i φ ψ h, neg_add]
  smul_mem' := by
    intro c u hu i φ ψ h
    change ⟪φ, P i (c • u.2)⟫_ℝ = -⟪ψ, c • u.1⟫_ℝ
    rw [map_smul, real_inner_smul_right, real_inner_smul_right, hu i φ ψ h, mul_neg]

/-- The weak gradient graph is closed in scalar and gradient `L²`. -/
theorem isClosed_axisWeakGradientGraph (X : ι → AcousticTranslationFlow H) (P : ι → G →L[ℝ] H) :
    IsClosed (axisWeakGradientGraph X P : Set (H × G)) := by
  change IsClosed {w : H × G | ∀ i φ ψ, HasDerivAt (fun t : ℝ ↦ (X i).act t φ) ψ 0 →
    ⟪φ, P i w.2⟫_ℝ = -⟪ψ, w.1⟫_ℝ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun φ ↦ isClosed_iInter fun ψ ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_const.inner ((P i).continuous.comp continuous_snd))
      (continuous_const.inner continuous_fst).neg

/-- The scalar derivative in the weak gradient graph is norm-differentiable
and its size is controlled by the component of the gradient. -/
theorem hasDerivAt_axisWeakGradientGraph [CompleteSpace H]
    (X : ι → AcousticTranslationFlow H) (P : ι → G →L[ℝ] H)
    (u : axisWeakGradientGraph X P) (i : ι) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (X i).act t u.val.1) ((X i).act s (P i u.val.2)) s := by
  have h := hasDerivAt_of_weak_axisDeriv (X i) (dense_axisOrbit_differentiable (X i))
    (fun _ h ↦ h) (fun φ ψ h ↦ u.property i φ ψ h)
  have hcomp := ((X i).act s).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  have h₁ : HasDerivAt (fun t : ℝ ↦ (X i).act s ((X i).act t u.val.1))
      ((X i).act s (P i u.val.2)) (s + -s) := by
    simpa only [add_neg_cancel, Function.comp_def, LinearIsometry.coe_toContinuousLinearMap] using hcomp
  convert h₁.comp_add_const s (-s) using 1
  ext t
  simp only [← (X i).act_add, add_comm s, add_assoc, neg_add_cancel, add_zero]

/-- If scalar translations commute and the component projections intertwine
scalar and gradient translations, the weak gradient graph is translation
invariant. -/
noncomputable def axisWeakGradientTranslate
    (X : ι → AcousticTranslationFlow H) (T : ι → AcousticTranslationFlow G)
    (P : ι → G →L[ℝ] H)
    (hX : ∀ i j s t a, (X i).act s ((X j).act t a) = (X j).act t ((X i).act s a))
    (hP : ∀ i j t a, P i ((T j).act t a) = (X j).act t (P i a)) (j : ι) (s : ℝ) :
    axisWeakGradientGraph X P →ₗ[ℝ] axisWeakGradientGraph X P := by
  let L : H × G →ₗ[ℝ] H × G := ((X j).act s).toLinearMap.prodMap ((T j).act s).toLinearMap
  refine (L.comp (axisWeakGradientGraph X P).subtype).codRestrict _ ?_
  intro u i φ ψ h
  change ⟪φ, P i ((T j).act s u.val.2)⟫_ℝ = -⟪ψ, (X j).act s u.val.1⟫_ℝ
  have h' : HasDerivAt (fun t : ℝ ↦ (X i).act t ((X j).act (-s) φ)) ((X j).act (-s) ψ) 0 := by
    simpa only [hX i j, LinearIsometry.coe_toContinuousLinearMap, Function.comp_def] using
      (((X j).act (-s)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h)
  have hp (a b : H) : ⟪a, (X j).act s b⟫_ℝ = ⟪(X j).act (-s) a, b⟫_ℝ := by
    rw [real_inner_comm _ a, ← axis_inner_translate (X j) s b a, real_inner_comm _ b]
  rw [hP, hp, hp]
  exact u.property i _ _ h'

end GradientGraph

section Bootstrap

/-- Iterated strong derivatives for a family of translation directions.
No commutation of different directions is required by this definition. -/
def AxisOrbitRegular {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ι → ℝ → E → E) : ℕ → E → Prop
  | 0, _ => True
  | n + 1, a => ∀ i, ∃ b, HasDerivAt (fun t : ℝ ↦ T i t a) b 0 ∧ AxisOrbitRegular T n b

private theorem AxisOrbitRegular.of_succ {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ι → ℝ → E → E} {n : ℕ} {a : E} :
    AxisOrbitRegular T (n + 1) a → AxisOrbitRegular T n a := by
  induction n generalizing a with
  | zero => exact fun _ ↦ trivial
  | succ n ih =>
    intro h i
    obtain ⟨b, hb, h⟩ := h i
    exact ⟨b, hb, ih h⟩

variable {ι V H G : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Conjugation of a multiplication operator by a spatial translation. -/
noncomputable def axisConjugate (T : ι → AcousticTranslationFlow G)
    (i : ι) (t : ℝ) (A : G →L[ℝ] G) : G →L[ℝ] G :=
  ((T i).act t).toContinuousLinearMap.comp (A.comp ((T i).act (-t)).toContinuousLinearMap)

@[simp] theorem axisConjugate_zero (T : ι → AcousticTranslationFlow G) (i : ι) (A : G →L[ℝ] G) :
    axisConjugate T i 0 A = A := by
  ext x
  simp only [axisConjugate, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    neg_zero, (T i).act_zero]

private theorem axisConjugate_apply_act (T : ι → AcousticTranslationFlow G)
    (i : ι) (t : ℝ) (A : G →L[ℝ] G) (a : G) :
    axisConjugate T i t A ((T i).act t a) = (T i).act t (A a) := by
  simp only [axisConjugate, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← (T i).act_add, neg_add_cancel, (T i).act_zero]

private theorem AxisOrbitRegular.sub (T : ι → AcousticTranslationFlow G) {n : ℕ} {a b : G}
    (ha : AxisOrbitRegular (fun i t x ↦ (T i).act t x) n a)
    (hb : AxisOrbitRegular (fun i t x ↦ (T i).act t x) n b) :
    AxisOrbitRegular (fun i t x ↦ (T i).act t x) n (a - b) := by
  induction n generalizing a b with
  | zero => trivial
  | succ n ih =>
    intro i
    obtain ⟨a', ha', ha''⟩ := ha i
    obtain ⟨b', hb', hb''⟩ := hb i
    exact ⟨a' - b', by simpa only [map_sub, Pi.sub_def] using ha'.sub hb', ih ha'' hb''⟩

private theorem AxisOrbitRegular.add (T : ι → AcousticTranslationFlow G) {n : ℕ} {a b : G}
    (ha : AxisOrbitRegular (fun i t x ↦ (T i).act t x) n a)
    (hb : AxisOrbitRegular (fun i t x ↦ (T i).act t x) n b) :
    AxisOrbitRegular (fun i t x ↦ (T i).act t x) n (a + b) := by
  induction n generalizing a b with
  | zero => trivial
  | succ n ih =>
    intro i
    obtain ⟨a', ha', ha''⟩ := ha i
    obtain ⟨b', hb', hb''⟩ := hb i
    exact ⟨a' + b', by simpa only [map_add, Pi.add_def] using ha'.add hb', ih ha'' hb''⟩

private theorem AxisOrbitRegular.clm_apply (T : ι → AcousticTranslationFlow G) {n : ℕ}
    {A : G →L[ℝ] G} {a : G} (hA : AxisOrbitRegular (axisConjugate T) n A)
    (ha : AxisOrbitRegular (fun i t x ↦ (T i).act t x) n a) :
    AxisOrbitRegular (fun i t x ↦ (T i).act t x) n (A a) := by
  induction n generalizing A a with
  | zero => trivial
  | succ n ih =>
    intro i
    obtain ⟨A', hA', hA''⟩ := hA i
    obtain ⟨a', ha', ha''⟩ := ha i
    refine ⟨_, ?_, AxisOrbitRegular.add T (ih hA'' ha.of_succ) (ih hA.of_succ ha'')⟩
    simpa only [axisConjugate_apply_act, axisConjugate_zero, (T i).act_zero] using hA'.clm_apply ha'

private theorem eventually_axis_comm_le_of_hasDerivAt
    (T : ι → AcousticTranslationFlow G) (i : ι) (A A' : G →L[ℝ] G) (a : G)
    (hA : HasDerivAt (fun t : ℝ ↦ axisConjugate T i t A) A' 0) :
    ∃ B : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖(T i).act t (A ((T i).act (-t) a)) - A a‖ ≤ ‖t‖ * B := by
  have h := (hA.clm_apply (hasDerivAt_const (0 : ℝ) a)).isBigO_sub
  obtain ⟨B, _, hB⟩ := h.exists_pos
  refine ⟨B, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hB.bound] with t ht
  simpa only [axisConjugate, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    neg_zero, (T i).act_zero, sub_zero, mul_comm B] using ht

private theorem eventually_norm_axisDifferenceQuotient_le_of_hasDerivAt
    (T : AcousticTranslationFlow G) {q q' : G}
    (h : HasDerivAt (fun t : ℝ ↦ T.act t q) q' 0) :
    ∃ Q : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖axisDifferenceQuotient t (T.act t).toLinearMap q‖ ≤ Q := by
  refine ⟨‖q'‖ + 1, ?_⟩
  have he := h.tendsto_slope_zero.norm.eventually_lt_const (u := ‖q'‖ + 1) (lt_add_one _)
  simpa only [zero_add, T.act_zero, axisDifferenceQuotient, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearIsometry.coe_toLinearMap]
    using he.mono fun _ ht ↦ ht.le

/-- **Spatial bootstrap for the localized elliptic equation** (Theorem 3(i)). For each spatial
direction, the energy inclusion has its usual first-order translation bound. On this closed energy
graph, smooth conjugated coefficients and smooth source orbits imply all finite orders of gradient
regularity. The scalar source can contain angular and mixed terms provided the needed spatial orders
of those terms are available; this theorem treats it as prescribed data. -/
theorem axisOrbitRegular_gradient_of_weakEquation [CompleteSpace G]
    (J : V →ₗ[ℝ] H) (D : V →ₗ[ℝ] G)
    (hclosed : IsClosed (Set.range fun v : V ↦ (J v, D v)))
    (R : ι → ℝ → V →ₗ[ℝ] V) (X : ι → AcousticTranslationFlow H) (T : ι → AcousticTranslationFlow G)
    (hJ : ∀ i t v, J (R i t v) = (X i).act t (J v))
    (hD : ∀ i t v, D (R i t v) = (T i).act t (D v))
    {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C)
    (horbit : ∀ i v, ∃ jv : H, ‖jv‖ ≤ C * ‖D v‖ ∧
      ∀ s, HasDerivAt (fun r : ℝ ↦ (X i).act r (J v)) ((X i).act s jv) s)
    (A : G →L[ℝ] G) (hell : ∀ a, lam * ‖a‖ ^ 2 ≤ ⟪A a, a⟫_ℝ)
    (n : ℕ) (hA : AxisOrbitRegular (axisConjugate T) n A)
    (u : V) (f : H) (q : G)
    (hf : AxisOrbitRegular (fun i t x ↦ (X i).act t x) n f)
    (hq : AxisOrbitRegular (fun i t x ↦ (T i).act t x) n q)
    (heq : ∀ v, ⟪A (D u), D v⟫_ℝ = ⟪f, J v⟫_ℝ + ⟪q, D v⟫_ℝ) :
    AxisOrbitRegular (fun i t x ↦ (T i).act t x) n (D u) := by
  induction n generalizing u f q with
  | zero => trivial
  | succ n ih =>
    have hA₀ := hA.of_succ
    have hu₀ := ih hA₀ u f q hf.of_succ hq.of_succ heq
    intro i
    obtain ⟨A', hA', hA''⟩ := hA i
    obtain ⟨f', hf', hf''⟩ := hf i
    obtain ⟨q', hq', hq''⟩ := hq i
    obtain ⟨B, hB⟩ := eventually_axis_comm_le_of_hasDerivAt T i A A' (D u) hA'
    obtain ⟨Q, hQ⟩ := eventually_norm_axisDifferenceQuotient_le_of_hasDerivAt (T i) hq'
    obtain ⟨u', _, _, hu'⟩ := exists_axisEnergy_deriv_of_weakEquation J D u hclosed
      (R i) (X i) (T i) (hJ i) (hD i) A.toLinearMap f q hlam hC hell (horbit i)
      hB hQ heq (dense_axisOrbit_differentiable (T i)) (fun _ h ↦ h)
    refine ⟨D u', hu', ih hA₀ u' f' (q' - A' (D u)) hf'' ?_ ?_⟩
    · exact AxisOrbitRegular.sub T hq'' (AxisOrbitRegular.clm_apply T hA'' hu₀)
    · exact axis_weakEquation_deriv J D u u' (R i) (X i) (T i) (hJ i) (hD i)
        A A' f f' q q' hA' hu' hf' hq' heq

/-- Spatial bootstrap on the full-space weak gradient graph (Theorem 3(i)). Its closure, translation
invariance, and first-order orbit estimates follow from the weak gradient identity, not from
separate regularity assumptions. -/
theorem axisOrbitRegular_of_weakGradientGraph [CompleteSpace H] [CompleteSpace G]
    (X : ι → AcousticTranslationFlow H) (T : ι → AcousticTranslationFlow G)
    (P : ι → G →L[ℝ] H)
    (hX : ∀ i j s t a, (X i).act s ((X j).act t a) = (X j).act t ((X i).act s a))
    (hP : ∀ i j t a, P i ((T j).act t a) = (X j).act t (P i a))
    {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C) (hPC : ∀ i, ‖P i‖ ≤ C)
    (A : G →L[ℝ] G) (hell : ∀ a, lam * ‖a‖ ^ 2 ≤ ⟪A a, a⟫_ℝ)
    (n : ℕ) (hA : AxisOrbitRegular (axisConjugate T) n A)
    (u : axisWeakGradientGraph X P) (f : H) (q : G)
    (hf : AxisOrbitRegular (fun i t x ↦ (X i).act t x) n f)
    (hq : AxisOrbitRegular (fun i t x ↦ (T i).act t x) n q)
    (heq : ∀ v : axisWeakGradientGraph X P,
      ⟪A u.val.2, v.val.2⟫_ℝ = ⟪f, v.val.1⟫_ℝ + ⟪q, v.val.2⟫_ℝ) :
    AxisOrbitRegular (fun i t x ↦ (T i).act t x) n u.val.2 := by
  let V := axisWeakGradientGraph X P
  let J := (LinearMap.fst ℝ H G).comp V.subtype
  let D := (LinearMap.snd ℝ H G).comp V.subtype
  have hclosed : IsClosed (Set.range fun v : V ↦ (J v, D v)) := by
    change IsClosed (Set.range (Subtype.val : V → H × G))
    rw [Subtype.range_coe]
    exact isClosed_axisWeakGradientGraph X P
  exact axisOrbitRegular_gradient_of_weakEquation J D hclosed
    (axisWeakGradientTranslate X T P hX hP) X T (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    hlam hC (fun i v ↦ ⟨P i v.val.2,
      ((P i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hPC i) (norm_nonneg _)),
      hasDerivAt_axisWeakGradientGraph X P v i⟩) A hell n hA u f q hf hq heq

end Bootstrap

/-- The spatial principal tensor acting on Cartesian gradients in the
hyperboloid chart. This is the spatial block, not the full spacetime tensor. -/
noncomputable def shiftedAxisSpatialTensor (α : ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (p : SeedFirstJet 3) (x : Space) : Space →L[ℝ] Space :=
  ∑ i, ∑ j, (seedTensor α p).1 i j •
    (innerSL ℝ (interiorHyperbolicFrameMap x (e i))).smulRight
      (interiorHyperbolicFrameMap x (e j))

/-- The spatial tensor in the difference-quotient estimate has a uniform
positive margin near the axis under the vanishing-axis-jet condition of
`exists_shiftedInterior_axis_ellipticity`. -/
theorem exists_shiftedAxisSpatialTensor_coercive
    {A : Type*} [TopologicalSpace A] {K : Set A} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (p : A × Space → SeedFirstJet 3) (hp : Continuous p)
    (haxis : ∀ η ∈ K, (p (η, 0)).2 = 0) :
    ∃ r > 0, ∀ η ∈ K, ∀ x ∈ Metric.ball (0 : Space) r, ∀ ξ : Space,
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ ⟪shiftedAxisSpatialTensor α e (p (η, x)) x ξ, ξ⟫_ℝ := by
  obtain ⟨r, hr, h⟩ := exists_shiftedInterior_axis_ellipticity hK hα e p hp haxis
  refine ⟨r, hr, fun η hη x hx ξ ↦ (h η hη x hx ξ).trans_eq ?_⟩
  simp only [shiftedAxisSpatialTensor, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner,
    real_inner_smul_left, mul_assoc]

/-- Pointwise ellipticity of a multiplier passes to the gradient `L²`
space, including for a product of an angular measure and spatial volume. -/
theorem shiftedAxis_L2_coercive_of_ae {Z E : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Z → E →L[ℝ] E) {lam : ℝ}
    (hA : ∀ᵐ z ∂μ, ∀ a, lam * ‖a‖ ^ 2 ≤ ⟪A z a, a⟫_ℝ)
    (g w : Lp E 2 μ) (hw : w =ᵐ[μ] fun z ↦ A z (g z)) :
    lam * ‖g‖ ^ 2 ≤ ⟪w, g⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq g, L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner g g).const_mul _) (L2.integrable_inner w g)
  filter_upwards [hA, hw] with z hz hwz
  rw [hwz, real_inner_self_eq_norm_sq]
  exact hz _

section CartesianTranslations

variable {Z Y E : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
  [AddCommGroup Y] [MeasurableAdd Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (μ : Measure Z) (ν : Measure Y) [SFinite μ] [SFinite ν] [ν.IsAddRightInvariant]

private theorem axisMeasurePreserving (d : Y) :
    MeasurePreserving (fun z : Z × Y ↦ (z.1, z.2 + d)) (μ.prod ν) (μ.prod ν) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_right ν d)

/-- Cartesian translation in the spatial factor of an angular-spatial `L²`
product. It acts on scalar fields as well as spatial gradients. -/
noncomputable def axisL2Translate (d : Y) : Lp E 2 (μ.prod ν) →ₗᵢ[ℝ] Lp E 2 (μ.prod ν) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (axisMeasurePreserving μ ν d)

theorem axisL2Translate_ae (d : Y) (u : Lp E 2 (μ.prod ν)) :
    axisL2Translate μ ν d u =ᵐ[μ.prod ν] fun z ↦ u (z.1, z.2 + d) :=
  Lp.coeFn_compMeasurePreserving u (axisMeasurePreserving μ ν d)

@[simp] theorem axisL2Translate_zero (u : Lp E 2 (μ.prod ν)) : axisL2Translate μ ν 0 u = u := by
  apply Lp.ext
  simpa only [add_zero] using axisL2Translate_ae μ ν 0 u

theorem axisL2Translate_add (d e : Y) (u : Lp E 2 (μ.prod ν)) :
    axisL2Translate μ ν (d + e) u = axisL2Translate μ ν d (axisL2Translate μ ν e u) := by
  apply Lp.ext
  filter_upwards [axisL2Translate_ae μ ν (d + e) u,
    axisL2Translate_ae μ ν d (axisL2Translate μ ν e u),
    (axisMeasurePreserving μ ν d).quasiMeasurePreserving.ae (axisL2Translate_ae μ ν e u)]
    with z h₁ h₂ h₃
  simpa only [h₁, h₂, ← add_assoc] using h₃.symm

/-- A pointwise spatial Lipschitz bound on the coefficient supplies the
translated multiplication commutator bound in the Caccioppoli estimate. -/
theorem norm_axisL2Translate_commutator_le
    (A : Lp E 2 (μ.prod ν) →ₗ[ℝ] Lp E 2 (μ.prod ν)) (a : Z × Y → E →L[ℝ] E)
    (hA : ∀ u, A u =ᵐ[μ.prod ν] fun z ↦ a z (u z))
    (u : Lp E 2 (μ.prod ν)) (d : Y) {C : ℝ}
    (hC : ∀ᵐ z ∂μ.prod ν, ‖a (z.1, z.2 + d) - a z‖ ≤ C) :
    ‖axisL2Translate μ ν d (A (axisL2Translate μ ν (-d) u)) - A u‖ ≤ C * ‖u‖ := by
  let v := axisL2Translate μ ν (-d) u
  let w := axisL2Translate μ ν d (A v)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [axisL2Translate_ae μ ν d (A v),
    (axisMeasurePreserving μ ν d).quasiMeasurePreserving.ae (hA v),
    (axisMeasurePreserving μ ν d).quasiMeasurePreserving.ae (axisL2Translate_ae μ ν (-d) u),
    hA u, Lp.coeFn_sub w (A u), hC] with z h₁ h₂ h₃ h₄ h₅ hz
  change v (z.1, z.2 + d) = u (z.1, z.2 + d + -d) at h₃
  rw [add_neg_cancel_right] at h₃
  change w z = A v (z.1, z.2 + d) at h₁
  change A v (z.1, z.2 + d) = a (z.1, z.2 + d) (v (z.1, z.2 + d)) at h₂
  change ‖(w - A u) z‖ ≤ C * ‖u z‖
  rw [h₅, Pi.sub_apply, h₁, h₂, h₃, h₄, ← sub_apply]
  exact ((a (z.1, z.2 + d) - a z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

section ContinuousCartesianTranslations

variable [TopologicalSpace Z] [BorelSpace Z] [T2Space Z] [WeaklyLocallyCompactSpace Z]
  [TopologicalSpace Y] [BorelSpace Y] [T2Space Y] [LocallyCompactSpace Y] [IsTopologicalAddGroup Y]
  [SecondCountableTopology Y] [(μ.prod ν).Regular]

omit [WeaklyLocallyCompactSpace Z] in
private theorem continuous_axisL2Translate_compact (f : Z × Y → E)
    (hf : Continuous f) (hk : HasCompactSupport f) :
    Continuous fun d ↦ axisL2Translate μ ν d ((hf.memLp_of_hasCompactSupport hk).toLp f) := by
  let μν := μ.prod ν
  let hfLp : MemLp f 2 μν := hf.memLp_of_hasCompactSupport hk
  let u := hfLp.toLp f
  change Continuous fun d ↦ axisL2Translate μ ν d u
  rw [continuous_iff_continuousAt]
  intro d
  obtain ⟨B, hB, hdB⟩ := exists_compact_mem_nhds d
  let K := (fun w : (Z × Y) × Y ↦ (w.1.1, w.1.2 - w.2)) '' (tsupport f ×ˢ B)
  have hK : IsCompact K := (hk.prod hB).image (continuous_fst.fst.prodMk
    (continuous_fst.snd.sub continuous_snd))
  let χ := K.indicator (fun _ : Z × Y ↦ (1 : ℝ))
  have hχ : MemLp χ 2 μν := memLp_indicator_const 2 hK.isClosed.measurableSet.nullMeasurableSet _ (Or.inr hK.measure_lt_top.ne)
  let χ₂ := hχ.toLp χ
  have hs (e : Y) (he : e ∈ B) (z : Z × Y) (hz : z ∉ K) : f (z.1, z.2 + e) = 0 := by
    by_contra hn
    exact hz ⟨((z.1, z.2 + e), e), ⟨subset_tsupport _ hn, he⟩, Prod.ext rfl (add_sub_cancel_right _ _)⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let b := ε / (‖χ₂‖ + 1)
  have hb : 0 < b := div_pos hε (by positivity)
  have he : ∀ᶠ e in 𝓝 d, ∀ z ∈ K, ‖f (z.1, z.2 + e) - f (z.1, z.2 + d)‖ < b := by
    apply hK.eventually_forall_of_forall_eventually
    intro z _
    have hc : Continuous (fun p : Y × (Z × Y) ↦
        ‖f (p.2.1, p.2.2 + p.1) - f (p.2.1, p.2.2 + d)‖) :=
      ((hf.comp (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_fst))).sub
        (hf.comp (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_const)))).norm
    have hdb : ‖f (z.1, z.2 + d) - f (z.1, z.2 + d)‖ < b := by
      simpa only [sub_self, norm_zero] using hb
    exact (hc.continuousAt (x := (d, z))).eventually (gt_mem_nhds hdb)
  filter_upwards [hdB, he] with e he he'
  rw [dist_eq_norm]
  have hAE (x : Y) : axisL2Translate μ ν x u =ᵐ[μν] fun z ↦ f (z.1, z.2 + x) :=
    (axisL2Translate_ae μ ν x u).trans ((axisMeasurePreserving μ ν x).quasiMeasurePreserving.ae hfLp.coeFn_toLp)
  have hn : ‖axisL2Translate μ ν e u - axisL2Translate μ ν d u‖ ≤ b * ‖χ₂‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hAE e, hAE d, Lp.coeFn_sub (axisL2Translate μ ν e u) (axisL2Translate μ ν d u),
      hχ.coeFn_toLp] with z h₁ h₂ h₃ h₄
    rw [h₃, Pi.sub_apply, h₁, h₂, h₄]
    by_cases hz : z ∈ K
    · simpa only [χ, indicator_of_mem hz, norm_one, mul_one] using (he' z hz).le
    · simp only [hs e he z hz, hs d (mem_of_mem_nhds hdB) z hz, sub_self, norm_zero]
      exact mul_nonneg hb.le (norm_nonneg _)
  apply hn.trans_lt
  dsimp [b]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ‖χ₂‖ + 1), mul_add, mul_one]
  exact lt_add_of_pos_right _ hε

/-- Cartesian spatial translations on the product are jointly strongly
continuous on `L²`. -/
theorem continuous_axisL2Translate :
    Continuous (fun p : Y × Lp E 2 (μ.prod ν) ↦ axisL2Translate μ ν p.1 p.2) := by
  let S : Set (Lp E 2 (μ.prod ν)) := {u | ∃ f : Z × Y → E,
    Continuous f ∧ HasCompactSupport f ∧ f =ᵐ[μ.prod ν] u}
  have hd : Dense S := by
    intro u
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f, hk, hnorm, hfc, hf⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
      (by simp : (2 : ℝ≥0∞) ≠ ∞) (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε))
    refine ⟨hf.toLp f, ⟨f, hfc, hk, hf.coeFn_toLp.symm⟩, ?_⟩
    rw [dist_eq_norm, ← Lp.toLp_coeFn u (Lp.memLp u), ← MemLp.toLp_sub, Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm).trans_lt (by
      rw [ENNReal.toReal_ofReal (half_pos hε).le]; exact half_lt_self hε)
  suffices Continuous (fun p : Lp E 2 (μ.prod ν) × Y ↦ axisL2Translate μ ν p.2 p.1) from
    this.comp continuous_swap
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1 hd ?_
    (fun d ↦ (axisL2Translate (E := E) μ ν d).isometry.lipschitzWith)
  rintro u ⟨f, hf, hk, hu⟩
  have h : u = (hf.memLp_of_hasCompactSupport hk).toLp f :=
    Lp.ext (hu.symm.trans (MemLp.coeFn_toLp _).symm)
  rw [h]
  exact continuous_axisL2Translate_compact μ ν f hf hk

/-- Strongly continuous Cartesian translation flow along a constant
direction in the spatial factor. -/
noncomputable def axisL2TranslationFlow (d : ℝ →+ Y) (hd : Continuous d) :
    AcousticTranslationFlow (Lp E 2 (μ.prod ν)) where
  act t := axisL2Translate μ ν (d t)
  act_zero u := by rw [map_zero, axisL2Translate_zero]
  act_add s t u := by rw [map_add, axisL2Translate_add]
  continuous_act := (continuous_axisL2Translate μ ν).comp ((hd.comp continuous_fst).prodMk continuous_snd)

end ContinuousCartesianTranslations
end CartesianTranslations

end NLW
