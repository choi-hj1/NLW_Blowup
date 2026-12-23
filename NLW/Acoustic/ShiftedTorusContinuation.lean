module

public import NLW.Acoustic.AcousticOverlapEnergy
public import NLW.Acoustic.GraphTrialInverseNormalization
public import NLW.Acoustic.WeakFiniteConstraint
public import NLW.Radial.BallForcingDensity
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import NLW.Oscillator.LinearEvolution
import all NLW.Radial.SolidHarmonicDensity
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Galerkin evolution for the shifted acoustic system

Orthogonal compression preserves the augmented graph mass lower bound.
The resulting bound gives an inverse on each finite-dimensional subspace.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

section Compression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Compression by orthogonal projection after restricting the input to the trial space. -/
noncomputable def graphGalerkinCompression (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (A : H →L[ℝ] H) : V →L[ℝ] V :=
  V.orthogonalProjectionOnto.comp (A.comp V.subtypeL)

/-- The compressed operator and the original operator have the same quadratic
form on the trial space. -/
theorem inner_graphGalerkinCompression (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (A : H →L[ℝ] H) (v : V) :
    inner ℝ v (graphGalerkinCompression V A v) = inner ℝ (v : H) (A v) :=
  V.inner_orthogonalProjectionOnto_eq_of_mem_left v (A v)

/-- The coercivity constant is also a lower bound on the norm of the compressed operator. -/
theorem mul_norm_le_graphGalerkinCompression (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (A : H →L[ℝ] H) {c : ℝ}
    (hA : ∀ v : V, c * ‖(v : H)‖ ^ 2 ≤ inner ℝ (v : H) (A v)) (v : V) :
    c * ‖v‖ ≤ ‖graphGalerkinCompression V A v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  apply le_of_mul_le_mul_left _ hp
  calc
    ‖v‖ * (c * ‖v‖) = c * ‖v‖ ^ 2 := by ring
    _ ≤ inner ℝ v (graphGalerkinCompression V A v) := by
      rw [inner_graphGalerkinCompression]
      exact hA v
    _ ≤ ‖v‖ * ‖graphGalerkinCompression V A v‖ := real_inner_le_norm _ _

/-- Finite-dimensional compression of a coercive mass is a continuous linear
equivalence, with inverse norm bounded independently of the trial dimension. -/
theorem graphGalerkinCompression_exists_inverse (V : Submodule ℝ H)
    [FiniteDimensional ℝ V] (A : H →L[ℝ] H) {c : ℝ} (hc : 0 < c)
    (hA : ∀ v : V, c * ‖(v : H)‖ ^ 2 ≤ inner ℝ (v : H) (A v)) :
    ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = graphGalerkinCompression V A ∧
      ‖(e.symm : V →L[ℝ] V)‖ ≤ c⁻¹ := by
  let B := graphGalerkinCompression V A
  have hB : ∀ v, c * ‖v‖ ≤ ‖B v‖ := mul_norm_le_graphGalerkinCompression V A hA
  have hi : Function.Injective B := by
    apply B.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have h := hB v
    rw [show B v = 0 from hv, norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hc)
      (norm_nonneg _))
  have hs : Function.Surjective B :=
    LinearMap.injective_iff_surjective.mp (show Function.Injective B.toLinearMap from hi)
  let e := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have he : (e : V →L[ℝ] V) = B := ContinuousLinearEquiv.coe_ofBijective _ _ _
  refine ⟨e, he, (e.symm : V →L[ℝ] V).opNorm_le_bound (inv_nonneg.mpr hc.le) ?_⟩
  intro w
  have h := hB (e.symm w)
  rw [← he, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at h
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hc).mpr (by rwa [mul_comm])

/-- The Galerkin mass solve converges with the best-approximation error.
This bound compares the compressed solve to the exact solution of the mass
equation with the same right-hand side. -/
theorem norm_graphGalerkin_mass_sub_le (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (A : H →L[ℝ] H) {c : ℝ} (hc : 0 < c)
    (hA : ∀ v : V, c * ‖(v : H)‖ ^ 2 ≤ inner ℝ (v : H) (A v))
    {x : H} {v : V} (hv : graphGalerkinCompression V A v = V.orthogonalProjectionOnto (A x)) :
    ‖(v : H) - x‖ ≤ (1 + ‖A‖ / c) * ‖x - (V.orthogonalProjectionOnto x : H)‖ := by
  let p := V.orthogonalProjectionOnto x
  have hp : graphGalerkinCompression V A (v - p) =
      V.orthogonalProjectionOnto (A (x - (p : H))) := by
    rw [map_sub, hv]
    change V.orthogonalProjectionOnto (A x) - V.orthogonalProjectionOnto (A (p : H)) = _
    rw [map_sub, map_sub]
  have hvp : ‖v - p‖ ≤ (‖A‖ / c) * ‖x - (p : H)‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm ‖v - p‖ c]
    calc
      _ ≤ ‖graphGalerkinCompression V A (v - p)‖ :=
        mul_norm_le_graphGalerkinCompression V A hA _
      _ ≤ ‖A (x - (p : H))‖ := by
        rw [hp]
        exact V.norm_orthogonalProjectionOnto_apply_le _
      _ ≤ _ := A.le_opNorm _
  calc
    ‖(v : H) - x‖ = ‖((v : H) - (p : H)) + ((p : H) - x)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖v - p‖ + ‖x - (p : H)‖ := by
      rw [norm_sub_rev x (p : H)]
      exact norm_add_le _ _
    _ ≤ (‖A‖ / c) * ‖x - (p : H)‖ + ‖x - (p : H)‖ := add_le_add hvp le_rfl
    _ = _ := by ring

/-- The projected evolution with a continuous coercive normal coefficient has
a solution on the full closed interval, initialized by the orthogonal projection
of the given trace. The right-hand operator acts on the finite trial space and
may include spatial derivatives restricted to that space. -/
theorem exists_graph_galerkin_evolution (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    {l r a c : ℝ} (ha : a ∈ Icc l r) (hc : 0 < c)
    (A : ℝ → H →L[ℝ] H) (B : ℝ → V →L[ℝ] H) (f : ℝ → H) (u₀ : H)
    (hA : ContinuousOn A (Icc l r)) (hB : ContinuousOn B (Icc l r))
    (hf : ContinuousOn f (Icc l r))
    (hcoer : ∀ t ∈ Icc l r, ∀ v : V, c * ‖(v : H)‖ ^ 2 ≤ inner ℝ (v : H) (A t v)) :
    ∃ u v : ℝ → V, u a = V.orthogonalProjectionOnto u₀ ∧
      ∀ t ∈ Icc l r, HasDerivAt u (v t) t ∧
        V.orthogonalProjectionOnto (A t (v t)) = V.orthogonalProjectionOnto (B t (u t) + f t) := by
  let M (t : ℝ) := graphGalerkinCompression V (A t)
  have hMc : ContinuousOn M (Icc l r) :=
    continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)
  have hMunit (t : ℝ) (ht : t ∈ Icc l r) : IsUnit (M t) := by
    obtain ⟨e, he, _⟩ := graphGalerkinCompression_exists_inverse V (A t) hc (hcoer t ht)
    rw [show M t = (e : V →L[ℝ] V) from he.symm]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr e.bijective
  let N (t : ℝ) : V →L[ℝ] V := Ring.inverse (M t)
  have hNc : ContinuousOn N (Icc l r) := by
    intro t ht
    obtain ⟨e, he⟩ := hMunit t ht
    have hinv : ContinuousAt (Ring.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) (M t) := by
      rw [← he]
      exact NormedRing.inverse_continuousAt (R := V →L[ℝ] V) e
    exact hinv.comp_continuousWithinAt (hMc t ht)
  let L (t : ℝ) := (N t).comp (V.orthogonalProjectionOnto.comp (B t))
  let g (t : ℝ) := N t (V.orthogonalProjectionOnto (f t))
  have hL : ContinuousOn L (Icc l r) :=
    hNc.clm_comp (continuousOn_const.clm_comp hB)
  have hg : ContinuousOn g (Icc l r) :=
    hNc.clm_apply (V.orthogonalProjectionOnto.continuous.comp_continuousOn hf)
  obtain ⟨u, hu₀, hu⟩ := exists_hasDerivAt_affine_ode_on_Icc hL hg ha
    (V.orthogonalProjectionOnto u₀)
  refine ⟨u, fun t => L t (u t) + g t, hu₀, fun t ht => ⟨hu t ht, ?_⟩⟩
  change M t (N t (V.orthogonalProjectionOnto (B t (u t))) +
    N t (V.orthogonalProjectionOnto (f t))) = _
  rw [← map_add, ← map_add]
  change (M t * Ring.inverse (M t)) (V.orthogonalProjectionOnto (B t (u t) + f t)) = _
  rw [Ring.mul_inverse_cancel (M t) (hMunit t ht)]
  rfl

end Compression

section Commutation

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Apply a list of tangential generators, with the first generator outermost. -/
def graphTangentialWord (D : ι → E →L[ℝ] E) : List ι → E →L[ℝ] E
  | [] => ContinuousLinearMap.id ℝ E
  | i :: w => (D i).comp (graphTangentialWord D w)

/-- The residual of the commuted equation. In the mass commutator the normal
derivative is acted on only by the shorter word. The flux commutator retains the
brackets of the tangential generators, as needed for spherical rotations. -/
def graphCommutedForcing (D : ι → E →L[ℝ] E) (A : E →L[ℝ] E)
    (S : ι → E →L[ℝ] E) (u v f : E) : List ι → E
  | [] => f
  | i :: w =>
    let x := graphTangentialWord D w u
    let y := graphTangentialWord D w v
    D i (graphCommutedForcing D A S u v f w) - (D i (A y) - A (D i y)) -
      ∑ k, ((D i (S k (D k x)) - S k (D i (D k x))) +
        S k (D i (D k x) - D k (D i x)))

/-- On a fixed trial space, commuting a tangential word preserves the mass and
flux operators on the left of the projected equation. -/
theorem graph_commuted_equation (D : ι → E →L[ℝ] E) (A : E →L[ℝ] E)
    (S : ι → E →L[ℝ] E) (u v f : E)
    (h : A v + ∑ k, S k (D k u) = f) (w : List ι) :
    A (graphTangentialWord D w v) + ∑ k, S k (D k (graphTangentialWord D w u)) =
      graphCommutedForcing D A S u v f w := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    let x := graphTangentialWord D w u
    let y := graphTangentialWord D w v
    change A (D i y) + ∑ k, S k (D k (D i x)) =
      D i (graphCommutedForcing D A S u v f w) - (D i (A y) - A (D i y)) -
        ∑ k, ((D i (S k (D k x)) - S k (D i (D k x))) +
          S k (D i (D k x) - D k (D i x)))
    rw [← ih, map_add, map_sum]
    change A (D i y) + ∑ k, S k (D k (D i x)) =
      D i (A y) + (∑ k, D i (S k (D k x))) - (D i (A y) - A (D i y)) -
        ∑ k, ((D i (S k (D k x)) - S k (D i (D k x))) +
          S k (D i (D k x) - D k (D i x)))
    have hsum :
        (∑ k, ((D i (S k (D k x)) - S k (D i (D k x))) +
          S k (D i (D k x) - D k (D i x)))) =
          ∑ k, (D i (S k (D k x)) - S k (D k (D i x))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sub]
      abel
    rw [hsum, Finset.sum_sub_distrib]
    abel

/-- The compressed equation estimates each normal derivative by the commuted
forcing and one more tangential derivative of the field. The forcing recursion
uses shorter words on the normal derivative in the mass term. -/
theorem norm_graph_normal_word_le (D : ι → E →L[ℝ] E) (A : E →L[ℝ] E)
    (S : ι → E →L[ℝ] E) (u v f : E) {c : ℝ} (hc : 0 < c)
    (hA : ∀ z, c * ‖z‖ ≤ ‖A z‖)
    (h : A v + ∑ k, S k (D k u) = f) (w : List ι) :
    ‖graphTangentialWord D w v‖ ≤
      (‖graphCommutedForcing D A S u v f w‖ +
        ∑ k, ‖S k (D k (graphTangentialWord D w u))‖) / c := by
  have heq := graph_commuted_equation D A S u v f h w
  have hmass := eq_sub_of_add_eq heq
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm ‖graphTangentialWord D w v‖ c]
  calc
    _ ≤ ‖A (graphTangentialWord D w v)‖ := hA _
    _ ≤ _ := by
      rw [hmass]
      exact (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)

omit [Fintype ι] in
/-- Fixed tangential operators on the trial space commute with normal
differentiation of the Galerkin path. -/
theorem hasDerivAt_graphTangentialWord (D : ι → E →L[ℝ] E)
    (w : List ι) {u : ℝ → E} {v : E} {t : ℝ} (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => graphTangentialWord D w (u s)) (graphTangentialWord D w v) t :=
  (graphTangentialWord D w).hasFDerivAt.comp_hasDerivAt t hu

end Commutation

section GraphMass

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Compressing the shifted velocity, gradient and potential mass preserves
the explicit finite graph coercivity constant. -/
theorem finite_graph_compressed_mass_exists_inverse
    (P : FiniteGraphOverlapCoefficients X) (t : ℝ)
    (V : Submodule ℝ (L2Array (Fin 6) ν)) [FiniteDimensional ℝ V]
    {d₀ a C_A C_B δ : ℝ} (XB : X → Fin 3 → ℝ)
    (hε : 0 < P.ε) (hε₁ : P.ε ≤ 1) (hd₀ : 0 < d₀) (ha₀ : 0 < a)
    (hd : ∀ x, d₀ ≤ P.d t x) (ha : ∀ x, a ≤ P.A t x) (hA : ∀ x, |P.A t x| ≤ C_A)
    (hXB : ∀ x i, |XB x i| ≤ C_B * P.ε ^ 2)
    (hT : ∀ x i, |P.T t x i - finiteGraphTransport P.ε (P.d t x) (XB x) i| ≤ δ)
    (hM : ∀ x i j, |P.M t x i j - finiteGraphSpatialIdentity i j| ≤ δ)
    (hsmall : δ / P.ε ^ 4 + 2 * δ / d₀ + C_A * P.ε ^ 4 + C_B * P.ε ^ 3 / 2 ≤ 1 / 8) :
    ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = graphGalerkinCompression V (P.mass (ν := ν) t) ∧
      ‖(e.symm : V →L[ℝ] V)‖ ≤ (min a (1 / 2))⁻¹ :=
  by
    have hpos : 0 < min a (1 / 2) := lt_min ha₀ (by norm_num)
    have hcoer (v : L2Array (Fin 6) ν) :
        min a (1 / 2) * ‖v‖ ^ 2 ≤ inner ℝ v (P.mass (ν := ν) t v) :=
      P.mass_coercive t XB hε hε₁ hd₀ hd ha hA hXB hT hM hsmall v
    exact graphGalerkinCompression_exists_inverse V (P.mass (ν := ν) t) hpos
      (fun v => hcoer (v : L2Array (Fin 6) ν))

end GraphMass

section OverlapUniqueness

private theorem eq_zero_on_overlap_of_abs_deriv_le
    {a b x K : ℝ} {e e' : ℝ → ℝ} (hx : x ∈ Ioo a b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt e (e' t) t)
    (hn : ∀ t ∈ Ioo a b, 0 ≤ e t)
    (hb : ∀ t ∈ Ioo a b, |e' t| ≤ K * e t) (hx₀ : e x = 0) :
    EqOn e 0 (Ioo a b) := by
  have hdplus (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => Real.exp (K * s) * e s)
        (Real.exp (K * t) * (K * e t + e' t)) t := by
    convert (((hasDerivAt_id' t).const_mul K).exp.mul (hd t ht)) using 1
    ring
  have hdminus (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => Real.exp (-K * s) * e s)
        (Real.exp (-K * t) * (e' t - K * e t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-K)).exp.mul (hd t ht)) using 1
    ring
  have hplus : MonotoneOn (fun t => Real.exp (K * t) * e t) (Ioo a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo a b)
      (fun t ht => (hdplus t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hdplus t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hdplus t ht').deriv]
      exact mul_nonneg (Real.exp_pos _).le
        (by linarith only [(neg_le_abs (e' t)).trans (hb t ht')])
  have hminus : AntitoneOn (fun t => Real.exp (-K * t) * e t) (Ioo a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo a b)
      (fun t ht => (hdminus t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hdminus t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hdminus t ht').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr ((le_abs_self (e' t)).trans (hb t ht')))
  intro t ht
  apply le_antisymm _ (hn t ht)
  rcases le_total t x with htx | hxt
  · have h := hplus ht hx htx
    change Real.exp (K * t) * e t ≤ Real.exp (K * x) * e x at h
    rw [hx₀, mul_zero] at h
    exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)
  · have h := hminus hx ht hxt
    change Real.exp (-K * t) * e t ≤ Real.exp (-K * x) * e x at h
    rw [hx₀, mul_zero] at h
    exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- The same symmetric energy identity gives uniqueness on both sides of an
interior section. Apply the result to the homogeneous difference of two solutions. -/
theorem symmetric_system_eq_zero_on_overlap
    {D : Submodule ℝ H} {Y : ι → D →ₗ[ℝ] H} {l r a μ T L : ℝ} {J : ι → ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S : ι → ℝ → H →L[ℝ] H}
    {u v g : ℝ → H} {w : ℝ → D} {C : ι → ℝ → H}
    (ha : a ∈ Ioo l r) (hμ : 0 < μ)
    (hA : ∀ t ∈ Ioo l r, HasDerivAt A (A' t) t)
    (hu : ∀ t ∈ Ioo l r, HasDerivAt u (v t) t)
    (hmass : ∀ t ∈ Ioo l r, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hfluxSymm : ∀ t ∈ Ioo l r, ∀ k, (S k t : H →ₗ[ℝ] H).IsSymmetric)
    (hw : ∀ t ∈ Ioo l r, (w t : H) = u t)
    (hflux : ∀ t ∈ Ioo l r, ∀ k, S k t (w t) ∈ D)
    (hskew : ∀ k (x y : D), inner ℝ (Y k x) (y : H) = -inner ℝ (x : H) (Y k y))
    (hprod : ∀ t (ht : t ∈ Ioo l r) k,
      Y k ⟨S k t (w t), hflux t ht k⟩ = S k t (Y k (w t)) + C k t)
    (heq : ∀ t ∈ Ioo l r, A t (v t) + ∑ k, S k t (Y k (w t)) = g t)
    (hT : ∀ t ∈ Ioo l r, ‖A' t (u t)‖ ≤ T * ‖u t‖)
    (hJ : ∀ t ∈ Ioo l r, ∀ k, ‖C k t‖ ≤ J k * ‖u t‖)
    (hg : ∀ t ∈ Ioo l r, ‖g t‖ ≤ L * ‖u t‖)
    (hK : 0 ≤ T + (∑ k, J k) + 2 * L)
    (hcoer : ∀ t ∈ Ioo l r, μ * ‖u t‖ ^ 2 ≤ inner ℝ (u t) (A t (u t)))
    (hu₀ : u a = 0) : EqOn u 0 (Ioo l r) := by
  let e (t : ℝ) := inner ℝ (u t) (A t (u t))
  let e' (t : ℝ) := inner ℝ (u t) (A' t (u t)) + (∑ k, inner ℝ (u t) (C k t)) +
    2 * inner ℝ (u t) (g t)
  have henergy (t : ℝ) (ht : t ∈ Ioo l r) :=
    hasDerivWithinAt_commuted_symmetric_energy ((hA t ht).hasDerivWithinAt (s := univ))
      ((hu t ht).hasDerivWithinAt (s := univ)) (hmass t ht) (hfluxSymm t ht)
      (w t) (hw t ht) (hflux t ht) hskew (hprod t ht) (heq t ht) (hT t ht) (hJ t ht)
  have hrate (t : ℝ) (ht : t ∈ Ioo l r) :
      |e' t| ≤ ((T + (∑ k, J k) + 2 * L) / μ) * e t := by
    have hn : ‖u t‖ ^ 2 ≤ e t / μ :=
      (le_div_iff₀ hμ).mpr (by rw [mul_comm]; exact hcoer t ht)
    calc
      _ ≤ (T + ∑ k, J k) * ‖u t‖ ^ 2 + 2 * ‖g t‖ * ‖u t‖ := (henergy t ht).2
      _ ≤ (T + ∑ k, J k) * ‖u t‖ ^ 2 + 2 * (L * ‖u t‖) * ‖u t‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hg t ht) (zero_le_two : (0 : ℝ) ≤ 2)) (norm_nonneg (u t)))
      _ = (T + (∑ k, J k) + 2 * L) * ‖u t‖ ^ 2 := by ring
      _ ≤ (T + (∑ k, J k) + 2 * L) * (e t / μ) := mul_le_mul_of_nonneg_left hn hK
      _ = _ := by ring
  have he₀ : e a = 0 := by simp [e, hu₀]
  have he : EqOn e 0 (Ioo l r) := eq_zero_on_overlap_of_abs_deriv_le ha
    (fun t ht => hasDerivWithinAt_univ.mp (henergy t ht).1)
    (fun t ht => (mul_nonneg hμ.le (sq_nonneg _)).trans (hcoer t ht)) hrate he₀
  intro t ht
  have h := hcoer t ht
  change μ * ‖u t‖ ^ 2 ≤ e t at h
  have hz : e t = 0 := he ht
  rw [hz] at h
  change u t = 0
  apply norm_eq_zero.mp
  nlinarith only [nonpos_of_mul_nonpos_right h hμ, norm_nonneg (u t)]

end OverlapUniqueness

section SpectralTruncation

local notation "Transverse" => OuterTorus × UnitSphere

private noncomputable def realTorusFactor (k : ℤ × ℤ) (imaginary : Bool) :
    C(OuterTorus, ℝ) :=
  if imaginary then
    ⟨fun θ => (ballTimeCharacter k θ).im,
      Complex.continuous_im.comp (ballTimeCharacter k).continuous⟩
  else
    ⟨fun θ => (ballTimeCharacter k θ).re,
      Complex.continuous_re.comp (ballTimeCharacter k).continuous⟩

/-- Multiply a spherical coefficient by a real or imaginary part of a two-angle
character. Both parts are used in the real trial space. -/
noncomputable def torusSphereMode (k : ℤ × ℤ) (imaginary : Bool) :
    C(UnitSphere, ℝ) →ₗ[ℝ] C(Transverse, ℝ) where
  toFun g := (realTorusFactor k imaginary).comp ContinuousMap.fst *
    g.comp ContinuousMap.snd
  map_add' g h := by
    ext x
    exact mul_add (realTorusFactor k imaginary x.1) (g x.2) (h x.2)
  map_smul' a g := by
    ext x
    exact mul_left_comm (realTorusFactor k imaginary x.1) a (g x.2)

/-- Real trial space keeping both frequencies in `[-N,N]` and the entire
space of solid harmonic restrictions at each degree at most `N`. -/
noncomputable def torusSphereTrial (N : ℕ) : Submodule ℝ C(Transverse, ℝ) :=
  Submodule.span ℝ {g | ∃ (k : ℤ × ℤ) (imaginary : Bool) (l : ℕ) (P : Space → ℝ)
    (hP : IsSolidHarmonic l P), k.1 ∈ Icc (-(N : ℤ)) N ∧ k.2 ∈ Icc (-(N : ℤ)) N ∧
      l ≤ N ∧ torusSphereMode k imaginary (solidHarmonicRestriction hP) = g}

/-- Every rectangular cutoff has finite rank. A finite coordinate-monomial
span contains all the retained full harmonic spaces. -/
theorem finiteDimensional_torusSphereTrial (N : ℕ) :
    FiniteDimensional ℝ (torusSphereTrial N) := by
  classical
  let K := (Finset.Icc (-(N : ℤ)) (N : ℤ) : Finset ℤ)
  let I := K × K × Bool × (Σ l : Fin (N + 1), Fin (l : ℕ) → Fin 3)
  let monomial {l : ℕ} (b : Fin l → Fin 3) : C(UnitSphere, ℝ) :=
    ⟨fun y => ∏ j, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ (b j)) (y : Space),
      continuous_finsetProd _ fun j _ =>
        (continuous_const.inner continuous_subtypeVal)⟩
  let mode (i : I) : C(Transverse, ℝ) :=
    torusSphereMode (i.1, i.2.1) i.2.2.1 (monomial i.2.2.2.2)
  let W := Submodule.span ℝ (range mode)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (finite_range mode)
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, imaginary, l, P, hP, hk₁, hk₂, hl, rfl⟩
  obtain ⟨a, ha⟩ := exists_coordinate_expansion_of_homogeneous hP.contDiff hP.homogeneous
  have hsum : solidHarmonicRestriction hP = ∑ b, a b • monomial b := by
    ext y
    simpa only [sum_apply, smul_apply, smul_eq_mul,
      solidHarmonicRestriction, ContinuousMap.coe_mk, monomial] using ha (y : Space)
  rw [hsum, map_sum]
  refine W.sum_mem fun b _ => ?_
  rw [map_smul]
  apply W.smul_mem
  apply Submodule.subset_span
  exact ⟨⟨⟨k.1, Finset.mem_Icc.mpr hk₁⟩, ⟨k.2, Finset.mem_Icc.mpr hk₂⟩,
    imaginary, ⟨⟨l, Nat.lt_succ_of_le hl⟩, b⟩⟩, rfl⟩

/-- Orthogonal pullback preserves each solid harmonic degree. -/
theorem IsSolidHarmonic.comp_isometry {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) (Q : Space ≃ₗᵢ[ℝ] Space) :
    IsSolidHarmonic l (P ∘ Q) := by
  unfold IsSolidHarmonic
  refine ⟨hP.contDiff.comp Q.toContinuousLinearEquiv.contDiff, ?_, ?_⟩
  · intro a x
    change P (Q (a • x)) = a ^ l * P (Q x)
    rw [map_smul, hP.homogeneous]
  · intro x
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let A := Q.toContinuousLinearEquiv.toContinuousLinearMap
    have hdiag (v : Space) :
        iteratedFDeriv ℝ 2 (P ∘ Q) x ![v, v] =
          iteratedFDeriv ℝ 2 P (Q x) ![Q v, Q v] := by
      change iteratedFDeriv ℝ 2 (P ∘ A) x ![v, v] = _
      rw [A.iteratedFDeriv_comp_right hP.contDiff x (by simp)]
      change iteratedFDeriv ℝ 2 P (Q x) (fun i => A (![v, v] i)) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    have htrace : Laplacian.laplacian (P ∘ Q) x = Laplacian.laplacian P (Q x) := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map Q.symm),
        InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
      simp only [OrthonormalBasis.map_apply, hdiag, Q.apply_symm_apply]
    exact htrace.trans (hP.laplacian_eq_zero _)

/-- Pull back a tangential section by torus translation and an orthogonal
transformation of the spherical coordinate. -/
def torusSphereTransform (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) :
    C(Transverse, Transverse) :=
  ⟨fun x => (x.1 + θ, sphereMap Q x.2),
    (continuous_fst.add continuous_const).prodMk
      (((Q.continuous.comp continuous_subtypeVal).subtype_mk _).comp continuous_snd)⟩

/-- Rectangular torus cutoffs and full spherical harmonic degrees are invariant
under phase translation and spherical rotation. -/
theorem comp_torusSphereTransform_mem_trial {N : ℕ} {g : C(Transverse, ℝ)}
    (hg : g ∈ torusSphereTrial N) (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) :
    g.comp (torusSphereTransform θ Q) ∈ torusSphereTrial N := by
  let U := torusSphereTrial N
  let C := (torusSphereTransform θ Q).compCLM ℝ ℝ
  change C g ∈ U
  have hle : U ≤ U.comap C.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, imaginary, l, P, hP, hk₁, hk₂, hl, rfl⟩
    let q := solidHarmonicRestriction (hP.comp_isometry Q)
    have hq (b : Bool) : torusSphereMode k b q ∈ U :=
      Submodule.subset_span ⟨k, b, l, P ∘ Q, hP.comp_isometry Q, hk₁, hk₂, hl, rfl⟩
    have hchar (x : OuterTorus) : ballTimeCharacter k (x + θ) =
        ballTimeCharacter k x * ballTimeCharacter k θ := by
      simp only [ballTimeCharacter_apply, Prod.fst_add, Prod.snd_add, AddCircle.fourier_apply,
        zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
      ring
    change C (torusSphereMode k imaginary (solidHarmonicRestriction hP)) ∈ U
    cases imaginary
    · have he : C (torusSphereMode k false (solidHarmonicRestriction hP)) =
          (ballTimeCharacter k θ).re • torusSphereMode k false q -
            (ballTimeCharacter k θ).im • torusSphereMode k true q := by
        ext x
        change (ballTimeCharacter k (x.1 + θ)).re * P (Q x.2) =
          (ballTimeCharacter k θ).re * ((ballTimeCharacter k x.1).re * P (Q x.2)) -
            (ballTimeCharacter k θ).im * ((ballTimeCharacter k x.1).im * P (Q x.2))
        rw [hchar, Complex.mul_re]
        ring
      rw [he]
      exact U.sub_mem (U.smul_mem _ (hq false)) (U.smul_mem _ (hq true))
    · have he : C (torusSphereMode k true (solidHarmonicRestriction hP)) =
          (ballTimeCharacter k θ).im • torusSphereMode k false q +
            (ballTimeCharacter k θ).re • torusSphereMode k true q := by
        ext x
        change (ballTimeCharacter k (x.1 + θ)).im * P (Q x.2) =
          (ballTimeCharacter k θ).im * ((ballTimeCharacter k x.1).re * P (Q x.2)) +
            (ballTimeCharacter k θ).re * ((ballTimeCharacter k x.1).im * P (Q x.2))
        rw [hchar, Complex.mul_im]
        ring
      rw [he]
      exact U.add_mem (U.smul_mem _ (hq false)) (U.smul_mem _ (hq true))
  exact hle hg

/-- Differentiating a translation or rotation curve in the norm on continuous
sections keeps the derivative in the same trial space. -/
theorem deriv_torusSphereTransform_mem_trial {N : ℕ} {g : C(Transverse, ℝ)}
    (hg : g ∈ torusSphereTrial N) (θ : ℝ → OuterTorus)
    (Q : ℝ → Space ≃ₗᵢ[ℝ] Space) {t : ℝ} {v : C(Transverse, ℝ)}
    (hd : HasDerivAt (fun s => g.comp (torusSphereTransform (θ s) (Q s))) v t) :
    v ∈ torusSphereTrial N := by
  let U := torusSphereTrial N
  have : FiniteDimensional ℝ U := finiteDimensional_torusSphereTrial N
  have hclosed : IsClosed (U : Set C(Transverse, ℝ)) := U.isClosed_of_finiteDimensional
  apply hclosed.mem_of_tendsto hd.tendsto_slope
  filter_upwards with s
  rw [slope_def_module]
  exact U.smul_mem _ (U.sub_mem (comp_torusSphereTransform_mem_trial hg (θ s) (Q s))
    (comp_torusSphereTransform_mem_trial hg (θ t) (Q t)))

/-- The images of the retained modes in the normalized tangential `L²` space. -/
noncomputable def torusSphereTrialL2 (N : ℕ) : Submodule ℝ (Lp ℝ 2 outerTransverseMeasure) := by
  letI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  exact (torusSphereTrial N).map (ContinuousMap.toLp 2 outerTransverseMeasure ℝ).toLinearMap

instance (N : ℕ) : FiniteDimensional ℝ (torusSphereTrialL2 N) := by
  have : FiniteDimensional ℝ (torusSphereTrial N) := finiteDimensional_torusSphereTrial N
  unfold torusSphereTrialL2
  infer_instance

/-- Orthogonal projection onto the real torus–sphere cutoff in tangential
`L²` for the normalized torus and spherical measures. -/
noncomputable def torusSphereProjection (N : ℕ) :
    Lp ℝ 2 outerTransverseMeasure →L[ℝ] Lp ℝ 2 outerTransverseMeasure :=
  (torusSphereTrialL2 N).starProjection

/-- The same rectangular and full-degree cutoff for the six components of the
augmented shifted acoustic system. -/
noncomputable def shiftedAcousticTrial (N : ℕ) :
    Submodule ℝ (L2Array (Fin 6) outerTransverseMeasure) :=
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => Lp ℝ 2 outerTransverseMeasure)).symm
  let insert : (Fin 6 → torusSphereTrialL2 N) →ₗ[ℝ] Fin 6 → Lp ℝ 2 outerTransverseMeasure :=
    LinearMap.pi fun i : Fin 6 => (torusSphereTrialL2 N).subtype.comp (LinearMap.proj i)
  LinearMap.range (e.toLinearEquiv.toLinearMap.comp insert)

instance (N : ℕ) : FiniteDimensional ℝ (shiftedAcousticTrial N) := by
  unfold shiftedAcousticTrial
  infer_instance

local notation "AcousticSection" => L2Array (Fin 6) outerTransverseMeasure

/-- Solve the augmented finite graph equations on the rectangular torus and
full-degree spherical trial space. The initial value is the projected interior
trace. The fluxes act on the tangential derivatives restricted to this space. -/
theorem exists_shifted_acoustic_galerkin_solution
    (P : FiniteGraphOverlapCoefficients Transverse) (N : ℕ)
    {l r a c : ℝ} (ha : a ∈ Icc l r) (hc : 0 < c)
    (Y : Fin 4 → shiftedAcousticTrial N →L[ℝ] AcousticSection)
    (Q : ℝ → AcousticSection →L[ℝ] AcousticSection) (f : ℝ → AcousticSection)
    (u₀ : AcousticSection)
    (hA : ContinuousOn (P.mass (ν := outerTransverseMeasure)) (Icc l r))
    (hS : ∀ k, ContinuousOn (P.flux (ν := outerTransverseMeasure) k) (Icc l r))
    (hQ : ContinuousOn Q (Icc l r)) (hf : ContinuousOn f (Icc l r))
    (hcoer : ∀ t ∈ Icc l r, ∀ u : AcousticSection, c * ‖u‖ ^ 2 ≤ inner ℝ u (P.mass t u)) :
    let V := shiftedAcousticTrial N
    ∃ u v : ℝ → V, u a = V.orthogonalProjectionOnto u₀ ∧
      ∀ t ∈ Icc l r, HasDerivAt u (v t) t ∧
        V.orthogonalProjectionOnto (P.mass t (v t) + ∑ k, P.flux k t (Y k (u t))) =
          V.orthogonalProjectionOnto (Q t (u t) + f t) := by
  let V := shiftedAcousticTrial N
  let B (t : ℝ) : V →L[ℝ] AcousticSection :=
    (Q t).comp V.subtypeL - ∑ k, (P.flux k t).comp (Y k)
  have hB : ContinuousOn B (Icc l r) :=
    (hQ.clm_comp continuousOn_const).sub
      (continuousOn_finsetSum _ fun k _ => (hS k).clm_comp continuousOn_const)
  obtain ⟨u, v, hinit, heq⟩ := exists_graph_galerkin_evolution V ha hc P.mass B f u₀
    hA hB hf (fun t ht x => hcoer t ht x)
  refine ⟨u, v, hinit, fun t ht => ⟨(heq t ht).1, ?_⟩⟩
  rw [map_add, (heq t ht).2, ← map_add]
  congr 1
  change Q t (u t) - (∑ k, (P.flux k t).comp (Y k)) (u t) + f t +
    (∑ k, P.flux k t (Y k (u t))) = Q t (u t) + f t
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
  abel

end SpectralTruncation

section Constraint

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommRing R] [Algebra ℝ R]

/-- Recover the potential gradient from a compatible trace at any section
before the evaluation section. The curl vanishes along its characteristics,
after which the potential and gradient equations give the same normal derivative. -/
theorem finite_graph_eq_potential_gradient_from_section
    {a T ε η : ℝ} {d : E} {B L : ℝ≥0}
    (ev : ℝ × E → R →ₐ[ℝ] ℝ)
    (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h : R) (p : Fin 4 → R) (i : Fin 4) (hε : ε ≠ 0)
    (htY : ∀ j, Function.Commute (Dₜ : R → R) (Y j : R → R))
    (hY : ∀ j, Function.Commute (Y j : R → R) (Y 0 : R → R))
    (ht : Dₜ h = b * u)
    (hgradient :
      let v := u + η • p 0
      let q := fun j => finiteGraphWeight ε j • p j
      ∀ j, Dₜ (q j) + η • (b * Y 0 (q j)) - b * (finiteGraphWeight ε j • Y j v) =
        (finiteGraphWeight ε j • Y j b) * u)
    (hb : FiniteConstraintCoefficient a T d (fun q => ev q b) B L)
    (hc : ContinuousOn (fun q => fderiv ℝ (fun v => ev v b) q (0, d))
      ((Icc a T) ×ˢ (univ : Set E)))
    (hdiff : ∀ (f : R), ∀ t ∈ Icc a T, ∀ x, DifferentiableAt ℝ (fun q => ev q f) (t, x))
    (htime : ∀ (f : R), ∀ t ∈ Icc a T, ∀ x,
      fderiv ℝ (fun q => ev q f) (t, x) (1, 0) = ev (t, x) (Dₜ f))
    (hangle : ∀ (f : R), ∀ t ∈ Icc a T, ∀ x,
      fderiv ℝ (fun q => ev q f) (t, x) (0, d) = ev (t, x) (Y 0 f))
    (r s : Icc a T) (hrs : (r : ℝ) ≤ s)
    (hcurl : ∀ x, ev (r, x) (Y 0 (p i) - Y i (p 0)) = 0)
    (htrace : ∀ x, ev (r, x) (p i) = ev (r, x) (Y i h)) (x : E) :
    ev (s, x) (p i) = ev (s, x) (Y i h) := by
  let z := Y 0 (p i) - Y i (p 0)
  have hz₀ : (fun y => ev (r, y) z) = 0 := funext hcurl
  have hz (t : ℝ) (ht' : t ∈ Icc (r : ℝ) (s : ℝ)) : ev (t, x) z = 0 := by
    have ht'' : t ∈ Icc a T := ⟨r.2.1.trans ht'.1, ht'.2.trans s.2.2⟩
    have hcharacteristic := finite_graph_constraint_eq_characteristic_solution ev Dₜ Y
      b u p i hε htY hY hgradient hb hc r ⟨t, ht''⟩ ht'.1 (hdiff z) (htime z)
      (hangle (b * z)) x
    change ev (t, x) z = finiteConstraintSolution hb η r ⟨t, ht''⟩
      (fun y => ev (r, y) z) 0 x at hcharacteristic
    rw [hz₀, finite_constraint_solution_zero] at hcharacteristic
    exact hcharacteristic
  have hnormal (f : R) (t : ℝ) (ht' : t ∈ Icc (r : ℝ) (s : ℝ)) :
      HasDerivAt (fun q => ev (q, x) f) (ev (t, x) (Dₜ f)) t := by
    have ht'' : t ∈ Icc a T := ⟨r.2.1.trans ht'.1, ht'.2.trans s.2.2⟩
    have hline : HasDerivAt (fun q : ℝ => (q, x)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact ((hdiff f t ht'' x).hasFDerivAt.comp_hasDerivAt t hline).congr_deriv
      (htime f t ht'' x)
  have hp (t : ℝ) (ht' : t ∈ Icc (r : ℝ) (s : ℝ)) :
      HasDerivAt (fun q => ev (q, x) (p i)) (ev (t, x) (Y i (b * u))) t := by
    let e := ev (t, x)
    let P := Matrix.of fun j k => e (Y j (p k))
    have heq := (finite_graph_gradient_eq_iff (η := η) (b := e b) (u := e u) hε
      (fun j => e (Dₜ (p j))) (fun j => e (Y j u)) (fun j => e (Y j b)) P i).1
    have he := congrArg e (hgradient i)
    have hp' := heq (by
      simpa only [P, Matrix.of_apply, finite_graph_j_mulVec, Derivation.map_smul, map_add,
        map_sub, map_mul, map_smul, smul_eq_mul, mul_assoc] using he)
    have hproduct : e (Y i (b * u)) = e b * e (Y i u) + e (Y i b) * e u := by
      rw [(Y i).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, mul_comm (e u)]
    apply (hnormal (p i) t ht').congr_deriv
    rw [hproduct]
    have hz' : e (Y 0 (p i)) - e (Y i (p 0)) = 0 := by
      simpa only [z, map_sub] using hz t ht'
    simpa only [P, Matrix.of_apply, hz', mul_zero, sub_zero] using hp'
  have hh (t : ℝ) (ht' : t ∈ Icc (r : ℝ) (s : ℝ)) :
      HasDerivAt (fun q => ev (q, x) (Y i h)) (ev (t, x) (Y i (b * u))) t := by
    rw [show Y i (b * u) = Dₜ (Y i h) from (congrArg (Y i) ht).symm.trans (htY i h).symm]
    exact hnormal (Y i h) t ht'
  exact eq_of_has_deriv_right_eq
    (fun t ht' => (hp t (mem_Icc_of_Ico ht')).hasDerivWithinAt)
    (fun t ht' => (hh t (mem_Icc_of_Ico ht')).hasDerivWithinAt)
    (fun t ht' => (hp t ht').continuousAt.continuousWithinAt)
    (fun t ht' => (hh t ht').continuousAt.continuousWithinAt) (htrace x) s ⟨hrs, le_rfl⟩

end Constraint

section Source

local notation "ST" => ℝ × Space
local notation "rate" => (fun i : Fin 4 => Prod.fst (spacetimeBasisDirection i))

/-- Convert the shifted trial source to the radial first-order forcing at the
outer section. The coefficient includes the graph amplitude and the factor
from radial conjugation. -/
noncomputable def acousticOuterContinuationSource (α L κ d ε : ℝ)
    (p : AcousticOuterFirstJet) (F : ℝ) : ℝ :=
  (d * ε ^ 2 / 4) * (α * acousticOuterNumerator α L κ p / acousticOuterSlope α p) * F

/-- The differentiated physical outer residual has exactly the normalization
used for the continuation source. -/
theorem acoustic_outer_continuation_source_eq {α L δ γ ε d : ℝ}
    {G V : ℝ × ℝ × Space → ℝ} {z : ST} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hy : z.2 ≠ 0)
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet} :
    let ψ := outerSimilarityGraph α L G
    let u : ST → ℝ := fun y => V (y.1, (nullPlaneCoords (α * L) 1 ‖y.2‖).2,
      (sphereNormalize y.2 : Space))
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let q := (z.1, κ, (ang : Space))
    let P := fun s (x : ℝ × ℝ × Space) => G x +
      s * (ε / 2) * Real.exp (-γ * (x.1 - z.1)) * V x
    let j := fun s => scaledAcousticGraphJet (nullSphereRadius (α * L)) (P s) z.1 κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    ContDiffAt ℝ 2 ψ z → ContDiffAt ℝ 2 u z →
    1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 ≠ 0 →
    (let J := trialDegreeJet δ rate trialChartDirection 0 ψ z
     trialAcousticMassSq (z, J.1, J.2.1) ≠ 0) →
    ScaledAcousticJet.chartDenom α L κ ≠ 0 →
    (∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (P s) q ∧
      0 < phaseGraphSlope α (P s) q ∧ 0 < phaseGraphMetricNumerator α L (P s) z.1 κ ang) →
    HasDerivAt p v 0 → HasDerivAt H K 0 →
    graphTrialAcoustic α δ (fun w : ST × ℝ => ψ w.1) (z, 0) = 0 →
    d * ε * (acousticOuterPrincipal α L κ (p 0) K +
      fderiv ℝ (fun b => acousticOuterResidual α L κ δ b (H 0)) (p 0) v) =
      acousticOuterContinuationSource α L κ d ε (p 0)
        (graphTrialShiftedPhaseLinearization α δ γ ψ u z) := by
  intro ψ u κ ang q P j p H hψ hu hs hm hd hnear hp hH hzero
  unfold acousticOuterContinuationSource
  exact graphTrialShiftedPhaseLinearization_outer_source (δ := δ) (γ := γ) (ε := ε)
    (d := d) (G := G) (V := V) he hα hL hLam₁ hy hψ hu hs hm hd hnear hp hH hzero

end Source

end NLW
