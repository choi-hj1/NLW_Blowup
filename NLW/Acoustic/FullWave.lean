module

public import NLW.Acoustic.PhaseOperator
import NLW.Acoustic.LeadingWave
import NLW.Physical.LocalBalance
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The wave operator on a spacetime profile evaluated at a fast phase -/

public section

open Filter InnerProductSpace
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

/-- The Hessian applied to the outer direction `v` and the inner direction `w`. -/
@[expose] noncomputable def secondDifferential {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (z v w : E) : F :=
  fderiv ℝ (fderiv ℝ f) z v w

private theorem diffAt_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E}
    (hf : ContDiffAt ℝ 2 f z) : DifferentiableAt ℝ f z :=
  hf.differentiableAt (by simp)

private theorem diffAt_fderiv_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E}
    (hf : ContDiffAt ℝ 2 f z) : DifferentiableAt ℝ (fderiv ℝ f) z :=
  (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero

private theorem secondDifferential_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z) (v w : E) :
    secondDifferential f z v w = fderiv ℝ (fun y => fderiv ℝ f y w) z v := by
  have h := (ContinuousLinearMap.apply ℝ F w).fderiv_comp_left (diffAt_fderiv_two hf)
  exact congrArg (fun L : E →L[ℝ] F => L v) h.symm

private theorem secondDifferential_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : F → G} {z : E}
    (hg : ContDiffAt ℝ 2 g (f z)) (hf : ContDiffAt ℝ 2 f z) (v w : E) :
    secondDifferential (g ∘ f) z v w =
      secondDifferential g (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) +
        fderiv ℝ g (f z) (secondDifferential f z v w) := by
  have heq : (fun y => fderiv ℝ (g ∘ f) y w) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ g (f y) (fderiv ℝ f y w)) := by
    filter_upwards [hf.eventually (by simp),
      (diffAt_two hf).continuousAt.tendsto.eventually (hg.eventually (by simp))] with y hy hy'
    exact congrArg (fun L : E →L[ℝ] G => L w)
      (fderiv_comp y (diffAt_two hy') (diffAt_two hy))
  have hG := (diffAt_fderiv_two hg).hasFDerivAt.comp z (diffAt_two hf).hasFDerivAt
  have hF := (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp z
    (diffAt_fderiv_two hf).hasFDerivAt
  rw [secondDifferential_eq (hg.comp z hf), heq.fderiv_eq]
  have hd := (hG.clm_apply hF).fderiv
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply] at hd
  rw [hd, add_apply, add_comm]
  rfl

private theorem fderiv_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → ℝ} {z : E} (hθ : DifferentiableAt ℝ θ z) (v : E) :
    fderiv ℝ (fun y => (y, θ y)) z v = (v, fderiv ℝ θ z v) :=
  congrArg (fun L : E →L[ℝ] (E × ℝ) => L v)
    ((hasFDerivAt_id z).prodMk hθ.hasFDerivAt).fderiv

private theorem secondDifferential_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → ℝ} {z : E} (hθ : ContDiffAt ℝ 2 θ z) (v w : E) :
    secondDifferential (fun y => (y, θ y)) z v w = (0, secondDifferential θ z v w) := by
  have heq : (fun y => fderiv ℝ (fun r => (r, θ r)) y w) =ᶠ[𝓝 z]
      (fun y => (w, fderiv ℝ θ y w)) :=
    (hθ.eventually (by simp)).mono fun _ hy => fderiv_graph (diffAt_two hy) w
  have hd := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z
    (diffAt_fderiv_two hθ).hasFDerivAt
  have hc : ContDiffAt ℝ 2 (fun y => (y, θ y)) z := contDiffAt_id.prodMk hθ
  rw [secondDifferential_eq hc, heq.fderiv_eq]
  have hd' := ((hasFDerivAt_const w z).prodMk hd).fderiv
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply] at hd'
  rw [hd']
  rfl

/-- The Hessian chain rule for a profile evaluated on a graph. The mixed term uses
the Hessian with one slow direction and one fast direction. -/
theorem second_differential_profile_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E × ℝ → ℝ} {θ : E → ℝ} {z : E}
    (hV : ContDiffAt ℝ 2 V (z, θ z)) (hθ : ContDiffAt ℝ 2 θ z) (v w : E) :
    secondDifferential (fun y => V (y, θ y)) z v w =
      secondDifferential V (z, θ z) (v, 0) (w, 0) +
      fderiv ℝ θ z w * secondDifferential V (z, θ z) (v, 0) (0, 1) +
      fderiv ℝ θ z v * secondDifferential V (z, θ z) (w, 0) (0, 1) +
      fderiv ℝ θ z v * fderiv ℝ θ z w *
        secondDifferential V (z, θ z) (0, 1) (0, 1) +
      secondDifferential θ z v w * fderiv ℝ V (z, θ z) (0, 1) := by
  let G := fun y => (y, θ y)
  have hG : ContDiffAt ℝ 2 G z := contDiffAt_id.prodMk hθ
  change secondDifferential (V ∘ G) z v w = _
  rw [secondDifferential_comp (f := G) hV hG, fderiv_graph (diffAt_two hθ),
    fderiv_graph (diffAt_two hθ), secondDifferential_graph hθ]
  change secondDifferential V (z, θ z) (v, fderiv ℝ θ z v) (w, fderiv ℝ θ z w) +
    fderiv ℝ V (z, θ z) (0, secondDifferential θ z v w) = _
  have split (u : E) (c : ℝ) : (u, c) = (u, 0) + c • ((0, 1) : E × ℝ) := by
    ext <;> simp
  have fast (c : ℝ) : ((0, c) : E × ℝ) = c • ((0, 1) : E × ℝ) := by
    ext <;> simp
  rw [split v (fderiv ℝ θ z v), split w (fderiv ℝ θ z w), fast (secondDifferential θ z v w)]
  simp only [secondDifferential, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [show fderiv ℝ (fderiv ℝ V) (z, θ z) (0, 1) (w, 0) =
      fderiv ℝ (fderiv ℝ V) (z, θ z) (w, 0) (0, 1) from
    hV.isSymmSndFDerivAt (by simp) _ _]
  ring

private theorem second_differential_affine_slice {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {z : E}
    (L : E →L[ℝ] F) (b : F) (h : ContDiffAt ℝ 2 f (b + L z)) (v w : E) :
    secondDifferential (fun y => f (b + L y)) z v w =
      secondDifferential f (b + L z) (L v) (L w) := by
  let g := fun y => b + L y
  have hg : ContDiff ℝ 2 g := contDiff_const.add L.contDiff
  have hg' : fderiv ℝ g = fun _ => L :=
    funext fun y => (L.hasFDerivAt.const_add b (x := y)).fderiv
  change secondDifferential (f ∘ g) z v w = _
  rw [secondDifferential_comp (f := g) h hg.contDiffAt, hg']
  simp only [secondDifferential, hg', g]
  rw [fderiv_const_apply, zero_apply, zero_apply, map_zero, add_zero]

/-- Cartesian spacetime with time as the first coordinate. -/
abbrev Spacetime := ℝ × Space

private noncomputable def cartesianTrace (q : Spacetime → ℝ) : ℝ :=
  q (1, 0) - ∑ i : Fin 3, q (0, EuclideanSpace.basisFun (Fin 3) ℝ i)

private theorem trace_add (q r : Spacetime → ℝ) :
    cartesianTrace (fun v => q v + r v) = cartesianTrace q + cartesianTrace r := by
  simp only [cartesianTrace, Finset.sum_add_distrib]
  ring

private theorem trace_mul (c : ℝ) (q : Spacetime → ℝ) :
    cartesianTrace (fun v => c * q v) = c * cartesianTrace q := by
  simp only [cartesianTrace, Finset.mul_sum, mul_sub]

private theorem wave_eq_trace {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
    waveOperator u t x =
      cartesianTrace (fun v => secondDifferential (Function.uncurry u) (t, x) v v) := by
  let L := ContinuousLinearMap.inl ℝ ℝ Space
  let R := ContinuousLinearMap.inr ℝ ℝ Space
  have ht : ContDiffAt ℝ 2 (u · x) t := hu.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have ht' : (fun s : ℝ => Function.uncurry u ((0, x) + L s)) = (u · x) := by
    funext s
    change u (0 + s) (x + 0) = u s x
    rw [zero_add, add_zero]
  have htu : ContDiffAt ℝ 2 (Function.uncurry u) ((0, x) + L t) := by
    simpa only [L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using hu
  have hxu : ContDiffAt ℝ 2 (Function.uncurry u) ((t, 0) + R x) := by
    simpa only [R, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using hu
  have ht2 := second_differential_affine_slice L (0, x) htu 1 1
  rw [ht', secondDifferential_eq ht] at ht2
  simp only [L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] at ht2
  have hx2 (w : Space) := second_differential_affine_slice R (t, 0) hxu w w
  simp only [R, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] at hx2
  rw [waveOperator, cartesianTrace, congrFun
    (laplacian_eq_iteratedFDeriv_orthonormalBasis (u t) (EuclideanSpace.basisFun (Fin 3) ℝ)) x]
  rw [show deriv (deriv (u · x)) t = _ from ht2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  exact hx2 _

private theorem time_fderiv {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, x)) :
    deriv (u · x) t = fderiv ℝ (Function.uncurry u) (t, x) (1, 0) := by
  exact (hu.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv

private theorem space_fderiv {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, x)) (w : Space) :
    fderiv ℝ (u t) x w = fderiv ℝ (Function.uncurry u) (t, x) (0, w) := by
  exact congrArg (fun D : Space →L[ℝ] ℝ => D w)
    (hu.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv

private theorem pair_eq_trace {u v : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hv : DifferentiableAt ℝ (Function.uncurry v) (t, x)) :
    lorentzPair u v t x = cartesianTrace (fun w =>
      fderiv ℝ (Function.uncurry u) (t, x) w * fderiv ℝ (Function.uncurry v) (t, x) w) := by
  rw [lorentzPair, time_fderiv hu, time_fderiv hv, ← sum_directional_deriv_mul_eq_inner_gradient]
  simp only [cartesianTrace, space_fderiv hu, space_fderiv hv]

/-- Partial derivative in the fast argument at fixed spacetime point. -/
@[expose] noncomputable def profileFastDeriv (V : Spacetime × ℝ → ℝ) (q : Spacetime × ℝ) : ℝ :=
  deriv (fun r => V (q.1, r)) q.2

private theorem fast_eq_fderiv {V : Spacetime × ℝ → ℝ} {q : Spacetime × ℝ}
    (hV : DifferentiableAt ℝ V q) :
    profileFastDeriv V q = fderiv ℝ V q (0, 1) := by
  exact (hV.hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).deriv

private theorem fderiv_fast_slice {V : Spacetime × ℝ → ℝ} {z : Spacetime} {r : ℝ}
    (hV : ContDiffAt ℝ 2 V (z, r)) (v : Spacetime) :
    fderiv ℝ (fun y => profileFastDeriv V (y, r)) z v =
      secondDifferential V (z, r) (v, 0) (0, 1) := by
  have hs : Tendsto (fun y : Spacetime => (y, r)) (𝓝 z) (𝓝 (z, r)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have heq : (fun y => profileFastDeriv V (y, r)) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ V (y, r) (0, 1)) :=
    (hs.eventually (hV.eventually (by simp))).mono fun _ hy => fast_eq_fderiv (diffAt_two hy)
  have hd := (diffAt_fderiv_two hV).hasFDerivAt.comp z
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const r z))
  have he := (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp z hd
  rw [heq.fderiv_eq]
  exact congrArg (fun D : Spacetime →L[ℝ] ℝ => D v) he.fderiv

private theorem fast_fast_eq {V : Spacetime × ℝ → ℝ} {z : Spacetime} {r : ℝ}
    (hV : ContDiffAt ℝ 2 V (z, r)) :
    profileFastDeriv (profileFastDeriv V) (z, r) =
      secondDifferential V (z, r) (0, 1) (0, 1) := by
  have hs : Tendsto (fun s : ℝ => (z, s)) (𝓝 r) (𝓝 (z, r)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have heq : (fun s => profileFastDeriv V (z, s)) =ᶠ[𝓝 r]
      (fun s => fderiv ℝ V (z, s) (0, 1)) :=
    (hs.eventually (hV.eventually (by simp))).mono fun _ hy => fast_eq_fderiv (diffAt_two hy)
  have hd := (diffAt_fderiv_two hV).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r z).prodMk (hasDerivAt_id' r))
  have he := (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt r hd
  rw [profileFastDeriv, heq.deriv_eq]
  exact he.deriv

private theorem profile_fast_deriv_mul_slow (A : Spacetime → ℝ) (V : Spacetime × ℝ → ℝ)
    (q : Spacetime × ℝ) :
    profileFastDeriv (fun y => A y.1 * V y) q = A q.1 * profileFastDeriv V q := by
  unfold profileFastDeriv
  exact deriv_const_mul_field (A q.1)

/-- Every second derivative of an amplitude times a graph-evaluated profile.
The two directions can be distinct spatial directions or a time and a spatial direction.
The derivatives of the weighted profile on the right freeze the fast argument. -/
theorem second_differential_mul_profile_graph {A θ : Spacetime → ℝ} {V : Spacetime × ℝ → ℝ}
    {z v w : Spacetime} (hA : ContDiffAt ℝ 2 A z) (hθ : ContDiffAt ℝ 2 θ z)
    (hV : ContDiffAt ℝ 2 V (z, θ z)) :
    let r := θ z
    let B := fun y => A y * profileFastDeriv V (y, r)
    secondDifferential (fun y => A y * V (y, θ y)) z v w =
      secondDifferential (fun y => A y * V (y, r)) z v w +
      fderiv ℝ θ z w * fderiv ℝ B z v + fderiv ℝ θ z v * fderiv ℝ B z w +
      fderiv ℝ θ z v * fderiv ℝ θ z w * (A z * profileFastDeriv (profileFastDeriv V) (z, r)) +
      secondDifferential θ z v w * B z := by
  dsimp only
  let r := θ z
  let F := fun q : Spacetime × ℝ => A q.1 * V q
  let B := fun y => A y * profileFastDeriv V (y, r)
  have hs : ContDiffAt ℝ 2 (Prod.fst : Spacetime × ℝ → Spacetime) (z, r) := contDiffAt_fst
  have hFA : ContDiffAt ℝ 2 (A ∘ Prod.fst : Spacetime × ℝ → ℝ) (z, r) :=
    hA.comp (z, r) hs
  have hF : ContDiffAt ℝ 2 F (z, r) := hFA.mul hV
  have hslow : secondDifferential (fun y => A y * V (y, r)) z v w =
      secondDifferential F (z, r) (v, 0) (w, 0) := by
    have hf : ContDiffAt ℝ 2 F ((0, r) + ContinuousLinearMap.inl ℝ Spacetime ℝ z) := by
      simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using hF
    change secondDifferential (fun y => F (y, r)) z v w = _
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using
      second_differential_affine_slice (ContinuousLinearMap.inl ℝ Spacetime ℝ) (0, r) hf v w
  have hfast : profileFastDeriv F = fun q => A q.1 * profileFastDeriv V q :=
    funext (profile_fast_deriv_mul_slow A V)
  have hmixed (d : Spacetime) :
      secondDifferential F (z, r) (d, 0) (0, 1) = fderiv ℝ B z d := by
    rw [← fderiv_fast_slice hF, hfast]
  have hfast₂ : secondDifferential F (z, r) (0, 1) (0, 1) =
      A z * profileFastDeriv (profileFastDeriv V) (z, r) := by
    rw [← fast_fast_eq hF, hfast, profile_fast_deriv_mul_slow]
  have hfast₁ : fderiv ℝ F (z, r) (0, 1) = B z := by
    rw [← fast_eq_fderiv (diffAt_two hF), hfast]
  change secondDifferential (fun y => F (y, θ y)) z v w = _
  rw [second_differential_profile_graph (θ := θ) hF hθ, ← hslow, hmixed, hmixed, hfast₂, hfast₁]

private theorem contDiffAt_fast_slice {V : Spacetime × ℝ → ℝ} {z : Spacetime} {r : ℝ}
    (hV : ContDiffAt ℝ 2 V (z, r)) :
    ContDiffAt ℝ 1 (fun y => profileFastDeriv V (y, r)) z := by
  have hs : ContDiffAt ℝ 1 (fun y : Spacetime => (y, r)) z :=
    contDiffAt_id.prodMk contDiffAt_const
  have hd := (hV.fderiv_right (m := 1) le_rfl).comp z hs
  have h := ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.contDiffAt.comp z hd)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hs.continuousAt.tendsto.eventually (hV.eventually (by simp))] with y hy
  exact fast_eq_fderiv (diffAt_two hy)

/-- The Cartesian wave operator on a graph-evaluated profile. The first term freezes the
fast argument and the mixed derivative is the Lorentz pairing with the fast partial. -/
theorem wave_operator_profile_graph {V : Spacetime × ℝ → ℝ} {θ : ℝ → Space → ℝ}
    {t : ℝ} {x : Space} (hθ : ContDiffAt ℝ 2 (Function.uncurry θ) (t, x))
    (hV : ContDiffAt ℝ 2 V ((t, x), θ t x)) :
    let r := θ t x
    waveOperator (fun s y => V ((s, y), θ s y)) t x =
      waveOperator (fun s y => V ((s, y), r)) t x +
      2 * lorentzPair (fun s y => profileFastDeriv V ((s, y), r)) θ t x +
      phaseLorentzSquare θ t x * profileFastDeriv (profileFastDeriv V) ((t, x), r) +
      waveOperator θ t x * profileFastDeriv V ((t, x), r) := by
  dsimp only
  let z := (t, x)
  let r := θ t x
  let θ' := Function.uncurry θ
  let U := fun s y => V ((s, y), θ s y)
  let W := fun s y => V ((s, y), r)
  let B := fun s y => profileFastDeriv V ((s, y), r)
  have hU : ContDiffAt ℝ 2 (Function.uncurry U) z :=
    hV.comp z (contDiffAt_id.prodMk hθ)
  have hW : ContDiffAt ℝ 2 (Function.uncurry W) z :=
    hV.comp z (contDiffAt_id.prodMk contDiffAt_const)
  have hB : DifferentiableAt ℝ (Function.uncurry B) z :=
    (contDiffAt_fast_slice hV).differentiableAt one_ne_zero
  have hslow (v : Spacetime) :
      secondDifferential (Function.uncurry W) z v v =
        secondDifferential V (z, r) (v, 0) (v, 0) := by
    have hv : ContDiffAt ℝ 2 V ((0, r) + ContinuousLinearMap.inl ℝ Spacetime ℝ z) := by
      simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using hV
    change secondDifferential (fun y => V (y, r)) z v v = _
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using
      second_differential_affine_slice (ContinuousLinearMap.inl ℝ Spacetime ℝ) (0, r) hv v v
  have hpoint (v : Spacetime) :
      secondDifferential (Function.uncurry U) z v v =
        secondDifferential (Function.uncurry W) z v v +
        2 * (fderiv ℝ (Function.uncurry B) z v * fderiv ℝ θ' z v) +
        profileFastDeriv (profileFastDeriv V) (z, r) *
          (fderiv ℝ θ' z v * fderiv ℝ θ' z v) +
        profileFastDeriv V (z, r) * secondDifferential θ' z v v := by
    change secondDifferential (fun y => V (y, θ' y)) z v v = _
    rw [second_differential_profile_graph (θ := θ') hV hθ, hslow v]
    have hb : fderiv ℝ (Function.uncurry B) z v =
        secondDifferential V (z, r) (v, 0) (0, 1) := fderiv_fast_slice hV v
    rw [hb, fast_fast_eq hV, fast_eq_fderiv (diffAt_two hV)]
    dsimp only [z, r, θ', Function.uncurry_apply_pair]
    ring
  change waveOperator U t x = waveOperator W t x + 2 * lorentzPair B θ t x +
    phaseLorentzSquare θ t x * _ + waveOperator θ t x * _
  rw [wave_eq_trace hU, wave_eq_trace hW, wave_eq_trace hθ,
    pair_eq_trace hB (diffAt_two hθ), ← lorentz_pair_self, pair_eq_trace (diffAt_two hθ) (diffAt_two hθ)]
  rw [show (fun v => secondDifferential (Function.uncurry U) (t, x) v v) = _ from funext hpoint]
  simp only [trace_add, trace_mul]
  ring

private theorem pair_mul_left {A B θ : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hA : DifferentiableAt ℝ (Function.uncurry A) (t, x))
    (hB : DifferentiableAt ℝ (Function.uncurry B) (t, x))
    (hθ : DifferentiableAt ℝ (Function.uncurry θ) (t, x)) :
    lorentzPair (fun s y => A s y * B s y) θ t x =
      A t x * lorentzPair B θ t x + B t x * lorentzPair A θ t x := by
  have hprod : DifferentiableAt ℝ (Function.uncurry (fun s y => A s y * B s y)) (t, x) :=
    hA.mul hB
  have hd (v : Spacetime) :
      fderiv ℝ (Function.uncurry (fun s y => A s y * B s y)) (t, x) v =
        A t x * fderiv ℝ (Function.uncurry B) (t, x) v +
        B t x * fderiv ℝ (Function.uncurry A) (t, x) v := by
    change fderiv ℝ (fun z => Function.uncurry A z * Function.uncurry B z) (t, x) v = _
    rw [fderiv_fun_mul hA hB, add_apply, smul_apply, smul_apply]
    simp only [Function.uncurry_apply_pair, smul_eq_mul]
  rw [pair_eq_trace hprod hθ, pair_eq_trace hA hθ, pair_eq_trace hB hθ]
  simp_rw [hd, add_mul, mul_assoc, trace_add, trace_mul]

/-- The full wave product rule with an arbitrary slow amplitude and a profile depending
jointly on spacetime and the fast argument. This extends the leading oscillation formula. -/
theorem wave_operator_mul_profile_graph {A θ : ℝ → Space → ℝ} {V : Spacetime × ℝ → ℝ}
    {t : ℝ} {x : Space} (hA : ContDiffAt ℝ 2 (Function.uncurry A) (t, x))
    (hθ : ContDiffAt ℝ 2 (Function.uncurry θ) (t, x)) (hV : ContDiffAt ℝ 2 V ((t, x), θ t x)) :
    let r := θ t x
    let B := fun s y => profileFastDeriv V ((s, y), r)
    waveOperator (fun s y => A s y * V ((s, y), θ s y)) t x =
      waveOperator (fun s y => A s y * V ((s, y), r)) t x +
      2 * A t x * lorentzPair B θ t x +
      (A t x * waveOperator θ t x + 2 * lorentzPair A θ t x) * B t x +
      A t x * phaseLorentzSquare θ t x * profileFastDeriv (profileFastDeriv V) ((t, x), r) := by
  dsimp only
  let F := fun q : Spacetime × ℝ => Function.uncurry A q.1 * V q
  have hs : ContDiffAt ℝ 2 (fun q : Spacetime × ℝ => q.1) ((t, x), θ t x) := contDiffAt_fst
  have hFA : ContDiffAt ℝ 2 (fun q : Spacetime × ℝ => Function.uncurry A q.1) ((t, x), θ t x) := by
    change ContDiffAt ℝ 2 (Function.uncurry A ∘ fun q : Spacetime × ℝ => q.1) ((t, x), θ t x)
    exact hA.comp ((t, x), θ t x) hs
  have hF : ContDiffAt ℝ 2 F ((t, x), θ t x) := hFA.mul hV
  have hfast : profileFastDeriv F =
      fun q => Function.uncurry A q.1 * profileFastDeriv V q :=
    funext (profile_fast_deriv_mul_slow (Function.uncurry A) V)
  have hsecond (q : Spacetime × ℝ) :
      profileFastDeriv (profileFastDeriv F) q =
        Function.uncurry A q.1 * profileFastDeriv (profileFastDeriv V) q := by
    rw [hfast, profile_fast_deriv_mul_slow]
  let B := fun s y => profileFastDeriv V ((s, y), θ t x)
  have hB : DifferentiableAt ℝ (Function.uncurry B) (t, x) :=
    (contDiffAt_fast_slice hV).differentiableAt one_ne_zero
  have hw := wave_operator_profile_graph hθ hF
  dsimp only at hw
  rw [hsecond, hfast] at hw
  dsimp only [F, Function.uncurry_apply_pair, Prod.fst] at hw
  rw [pair_mul_left (B := B) (diffAt_two hA) hB (diffAt_two hθ)] at hw
  rw [hw]
  ring

/-- The reciprocal fast frequency in Section 2.1, with positive initial scale `h` (`h₀` in the
paper). -/
@[expose] noncomputable def acousticScale (h δ r : ℝ) : ℝ :=
  h * Real.exp (-δ * r)

/-- A primitive of the fast frequency. For nonzero `δ` this is `1 / (δ H)`. -/
@[expose] noncomputable def acousticFastPhase (h δ r : ℝ) : ℝ :=
  if δ = 0 then r / h else Real.exp (δ * r) / (δ * h)

/-- Differentiating the fast phase with respect to the slow phase gives `1 / H`. -/
theorem hasDerivAt_acoustic_fast_phase {h δ : ℝ} (hh : 0 < h) (r : ℝ) :
    HasDerivAt (acousticFastPhase h δ) ((acousticScale h δ r)⁻¹) r := by
  by_cases hd : δ = 0
  · subst δ
    change HasDerivAt (fun s => acousticFastPhase h 0 s) _ r
    simp only [acousticFastPhase, ite_true]
    simpa only [acousticScale, neg_zero, zero_mul,
      Real.exp_zero, mul_one, one_div] using (hasDerivAt_id' r).div_const h
  · have he := (((hasDerivAt_id' r).const_mul δ).exp).div_const (δ * h)
    have hcoeff : (Real.exp (δ * r) * (δ * 1)) / (δ * h) = (acousticScale h δ r)⁻¹ := by
      rw [acousticScale, neg_mul, Real.exp_neg]
      field_simp [hh.ne', hd, Real.exp_ne_zero]
    change HasDerivAt (fun s => acousticFastPhase h δ s) _ r
    simp only [acousticFastPhase, ite_eq_right hd]
    simpa only [hcoeff] using he

private theorem contDiff_acoustic_fast_phase (h δ : ℝ) :
    ContDiff ℝ 2 (acousticFastPhase h δ) := by
  by_cases hd : δ = 0
  · change ContDiff ℝ 2 (fun s => acousticFastPhase h δ s)
    simp only [acousticFastPhase, ite_eq_left hd]
    exact
      (contDiff_id.div_const h : ContDiff ℝ 2 (fun r : ℝ => r / h))
  · change ContDiff ℝ 2 (fun s => acousticFastPhase h δ s)
    simp only [acousticFastPhase, ite_eq_right hd]
    exact
      (((contDiff_const.mul contDiff_id).exp).div_const (δ * h) :
        ContDiff ℝ 2 (fun r : ℝ => Real.exp (δ * r) / (δ * h)))

private theorem deriv_acoustic_frequency (h δ r : ℝ) :
    HasDerivAt (fun s => (acousticScale h δ s)⁻¹) (δ * (acousticScale h δ r)⁻¹) r := by
  have heq (s : ℝ) : (acousticScale h δ s)⁻¹ = Real.exp (δ * s) / h := by
    rw [acousticScale, neg_mul, Real.exp_neg, mul_inv_rev, inv_inv, div_eq_mul_inv]
  simp_rw [heq]
  convert (((hasDerivAt_id' r).const_mul δ).exp).div_const h using 1
  ring

private theorem fderiv_real_apply (f : ℝ → ℝ) (r v : ℝ) :
    fderiv ℝ f r v = v * deriv f r := by
  rw [show v = v • (1 : ℝ) from (mul_one v).symm, map_smul]
  simp only [smul_eq_mul, mul_one]
  rfl

private theorem second_differential_real {f : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ 2 f r)
    (v w : ℝ) : secondDifferential f r v w = v * w * deriv (deriv f) r := by
  have he : (fun y => fderiv ℝ f y w) = fun y => w * deriv f y :=
    funext fun y => fderiv_real_apply f y w
  rw [secondDifferential_eq hf, he, fderiv_real_apply, deriv_const_mul_field]
  ring

private theorem fast_phase_fderiv {a : ℝ → Space → ℝ} {t : ℝ} {x : Space} {h δ : ℝ}
    (ha : DifferentiableAt ℝ (Function.uncurry a) (t, x)) (hh : 0 < h) (v : Spacetime) :
    fderiv ℝ (Function.uncurry (fun s y => acousticFastPhase h δ (a s y))) (t, x) v =
      (acousticScale h δ (a t x))⁻¹ * fderiv ℝ (Function.uncurry a) (t, x) v := by
  have hd := (hasDerivAt_acoustic_fast_phase (δ := δ) hh (a t x)).comp_hasFDerivAt
    (t, x) ha.hasFDerivAt
  exact congrArg (fun D : Spacetime →L[ℝ] ℝ => D v) hd.fderiv

/-- Lorentz pairing against the fast phase rescales pairing against the slow phase by `1 / H`. -/
theorem lorentz_pair_acoustic_fast_phase {a u : ℝ → Space → ℝ} {t : ℝ} {x : Space} {h δ : ℝ}
    (ha : DifferentiableAt ℝ (Function.uncurry a) (t, x))
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, x)) (hh : 0 < h) :
    lorentzPair u (fun s y => acousticFastPhase h δ (a s y)) t x =
      (acousticScale h δ (a t x))⁻¹ * lorentzPair u a t x := by
  have hθ : DifferentiableAt ℝ (Function.uncurry (fun s y => acousticFastPhase h δ (a s y)))
      (t, x) := (hasDerivAt_acoustic_fast_phase (δ := δ) hh (a t x)).differentiableAt.comp (t, x) ha
  rw [pair_eq_trace hu hθ, pair_eq_trace hu ha, ← trace_mul]
  congr 1
  funext v
  rw [fast_phase_fderiv ha hh]
  ring

/-- The fast phase has Lorentz square `[a,a] / H²`. -/
theorem phase_lorentz_square_acoustic_fast_phase {a : ℝ → Space → ℝ} {t : ℝ} {x : Space} {h δ : ℝ}
    (ha : DifferentiableAt ℝ (Function.uncurry a) (t, x)) (hh : 0 < h) :
    phaseLorentzSquare (fun s y => acousticFastPhase h δ (a s y)) t x =
      phaseLorentzSquare a t x / acousticScale h δ (a t x) ^ 2 := by
  have hθ : DifferentiableAt ℝ (Function.uncurry (fun s y => acousticFastPhase h δ (a s y)))
      (t, x) := (hasDerivAt_acoustic_fast_phase (δ := δ) hh (a t x)).differentiableAt.comp (t, x) ha
  let θ := fun s y => acousticFastPhase h δ (a s y)
  let H := acousticScale h δ (a t x)
  change phaseLorentzSquare θ t x = phaseLorentzSquare a t x / H ^ 2
  have ht (v : Spacetime) :
      fderiv ℝ (Function.uncurry θ) (t, x) v * fderiv ℝ (Function.uncurry θ) (t, x) v =
        H⁻¹ ^ 2 * (fderiv ℝ (Function.uncurry a) (t, x) v *
          fderiv ℝ (Function.uncurry a) (t, x) v) := by
    rw [fast_phase_fderiv (δ := δ) ha hh]
    change (H⁻¹ * _) * (H⁻¹ * _) = _
    ring
  rw [← lorentz_pair_self θ, ← lorentz_pair_self a, pair_eq_trace hθ hθ, pair_eq_trace ha ha,
    show (fun v => fderiv ℝ (Function.uncurry θ) (t, x) v *
      fderiv ℝ (Function.uncurry θ) (t, x) v) = _ from funext ht, trace_mul, inv_pow]
  ring

/-- The wave operator on the fast phase is `(□a + δ [a,a]) / H`. -/
theorem wave_operator_acoustic_fast_phase {a : ℝ → Space → ℝ} {t : ℝ} {x : Space} {h δ : ℝ}
    (ha : ContDiffAt ℝ 2 (Function.uncurry a) (t, x)) (hh : 0 < h) :
    waveOperator (fun s y => acousticFastPhase h δ (a s y)) t x =
      (waveOperator a t x + δ * phaseLorentzSquare a t x) / acousticScale h δ (a t x) := by
  let z := (t, x)
  let θ := fun s y => acousticFastPhase h δ (a s y)
  let H := acousticScale h δ (a t x)
  have hΦ : ContDiffAt ℝ 2 (acousticFastPhase h δ) (a t x) :=
    (contDiff_acoustic_fast_phase h δ).contDiffAt
  have hθ : ContDiffAt ℝ 2 (Function.uncurry θ) z := by
    change ContDiffAt ℝ 2 (acousticFastPhase h δ ∘ Function.uncurry a) z
    exact hΦ.comp z ha
  have hfirst : deriv (acousticFastPhase h δ) = fun r => (acousticScale h δ r)⁻¹ :=
    funext fun r => (hasDerivAt_acoustic_fast_phase (δ := δ) hh r).deriv
  have hpoint (v : Spacetime) :
      secondDifferential (Function.uncurry θ) z v v =
        H⁻¹ * secondDifferential (Function.uncurry a) z v v +
        (δ * H⁻¹) * (fderiv ℝ (Function.uncurry a) z v * fderiv ℝ (Function.uncurry a) z v) := by
    change secondDifferential (acousticFastPhase h δ ∘ Function.uncurry a) z v v = _
    rw [secondDifferential_comp (f := Function.uncurry a) hΦ ha]
    simp only [Function.uncurry_apply_pair]
    rw [second_differential_real hΦ, fderiv_real_apply, hfirst, (deriv_acoustic_frequency h δ _).deriv]
    dsimp only [H, z, Function.uncurry_apply_pair]
    ring
  change waveOperator θ t x = _
  rw [wave_eq_trace hθ, wave_eq_trace ha, ← lorentz_pair_self, pair_eq_trace (diffAt_two ha) (diffAt_two ha),
    show (fun v => secondDifferential (Function.uncurry θ) z v v) = _ from funext hpoint,
    trace_add, trace_mul, trace_mul]
  change H⁻¹ * _ + δ * H⁻¹ * _ = (_ + δ * _) / H
  ring

/-- The phase square is locally `C²` when the Cartesian slow phase is locally `C³`. -/
theorem contDiffAt_two_phase_lorentz_square {a : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (ha : ContDiffAt ℝ 3 (Function.uncurry a) (t, x)) :
    ContDiffAt ℝ 2 (Function.uncurry (phaseLorentzSquare a)) (t, x) := by
  let F := fun (z v : Spacetime) => fderiv ℝ (Function.uncurry a) z v
  have hd : ContDiffAt ℝ 2 (fderiv ℝ (Function.uncurry a)) (t, x) := ha.fderiv_right le_rfl
  have hv (v : Spacetime) : ContDiffAt ℝ 2 (fun z => F z v * F z v) (t, x) :=
    (hd.clm_apply contDiffAt_const).mul (hd.clm_apply contDiffAt_const)
  have htrace : ContDiffAt ℝ 2 (fun z => cartesianTrace (fun v => F z v * F z v)) (t, x) :=
    (hv (1, 0)).sub (ContDiffAt.sum fun i _ => hv (0, EuclideanSpace.basisFun (Fin 3) ℝ i))
  refine htrace.congr_of_eventuallyEq ?_
  filter_upwards [ha.eventually (by simp)] with z hz
  rcases z with ⟨s, y⟩
  exact (lorentz_pair_self a s y).symm.trans
    (pair_eq_trace (hz.differentiableAt (by simp)) (hz.differentiableAt (by simp)))

/-- The amplitude `A` of Section 2.1, written using `m² = [a,a]` and `α = 2/(p-1)`. -/
@[expose] noncomputable def acousticAmplitude (p : ℕ) (h δ : ℝ) (a : ℝ → Space → ℝ)
    (t : ℝ) (x : Space) : ℝ :=
  (phaseLorentzSquare a t x / acousticScale h δ (a t x) ^ 2) ^ (1 / ((p : ℝ) - 1))

/-- At timelike points the amplitude equals the positive-mass expression from Section 2.1. -/
theorem acoustic_amplitude_eq_sqrt_div_rpow {h δ : ℝ} {p : ℕ} {a : ℝ → Space → ℝ}
    {t : ℝ} {x : Space} (hh : 0 < h) (hm : 0 < phaseLorentzSquare a t x) :
    acousticAmplitude p h δ a t x =
      (Real.sqrt (phaseLorentzSquare a t x) / acousticScale h δ (a t x)) ^
        (2 / ((p : ℝ) - 1)) := by
  let m := Real.sqrt (phaseLorentzSquare a t x)
  let H := acousticScale h δ (a t x)
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  change (phaseLorentzSquare a t x / H ^ 2) ^ (1 / ((p : ℝ) - 1)) =
    (m / H) ^ (2 / ((p : ℝ) - 1))
  rw [show phaseLorentzSquare a t x / H ^ 2 = (m / H) ^ 2 by
    rw [div_pow, Real.sq_sqrt hm.le], ← Real.rpow_two,
    ← Real.rpow_mul (div_nonneg (Real.sqrt_nonneg _) hH.le)]
  congr 1
  ring

private theorem acoustic_amplitude_log_form {h δ : ℝ} {p : ℕ} {a : ℝ → Space → ℝ}
    {t : ℝ} {x : Space} (hh : 0 < h) (hM : 0 < phaseLorentzSquare a t x) :
    acousticAmplitude p h δ a t x =
      Real.exp ((Real.log (phaseLorentzSquare a t x) - 2 * Real.log h + 2 * δ * a t x) *
        (1 / ((p : ℝ) - 1))) := by
  have hH : 0 < acousticScale h δ (a t x) := mul_pos hh (Real.exp_pos _)
  rw [acousticAmplitude, Real.rpow_def_of_pos (div_pos hM (pow_pos hH _)),
    Real.log_div hM.ne' (pow_pos hH 2).ne', Real.log_pow, acousticScale,
    Real.log_mul hh.ne' (Real.exp_ne_zero _), Real.log_exp]
  congr 1
  push_cast
  ring

private theorem amplitude_regular_and_pair {h δ : ℝ} {p : ℕ} {a : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hh : 0 < h) (ha : ContDiffAt ℝ 3 (Function.uncurry a) (t, x))
    (hm : 0 < phaseLorentzSquare a t x) :
    ContDiffAt ℝ 2 (Function.uncurry (acousticAmplitude p h δ a)) (t, x) ∧
    lorentzPair (acousticAmplitude p h δ a) a t x =
      acousticAmplitude p h δ a t x * (1 / ((p : ℝ) - 1)) *
        (lorentzPair (fun s y => Real.log (phaseLorentzSquare a s y)) a t x +
          2 * δ * phaseLorentzSquare a t x) := by
  let z := (t, x)
  let M := phaseLorentzSquare a
  let J := fun s y => Real.log (M s y)
  let A := acousticAmplitude p h δ a
  let β : ℝ := 1 / ((p : ℝ) - 1)
  let E := fun z : Spacetime => Real.exp ((Function.uncurry J z - 2 * Real.log h +
    2 * δ * Function.uncurry a z) * β)
  have hmC := contDiffAt_two_phase_lorentz_square ha
  have hJ : ContDiffAt ℝ 2 (Function.uncurry J) z := hmC.log hm.ne'
  have ha2 : ContDiffAt ℝ 2 (Function.uncurry a) z := ha.of_le (by norm_num)
  have he : E =ᶠ[𝓝 z] Function.uncurry A := by
    filter_upwards [hmC.continuousAt (Ioi_mem_nhds hm)] with y hy
    exact (acoustic_amplitude_log_form hh hy).symm
  have hE : ContDiffAt ℝ 2 E z :=
    (((hJ.sub contDiffAt_const).add (contDiffAt_const.mul ha2)).mul contDiffAt_const).exp
  have hA := hE.congr_of_eventuallyEq he.symm
  refine ⟨hA, ?_⟩
  have hD := (((((diffAt_two hJ).hasFDerivAt.sub (hasFDerivAt_const (2 * Real.log h) z)).add
    ((diffAt_two ha2).hasFDerivAt.const_mul (2 * δ))).mul_const β).exp).fderiv
  have hpoint (v : Spacetime) :
      fderiv ℝ (Function.uncurry A) z v =
        (A t x * β) * (fderiv ℝ (Function.uncurry J) z v +
          (2 * δ) * fderiv ℝ (Function.uncurry a) z v) := by
    rw [← he.fderiv_eq]
    change fderiv ℝ E z v = _
    rw [show fderiv ℝ E z = _ from hD]
    simp only [sub_zero, add_apply, smul_apply, smul_eq_mul]
    have hval : E z = A t x := he.eq_of_nhds
    change E z * _ = _
    rw [hval]
    ring
  change lorentzPair A a t x = A t x * β * (lorentzPair J a t x + 2 * δ * _)
  rw [← lorentz_pair_self a, pair_eq_trace (diffAt_two hA) (diffAt_two ha2),
    pair_eq_trace (diffAt_two hJ) (diffAt_two ha2), pair_eq_trace (diffAt_two ha2) (diffAt_two ha2)]
  rw [show (fun v => fderiv ℝ (Function.uncurry A) z v *
    fderiv ℝ (Function.uncurry a) z v) =
      (fun v => (A t x * β) * (fderiv ℝ (Function.uncurry J) z v *
        fderiv ℝ (Function.uncurry a) z v + (2 * δ) *
          (fderiv ℝ (Function.uncurry a) z v * fderiv ℝ (Function.uncurry a) z v))) from
    funext fun v => by rw [hpoint]; ring]
  simp only [trace_mul, trace_add]
  rfl

/-- The exact normalized scalar identity (2.2) for an arbitrary jointly `C²` profile. All slow
derivatives on the right are taken at the fixed value of the fast argument. The fast phase and
amplitude are defined from the slow phase, including at `δ = 0`. -/
theorem normalized_scalar_wave_profile {p : ℕ} {h δ : ℝ} {a : ℝ → Space → ℝ}
    {V : Spacetime × ℝ → ℝ} {t : ℝ} {x : Space}
    (hp : 1 < p) (hh : 0 < h) (ha : ContDiffAt ℝ 3 (Function.uncurry a) (t, x))
    (hm : 0 < phaseLorentzSquare a t x)
    (hV : ContDiffAt ℝ 2 V ((t, x), acousticFastPhase h δ (a t x))) :
    let θ := fun s y => acousticFastPhase h δ (a s y)
    let r := θ t x
    let H := acousticScale h δ (a t x)
    let M := phaseLorentzSquare a t x
    let A := acousticAmplitude p h δ a
    let u := fun s y => A s y * V ((s, y), θ s y)
    let B := fun s y => profileFastDeriv V ((s, y), r)
    H ^ 2 / (M * A t x) * (waveOperator u t x + u t x ^ p) =
      profileFastDeriv (profileFastDeriv V) ((t, x), r) + V ((t, x), r) ^ p +
      H * (2 * (lorentzPair B a t x / M) +
        phaseOperator (2 / ((p : ℝ) - 1)) δ a t x * B t x) +
      H ^ 2 * (waveOperator (fun s y => A s y * V ((s, y), r)) t x / (M * A t x)) := by
  dsimp only
  let θ := fun s y => acousticFastPhase h δ (a s y)
  let r := θ t x
  let H := acousticScale h δ (a t x)
  let M := phaseLorentzSquare a t x
  let A := acousticAmplitude p h δ a
  let B := fun s y => profileFastDeriv V ((s, y), r)
  let W := waveOperator (fun s y => A s y * V ((s, y), r)) t x
  let J := fun s y => Real.log (phaseLorentzSquare a s y)
  have ha2 : ContDiffAt ℝ 2 (Function.uncurry a) (t, x) := ha.of_le (by norm_num)
  have hθ : ContDiffAt ℝ 2 (Function.uncurry θ) (t, x) := by
    change ContDiffAt ℝ 2 (acousticFastPhase h δ ∘ Function.uncurry a) (t, x)
    exact (contDiff_acoustic_fast_phase h δ).contDiffAt.comp (t, x) ha2
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  obtain ⟨hA, hApair⟩ := amplitude_regular_and_pair (p := p) hh ha hm
  have hB : DifferentiableAt ℝ (Function.uncurry B) (t, x) :=
    (contDiffAt_fast_slice hV).differentiableAt one_ne_zero
  have hS : phaseLorentzSquare θ t x = M / H ^ 2 :=
    phase_lorentz_square_acoustic_fast_phase (diffAt_two ha2) hh
  have hAdef : A t x = (M / H ^ 2) ^ (1 / ((p : ℝ) - 1)) := rfl
  obtain ⟨hApos, hApow, _⟩ := timelike_amplitude_powers hp (div_pos hm (pow_pos hH 2)) hAdef
  have hpow : A t x ^ p = A t x * (M / H ^ 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_lt hp), pow_succ', hApow]
  have hθwave : waveOperator θ t x = (waveOperator a t x + δ * M) / H :=
    wave_operator_acoustic_fast_phase ha2 hh
  have htransport : A t x * waveOperator θ t x + 2 * lorentzPair A θ t x =
      A t x * M / H * phaseOperator (2 / ((p : ℝ) - 1)) δ a t x := by
    rw [hθwave, lorentz_pair_acoustic_fast_phase (diffAt_two ha2) (diffAt_two hA) hh, hApair]
    change A t x * ((waveOperator a t x + δ * M) / H) +
      2 * (H⁻¹ * (A t x * (1 / ((p : ℝ) - 1)) * (lorentzPair J a t x + 2 * δ * M))) = _
    rw [phaseOperator]
    change _ = A t x * M / H *
      ((waveOperator a t x + (2 / ((p : ℝ) - 1)) * lorentzPair J a t x) / M +
        (1 + 2 * (2 / ((p : ℝ) - 1))) * δ)
    have hpne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
    have hmne : M ≠ 0 := hm.ne'
    field_simp [hH.ne', hmne, hpne]
    ring
  change H ^ 2 / (M * A t x) *
    (waveOperator (fun s y => A s y * V ((s, y), θ s y)) t x + (A t x * V ((t, x), r)) ^ p) =
    profileFastDeriv (profileFastDeriv V) ((t, x), r) + V ((t, x), r) ^ p +
    H * (2 * (lorentzPair B a t x / M) +
      phaseOperator (2 / ((p : ℝ) - 1)) δ a t x * B t x) + H ^ 2 * (W / (M * A t x))
  rw [wave_operator_mul_profile_graph hA hθ hV]
  dsimp only
  rw [htransport, hS, lorentz_pair_acoustic_fast_phase (diffAt_two ha2) hB hh, mul_pow, hpow]
  change H ^ 2 / (M * A t x) *
      (W + 2 * A t x * (H⁻¹ * lorentzPair B a t x) +
        (A t x * M / H * phaseOperator (2 / ((p : ℝ) - 1)) δ a t x) * B t x +
        A t x * (M / H ^ 2) * profileFastDeriv (profileFastDeriv V) ((t, x), r) +
        A t x * (M / H ^ 2) * V ((t, x), r) ^ p) = _
  have hmne : M ≠ 0 := hm.ne'
  field_simp [hH.ne', hmne, hApos.ne']
  ring

end NLW

end
