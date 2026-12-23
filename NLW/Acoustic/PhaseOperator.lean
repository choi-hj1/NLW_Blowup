module

public import NLW.Acoustic.Trial
import NLW.Physical.LocalBalance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cartesian phase operator and its divergence form -/

public section

open Filter
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

/-- The Cartesian wave operator with sign convention `∂ₜ² - Δₓ`. -/
@[expose] noncomputable def waveOperator (u : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  deriv (deriv (u · x)) t - Laplacian.laplacian (u t) x

/-- The time derivative product minus the spatial gradient pairing. -/
@[expose] noncomputable def lorentzPair (u v : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  deriv (u · x) t * deriv (v · x) t - ⟪gradient (u t) x, gradient (v t) x⟫_ℝ

/-- The Lorentz self-pairing is the established phase square. -/
theorem lorentz_pair_self (u : ℝ → Space → ℝ) (t : ℝ) (x : Space) :
    lorentzPair u u t x = phaseLorentzSquare u t x := by
  simp only [lorentzPair, phaseLorentzSquare, real_inner_self_eq_norm_sq, pow_two]

/-- The phase operator of Section 2.1, written with `M = [a,a]` and `2 log m = log M`. -/
@[expose] noncomputable def phaseOperator (α δ : ℝ) (a : ℝ → Space → ℝ)
    (t : ℝ) (x : Space) : ℝ :=
  (waveOperator a t x +
    α * lorentzPair (fun s y => Real.log (phaseLorentzSquare a s y)) a t x) /
      phaseLorentzSquare a t x + (1 + 2 * α) * δ

/-- The time divergence minus the spatial divergence of a weighted phase flux. -/
@[expose] noncomputable def weightedWaveDivergence (w u : ℝ → Space → ℝ)
    (t : ℝ) (x : Space) : ℝ :=
  deriv (fun s => w s x * deriv (u · x) s) t -
    ∑ i : Fin 3, fderiv ℝ
      (fun y => w t y * fderiv ℝ (u t) y (EuclideanSpace.basisFun (Fin 3) ℝ i))
      x (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- The left side of the current equation (2.4) in Cartesian coordinates. -/
@[expose] noncomputable def acousticPhaseDivergence (α : ℝ) (u : ℝ → Space → ℝ)
    (t : ℝ) (x : Space) : ℝ :=
  weightedWaveDivergence (fun s y => phaseLorentzSquare u s y ^ α) u t x

private theorem time_slice_contDiffAt {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    {n : WithTop ℕ∞} (hu : ContDiffAt ℝ n (Function.uncurry u) (t, x)) :
    ContDiffAt ℝ n (u · x) t :=
  hu.comp t (contDiffAt_id.prodMk contDiffAt_const)

private theorem space_slice_contDiffAt {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    {n : WithTop ℕ∞} (hu : ContDiffAt ℝ n (Function.uncurry u) (t, x)) :
    ContDiffAt ℝ n (u t) x :=
  hu.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- For a locally `C²` phase, the Lorentz square is locally `C¹`. -/
theorem contDiffAt_phase_lorentz_square {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
    ContDiffAt ℝ 1 (Function.uncurry (phaseLorentzSquare u)) (t, x) := by
  let D : (ℝ × Space) → ((ℝ × Space) →L[ℝ] ℝ) := fderiv ℝ (Function.uncurry u)
  let dt : ((ℝ × Space) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  let dx : ((ℝ × Space) →L[ℝ] ℝ) →L[ℝ] (Space →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Space (ℝ × Space) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Space)
  let grad : (Space →L[ℝ] ℝ) →L[ℝ] Space :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ContDiffAt ℝ 1 D (t, x) := hu.fderiv_right le_rfl
  have ht : ContDiffAt ℝ 1 (fun z => dt (D z)) (t, x) := dt.contDiff.contDiffAt.comp _ hD
  have hx : ContDiffAt ℝ 1 (fun z => grad (dx (D z))) (t, x) :=
    grad.contDiff.contDiffAt.comp _ (dx.contDiff.contDiffAt.comp _ hD)
  refine ((ht.pow 2).sub (hx.norm_sq ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with z hz
  obtain ⟨s, y⟩ := z
  have h : HasFDerivAt (Function.uncurry u) (D (s, y)) (s, y) :=
    (hz.differentiableAt (by simp)).hasFDerivAt
  have htimeSlice : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hspaceSlice : HasFDerivAt (fun v : Space => (s, v))
      (ContinuousLinearMap.inr ℝ ℝ Space) y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
  have htime : HasDerivAt (u · y) (D (s, y) (1, 0)) s := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h.comp_hasDerivAt s htimeSlice
  have hspace : HasFDerivAt (u s) ((D (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) y := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h.comp y hspaceSlice
  change deriv (u · y) s ^ 2 - ‖gradient (u s) y‖ ^ 2 = _
  rw [htime.deriv, gradient, hspace.fderiv]
  rfl

/-- The spatial weighted flux product rule at the regularity of the phase
equation. The orthonormal-basis calculation is the one in
`divergence_weighted_wave_flux`, with a single differentiable weight. -/
private theorem spatial_weighted_divergence {w u : Space → ℝ} {x : Space}
    (hw : DifferentiableAt ℝ w x) (hu : ContDiffAt ℝ 2 u x) :
    (∑ i : Fin 3, fderiv ℝ
      (fun y => w y * fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ i))
      x (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
    ⟪gradient w x, gradient u x⟫_ℝ + w x * Laplacian.laplacian u x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hDu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hpoint (i : Fin 3) :
      fderiv ℝ (fun y => w y * fderiv ℝ u y (e i)) x (e i) =
        fderiv ℝ w x (e i) * fderiv ℝ u x (e i) +
          w x * iteratedFDeriv ℝ 2 u x ![e i, e i] := by
    have hi : HasFDerivAt (fun y => fderiv ℝ u y (e i))
        ((ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x hDu.hasFDerivAt
    rw [(hw.hasFDerivAt.fun_mul hi).fderiv, iteratedFDeriv_two_apply]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  calc
    _ = ∑ i : Fin 3, (fderiv ℝ w x (e i) * fderiv ℝ u x (e i) +
          w x * iteratedFDeriv ℝ 2 u x ![e i, e i]) :=
      Finset.sum_congr rfl fun i _ => hpoint i
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_directional_deriv_mul_eq_inner_gradient,
        ← congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u e) x]

/-- The Cartesian flux product rule for a differentiable weight and a locally
`C²` phase. -/
theorem weighted_wave_divergence_eq {w u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (t, x))
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
    weightedWaveDivergence w u t x = w t x * waveOperator u t x + lorentzPair w u t x := by
  have hwt : DifferentiableAt ℝ (w · x) t :=
    hw.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hwx : DifferentiableAt ℝ (w t) x :=
    hw.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hut : DifferentiableAt ℝ (deriv (u · x)) t :=
    ((time_slice_contDiffAt hu).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [weightedWaveDivergence, (hwt.hasDerivAt.fun_mul hut.hasDerivAt).deriv,
    spatial_weighted_divergence hwx (space_slice_contDiffAt hu), waveOperator, lorentzPair]
  ring

private theorem fderiv_exp_mul_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u M : E → ℝ} {z : E} {c α : ℝ}
    (hu : DifferentiableAt ℝ u z) (hM : DifferentiableAt ℝ M z) (hpos : 0 < M z) :
    fderiv ℝ (fun y => Real.exp (c * u y) * M y ^ α) z =
      (Real.exp (c * u z) * M z ^ α) •
        (c • fderiv ℝ u z + α • fderiv ℝ (fun y => Real.log (M y)) z) := by
  have hExp := (hu.hasFDerivAt.const_mul c).exp
  have hPow := hM.hasFDerivAt.rpow_const (p := α) (Or.inl hpos.ne')
  rw [(hExp.fun_mul hPow).fderiv, (hM.hasFDerivAt.log hpos.ne').fderiv,
    Real.rpow_sub_one hpos.ne']
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- If `Φ' = exp (δ ·)` near the phase value, the Cartesian current divergence of `Φ ∘ a` factors
into the positive weight and the phase operator, as in (2.4). -/
theorem acoustic_phase_divergence_eq {α δ : ℝ} {a : ℝ → Space → ℝ} {Φ : ℝ → ℝ}
    {t : ℝ} {x : Space} (ha : ContDiffAt ℝ 2 (Function.uncurry a) (t, x))
    (hM : 0 < phaseLorentzSquare a t x)
    (hΦ : ∀ᶠ r in 𝓝 (a t x), HasDerivAt Φ (Real.exp (δ * r)) r) :
    acousticPhaseDivergence α (fun s y => Φ (a s y)) t x =
      Real.exp ((1 + 2 * α) * δ * a t x) *
        phaseLorentzSquare a t x ^ (1 + α) * phaseOperator α δ a t x := by
  let M := phaseLorentzSquare a
  let u := fun s y => Φ (a s y)
  let c := (1 + 2 * α) * δ
  let w := fun s y => Real.exp (c * a s y) * M s y ^ α
  have hMd := contDiffAt_phase_lorentz_square ha
  have had := ha.differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (Function.uncurry w) (t, x) :=
    ((had.hasFDerivAt.const_mul c).exp.mul
      ((hMd.differentiableAt one_ne_zero).hasFDerivAt.rpow_const
        (p := α) (Or.inl hM.ne'))).differentiableAt
  have hΦnear := had.continuousAt.tendsto.eventually hΦ
  have hposNear : ∀ᶠ z : ℝ × Space in 𝓝 (t, x), 0 < M z.1 z.2 :=
    hMd.continuousAt (Ioi_mem_nhds hM)
  have hflux : ∀ᶠ z : ℝ × Space in 𝓝 (t, x),
      phaseLorentzSquare u z.1 z.2 ^ α * deriv (u · z.2) z.1 =
        w z.1 z.2 * deriv (a · z.2) z.1 ∧
      ∀ v : Space, phaseLorentzSquare u z.1 z.2 ^ α * fderiv ℝ (u z.1) z.2 v =
        w z.1 z.2 * fderiv ℝ (a z.1) z.2 v := by
    filter_upwards [ha.eventually (by simp), hΦnear, hposNear] with z hz hφ hpos
    have hzt := ((time_slice_contDiffAt hz).differentiableAt (by simp)).hasDerivAt
    have hzx := ((space_slice_contDiffAt hz).differentiableAt (by simp)).hasFDerivAt
    have ht : deriv (u · z.2) z.1 = Real.exp (δ * a z.1 z.2) * deriv (a · z.2) z.1 :=
      (hφ.comp z.1 hzt).deriv
    have hx : fderiv ℝ (u z.1) z.2 = Real.exp (δ * a z.1 z.2) • fderiv ℝ (a z.1) z.2 :=
      (hφ.comp_hasFDerivAt z.2 hzx).fderiv
    have hgrad : gradient (u z.1) z.2 = Real.exp (δ * a z.1 z.2) • gradient (a z.1) z.2 := by
      simp only [gradient, hx, map_smul]
    have hSquare : phaseLorentzSquare u z.1 z.2 = Real.exp (2 * (δ * a z.1 z.2)) * M z.1 z.2 := by
      simp only [M, phaseLorentzSquare, ht, hgrad, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), two_mul, Real.exp_add]
      ring
    have hweight :
        phaseLorentzSquare u z.1 z.2 ^ α * Real.exp (δ * a z.1 z.2) = w z.1 z.2 := by
      rw [hSquare, Real.mul_rpow (Real.exp_pos _).le hpos.le, ← Real.exp_mul]
      dsimp only [w, c]
      rw [mul_right_comm, ← Real.exp_add]
      congr 2
      ring
    refine ⟨?_, fun v => ?_⟩
    · rw [ht, ← mul_assoc, hweight]
    · rw [hx, smul_apply, smul_eq_mul, ← mul_assoc, hweight]
  have htimeMap : Tendsto (fun s : ℝ => (s, x)) (𝓝 t) (𝓝 (t, x)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hspaceMap : Tendsto (fun y : Space => (t, y)) (𝓝 x) (𝓝 (t, x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have htime : (fun s => phaseLorentzSquare u s x ^ α * deriv (u · x) s) =ᶠ[𝓝 t]
        (fun s => w s x * deriv (a · x) s) :=
    (htimeMap.eventually hflux).mono fun _ hz => hz.1
  have hspace (v : Space) :
      (fun y => phaseLorentzSquare u t y ^ α * fderiv ℝ (u t) y v) =ᶠ[𝓝 x]
        (fun y => w t y * fderiv ℝ (a t) y v) :=
    (hspaceMap.eventually hflux).mono fun _ hz => hz.2 v
  have hcurrent : acousticPhaseDivergence α u t x = weightedWaveDivergence w a t x := by
    rw [acousticPhaseDivergence, weightedWaveDivergence, weightedWaveDivergence, htime.deriv_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    let v := EuclideanSpace.basisFun (Fin 3) ℝ i
    exact congrArg (fun L : Space →L[ℝ] ℝ => L v) (hspace v).fderiv_eq
  have hmt := (time_slice_contDiffAt hMd).differentiableAt one_ne_zero
  have hmx := (space_slice_contDiffAt hMd).differentiableAt one_ne_zero
  have hwt := fderiv_exp_mul_rpow ((time_slice_contDiffAt ha).differentiableAt (by simp))
    hmt (c := c) (α := α) hM
  have hwx := fderiv_exp_mul_rpow ((space_slice_contDiffAt ha).differentiableAt (by simp))
    hmx (c := c) (α := α) hM
  have hpair : lorentzPair w a t x = w t x *
      (c * M t x + α * lorentzPair (fun s y => Real.log (M s y)) a t x) := by
    calc
      _ = w t x * (c * lorentzPair a a t x +
          α * lorentzPair (fun s y => Real.log (M s y)) a t x) := by
        unfold lorentzPair
        have hwt' : fderiv ℝ (w · x) t = _ := hwt
        have hwx' : fderiv ℝ (w t) x = _ := hwx
        simp only [deriv, gradient, hwt', hwx', smul_apply, add_apply, map_smul, map_add,
          real_inner_smul_left, inner_add_left, smul_eq_mul]
        dsimp only [w, M]
        ring
      _ = _ := by rw [lorentz_pair_self]
  change acousticPhaseDivergence α u t x =
    Real.exp (c * a t x) * M t x ^ (1 + α) * phaseOperator α δ a t x
  rw [hcurrent, weighted_wave_divergence_eq hw ha, hpair, Real.rpow_add hM, Real.rpow_one]
  change w t x * waveOperator a t x + w t x *
      (c * M t x + α * lorentzPair (fun s y => Real.log (M s y)) a t x) =
    Real.exp (c * a t x) * (M t x * M t x ^ α) *
      ((waveOperator a t x + α * lorentzPair (fun s y => Real.log (M s y)) a t x) / M t x + c)
  dsimp only [w]
  have hMne : M t x ≠ 0 := hM.ne'
  field_simp [hMne]
  ring

/-- At a timelike point, the vanishing of the current divergence in (2.4) is equivalent to the phase
equation (2.3). -/
theorem acoustic_phase_divergence_eq_zero_iff {α δ : ℝ} {a : ℝ → Space → ℝ} {Φ : ℝ → ℝ}
    {t : ℝ} {x : Space} (ha : ContDiffAt ℝ 2 (Function.uncurry a) (t, x))
    (hM : 0 < phaseLorentzSquare a t x)
    (hΦ : ∀ᶠ r in 𝓝 (a t x), HasDerivAt Φ (Real.exp (δ * r)) r) :
    acousticPhaseDivergence α (fun s y => Φ (a s y)) t x = 0 ↔
      phaseOperator α δ a t x = 0 := by
  rw [acoustic_phase_divergence_eq ha hM hΦ, mul_eq_zero]
  exact or_iff_right (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hM _)).ne'

end NLW

end
