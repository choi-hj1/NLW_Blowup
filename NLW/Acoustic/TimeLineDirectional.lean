module

public import NLW.Acoustic.ShiftedPeriodicEnergySpace
public import NLW.Acoustic.TorusPerturbationInsertion

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The local directional pairing for perturbed acoustic coefficients

The local time multiplier in the estimate (5.13) of order zero uses only the phase velocity and
spatial derivatives. We establish its second-order error bound on the smooth periodic Dirichlet
core, before regularization.
-/

public section

open Function MeasureTheory Set Filter
open scoped ContDiff Topology

namespace NLW

local notation "Chart" => (ℝ × ℝ) × Space
local notation "Domain" => OuterTorus × Space
local notation "cover" => periodicEnergyCover

/-- Differentiation in one constant direction on the periodic cover. -/
noncomputable def periodicDirectionalDeriv (v : Chart) (f : Domain → ℝ) (z : Domain) : ℝ :=
  deriv (fun t : ℝ ↦ f (z + cover (t • v))) 0

local notation "D" => periodicDirectionalDeriv

private theorem cover_add (x y : Chart) : cover (x + y) = cover x + cover y := by
  simp [periodicEnergyCover]

private theorem cover_surj : Surjective cover := by
  rintro ⟨⟨a, b⟩, x⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨((s, t), x), rfl⟩

private theorem deriv_cover {f : Domain → ℝ} (hf : Differentiable ℝ (f ∘ cover))
    (v x : Chart) : D v f (cover x) = fderiv ℝ (f ∘ cover) x v := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hx : HasFDerivAt (f ∘ cover) (fderiv ℝ (f ∘ cover) x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hf x).hasFDerivAt
  simpa only [periodicDirectionalDeriv, Function.comp_def, cover_add] using
    (hx.comp_hasDerivAt 0 hl).deriv

private theorem smooth_deriv {f : Domain → ℝ} (hf : ContDiff ℝ ∞ (f ∘ cover)) (v : Chart) :
    ContDiff ℝ ∞ (D v f ∘ cover) := by
  have he : D v f ∘ cover = fun x ↦ fderiv ℝ (f ∘ cover) x v :=
    funext (deriv_cover (hf.differentiable (by simp)) v)
  rw [he]
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

private theorem continuous_of_smooth_cover {n : WithTop ℕ∞} {f : Domain → ℝ}
    (hf : ContDiff ℝ n (f ∘ cover)) :
    Continuous f := by
  have h : IsOpenQuotientMap cover := by
    have h₁ : IsOpenQuotientMap (fun x : ℝ ↦ (x : UnitAddCircle)) :=
      QuotientAddGroup.isOpenQuotientMap_mk
    exact (h₁.prodMap h₁).prodMap IsOpenQuotientMap.id
  exact h.continuous_comp_iff.mp hf.continuous

private theorem continuous_deriv {f : Domain → ℝ} (hf : ContDiff ℝ 1 (f ∘ cover)) (v : Chart) :
    Continuous (D v f) := by
  have h : IsOpenQuotientMap cover := by
    have h₁ : IsOpenQuotientMap (fun x : ℝ ↦ (x : UnitAddCircle)) :=
      QuotientAddGroup.isOpenQuotientMap_mk
    exact (h₁.prodMap h₁).prodMap IsOpenQuotientMap.id
  apply h.continuous_comp_iff.mp
  have he : D v f ∘ cover = fun x ↦ fderiv ℝ (f ∘ cover) x v :=
    funext (deriv_cover (hf.differentiable (by simp)) v)
  rw [he]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem deriv_mul {f g : Domain → ℝ} (hf : ContDiff ℝ 1 (f ∘ cover))
    (hg : ContDiff ℝ 1 (g ∘ cover)) (v : Chart) (z : Domain) :
    D v (fun z ↦ f z * g z) z = D v f z * g z + f z * D v g z := by
  obtain ⟨x, rfl⟩ := cover_surj z
  have hf' := hf.differentiable (by simp)
  have hg' := hg.differentiable (by simp)
  rw [deriv_cover (f := fun z ↦ f z * g z) (hf'.mul hg') v, deriv_cover hf', deriv_cover hg']
  change fderiv ℝ ((f ∘ cover) * (g ∘ cover)) x v = _
  rw [fderiv_mul (hf' x) (hg' x)]
  change f (cover x) * fderiv ℝ (g ∘ cover) x v + g (cover x) * fderiv ℝ (f ∘ cover) x v = _
  ring

private theorem deriv_comm {f : Domain → ℝ} (hf : ContDiff ℝ ∞ (f ∘ cover)) (v w : Chart)
    (z : Domain) : D v (D w f) z = D w (D v f) z := by
  obtain ⟨x, rfl⟩ := cover_surj z
  have he (a b : Chart) : D a (D b f) (cover x) = fderiv ℝ (fderiv ℝ (f ∘ cover)) x a b := by
    rw [deriv_cover ((smooth_deriv hf b).differentiable (by simp))]
    have hh : D b f ∘ cover = fun y ↦ fderiv ℝ (f ∘ cover) y b :=
      funext (deriv_cover (hf.differentiable (by simp)) b)
    rw [hh]
    have hd := ((contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : Chart →L[ℝ] ℝ ↦ L a)
      (((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt).comp x hd).fderiv
  rw [he, he]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private theorem deriv_spatial_support {f : Domain → ℝ} {r : ℝ}
    (h : ∀ z, r < ‖z.2‖ → f z = 0) (v : Chart) {z : Domain} (hz : r < ‖z.2‖) :
    D v f z = 0 := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, r < ‖z.2 + t • v.2‖ := by
    have hc : Continuous (fun t : ℝ ↦ ‖z.2 + t • v.2‖) := by fun_prop
    apply (isOpen_lt continuous_const hc).mem_nhds
    simpa only [mem_ofPred_eq, zero_smul, add_zero] using hz
  have he : (fun t : ℝ ↦ f (z + cover (t • v))) =ᶠ[𝓝 0] fun _ ↦ 0 :=
    hnear.mono fun t ht ↦ h _ ht
  exact he.deriv_eq.trans (deriv_const _ _)

private theorem integrable_periodic {f : Domain → ℝ} (hf : Continuous f) (R : ℝ) :
    Integrable f (periodicEnergyMeasure R) := by
  change Integrable f (outerTorusMeasure.prod (volume.restrict (Metric.closedBall _ R)))
  have he : outerTorusMeasure.prod (volume.restrict (Metric.closedBall (0 : Space) R)) =
      (outerTorusMeasure.prod volume).restrict (univ ×ˢ Metric.closedBall (0 : Space) R) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [he]
  exact hf.continuousOn.integrableOn_compact (isCompact_univ.prod (isCompact_closedBall _ _))

private theorem integral_deriv_phase_eq_zero {f : Domain → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ cover)) (v : ℝ × ℝ) (R : ℝ) :
    (∫ z, D (v, 0) f z ∂periodicEnergyMeasure R) = 0 := by
  have hc := continuous_of_smooth_cover hf
  have hd := continuous_deriv hf (v, 0)
  rw [periodicEnergyMeasure, integral_prod_symm _ (integrable_periodic hd R)]
  have hz (x : Space) : (∫ θ, D (v, 0) f (θ, x) ∂outerTorusMeasure) = 0 := by
    apply integral_outer_torus_derivative_eq_zero v (hc.comp (continuous_id.prodMk continuous_const))
      (hd.comp (continuous_id.prodMk continuous_const))
    intro θ
    change HasDerivAt (fun t ↦ f (θ + outerPhaseShift v t, x)) (D (v, 0) f (θ, x)) 0
    obtain ⟨p, hp⟩ := cover_surj (θ, x)
    have hline : HasDerivAt (fun t : ℝ ↦ p + t • ((v, 0) : Chart)) ((v, 0) : Chart) 0 := by
      simpa only [one_smul, id_eq] using
        (((hasDerivAt_id (0 : ℝ)).smul_const ((v, 0) : Chart)).const_add p)
    have hx : HasFDerivAt (f ∘ cover) (fderiv ℝ (f ∘ cover) p) (p + (0 : ℝ) • ((v, 0) : Chart)) := by
      simpa only [zero_smul, add_zero] using (hf.differentiable (by simp) p).hasFDerivAt
    have hshift (t : ℝ) : cover (t • ((v, 0) : Chart)) = (outerPhaseShift v t, 0) := by
      simp [periodicEnergyCover, outerPhaseShift, smul_eq_mul, mul_comm]
    have he (t : ℝ) : cover (p + t • ((v, 0) : Chart)) = (θ + outerPhaseShift v t, x) := by
      rw [cover_add, hp, hshift, Prod.mk_add_mk, add_zero]
    have hval : D (v, 0) f (θ, x) = fderiv ℝ (f ∘ cover) p (v, 0) :=
      hp ▸ deriv_cover (hf.differentiable (by simp)) (v, 0) p
    rw [hval]
    simpa only [Function.comp_def, he] using hx.comp_hasDerivAt 0 hline
  simp only [hz, integral_zero]

private theorem integral_deriv_space_eq_zero {f : Domain → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ cover)) (v : Space) {R r : ℝ} (hr : r ≤ R)
    (hs : ∀ z, r < ‖z.2‖ → f z = 0) :
    (∫ z, D (0, v) f z ∂periodicEnergyMeasure R) = 0 := by
  have hd := continuous_deriv hf (0, v)
  rw [periodicEnergyMeasure, integral_prod _ (integrable_periodic hd R)]
  have hz (θ : OuterTorus) :
      (∫ x, D (0, v) f (θ, x) ∂volume.restrict (Metric.closedBall 0 R)) = 0 := by
    let g : Space → ℝ := fun x ↦ f (θ, x)
    obtain ⟨p, hp⟩ := cover_surj (θ, (0 : Space))
    have hθ : (cover (p.1, (0 : Space))).1 = θ := congrArg Prod.fst hp
    have he (x : Space) : cover (p.1, x) = (θ, x) := Prod.ext hθ rfl
    have hg : ContDiff ℝ 1 g := by
      have hc := hf.comp ((contDiff_const (c := p.1)).prodMk (contDiff_id (E := Space)))
      simpa only [g, Function.comp_def, id_eq, he] using hc
    have he' (x : Space) : fderiv ℝ g x v = D (0, v) f (θ, x) := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
      have hx : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using (hg.differentiable (by simp) x).hasFDerivAt
      have hzero : ((0, 0) : OuterTorus) = 0 := rfl
      simpa [g, periodicDirectionalDeriv, periodicEnergyCover, Function.comp_def, hzero] using
        (hx.comp_hasDerivAt 0 hline).deriv.symm
    have hgcs : HasCompactSupport g := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) R)
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_gt fun h ↦ hx (hs (θ, x) (hr.trans_lt h))
    have hds : support (fun x ↦ D (0, v) f (θ, x)) ⊆ Metric.closedBall 0 R := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_gt fun h ↦ hx (deriv_spatial_support hs _ (hr.trans_lt h))
    rw [← integral_indicator measurableSet_closedBall, Set.indicator_eq_self.mpr hds]
    have hgi := hg.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure Space)) hgcs
    have hdi := ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (μ := (volume : Measure Space)) (hgcs.fderiv_apply ℝ v)
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v)
      (f := fun _ : Space ↦ (1 : ℝ)) (g := g)
      (by simp) (by simpa only [one_mul] using hdi) (by simpa only [one_mul] using hgi)
      (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hg.differentiable (by simp) x)
    have hd1 (x : Space) : fderiv ℝ (fun _ : Space ↦ (1 : ℝ)) x v = 0 :=
      congrArg (fun L : Space →L[ℝ] ℝ ↦ L v) (hasFDerivAt_const (1 : ℝ) x).fderiv
    simpa only [one_mul, hd1, zero_mul, integral_zero, neg_zero, he'] using h
  simp only [hz, integral_zero]

private theorem integral_deriv_eq_zero {f : Domain → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ cover)) (v : Chart) {R r : ℝ} (hr : r ≤ R)
    (hs : ∀ z, r < ‖z.2‖ → f z = 0) :
    (∫ z, D v f z ∂periodicEnergyMeasure R) = 0 := by
  have he (z : Domain) : D v f z = D (v.1, 0) f z + D (0, v.2) f z := by
    obtain ⟨p, rfl⟩ := cover_surj z
    simp only [deriv_cover (hf.differentiable (by simp))]
    rw [← map_add]
    congr 1
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  simp_rw [he]
  rw [integral_add (integrable_periodic (continuous_deriv hf (v.1, 0)) R)
      (integrable_periodic (continuous_deriv hf (0, v.2)) R),
    integral_deriv_phase_eq_zero hf, integral_deriv_space_eq_zero hf _ hr hs, add_zero]

private theorem integral_mul_deriv_eq_neg {f g : Domain → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ cover)) (hg : ContDiff ℝ 1 (g ∘ cover))
    (v : Chart) {R r : ℝ} (hr : r ≤ R) (hs : ∀ z, r < ‖z.2‖ → f z * g z = 0) :
    (∫ z, f z * D v g z ∂periodicEnergyMeasure R) =
      -(∫ z, D v f z * g z ∂periodicEnergyMeasure R) := by
  have h := integral_deriv_eq_zero (f := fun z ↦ f z * g z) (hf.mul hg) v hr hs
  simp_rw [deriv_mul hf hg v] at h
  have hadd := integral_add
    (integrable_periodic ((continuous_deriv hf v).mul (continuous_of_smooth_cover hg)) R)
    (integrable_periodic ((continuous_of_smooth_cover hf).mul (continuous_deriv hg v)) R)
  simp only [Pi.mul_apply] at hadd
  rw [hadd] at h
  linarith

section LocalPairing

variable {ι : Type*} [Fintype ι] {R : ℝ}
local notation "μ" => periodicEnergyMeasure R

/-- (5.13), local contribution to the order-zero energy pairing. The time-multiplier pairing of a
symmetric second-order perturbation in nondivergence form reduces exactly to first derivatives of
the field and directional derivatives of its coefficients. No transverse phase derivative is used
when `d` and `v` use only spatial directions and the phase velocity. -/
theorem periodic_directional_principal_pairing_eq (d : ι → Chart) (v : Chart)
    (u : periodicDirichletCore R) (e : ι → ι → Domain → ℝ)
    (he : ∀ i j, ContDiff ℝ 1 (e i j ∘ cover)) (hsym : ∀ i j, e i j = e j i) :
    (∑ i, ∑ j, ∫ z, (e i j z * D (d i) (D (d j) u.val) z) * D v u.val z ∂μ) =
      (1 / 2 : ℝ) * (∑ i, ∑ j, ∫ z, D v (e i j) z * D (d i) u.val z * D (d j) u.val z ∂μ) -
      ∑ i, ∑ j, ∫ z, D (d i) (e i j) z * D (d j) u.val z * D v u.val z ∂μ := by
  classical
  obtain ⟨hu, r, hr, hzero⟩ := u.property
  have hd (w : Chart) : ContDiff ℝ 1 (D w u.val ∘ cover) :=
    (smooth_deriv hu w).of_le (by simp)
  have hc₁ (w : Chart) := continuous_deriv (hd w)
  have hs (w : Chart) (z : Domain) (hz : r < ‖z.2‖) : D w u.val z = 0 :=
    deriv_spatial_support (fun z hz ↦ hzero z hz.le) w hz
  let A (i j : ι) := ∫ z, (e i j z * D (d i) (D (d j) u.val) z) * D v u.val z ∂μ
  let B (i j : ι) := ∫ z, D (d i) (e i j) z * D (d j) u.val z * D v u.val z ∂μ
  let C (i j : ι) := ∫ z, e i j z * D (d j) u.val z * D v (D (d i) u.val) z ∂μ
  let E (i j : ι) := ∫ z, D v (e i j) z * D (d i) u.val z * D (d j) u.val z ∂μ
  have ha (i j : ι) : A i j = -(B i j + C i j) := by
    have h := integral_mul_deriv_eq_neg (f := fun z ↦ e i j z * D v u.val z)
      ((he i j).mul (hd v)) (hd (d j)) (d i) hr.le
      (fun z hz ↦ by rw [hs v z hz, mul_zero, zero_mul])
    have hpoint (z : Domain) : D (d i) (fun z ↦ e i j z * D v u.val z) z * D (d j) u.val z =
        D (d i) (e i j) z * D (d j) u.val z * D v u.val z +
        e i j z * D (d j) u.val z * D v (D (d i) u.val) z := by
      rw [deriv_mul (he i j) (hd v), deriv_comm hu (d i) v]
      ring
    simp_rw [hpoint] at h
    have hadd := integral_add
      (integrable_periodic (((continuous_deriv (he i j) (d i)).mul
        (continuous_of_smooth_cover (hd (d j)))).mul (continuous_of_smooth_cover (hd v))) R)
      (integrable_periodic (((continuous_of_smooth_cover (he i j)).mul
        (continuous_of_smooth_cover (hd (d j)))).mul (hc₁ (d i) v)) R)
    simp only [Pi.mul_apply] at hadd
    rw [hadd] at h
    exact (integral_congr_ae (.of_forall fun z ↦ mul_right_comm _ _ _)).trans h
  have hc (i j : ι) : C i j + C j i = -E i j := by
    have h := integral_mul_deriv_eq_neg (f := e i j)
      (g := fun z ↦ D (d i) u.val z * D (d j) u.val z) (he i j)
      ((hd (d i)).mul (hd (d j))) v hr.le
      (fun z hz ↦ by rw [hs (d i) z hz, zero_mul, mul_zero])
    have hpoint (z : Domain) : e i j z * D v (fun z ↦ D (d i) u.val z * D (d j) u.val z) z =
        e i j z * D (d j) u.val z * D v (D (d i) u.val) z +
        e j i z * D (d i) u.val z * D v (D (d j) u.val) z := by
      rw [deriv_mul (hd (d i)) (hd (d j)), ← hsym i j]
      ring
    simp_rw [hpoint] at h
    have hadd := integral_add
      (integrable_periodic (((continuous_of_smooth_cover (he i j)).mul
        (continuous_of_smooth_cover (hd (d j)))).mul (hc₁ (d i) v)) R)
      (integrable_periodic (((continuous_of_smooth_cover (he j i)).mul
        (continuous_of_smooth_cover (hd (d i)))).mul (hc₁ (d j) v)) R)
    simp only [Pi.mul_apply] at hadd
    rw [hadd] at h
    refine h.trans (congrArg Neg.neg (integral_congr_ae (.of_forall fun z ↦ ?_)))
    exact (mul_assoc _ _ _).symm
  change (∑ i, ∑ j, A i j) = 1 / 2 * (∑ i, ∑ j, E i j) - ∑ i, ∑ j, B i j
  have hcs : (∑ i, ∑ j, C i j) + (∑ i, ∑ j, C j i) = -(∑ i, ∑ j, E i j) := by
    simp_rw [← Finset.sum_add_distrib, hc, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ C j i)] at hcs
  simp_rw [ha, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  linarith

private theorem abs_integral_directional_term_le {a f g : Domain → ℝ}
    (ha : Continuous a) (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (hε : 0 ≤ ε) (hb : ∀ z, |a z| ≤ ε) :
    |∫ z, a z * f z * g z ∂μ| ≤ (ε / 2) * ∫ z, f z ^ 2 + g z ^ 2 ∂μ := by
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  apply integral_mono (integrable_periodic ((ha.mul hf).mul hg).abs R)
    (integrable_periodic (((hf.pow 2).add (hg.pow 2)).const_mul _) R)
  intro z
  change |a z * f z * g z| ≤ _
  simp only [abs_mul]
  calc |a z| * |f z| * |g z| ≤ ε * (|f z| * |g z|) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb z) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ ε / 2 * (f z ^ 2 + g z ^ 2) := by
      have he : |f z| * |g z| ≤ (f z ^ 2 + g z ^ 2) / 2 := by
        nlinarith only [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z)]
      linarith only [mul_le_mul_of_nonneg_left he hε]

/-- (5.13), width-independent local smallness estimate for unregularized principal perturbations
paired with a constant directional multiplier. The norms on the right use only first derivatives of
the field. In particular the coefficient bounds can be those in the longitudinal and spatial
directions, with no control in the transverse angle. -/
theorem abs_periodic_directional_principal_pairing_le (d : ι → Chart) (v : Chart)
    (u : periodicDirichletCore R) (e : ι → ι → Domain → ℝ)
    (he : ∀ i j, ContDiff ℝ 1 (e i j ∘ cover)) (hsym : ∀ i j, e i j = e j i)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hphase : ∀ i j z, |D v (e i j) z| ≤ ε)
    (hdir : ∀ i j z, |D (d i) (e i j) z| ≤ ε) :
    |∑ i, ∑ j, ∫ z, (e i j z * D (d i) (D (d j) u.val) z) * D v u.val z ∂μ| ≤
      (3 * ε / 4) * ∑ i, ∑ j, ∫ z,
        (D (d i) u.val z ^ 2 + D (d j) u.val z ^ 2) + D v u.val z ^ 2 ∂μ := by
  classical
  let S (i j : ι) : ℝ := ∫ z,
    (D (d i) u.val z ^ 2 + D (d j) u.val z ^ 2) + D v u.val z ^ 2 ∂μ
  have hcont (w : Chart) := continuous_of_smooth_cover (smooth_deriv u.property.1 w)
  have hterm (a : Domain → ℝ) (ha : Continuous a) (hb : ∀ z, |a z| ≤ ε)
      (i j : ι) (w w' : Chart)
      (h : ∀ z, D w u.val z ^ 2 + D w' u.val z ^ 2 ≤
        (D (d i) u.val z ^ 2 + D (d j) u.val z ^ 2) + D v u.val z ^ 2) :
      |∫ z, a z * D w u.val z * D w' u.val z ∂μ| ≤ (ε / 2) * S i j :=
    (abs_integral_directional_term_le ha (hcont w) (hcont w') hε hb).trans
      (mul_le_mul_of_nonneg_left (integral_mono
        (integrable_periodic (((hcont w).pow 2).add ((hcont w').pow 2)) R)
        (integrable_periodic ((((hcont (d i)).pow 2).add ((hcont (d j)).pow 2)).add
          ((hcont v).pow 2)) R) h) (by positivity))
  have hsum (a : ι → ι → ℝ) (ha : ∀ i j, |a i j| ≤ (ε / 2) * S i j) :
      |∑ i, ∑ j, a i j| ≤ (ε / 2) * ∑ i, ∑ j, S i j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ha i j)
  have h₁ := hsum (fun i j ↦ ∫ z, D v (e i j) z * D (d i) u.val z * D (d j) u.val z ∂μ)
    (fun i j ↦ hterm _ (continuous_deriv (he i j) v) (hphase i j)
      i j (d i) (d j) (fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)))
  have h₂ := hsum (fun i j ↦ ∫ z, D (d i) (e i j) z * D (d j) u.val z * D v u.val z ∂μ)
    (fun i j ↦ hterm _ (continuous_deriv (he i j) (d i)) (hdir i j)
      i j (d j) v (fun _ ↦ add_le_add (le_add_of_nonneg_left (sq_nonneg _)) le_rfl))
  rw [periodic_directional_principal_pairing_eq d v u e he hsym]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂).trans_eq (by ring)

private theorem integral_periodicDirectionalDeriv_sq (d : ι → Chart)
    (u : periodicDirichletCore R) (i : ι) :
    (∫ z, D (d i) u.val z ^ 2 ∂μ) = ‖periodicDirichletJet d R u (some i)‖ ^ 2 := by
  let U := periodicDirichletJet d R u (some i)
  have hU : (U : Domain → ℝ) =ᵐ[μ] D (d i) u.val :=
    MemLp.coeFn_toLp (memLp_periodicEnergyJet d u (some i))
  change _ = ‖U‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hU] with z hz
  rw [hz, Real.inner_apply, pow_two]

/-- The local perturbation estimate for (5.13) in the periodic Dirichlet energy norm. The multiplier
direction is one of the directions of the jet. -/
theorem abs_periodic_directional_principal_pairing_le_norm_sq (d : ι → Chart) (k : ι)
    (u : periodicDirichletCore R) (e : ι → ι → Domain → ℝ)
    (he : ∀ i j, ContDiff ℝ 1 (e i j ∘ cover)) (hsym : ∀ i j, e i j = e j i)
    {ε : ℝ} (hε : 0 ≤ ε) (hdir : ∀ i j l z, |D (d l) (e i j) z| ≤ ε) :
    |∑ i, ∑ j, ∫ z, (e i j z * D (d i) (D (d j) u.val) z) * D (d k) u.val z ∂μ| ≤
      (9 * ε / 4 * (Fintype.card ι : ℝ) ^ 2) * ‖periodicDirichletJet d R u‖ ^ 2 := by
  have hslot (i : ι) : (∫ z, D (d i) u.val z ^ 2 ∂μ) ≤ ‖periodicDirichletJet d R u‖ ^ 2 := by
    rw [integral_periodicDirectionalDeriv_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2
  have hint (i : ι) : Integrable (fun z ↦ D (d i) u.val z ^ 2) μ := integrable_periodic
    ((continuous_of_smooth_cover (smooth_deriv u.property.1 (d i))).pow 2) R
  have hsum (i j : ι) : (∫ z, (D (d i) u.val z ^ 2 + D (d j) u.val z ^ 2) +
      D (d k) u.val z ^ 2 ∂μ) ≤ 3 * ‖periodicDirichletJet d R u‖ ^ 2 := by
    have h := integral_add ((hint i).add (hint j)) (hint k)
    simp only [Pi.add_apply] at h
    rw [h, integral_add (hint i) (hint j)]
    linarith only [hslot i, hslot j, hslot k]
  refine (abs_periodic_directional_principal_pairing_le d (d k) u e he hsym hε
    (fun i j ↦ hdir i j k) (fun i j ↦ hdir i j i)).trans ?_
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ ↦
    Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun j _ ↦ hsum i j))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3 * ε / 4)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The local pairing also allows a variable multiplier coefficient. The
product of the multiplier coefficient and the principal error is still a
symmetric array, and the product rule uses only directions in the jet. -/
theorem abs_periodic_weighted_directional_principal_pairing_le (d : ι → Chart) (k : ι)
    (u : periodicDirichletCore R) (e : ι → ι → Domain → ℝ) (a : Domain → ℝ)
    (ha : ContDiff ℝ 1 (a ∘ cover))
    (he : ∀ i j, ContDiff ℝ 1 (e i j ∘ cover)) (hsym : ∀ i j, e i j = e j i)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (ha₀ : ∀ z, |a z| ≤ M) (ha₁ : ∀ l z, |D (d l) a z| ≤ M)
    (he₀ : ∀ i j z, |e i j z| ≤ ε) (he₁ : ∀ i j l z, |D (d l) (e i j) z| ≤ ε) :
    |∑ i, ∑ j, ∫ z, (e i j z * D (d i) (D (d j) u.val) z) * (a z * D (d k) u.val z) ∂μ| ≤
      (9 * (2 * (M * ε)) / 4 * (Fintype.card ι : ℝ) ^ 2) * ‖periodicDirichletJet d R u‖ ^ 2 := by
  let c (i j : ι) (z : Domain) := a z * e i j z
  have hc (i j : ι) : ContDiff ℝ 1 (c i j ∘ cover) := ha.mul (he i j)
  have hcs (i j : ι) : c i j = c j i := congrArg (fun g z ↦ a z * g z) (hsym i j)
  have hc₁ (i j l : ι) (z : Domain) : |D (d l) (c i j) z| ≤ 2 * (M * ε) := by
    rw [show c i j = (fun z ↦ a z * e i j z) from rfl, deriv_mul ha (he i j), two_mul]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul (ha₁ l z) (he₀ i j z) (abs_nonneg _) hM)
      (by rw [abs_mul]; exact mul_le_mul (ha₀ z) (he₁ i j l z) (abs_nonneg _) hM))
  have hh (i j : ι) :
      (∫ z, (e i j z * D (d i) (D (d j) u.val) z) * (a z * D (d k) u.val z) ∂μ) =
        ∫ z, (c i j z * D (d i) (D (d j) u.val) z) * D (d k) u.val z ∂μ := by
    apply integral_congr_ae
    refine .of_forall (fun z ↦ ?_)
    dsimp only [c]
    ring
  simp_rw [hh]
  exact abs_periodic_directional_principal_pairing_le_norm_sq d k u c hc hcs (by positivity) hc₁

end LocalPairing

private noncomputable def phaseCircleScale (x : UnitAddCircle) : AddCircle (2 * Real.pi) :=
  AddCircle.liftIco 1 0 (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi))) x

private theorem phaseCircleScale_coe (t : ℝ) :
    phaseCircleScale (t : UnitAddCircle) = ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi)) := by
  unfold phaseCircleScale
  apply AddCircle.liftIco_coe_apply_of_periodic
  intro s
  change ((2 * Real.pi * (s + 1) : ℝ) : AddCircle (2 * Real.pi)) = _
  rw [mul_add, mul_one, AddCircle.coe_add_period]

/-- A coefficient insertion expressed on the period-one torus of the periodic
energy space; the physical phase velocity is divided by `2π` there. -/
noncomputable def periodicCoefficientInsertion (v e : ℝ × ℝ) (T r : ℝ)
    (b : ℝ × Space → ℝ) (z : Domain) : ℝ :=
  torusCoefficientInsertion v e T r b (phaseCircleScale z.1.1, phaseCircleScale z.1.2) z.2

private theorem contDiff_periodicCoefficientInsertion {v e : ℝ × ℝ} {T r : ℝ}
    (hT : 0 < T) (hr : 0 < r) (hdet : planarDet v e ≠ 0)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    {b : ℝ × Space → ℝ} (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 1 (periodicCoefficientInsertion v e T r b ∘ cover) := by
  let L (p : ℝ × ℝ) : ℝ × ℝ :=
    (planarDet p e / planarDet v e, planarDet v p / planarDet v e)
  have hL : ContDiff ℝ 1 L := by
    unfold L planarDet
    fun_prop
  have hright (p : ℝ × ℝ) : torusTubeLift v e (L p) = p := by
    rw [torus_tube_lift_apply]
    apply Prod.ext
    · change (L p).1 * v.1 + (L p).2 * e.1 = p.1
      dsimp [L]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      unfold planarDet
      ring
    · change (L p).1 * v.2 + (L p).2 * e.2 = p.2
      dsimp [L]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      unfold planarDet
      ring
  have hφ : ContDiff ℝ 1 (fun x : Chart ↦ (L ((2 * Real.pi) • x.1), x.2)) :=
    (hL.comp (contDiff_fst.const_smul _)).prodMk contDiff_snd
  have he := (contDiff_torus_coefficient_insertion_cover hT hr hi hb).comp hφ
  convert he using 1
  funext x
  simp only [Function.comp_def, periodicCoefficientInsertion, periodicEnergyCover, phaseCircleScale_coe,
    torusTube, hright, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

private theorem abs_deriv_periodicCoefficientInsertion_le
    {v e : ℝ × ℝ} {T r B C : ℝ} {b : ℝ × Space → ℝ}
    (hb : ContDiff ℝ 1 (periodicCoefficientInsertion v e T r b ∘ cover))
    (h : ∀ θ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi), ∀ x : Space,
      ‖iteratedFDeriv ℝ 1 (fun w : ℝ × Space ↦
        torusCoefficientInsertion v e T r b (θ + torusTube v e (w.1, 0)) w.2) (0, x)‖ ≤ C * B)
    (z : Domain) (w : ℝ × Space) (hw : ‖w‖ ≤ 1) :
    |D ((2 * Real.pi)⁻¹ • (w.1 • v), w.2) (periodicCoefficientInsertion v e T r b) z| ≤ C * B := by
  obtain ⟨p, rfl⟩ := cover_surj z
  let a : Chart := ((2 * Real.pi)⁻¹ • (w.1 • v), w.2)
  let θ := (phaseCircleScale ((cover p).1.1), phaseCircleScale ((cover p).1.2))
  let f (y : ℝ × Space) := torusCoefficientInsertion v e T r b
    (θ + torusTube v e (y.1, 0)) y.2
  have hline : (fun t : ℝ ↦ periodicCoefficientInsertion v e T r b (cover p + cover (t • a))) =
      fun t : ℝ ↦ f ((0, p.2) + t • w) := by
    funext t
    rw [← cover_add]
    have hP : 2 * Real.pi ≠ 0 := by positivity
    have hh (j k : ℝ) : 2 * Real.pi * (j + t * ((2 * Real.pi)⁻¹ * (w.1 * k))) =
        2 * Real.pi * j + (t * w.1) * k := by field_simp
    simp only [periodicCoefficientInsertion, periodicEnergyCover, phaseCircleScale_coe, f, θ,
      a, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      zero_add, smul_eq_mul, hh, torusTube, torus_tube_lift_apply, zero_smul,
      add_zero, Prod.mk_add_mk, ← AddCircle.coe_add]
  have hf : DifferentiableAt ℝ f (0, p.2) := by
    let L : (ℝ × Space) →L[ℝ] Chart :=
      (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight ((2 * Real.pi)⁻¹ • v))).prod
        (ContinuousLinearMap.snd ℝ ℝ Space)
    let Φ (y : ℝ × Space) := (p.1, (0 : Space)) + L y
    have hΦ (y : ℝ × Space) : (periodicCoefficientInsertion v e T r b ∘ cover) (Φ y) = f y := by
      have hP : 2 * Real.pi ≠ 0 := by positivity
      have hh (j k : ℝ) : 2 * Real.pi * (j + y.1 * ((2 * Real.pi)⁻¹ * k)) =
          2 * Real.pi * j + y.1 * k := by field_simp
      have hL : L y = (y.1 • ((2 * Real.pi)⁻¹ • v), y.2) := rfl
      simp only [Φ, hL, Function.comp_def, periodicCoefficientInsertion, periodicEnergyCover,
        phaseCircleScale_coe, f, θ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        zero_add, smul_eq_mul, hh, torusTube, torus_tube_lift_apply, zero_smul, add_zero,
        Prod.mk_add_mk, ← AddCircle.coe_add]
    have hcomp := (hb.differentiable (by simp)).comp (L.differentiable.const_add (p.1, (0 : Space)))
    have heq : (periodicCoefficientInsertion v e T r b ∘ cover) ∘ Φ = f := funext hΦ
    change Differentiable ℝ ((periodicCoefficientInsertion v e T r b ∘ cover) ∘ Φ) at hcomp
    rw [heq] at hcomp
    exact hcomp.differentiableAt
  have hwline : HasDerivAt (fun t : ℝ ↦ (0, p.2) + t • w) w 0 := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (0, p.2))
  have hfw : HasFDerivAt f (fderiv ℝ f (0, p.2)) ((0, p.2) + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  change |deriv (fun t : ℝ ↦ periodicCoefficientInsertion v e T r b (cover p + cover (t • a))) 0| ≤ _
  rw [hline]
  change |deriv (f ∘ fun t ↦ (0, p.2) + t • w) 0| ≤ _
  rw [(hfw.comp_hasDerivAt 0 hwline).deriv, ← Real.norm_eq_abs]
  refine ((fderiv ℝ f (0, p.2)).le_opNorm w).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ?_)
  rw [← norm_iteratedFDeriv_one]
  exact h θ p.2

/-- Theorem 3(ii) and (5.13): the unregularized local time-multiplier contribution of the inserted
principal coefficient error is bounded by its bounded `C^48` size times the squared first-order
directional energy. The constant is uniform over injective tube widths and segment lengths at least
one. This estimates the perturbation pairing, not the coercivity of the full acoustic operator. -/
theorem exists_abs_inserted_directional_principal_pairing_le {ι : Type*} [Fintype ι] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {v e : ℝ × ℝ} {T r ε R : ℝ}, 1 ≤ T → 0 < r → 0 ≤ ε →
      planarDet v e ≠ 0 →
      InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r} →
      ∀ (w : ι → ℝ × Space), (∀ i, ‖w i‖ ≤ 1) → ∀ (k : ι)
        (b : ι → ι → ℝ × Space → ℝ),
        (∀ i j, b i j = b j i) → (∀ i j, ContDiff ℝ 48 (b i j)) →
        (∀ i j l, l ≤ 48 → ∀ x, ‖iteratedFDeriv ℝ l (b i j) x‖ ≤ ε) →
        ∀ u : periodicDirichletCore R,
          let d (i : ι) : Chart := ((2 * Real.pi)⁻¹ • ((w i).1 • v), (w i).2)
          |∑ i, ∑ j, ∫ z, (periodicCoefficientInsertion v e T r (b i j) z *
            D (d i) (D (d j) u.val) z) * D (d k) u.val z ∂periodicEnergyMeasure R| ≤
              K * ε * ‖periodicDirichletJet d R u‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_torus_coefficient_insertion_jet_bound (X := Space) 48
  refine ⟨9 * C / 4 * (Fintype.card ι : ℝ) ^ 2, by positivity, ?_⟩
  intro v e T r ε R hT hr hε hdet hi w hw k b hsym hb hsize u d
  let A (i j : ι) := periodicCoefficientInsertion v e T r (b i j)
  have hA (i j : ι) : ContDiff ℝ 1 (A i j ∘ cover) :=
    contDiff_periodicCoefficientInsertion (zero_lt_one.trans_le hT) hr hdet hi
      ((hb i j).of_le (by norm_num))
  have hAs (i j : ι) : A i j = A j i := congrArg (periodicCoefficientInsertion v e T r) (hsym i j)
  have hdir (i j l : ι) (z : Domain) : |D (d l) (A i j) z| ≤ C * ε :=
    abs_deriv_periodicCoefficientInsertion_le (hA i j)
      (fun θ x ↦ hbound hT hr hε hi (S := univ) (hb i j)
        (fun n hn p _ ↦ hsize i j n hn p) 1 (by decide) θ x (mem_univ x)) z (w l) (hw l)
  exact (abs_periodic_directional_principal_pairing_le_norm_sq d k u A hA hAs
    (mul_nonneg hC hε) hdir).trans_eq (by ring)

end NLW
