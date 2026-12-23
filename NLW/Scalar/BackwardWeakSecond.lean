module

public import NLW.Scalar.WeakTimePrimitive
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integrating a weak second time derivative from the past -/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_open_interval_of_isCompact {K : Set ℝ} (hK : IsCompact K) :
    ∃ l r : ℝ, l < r ∧ K ⊆ Ioo l r := by
  obtain ⟨l, hl⟩ := (hK.insert 0).exists_isLeast (insert_nonempty _ _)
  obtain ⟨r, hr⟩ := (hK.insert 0).exists_isGreatest (insert_nonempty _ _)
  refine ⟨l - 1, r + 1, ?_, fun x hx => ?_⟩
  · exact (sub_lt_self l zero_lt_one).trans
      ((hr.2 hl.1).trans_lt (lt_add_one r))
  · exact ⟨(sub_lt_self l zero_lt_one).trans_le (hl.2 (mem_insert_of_mem _ hx)),
      (hr.2 (mem_insert_of_mem _ hx)).trans_lt (lt_add_one r)⟩

/-- A smooth compactly supported scalar test of zero integral has a smooth compactly
supported primitive. -/
theorem exists_compactSupport_contDiff_deriv_of_integral_eq_zero {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hzero : ∫ x, ψ x = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ deriv φ = ψ := by
  obtain ⟨l, r, _, hs⟩ := exists_open_interval_of_isCompact hψc
  let φ (x : ℝ) := ∫ t in l..x, ψ t
  have hd (x : ℝ) : HasDerivAt φ (ψ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hψ.continuous.intervalIntegrable l x)
      hψ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hψ.continuous.continuousAt
  have hder : deriv φ = ψ := funext fun x => (hd x).deriv
  have hφs : support φ ⊆ Icc l r := by
    intro x hx
    by_contra h
    have hs' : support ψ ⊆ Ioo l r := (subset_tsupport _).trans hs
    apply hx
    rcases not_and_or.mp (show ¬ (l ≤ x ∧ x ≤ r) from h) with hxl | hrx
    · rw [show φ x = -(∫ t in x..l, ψ t) from intervalIntegral.integral_symm x l]
      rw [intervalIntegral.integral_zero_ae]
      · exact neg_zero
      · rw [uIoc_of_le (lt_of_not_ge hxl).le]
        exact Eventually.of_forall fun t ht =>
          notMem_support.mp (fun ht' => (not_lt_of_ge ht.2) (hs' ht').1)
    · exact (intervalIntegral.integral_eq_integral_of_support_subset
        (hs'.trans (fun _ ht => ⟨ht.1, ht.2.le.trans (le_of_not_ge hrx)⟩))).trans hzero
  exact ⟨φ, contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, hder.symm ▸ hψ⟩,
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hφs isClosed_Icc), hder⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem intervalIntegrable_of_locallyIntegrable {f : ℝ → E}
    (hf : LocallyIntegrable f) (l r : ℝ) : IntervalIntegrable f volume l r :=
  (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

omit [CompleteSpace E] in
private theorem locallyIntegrable_time_primitive {f : ℝ → E}
    (hf : LocallyIntegrable f) (a : ℝ) :
    LocallyIntegrable (fun x => ∫ t in a..x, f t) :=
  (intervalIntegral.continuous_primitive (intervalIntegrable_of_locallyIntegrable hf) a).locallyIntegrable

private theorem integral_eq_sub_of_ac_of_ae_hasDerivAt {F G : ℝ → E} {l r : ℝ}
    (hF : AbsolutelyContinuousOnInterval F l r) (hG : IntervalIntegrable G volume l r)
    (hd : ∀ᵐ x, x ∈ uIcc l r → HasDerivAt F (G x) x) :
    (∫ x in l..r, G x) = F r - F l := by
  let d := (∫ x in l..r, G x) - (F r - F l)
  obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ d
  have hLF := L.lipschitzWith.comp_absolutelyContinuousOnInterval hF
  have hi : (∫ x in l..r, L (G x)) = L (F r) - L (F l) := by
    change _ = (L ∘ F) r - (L ∘ F) l
    rw [← hLF.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with x hx hxmem
    exact (L.hasFDerivAt.comp_hasDerivAt x (hx (uIoc_subset_uIcc hxmem))).deriv.symm
  have hLd : L d = 0 := by
    dsimp only [d]
    rw [map_sub, map_sub, ← L.intervalIntegral_comp_comm hG, hi, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (hL.symm.trans hLd))

/-- Integration by parts against a smooth compactly supported test for the Bochner
primitive of a locally integrable function. -/
theorem integral_deriv_smul_time_primitive {f : ℝ → E} (hf : LocallyIntegrable f)
    (a : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, deriv φ x • (∫ t in a..x, f t)) = -(∫ x, φ x • f x) := by
  obtain ⟨l, r, hlr, hs⟩ := exists_open_interval_of_isCompact hφc
  let P (x : ℝ) := ∫ t in a..x, f t
  let b := min a l - 1
  have hbl : b < l := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  have hba : b < a := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  obtain ⟨_, hac, hd⟩ :=
    time_primitive_Ioi (hv := hf.locallyIntegrableOn (s := Ioi b)) hba
  have hPa : AbsolutelyContinuousOnInterval P l r := hac l r hbl (hbl.trans hlr)
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφd := hφ₁.continuous_deriv le_rfl
  have hG₁ := (intervalIntegrable_of_locallyIntegrable hf l r).continuousOn_smul
    hφ.continuous.continuousOn
  have hG₂ := (hφd.intervalIntegrable (μ := volume) l r).smul_continuousOn hPa.continuousOn
  have hprod := (hφ₁.contDiffOn.absolutelyContinuousOnInterval (a := l) (b := r)).smul hPa
  have hder : ∀ᵐ x, x ∈ uIcc l r →
      HasDerivAt (fun x => φ x • P x) (φ x • f x + deriv φ x • P x) x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hd] with x hx hxmem
    exact ((hφ₁.differentiable (by simp) x).hasDerivAt).smul
      (hx (hbl.trans_le ((uIcc_of_le hlr.le ▸ hxmem : x ∈ Icc l r).1)))
  have hi := integral_eq_sub_of_ac_of_ae_hasDerivAt hprod (hG₁.add hG₂) hder
  have hs₁ : support (fun x => φ x • f x) ⊆ Ioc l r :=
    (subset_tsupport _).trans ((tsupport_smul_subset_left φ f).trans (hs.trans Ioo_subset_Ioc_self))
  have hs₂ : support (fun x => deriv φ x • P x) ⊆ Ioc l r :=
    (subset_tsupport _).trans ((tsupport_smul_subset_left (deriv φ) P).trans
      (tsupport_deriv_subset.trans (hs.trans Ioo_subset_Ioc_self)))
  have hφl : φ l = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).1.false)
  have hφr : φ r = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.false)
  rw [intervalIntegral.integral_add hG₁ hG₂,
    intervalIntegral.integral_eq_integral_of_support_subset hs₁,
    intervalIntegral.integral_eq_integral_of_support_subset hs₂] at hi
  change (∫ x, φ x • f x) + (∫ x, deriv φ x • P x) = φ r • P r - φ l • P l at hi
  rw [hφl, hφr, zero_smul, zero_smul, sub_self] at hi
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hi)

private theorem exists_normalized_test_in_past (a : ℝ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Iio a ∧
      ∫ x, ρ x = 1 := by
  let b : ContDiffBump (a - 2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hbc : ContDiff ℝ ∞ (b : ℝ → ℝ) := contDiff_infty.mpr fun n => b.contDiff (n := n)
  have hb : 0 < ∫ x, b x := by
    apply (integral_pos_iff_support_of_nonneg b.nonneg'
      (hbc.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)).2
    rw [b.support_eq]
    exact Metric.measure_ball_pos volume _ b.rOut_pos
  let ρ : ℝ → ℝ := (∫ x, b x)⁻¹ • (b : ℝ → ℝ)
  have hρ : ContDiff ℝ ∞ ρ := hbc.const_smul (∫ x, b x)⁻¹
  have hs : tsupport ρ ⊆ tsupport b :=
    tsupport_smul_subset_right (fun _ : ℝ => (∫ x, b x)⁻¹) b
  refine ⟨ρ, hρ, b.hasCompactSupport.of_isClosed_subset isClosed_closure hs,
    hs.trans ?_, ?_⟩
  · rw [b.tsupport_eq]
    intro x hx
    have hx' := (abs_le.mp (show |x - (a - 2)| ≤ 1 from by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using hx)).2
    show x < a
    linarith
  · change (∫ x, (∫ y, b y)⁻¹ • b x) = 1
    rw [integral_smul, smul_eq_mul, inv_mul_cancel₀ hb.ne']

omit [CompleteSpace E] in
private theorem time_primitive_eq_zero_of_past {f : ℝ → E} {a x : ℝ}
    (hf : f =ᵐ[volume.restrict (Iio a)] fun _ => 0) (hx : x < a) :
    (∫ t in a..x, f t) = 0 := by
  rw [intervalIntegral.integral_symm x a, intervalIntegral.integral_zero_ae, neg_zero]
  rw [uIoc_of_le hx.le]
  filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp hf, Measure.ae_ne volume a]
    with t ht hne htmem
  exact ht (lt_of_le_of_ne htmem.2 hne)

omit [CompleteSpace E] in
private theorem ae_eq_zero_add_time_primitive_of_past {B C : ℝ → E} {a : ℝ}
    (hB : B =ᵐ[volume.restrict (Iio a)] fun _ => 0)
    (hC : C =ᵐ[volume.restrict (Iio a)] fun _ => 0) :
    (fun x => B x + ∫ t in a..x, C t) =ᵐ[volume.restrict (Iio a)] fun _ => 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Iio, hB] with x hx hBx
  rw [hBx, time_primitive_eq_zero_of_past hC hx, add_zero]

omit [CompleteSpace E] in
private theorem integral_test_smul_eq_zero_of_past {f : ℝ → E} {ψ : ℝ → ℝ} {a : ℝ}
    (hf : f =ᵐ[volume.restrict (Iio a)] fun _ => 0) (hs : tsupport ψ ⊆ Iio a) :
    (∫ x, ψ x • f x) = 0 := by
  calc
    (∫ x, ψ x • f x) = ∫ _ : ℝ, (0 : E) := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp hf] with x hx
      by_cases h : x ∈ Iio a
      · rw [hx h, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport (fun hx => h (hs hx)), zero_smul]
    _ = 0 := integral_zero ℝ E

/-- If locally integrable data vanish almost everywhere before time `a` and satisfy
`z'' = B' + C` in distributions, then `B + ∫ a..t, C` is the weak first derivative of `z`. -/
theorem weak_time_deriv_of_backward_weak_second {z B C : ℝ → E} {a : ℝ}
    (hz : LocallyIntegrable z) (hB : LocallyIntegrable B) (hC : LocallyIntegrable C)
    (hzpast : z =ᵐ[volume.restrict (Iio a)] fun _ => 0)
    (hBpast : B =ᵐ[volume.restrict (Iio a)] fun _ => 0)
    (hCpast : C =ᵐ[volume.restrict (Iio a)] fun _ => 0)
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, deriv (deriv φ) x • z x) + (∫ x, deriv φ x • B x) = ∫ x, φ x • C x) :
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, deriv ψ x • z x) + (∫ x, ψ x • (B x + ∫ t in a..x, C t)) = 0 := by
  let g (x : ℝ) := ∫ t in a..x, C t
  let v (x : ℝ) := B x + g x
  have hg : LocallyIntegrable g := locallyIntegrable_time_primitive hC a
  have hv : LocallyIntegrable v := hB.add hg
  have hvpast : v =ᵐ[volume.restrict (Iio a)] fun _ => 0 :=
    ae_eq_zero_add_time_primitive_of_past hBpast hCpast
  have hzero (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hmean : ∫ x, ψ x = 0) :
      (∫ x, deriv ψ x • z x) + (∫ x, ψ x • v x) = 0 := by
    obtain ⟨φ, hφ, hφc, hder⟩ :=
      exists_compactSupport_contDiff_deriv_of_integral_eq_zero hψ hψc hmean
    have hweak := hsecond φ hφ hφc
    have hparts := integral_deriv_smul_time_primitive hC a hφ hφc
    rw [hder] at hweak hparts
    change (∫ x, ψ x • g x) = _ at hparts
    change (∫ x, deriv ψ x • z x) + (∫ x, ψ x • (B x + g x)) = 0
    simp_rw [smul_add]
    rw [integral_add (hB.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc)
      (hg.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc),
      ← add_assoc, hweak, hparts, add_neg_cancel]
  obtain ⟨ρ, hρ, hρc, hρs, hρmean⟩ := exists_normalized_test_in_past a
  intro ψ hψ hψc
  let k := ∫ x, ψ x
  let w := ψ - k • ρ
  have hw : ContDiff ℝ ∞ w := hψ.sub (hρ.const_smul k)
  have hwc : HasCompactSupport w := hψc.sub hρc.smul_left
  have hwmean : ∫ x, w x = 0 := by
    change (∫ x, ψ x - (k • ρ) x) = 0
    rw [integral_sub (hψ.continuous.integrable_of_hasCompactSupport hψc)
      ((hρ.continuous.integrable_of_hasCompactSupport hρc).smul k)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hρmean, mul_one, k, sub_self]
  have hwzero := hzero w hw hwc hwmean
  have hwd : deriv w = deriv ψ - k • deriv ρ := by
    funext x
    exact (hψ.differentiable (by simp) x).hasDerivAt.sub
      ((hρ.differentiable (by simp) x).hasDerivAt.const_smul k) |>.deriv
  have hzρ := integral_test_smul_eq_zero_of_past hzpast (tsupport_deriv_subset.trans hρs)
  have hvρ := integral_test_smul_eq_zero_of_past hvpast hρs
  have htestsub {F : ℝ → E} {p q : ℝ → ℝ}
      (hp : Integrable (fun x => p x • F x)) (hq : Integrable (fun x => q x • F x)) :
      (∫ x, (p - k • q) x • F x) = (∫ x, p x • F x) - k • (∫ x, q x • F x) := by
    simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc]
    change (∫ x, p x • F x - (k • fun x => q x • F x) x) = _
    rw [integral_sub hp (hq.smul k)]
    simp only [Pi.smul_apply, integral_smul]
  rw [hwd, htestsub
      (hz.integrable_smul_left_of_hasCompactSupport (contDiff_infty_iff_deriv.mp hψ).2.continuous
        hψc.deriv)
      (hz.integrable_smul_left_of_hasCompactSupport (contDiff_infty_iff_deriv.mp hρ).2.continuous
        hρc.deriv),
    show w = ψ - k • ρ from rfl,
    htestsub (hv.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc)
      (hv.integrable_smul_left_of_hasCompactSupport hρ.continuous hρc),
    hzρ, hvρ, smul_zero, sub_zero, sub_zero] at hwzero
  exact hwzero

/-- The solution of `z'' = B' + C` with all three data vanishing almost everywhere before
`a` agrees almost everywhere with the Bochner primitive of `B + ∫ a..t, C` based at `a`. -/
theorem ae_eq_time_primitive_of_backward_weak_second {z B C : ℝ → E} {a : ℝ}
    (hz : LocallyIntegrable z) (hB : LocallyIntegrable B) (hC : LocallyIntegrable C)
    (hzpast : z =ᵐ[volume.restrict (Iio a)] fun _ => 0)
    (hBpast : B =ᵐ[volume.restrict (Iio a)] fun _ => 0)
    (hCpast : C =ᵐ[volume.restrict (Iio a)] fun _ => 0)
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, deriv (deriv φ) x • z x) + (∫ x, deriv φ x • B x) = ∫ x, φ x • C x) :
    z =ᵐ[volume] fun x => ∫ t in a..x, (B t + ∫ s in a..t, C s) := by
  let v (x : ℝ) := B x + ∫ t in a..x, C t
  let P (x : ℝ) := ∫ t in a..x, v t
  have hv : LocallyIntegrable v := hB.add (locallyIntegrable_time_primitive hC a)
  have hP : LocallyIntegrable P := locallyIntegrable_time_primitive hv a
  have hzero (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      (∫ x, deriv φ x • (z x - P x)) = 0 := by
    have hφd := (contDiff_infty_iff_deriv.mp hφ).2.continuous
    have hweak := weak_time_deriv_of_backward_weak_second hz hB hC hzpast hBpast hCpast
      hsecond φ hφ hφc
    simp_rw [smul_sub]
    rw [integral_sub (hz.integrable_smul_left_of_hasCompactSupport hφd hφc.deriv)
      (hP.integrable_smul_left_of_hasCompactSupport hφd hφc.deriv),
      show (∫ x, deriv φ x • P x) = -(∫ x, φ x • v x) from
        integral_deriv_smul_time_primitive hv a hφ hφc,
      sub_neg_eq_add]
    exact hweak
  obtain ⟨d, hd⟩ := ae_eq_const_of_weak_time_deriv_zero
    ((hz.sub hP).locallyIntegrableOn (s := Ioi (a - 1))) (fun φ hφ hc _ => hzero φ hφ hc)
  have hvpast : v =ᵐ[volume.restrict (Iio a)] fun _ => 0 :=
    ae_eq_zero_add_time_primitive_of_past hBpast hCpast
  have hPpast (x : ℝ) (hx : x < a) : P x = 0 := time_primitive_eq_zero_of_past hvpast hx
  have hzpast' := (ae_restrict_iff' measurableSet_Iio).mp hzpast
  have hd' := (ae_restrict_iff' measurableSet_Ioi).mp hd
  have hd0 : d = 0 := by
    have : (ae (volume.restrict (Ioo (a - 1) a))).NeBot :=
      ae_restrict_neBot.mpr (by
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (sub_lt_self _ zero_lt_one))).ne')
    have hd0' : ∀ᵐ x ∂volume.restrict (Ioo (a - 1) a), d = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hd', hzpast'] with x hdx hzx hx
      have h := hdx hx.1
      change z x - P x = d at h
      rw [hzx hx.2, hPpast x hx.2, sub_self] at h
      exact h.symm
    exact hd0'.exists.choose_spec
  change ∀ᵐ x ∂(volume : Measure ℝ), z x = P x
  filter_upwards [hd', hzpast'] with x hdx hzx
  by_cases hx : x < a
  · exact (hzx hx).trans (hPpast x hx).symm
  · exact sub_eq_zero.mp ((hdx ((sub_lt_self a zero_lt_one).trans_le (le_of_not_gt hx))).trans hd0)

end NLW
