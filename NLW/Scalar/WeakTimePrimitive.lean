module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Primitives of weak time derivatives on an open half-line -/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem intervalIntegrable_of_locallyIntegrableOn_Ioi {v : ℝ → E} {t a b : ℝ}
    (hv : LocallyIntegrableOn v (Ioi t)) (ha : t < a) (hb : t < b) :
    IntervalIntegrable v volume a b :=
  intervalIntegrable_iff.mpr
    ((hv.integrableOn_compact_subset (t := uIcc a b)
      (fun _ hx => (lt_min ha hb).trans_le hx.1) isCompact_uIcc).mono_set uIoc_subset_uIcc)

omit [CompleteSpace E] in
private theorem absolutelyContinuousOnInterval_of_integral_increment {U v : ℝ → E} {a b : ℝ}
    (hv : IntervalIntegrable v volume a b)
    (hinc : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, U y - U x = ∫ z in x..y, v z) :
    AbsolutelyContinuousOnInterval U a b := by
  let N (x : ℝ) := ∫ z in a..x, ‖v z‖
  have hN : AbsolutelyContinuousOnInterval N a b :=
    hv.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hdist (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
      dist (U x) (U y) ≤ dist (N x) (N y) := by
    suffices hordered : ∀ p q, p ∈ uIcc a b → q ∈ uIcc a b → p ≤ q →
        dist (U p) (U q) ≤ dist (N p) (N q) by
      rcases le_total x y with hxy | hyx
      · exact hordered x y hx hy hxy
      · simpa only [dist_comm] using hordered y x hy hx hyx
    intro p q hp hq hpq
    have hi (r : ℝ) (hr : r ∈ uIcc a b) : IntervalIntegrable v volume a r :=
      hv.mono (uIcc_subset_uIcc left_mem_uIcc hr) le_rfl
    have hdiff : N q - N p = ∫ z in p..q, ‖v z‖ :=
      intervalIntegral.integral_interval_sub_left (hi q hq).norm (hi p hp).norm
    rw [dist_comm (U p), dist_eq_norm, hinc p hp q hq, dist_comm (N p), Real.dist_eq, hdiff,
      abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hpq (fun _ => norm_nonneg _))]
    exact intervalIntegral.norm_integral_le_integral_norm hpq
  rw [absolutelyContinuousOnInterval_iff] at hN ⊢
  intro ε hε
  obtain ⟨δ, hδ, hNδ⟩ := hN ε hε
  refine ⟨δ, hδ, fun I hI hlen => lt_of_le_of_lt ?_ (hNδ I hI hlen)⟩
  exact Finset.sum_le_sum fun i hi => hdist _ _ (hI.1 i hi).1 (hI.1 i hi).2

/-- The Bochner primitive based at an interior point of a half-line has interval increments,
is absolutely continuous on each compact subinterval, and has the given derivative almost everywhere. -/
theorem time_primitive_Ioi {v : ℝ → E} {t c : ℝ}
    (hv : LocallyIntegrableOn v (Ioi t)) (hc : t < c) :
    let P (x : ℝ) := ∫ z in c..x, v z
    (∀ a b, t < a → t < b → P b - P a = ∫ z in a..b, v z) ∧
    (∀ a b, t < a → t < b → AbsolutelyContinuousOnInterval P a b) ∧
    (∀ᵐ x ∂volume.restrict (Ioi t), HasDerivAt P (v x) x) := by
  intro P
  have hi := fun a b => intervalIntegrable_of_locallyIntegrableOn_Ioi (a := a) (b := b) hv
  have hinc (a b : ℝ) (ha : t < a) (hb : t < b) :
      P b - P a = ∫ z in a..b, v z :=
    intervalIntegral.integral_interval_sub_left (hi c b hc hb) (hi c a hc ha)
  refine ⟨hinc, ?_, ?_⟩
  · intro a b ha hb
    exact absolutelyContinuousOnInterval_of_integral_increment (hi a b ha hb)
      (fun x hx y hy => hinc x y ((lt_min ha hb).trans_le hx.1) ((lt_min ha hb).trans_le hy.1))
  have hlocal (a b : ℚ) : ∀ᵐ x ∂(volume : Measure ℝ),
      t < (a : ℝ) → x ∈ Ioo (a : ℝ) (b : ℝ) → HasDerivAt P (v x) x := by
    by_cases hab : (a : ℝ) < b
    · by_cases ha : t < (a : ℝ)
      · filter_upwards [(hi a b ha (ha.trans hab)).ae_hasDerivAt_integral] with x hx _ hxmem
        have hd := hx (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hxmem) a left_mem_uIcc
        apply (hd.const_add (P a)).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds hxmem.1 hxmem.2] with y hy
        exact (eq_add_of_sub_eq (hinc a y ha (ha.trans hy.1))).trans (add_comm _ _)
      · exact Eventually.of_forall fun _ h _ => (ha h).elim
    · exact Eventually.of_forall fun _ _ hx => (hab (hx.1.trans hx.2)).elim
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr (fun a : ℚ => ae_all_iff.mpr (hlocal a))] with x hx htx
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn (show t < x from htx)
  obtain ⟨b, hxb, _⟩ := exists_rat_btwn (lt_add_one x)
  exact hx a b ha ⟨hax, hxb⟩

private theorem exists_Ioo_of_isCompact_subset_Ioi {K : Set ℝ} {t : ℝ}
    (hK : IsCompact K) (hKt : K ⊆ Ioi t) :
    ∃ a b, t < a ∧ a < b ∧ K ⊆ Ioo a b := by
  have hne : (insert (t + 1) K).Nonempty := insert_nonempty _ _
  obtain ⟨m, hm⟩ := (hK.insert (t+1)).exists_isLeast hne
  obtain ⟨M, hM⟩ := (hK.insert (t+1)).exists_isGreatest hne
  have htm : t < m := by
    rcases mem_insert_iff.mp hm.1 with h | h
    · rw [h]; exact lt_add_one t
    · exact hKt h
  obtain ⟨a, hta, ham⟩ := exists_between htm
  refine ⟨a, M + 1, hta, ham.trans ((hM.2 hm.1).trans_lt (lt_add_one M)), ?_⟩
  exact fun x hx => ⟨ham.trans_le (hm.2 (mem_insert_of_mem _ hx)),
    (hM.2 (mem_insert_of_mem _ hx)).trans_lt (lt_add_one M)⟩

omit [CompleteSpace E] in
private theorem integrable_test_smul {f : ℝ → E} {g : ℝ → ℝ} {t : ℝ}
    (hf : LocallyIntegrableOn f (Ioi t)) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Ioi t) : Integrable (fun x => g x • f x) := by
  obtain ⟨a, b, ha, hab, hs⟩ := exists_Ioo_of_isCompact_subset_Ioi hgc hgs
  have hi := (intervalIntegrable_of_locallyIntegrableOn_Ioi hf ha (ha.trans hab)).continuousOn_smul
    hg.continuousOn
  refine hi.left.integrable_of_forall_notMem_eq_zero ?_
  exact fun x hx => notMem_support.mp (fun hx' => hx
    (Ioo_subset_Ioc_self (hs (subset_tsupport _ (support_smul_subset_left g f hx')))))

private theorem exists_smooth_test_deriv {g : ℝ → ℝ} {t : ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ioi t)
    (hzero : ∫ x, g x = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Ioi t ∧ deriv φ = g := by
  obtain ⟨a, b, ha, hab, hs⟩ := exists_Ioo_of_isCompact_subset_Ioi hgc hgs
  let φ (x : ℝ) := ∫ z in a..x, g z
  have hd (x : ℝ) : HasDerivAt φ (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable a x)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hder : deriv φ = g := funext fun x => (hd x).deriv
  have hφs : support φ ⊆ Icc a b := by
    intro x hx
    by_contra h
    have hs' : support g ⊆ Ioo a b := subset_tsupport _ |>.trans hs
    apply hx
    rcases not_and_or.mp (show ¬ (a ≤ x ∧ x ≤ b) from h) with hxa | hbx
    · rw [show φ x = -(∫ z in x..a, g z) from intervalIntegral.integral_symm x a]
      rw [intervalIntegral.integral_zero_ae]
      · exact neg_zero
      · rw [uIoc_of_le (lt_of_not_ge hxa).le]
        exact Eventually.of_forall fun z hz => notMem_support.mp
          (fun hz' => (not_lt_of_ge hz.2) (hs' hz').1)
    · exact (intervalIntegral.integral_eq_integral_of_support_subset
        (hs'.trans (fun _ hz => ⟨hz.1, hz.2.le.trans (le_of_not_ge hbx)⟩))).trans hzero
  have hφts : tsupport φ ⊆ Icc a b := closure_minimal hφs isClosed_Icc
  refine ⟨φ, contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, hder.symm ▸ hg⟩,
    isCompact_Icc.of_isClosed_subset isClosed_closure hφts, ?_, hder⟩
  exact fun _ hx => ha.trans_le (hφts hx).1

private theorem exists_normalized_smooth_test (t : ℝ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Ioi t ∧
      ∫ x, ρ x = 1 := by
  let b : ContDiffBump (t + 2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hbc : ContDiff ℝ ∞ (b : ℝ → ℝ) := contDiff_infty.mpr fun n => b.contDiff (n := n)
  have hb : 0 < ∫ x, b x := by
    apply (integral_pos_iff_support_of_nonneg b.nonneg'
      (hbc.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)).2
    rw [b.support_eq]
    exact Metric.measure_ball_pos volume _ b.rOut_pos
  let ρ : ℝ → ℝ := (∫ x, b x)⁻¹ • (b : ℝ → ℝ)
  have hs : tsupport ρ ⊆ tsupport b := by
    apply closure_mono
    exact fun x hx hbx => hx (by simp [ρ, hbx])
  have hρ : ContDiff ℝ ∞ ρ := hbc.const_smul (∫ x, b x)⁻¹
  refine ⟨ρ, hρ, b.hasCompactSupport.of_isClosed_subset isClosed_closure hs,
    hs.trans ?_, ?_⟩
  · rw [b.tsupport_eq]
    intro x hx
    have hx' := (abs_le.mp (show |x - (t + 2)| ≤ 1 from by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using hx)).1
    show t < x
    linarith
  · change (∫ x, (∫ y, b y)⁻¹ • b x) = 1
    rw [integral_smul, smul_eq_mul, inv_mul_cancel₀ hb.ne']

/-- A locally Bochner-integrable function with zero weak time derivative is constant almost
everywhere on the open half-line. Tests are smooth on the real line with compact support
contained in the half-line. -/
theorem ae_eq_const_of_weak_time_deriv_zero {f : ℝ → E} {t : ℝ}
    (hf : LocallyIntegrableOn f (Ioi t))
    (hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi t → ∫ x, deriv φ x • f x = 0) :
    ∃ C : E, f =ᵐ[volume.restrict (Ioi t)] fun _ => C := by
  obtain ⟨ρ, hρ, hρc, hρs, hρint⟩ := exists_normalized_smooth_test t
  let C := ∫ x, ρ x • f x
  refine ⟨C, ?_⟩
  change ∀ᵐ x ∂volume.restrict (Ioi t), f x = C
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hloc : LocallyIntegrableOn (fun x => f x - C) (Ioi t) :=
    hf.sub (locallyIntegrableOn_const C)
  have hfρ := integrable_test_smul hf hρ.continuous hρc hρs
  have hz : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi t →
      ∫ x, g x • (f x - C) = 0 := by
    intro g hg hgc hgs
    let k := ∫ x, g x
    let w := g - k • ρ
    have hwc : HasCompactSupport w := hgc.sub (hρc.smul_left)
    have hws : tsupport w ⊆ Ioi t := (tsupport_sub _ _).trans
      (union_subset hgs ((tsupport_smul_subset_right (fun _ : ℝ => k) ρ).trans hρs))
    have hwi : ∫ x, w x = 0 := calc
      (∫ x, w x) = (∫ x, g x) - ∫ x, (k • ρ) x :=
        integral_sub (hg.continuous.integrable_of_hasCompactSupport hgc)
          ((hρ.continuous.integrable_of_hasCompactSupport hρc).smul k)
      _ = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hρint, mul_one, k, sub_self]
    obtain ⟨φ, hφ, hφc, hφs, hder⟩ :=
      exists_smooth_test_deriv (hg.sub (hρ.const_smul k)) hwc hws hwi
    have htest := hzero φ hφ hφc hφs
    rw [hder] at htest
    change (∫ x, w x • f x) = 0 at htest
    have hfg := integrable_test_smul hf hg.continuous hgc hgs
    have hrewrite : (fun x => w x • f x) = fun x => g x • f x - k • (ρ x • f x) := by
      funext x
      change (g x - k • ρ x) • f x = _
      rw [sub_smul, smul_assoc]
    rw [hrewrite] at htest
    change (∫ x, _ - (k • fun x => ρ x • f x) x) = 0 at htest
    rw [integral_sub hfg (hfρ.smul k)] at htest
    simp only [Pi.smul_apply, integral_smul] at htest
    calc
      (∫ x, g x • (f x - C)) = ∫ x, (g x • f x - g x • C) := by simp only [smul_sub]
      _ = (∫ x, g x • f x) - ∫ x, g x • C :=
        integral_sub hfg ((hg.continuous.integrable_of_hasCompactSupport hgc).smul_const C)
      _ = 0 := by rw [integral_smul_const]; exact htest
  filter_upwards [isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hz] with x hx hxt
  exact sub_eq_zero.mp (hx hxt)

private theorem integral_eq_sub_of_ac_of_ae_hasDerivAt {F G : ℝ → E} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) (hG : IntervalIntegrable G volume a b)
    (hd : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt F (G x) x) :
    (∫ x in a..b, G x) = F b - F a := by
  let d := (∫ x in a..b, G x) - (F b - F a)
  obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ d
  have hLF := L.lipschitzWith.comp_absolutelyContinuousOnInterval hF
  have hi : (∫ x in a..b, L (G x)) = L (F b) - L (F a) := by
    change _ = (L ∘ F) b - (L ∘ F) a
    rw [← hLF.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with x hx hxmem
    exact (L.hasFDerivAt.comp_hasDerivAt x (hx (uIoc_subset_uIcc hxmem))).deriv.symm
  have hLd : L d = 0 := by
    dsimp only [d]
    rw [map_sub, map_sub, ← L.intervalIntegral_comp_comm hG, hi, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (hL.symm.trans hLd))

private theorem integral_deriv_smul_eq_neg_of_ac_of_ae_hasDerivAt
    {P v : ℝ → E} {t : ℝ} {φ : ℝ → ℝ}
    (hv : LocallyIntegrableOn v (Ioi t))
    (hac : ∀ a b, t < a → t < b → AbsolutelyContinuousOnInterval P a b)
    (hd : ∀ᵐ x ∂volume.restrict (Ioi t), HasDerivAt P (v x) x)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioi t) :
    (∫ x, deriv φ x • P x) = -(∫ x, φ x • v x) := by
  obtain ⟨a, b, ha, hab, hs⟩ := exists_Ioo_of_isCompact_subset_Ioi hφc hφs
  have hb := ha.trans hab
  have hPa := hac a b ha hb
  have hvI := intervalIntegrable_of_locallyIntegrableOn_Ioi hv ha hb
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφd := hφ₁.continuous_deriv le_rfl
  have hG₁ := hvI.continuousOn_smul hφ.continuous.continuousOn
  have hG₂ := (hφd.intervalIntegrable (μ := volume) a b).smul_continuousOn hPa.continuousOn
  have hprod := (hφ₁.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := b)).smul hPa
  have hder : ∀ᵐ x, x ∈ uIcc a b →
      HasDerivAt (fun x => φ x • P x) (φ x • v x + deriv φ x • P x) x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hd] with x hx hxmem
    exact ((hφ₁.differentiable (by simp) x).hasDerivAt).smul
      (hx (ha.trans_le ((uIcc_of_le hab.le ▸ hxmem : x ∈ Icc a b).1)))
  have hi := integral_eq_sub_of_ac_of_ae_hasDerivAt hprod (hG₁.add hG₂) hder
  have hs₁ : support (fun x => φ x • v x) ⊆ Ioc a b :=
    (subset_tsupport _).trans ((tsupport_smul_subset_left φ v).trans (hs.trans Ioo_subset_Ioc_self))
  have hs₂ : support (fun x => deriv φ x • P x) ⊆ Ioc a b :=
    (subset_tsupport _).trans ((tsupport_smul_subset_left (deriv φ) P).trans
      (tsupport_deriv_subset.trans (hs.trans Ioo_subset_Ioc_self)))
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).1.false)
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.false)
  rw [intervalIntegral.integral_add hG₁ hG₂,
    intervalIntegral.integral_eq_integral_of_support_subset hs₁,
    intervalIntegral.integral_eq_integral_of_support_subset hs₂] at hi
  change (∫ x, φ x • v x) + (∫ x, deriv φ x • P x) = φ b • P b - φ a • P a at hi
  rw [hφa, hφb, zero_smul, zero_smul, sub_self] at hi
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hi)

/-- A locally Bochner-integrable function with a locally Bochner-integrable weak time derivative
has an almost-everywhere equal representative on the open half-line. The representative has
the stated Bochner interval increments, is locally absolutely continuous, and has the prescribed
strong derivative almost everywhere. -/
theorem exists_time_primitive_of_weak_deriv_Ioi {u v : ℝ → E} {t : ℝ}
    (hu : LocallyIntegrableOn u (Ioi t)) (hv : LocallyIntegrableOn v (Ioi t))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ x, deriv φ x • u x) = -(∫ x, φ x • v x)) :
    ∃ U : ℝ → E, U =ᵐ[volume.restrict (Ioi t)] u ∧
      (∀ a b, t < a → t < b → U b - U a = ∫ x in a..b, v x) ∧
      (∀ a b, t < a → t < b → AbsolutelyContinuousOnInterval U a b) ∧
      (∀ᵐ x ∂volume.restrict (Ioi t), HasDerivAt U (v x) x) := by
  let P (x : ℝ) := ∫ z in (t + 1)..x, v z
  obtain ⟨hinc, hac, hd⟩ := time_primitive_Ioi hv (lt_add_one t)
  have hcont : ContinuousOn P (Ioi t) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    obtain ⟨a, ha, hax⟩ := exists_between (show t < x from hx)
    have hxb := lt_add_one x
    exact ((hac a (x + 1) ha ((show t < x from hx).trans hxb)).continuousOn x
      (uIcc_of_le (hax.trans hxb).le ▸ ⟨hax.le, hxb.le⟩)).continuousAt
        (mem_of_superset (Ioo_mem_nhds hax hxb) (fun _ hy =>
          uIcc_of_le (hax.trans hxb).le ▸ Ioo_subset_Icc_self hy))
  have hP := hcont.locallyIntegrableOn measurableSet_Ioi (μ := volume)
  have hz : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      ∫ x, deriv φ x • (u x - P x) = 0 := by
    intro φ hφ hφc hφs
    have hφd := (contDiff_infty_iff_deriv.mp hφ).2.continuous
    simp_rw [smul_sub]
    rw [integral_sub (integrable_test_smul hu hφd hφc.deriv (tsupport_deriv_subset.trans hφs))
      (integrable_test_smul hP hφd hφc.deriv (tsupport_deriv_subset.trans hφs)),
      hweak φ hφ hφc hφs, integral_deriv_smul_eq_neg_of_ac_of_ae_hasDerivAt hv hac hd hφ hφc hφs,
      sub_self]
  obtain ⟨C, hC⟩ := ae_eq_const_of_weak_time_deriv_zero (hu.sub hP) hz
  let U (x : ℝ) := C + P x
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hC] with x hx
    exact (eq_add_of_sub_eq hx).symm
  · intro a b ha hb
    simpa only [U, add_sub_add_left_eq_sub] using hinc a b ha hb
  · intro a b ha hb
    exact absolutelyContinuousOnInterval_of_integral_increment
      (intervalIntegrable_of_locallyIntegrableOn_Ioi hv ha hb) (fun x hx y hy => by
        simpa only [U, add_sub_add_left_eq_sub] using
          hinc x y ((lt_min ha hb).trans_le hx.1) ((lt_min ha hb).trans_le hy.1))
  · filter_upwards [hd] with x hx
    exact hx.const_add C

/-- If the weak derivative is also integrable from the left endpoint to every interior point,
the representative extends absolutely continuously to compact subintervals of the closed
half-line, with the same interval increments up to the endpoint. -/
theorem exists_time_primitive_of_weak_deriv_Ici {u v : ℝ → E} {t : ℝ}
    (hu : LocallyIntegrableOn u (Ioi t)) (hv : LocallyIntegrableOn v (Ioi t))
    (hleft : ∀ b, t < b → IntervalIntegrable v volume t b)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ x, deriv φ x • u x) = -(∫ x, φ x • v x)) :
    ∃ U : ℝ → E, U =ᵐ[volume.restrict (Ioi t)] u ∧
      (∀ a b, t ≤ a → t ≤ b → U b - U a = ∫ x in a..b, v x) ∧
      (∀ a b, t ≤ a → t ≤ b → AbsolutelyContinuousOnInterval U a b) ∧
      (∀ᵐ x ∂volume.restrict (Ioi t), HasDerivAt U (v x) x) := by
  obtain ⟨W, hrep, hinc, _, hd⟩ := exists_time_primitive_of_weak_deriv_Ioi hu hv hweak
  let U (x : ℝ) := W (t + 1) + ∫ z in (t + 1)..x, v z
  have hUW : EqOn U W (Ioi t) := by
    intro x hx
    exact ((eq_add_of_sub_eq (hinc (t + 1) x (lt_add_one t) hx)).trans (add_comm _ _)).symm
  have hit (a : ℝ) (ha : t ≤ a) : IntervalIntegrable v volume t a := by
    rcases ha.eq_or_lt with rfl | ha
    · exact IntervalIntegrable.refl
    · exact hleft a ha
  have hi (a b : ℝ) (ha : t ≤ a) (hb : t ≤ b) : IntervalIntegrable v volume a b :=
    (hit a ha).symm.trans (hit b hb)
  have hUinc (a b : ℝ) (ha : t ≤ a) (hb : t ≤ b) :
      U b - U a = ∫ x in a..b, v x := by
    simpa only [U, add_sub_add_left_eq_sub] using
      intervalIntegral.integral_interval_sub_left (hi (t + 1) b (lt_add_one t).le hb)
        (hi (t + 1) a (lt_add_one t).le ha)
  refine ⟨U, ?_, hUinc, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hrep] with x hx h
    exact (hUW hx).trans h
  · intro a b ha hb
    exact absolutelyContinuousOnInterval_of_integral_increment (hi a b ha hb)
      (fun x hx y hy => hUinc x y ((le_min ha hb).trans hx.1) ((le_min ha hb).trans hy.1))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hd] with x hx h
    exact h.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds hx) fun _ hy => hUW hy)

end NLW
