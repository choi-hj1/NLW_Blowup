module

public import NLW.Scalar.WeakTimePrimitive
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import NLW.Scalar.BackwardWeakSecond
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak second time equations with an initial endpoint -/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_test_with_integral_one (a : ℝ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Ioi a ∧
      (∫ x, ρ x) = 1 := by
  let b : ContDiffBump (a + 2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hbc : ContDiff ℝ ∞ (b : ℝ → ℝ) := contDiff_infty.mpr fun n => b.contDiff (n := n)
  have hb : 0 < ∫ x, b x := by
    apply (integral_pos_iff_support_of_nonneg b.nonneg'
      (hbc.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)).2
    rw [b.support_eq]
    exact Metric.measure_ball_pos volume _ b.rOut_pos
  let k := (∫ x, b x)⁻¹
  have hs : tsupport (k • (b : ℝ → ℝ)) ⊆ tsupport b :=
    tsupport_smul_subset_right (fun _ : ℝ => k) b
  refine ⟨k • (b : ℝ → ℝ), hbc.const_smul k,
    b.hasCompactSupport.of_isClosed_subset isClosed_closure hs, hs.trans ?_, ?_⟩
  · rw [b.tsupport_eq]
    intro x hx
    have hx' := (abs_le.mp (show |x - (a + 2)| ≤ 1 from by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using hx)).1
    show a < x
    linarith
  · change (∫ x, k • b x) = 1
    rw [integral_smul, smul_eq_mul, inv_mul_cancel₀ hb.ne']

private theorem exists_interior_test_deriv {ψ : ℝ → ℝ} {a : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi a)
    (hmean : (∫ x, ψ x) = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioi a ∧
      deriv φ = ψ := by
  obtain ⟨φ, hφ, hφc, hd⟩ := exists_compactSupport_contDiff_deriv_of_integral_eq_zero hψ hc hmean
  obtain ⟨l, hl⟩ := (hc.insert (a + 1)).exists_isLeast (insert_nonempty _ _)
  have hal : a < l := by
    rcases mem_insert_iff.mp hl.1 with rfl | h
    · exact lt_add_one a
    · exact hs h
  obtain ⟨m, hm⟩ := hφc.bddBelow
  obtain ⟨y, hy⟩ := exists_lt (min m l)
  have hzero : EqOn (deriv φ) 0 (Iio l) := by
    intro x hx
    rw [hd]
    exact image_eq_zero_of_notMem_tsupport fun h =>
      (not_lt_of_ge (hl.2 (mem_insert_of_mem _ h))) hx
  have hφzero (x : ℝ) (hx : x < l) : φ x = 0 := by
    rw [isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio l).isPreconnected
      ((hφ.differentiable (by simp)).differentiableOn) hzero hx
      (hy.trans_le (min_le_right _ _))]
    exact image_eq_zero_of_notMem_tsupport fun h =>
      (not_lt_of_ge (hm h)) (hy.trans_le (min_le_left _ _))
  refine ⟨φ, hφ, hφc, ?_, hd⟩
  have hsupport : support φ ⊆ Ici l := fun x hx => le_of_not_gt fun h => hx (hφzero x h)
  exact fun x hx => hal.trans_le (closure_minimal hsupport isClosed_Ici hx)

private theorem exists_right_bound {K : Set ℝ} (hK : IsCompact K) (a : ℝ) :
    ∃ b, a < b ∧ K ⊆ Iio b := by
  obtain ⟨m, hm⟩ := hK.bddAbove
  refine ⟨max a m + 1, (le_max_left _ _).trans_lt (lt_add_one _), fun x hx => ?_⟩
  exact (hm hx).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem locallyIntegrableOn_Ioi_of_integrable_Ioo {f : ℝ → E} {a : ℝ}
    (hf : ∀ b, a < b → IntegrableOn f (Ioo a b)) : LocallyIntegrableOn f (Ioi a) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun K hs hc => ?_
  obtain ⟨b, hb, hKb⟩ := exists_right_bound hc a
  exact (hf b hb).mono_set fun x hx => ⟨hs hx, hKb hx⟩

omit [CompleteSpace E] in
private theorem integrable_smul_interior_test {f : ℝ → E} {a : ℝ} {ψ : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ioi a)) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioi a) : Integrable (fun x => ψ x • f x) := by
  let F := (tsupport ψ).indicator f
  have hF : Integrable F :=
    (integrable_indicator_iff isClosed_closure.measurableSet).2
      (hf.integrableOn_compact_subset hs hc)
  convert hF.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hψ hc using 1
  funext x
  by_cases hx : x ∈ tsupport ψ
  · rw [show F x = f x from indicator_of_mem hx _]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]

private theorem integral_deriv_smul_endpoint_primitive {f : ℝ → E} {a : ℝ}
    (hf : ∀ b, a < b → IntervalIntegrable f volume a b) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi a) :
    (∫ x, deriv φ x • (∫ y in a..x, f y)) = -(∫ x, φ x • f x) := by
  obtain ⟨b, hb, hφb⟩ := exists_right_bound hc a
  -- On the support of the test, every primitive only uses data in this finite interval.
  let F := (Ioc a b).indicator f
  have hF : Integrable F :=
    (integrable_indicator_iff measurableSet_Ioc).2 (hf b hb).left
  have heq : tsupport φ ⊆ Ioc a b := fun x hx => ⟨hs hx, (hφb hx).le⟩
  have hfg : (fun x => φ x • F x) = fun x => φ x • f x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [show F x = f x from indicator_of_mem (heq hx) _]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
  have hPg : (fun x => deriv φ x • (∫ y in a..x, F y)) =
      fun x => deriv φ x • (∫ y in a..x, f y) := by
    funext x
    by_cases hx : x ∈ tsupport (deriv φ)
    · have hx' := heq (tsupport_deriv_subset hx)
      congr 1
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le hx'.1.le]
      exact Eventually.of_forall fun y hy =>
        indicator_of_mem (show y ∈ Ioc a b from ⟨hy.1, hy.2.trans hx'.2⟩) _
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
  simpa only [hfg, hPg] using integral_deriv_smul_time_primitive hF.locallyIntegrable a hφ hc

private theorem exists_constant_of_weak_second_Ioi {g h₁ h₂ : ℝ → E} {a : ℝ}
    (hg : LocallyIntegrableOn g (Ioi a)) (h₁loc : LocallyIntegrableOn h₁ (Ioi a))
    (h₂int : ∀ b, a < b → IntervalIntegrable h₂ volume a b)
    (hPloc : LocallyIntegrableOn (fun x => ∫ y in a..x, h₂ y) (Ioi a))
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ x, deriv (deriv φ) x • g x) + (∫ x, deriv φ x • h₁ x) = ∫ x, φ x • h₂ x) :
    ∃ C : E, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ x, deriv φ x • g x) = -(∫ x, φ x • (h₁ x + (∫ y in a..x, h₂ y) + C)) := by
  let P (x : ℝ) := ∫ y in a..x, h₂ y
  let w (x : ℝ) := h₁ x + P x
  have hwloc : LocallyIntegrableOn w (Ioi a) := h₁loc.add hPloc
  -- The weak equation makes this functional vanish on tests of integral zero.
  let Λ (φ : ℝ → ℝ) := (∫ x, deriv φ x • g x) + ∫ x, φ x • w x
  have hz (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
      (hs : tsupport ψ ⊆ Ioi a) (hm : (∫ x, ψ x) = 0) : Λ ψ = 0 := by
    obtain ⟨φ, hφ, hφc, hφs, hd⟩ := exists_interior_test_deriv hψ hc hs hm
    have hweak := hsecond φ hφ hφc hφs
    have hparts := integral_deriv_smul_endpoint_primitive h₂int hφ hφc hφs
    rw [hd] at hweak hparts
    change (∫ x, ψ x • P x) = _ at hparts
    change (∫ x, deriv ψ x • g x) + (∫ x, ψ x • (h₁ x + P x)) = 0
    simp_rw [smul_add]
    rw [integral_add (integrable_smul_interior_test h₁loc hψ.continuous hc hs)
      (integrable_smul_interior_test hPloc hψ.continuous hc hs),
      ← add_assoc, hweak, hparts, add_neg_cancel]
  obtain ⟨ρ, hρ, hρc, hρs, hρmean⟩ := exists_test_with_integral_one a
  refine ⟨-Λ ρ, ?_⟩
  intro φ hφ hφc hφs
  let k := ∫ x, φ x
  let ψ := φ - k • ρ
  have hψs : tsupport ψ ⊆ Ioi a := (tsupport_sub _ _).trans
    (union_subset hφs ((tsupport_smul_subset_right (fun _ : ℝ => k) ρ).trans hρs))
  have hψmean : (∫ x, ψ x) = 0 := by
    change (∫ x, φ x - (k • ρ) x) = 0
    rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφc)
      ((hρ.continuous.integrable_of_hasCompactSupport hρc).smul k)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hρmean, mul_one, k, sub_self]
  have hψzero := hz ψ (hφ.sub (hρ.const_smul k)) (hφc.sub hρc.smul_left) hψs hψmean
  have hψd : deriv ψ = deriv φ - k • deriv ρ := by
    funext x
    exact ((hφ.differentiable (by simp) x).hasDerivAt.sub
      ((hρ.differentiable (by simp) x).hasDerivAt.const_smul k)).deriv
  have hsub {F : ℝ → E} {p q : ℝ → ℝ}
      (hp : Integrable (fun x => p x • F x)) (hq : Integrable (fun x => q x • F x)) :
      (∫ x, (p - k • q) x • F x) = (∫ x, p x • F x) - k • (∫ x, q x • F x) := by
    simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc]
    change (∫ x, p x • F x - (k • fun x => q x • F x) x) = _
    rw [integral_sub hp (hq.smul k)]
    simp only [Pi.smul_apply, integral_smul]
  have hφg := integrable_smul_interior_test hg (contDiff_infty_iff_deriv.mp hφ).2.continuous
    hφc.deriv (tsupport_deriv_subset.trans hφs)
  have hρg := integrable_smul_interior_test hg (contDiff_infty_iff_deriv.mp hρ).2.continuous
    hρc.deriv (tsupport_deriv_subset.trans hρs)
  have hφw := integrable_smul_interior_test hwloc hφ.continuous hφc hφs
  have hρw := integrable_smul_interior_test hwloc hρ.continuous hρc hρs
  change (∫ x, deriv ψ x • g x) + (∫ x, ψ x • w x) = 0 at hψzero
  rw [hψd, hsub hφg hρg, show ψ = φ - k • ρ from rfl, hsub hφw hρw,
    sub_add_sub_comm, ← smul_add] at hψzero
  change (∫ x, deriv φ x • g x) = -(∫ x, φ x • (w x + -Λ ρ))
  simp_rw [smul_add]
  rw [integral_add hφw ((hφ.continuous.integrable_of_hasCompactSupport hφc).smul_const _),
    integral_smul_const, smul_neg]
  exact eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans
    (by simpa only [sub_eq_add_neg] using hψzero))

/-- A weak equation `g'' = h₁' + h₂` on the open half-line determines a first derivative
`h₁ + ∫ a..t, h₂ + C`. Square integrability from the initial endpoint gives an absolutely
continuous representative on every compact subinterval of the closed half-line, including its
initial trace. The tests for both identities have support strictly inside the open half-line. -/
theorem exists_time_primitive_of_weak_second_Ici {g h₁ h₂ : ℝ → E} {a : ℝ}
    (hg : ∀ b, a < b → MemLp g 2 (volume.restrict (Ioo a b)))
    (hh₁ : ∀ b, a < b → MemLp h₁ 2 (volume.restrict (Ioo a b)))
    (hh₂ : ∀ b, a < b → MemLp h₂ 2 (volume.restrict (Ioo a b)))
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ x, deriv (deriv φ) x • g x) + (∫ x, deriv φ x • h₁ x) = ∫ x, φ x • h₂ x) :
    ∃ C : E, ∃ G : ℝ → E,
      let v (x : ℝ) := h₁ x + (∫ y in a..x, h₂ y) + C
      (∀ b, a < b → MemLp v 2 (volume.restrict (Ioo a b))) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
        (∫ x, deriv φ x • g x) = -(∫ x, φ x • v x)) ∧
      G =ᵐ[volume.restrict (Ioi a)] g ∧
      (∀ l r, a ≤ l → a ≤ r → G r - G l = ∫ x in l..r, v x) ∧
      (∀ l r, a ≤ l → a ≤ r → AbsolutelyContinuousOnInterval G l r) ∧
      (∀ᵐ x ∂volume.restrict (Ioi a), HasDerivAt G (v x) x) := by
  have hInt {f : ℝ → E} (hf : ∀ b, a < b → MemLp f 2 (volume.restrict (Ioo a b)))
      (b : ℝ) (hb : a < b) : IntegrableOn f (Ioo a b) :=
    (hf b hb).integrable (by norm_num)
  have h₂int (b : ℝ) (hb : a < b) : IntervalIntegrable h₂ volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).2 (hInt hh₂ b hb)
  let P (x : ℝ) := ∫ y in a..x, h₂ y
  have hPcont (b : ℝ) (hb : a < b) : ContinuousOn P (Icc a b) :=
    uIcc_of_le hb.le ▸ intervalIntegral.continuousOn_primitive_interval' (h₂int b hb) left_mem_uIcc
  have hP (b : ℝ) (hb : a < b) : MemLp P 2 (volume.restrict (Ioo a b)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image ((hPcont b hb).norm)
    have hm := (hPcont b hb).aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc
      (μ := volume)
    have hm' := hm.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    refine (memLp_top_of_bound hm' M ?_).mono_exponent le_top
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hM ⟨x, Ioo_subset_Icc_self hx, rfl⟩
  have hgloc := locallyIntegrableOn_Ioi_of_integrable_Ioo (hInt hg)
  obtain ⟨C, hweak⟩ := exists_constant_of_weak_second_Ioi hgloc
    (locallyIntegrableOn_Ioi_of_integrable_Ioo (hInt hh₁)) h₂int
    (locallyIntegrableOn_Ioi_of_integrable_Ioo (hInt hP)) hsecond
  let v (x : ℝ) := h₁ x + P x + C
  have hv (b : ℝ) (hb : a < b) : MemLp v 2 (volume.restrict (Ioo a b)) :=
    ((hh₁ b hb).add (hP b hb)).add (memLp_const C)
  obtain ⟨G, hrep, hinc, hac, hd⟩ := exists_time_primitive_of_weak_deriv_Ici hgloc
    (locallyIntegrableOn_Ioi_of_integrable_Ioo (hInt hv))
    (fun b hb => (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).2 (hInt hv b hb)) hweak
  exact ⟨C, G, hv, hweak, hrep, hinc, hac, hd⟩

end NLW
