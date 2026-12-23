module

public import NLW.Scalar.JoinKernelFamily
public import NLW.Scalar.JoinTimeLeibniz

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Temporal localization of the physical join kernel

The compact test calculus applies to the physical inverse transform of the
logarithmic joining symbol on any compact admissible set of times.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
variable {h δ : ℝ}

/-- The open time domain on which the logarithmic join has positive logarithmic scale. -/
@[expose] def joinAdmissibleTimes (h δ : ℝ) : Set ℝ :=
  {a | 0 < sourceScheduleScale h δ a ∧ sourceScheduleScale h δ a < 1}

/-- The admissible time domain is open. -/
theorem isOpen_joinAdmissibleTimes : IsOpen (joinAdmissibleTimes h δ) := by
  have hc : Continuous (sourceScheduleScale h δ) := by
    unfold sourceScheduleScale
    fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- A compact subset of an open time set has a smooth cutoff supported in the
open set and equal to one in a neighborhood of the compact subset. -/
theorem exists_smooth_time_cutoff {T U : Set ℝ} (hT : IsCompact T) (hU : IsOpen U)
    (hTU : T ⊆ U) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ T ⊆ interior {a | χ a = 1} := by
  obtain ⟨K, hK, hTK, hKU⟩ := exists_compact_between hT hU hTU
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hs, hr, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed hKL
  have hsub : tsupport χ ⊆ L := closure_minimal (hsupport ▸ interior_subset) hL.isClosed
  refine ⟨χ, hs, hr, hL.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hLU, ?_⟩
  exact hTK.trans (interior_mono fun a ha => (hone a).mp ha)

/-- Every compact admissible time set has a smooth temporal cutoff equal to one
on an open neighborhood of that set. -/
theorem exists_join_time_cutoff {T : Set ℝ} (hT : IsCompact T)
    (hTU : T ⊆ joinAdmissibleTimes h δ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ joinAdmissibleTimes h δ ∧ T ⊆ interior {a | χ a = 1} :=
  exists_smooth_time_cutoff hT isOpen_joinAdmissibleTimes hTU

/-- The physical join, multiplied by a smooth temporal cutoff supported inside
the admissible time domain, is a smooth kernel with common compact spatial support. -/
@[expose] noncomputable def localizedJoinKernel (ρ : 𝓢(Space, ℂ))
    (hρ : HasCompactSupport (ρ : Space → ℂ)) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ) :
    CompactTimeKernel Space where
  toFun z := (χ z.1 : ℂ) * joinPhysicalKernelFamily ρ h δ z
  contDiff := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.1 ∈ joinAdmissibleTimes h δ
    · have hk := (contDiffOn_joinPhysicalKernelFamily ρ hh (δ := δ)).contDiffAt
        ((isOpen_joinAdmissibleTimes.prod isOpen_univ).mem_nhds
          (show z ∈ joinAdmissibleTimes h δ ×ˢ univ from ⟨hz, mem_univ _⟩))
      exact ((Complex.ofRealCLM.contDiff.comp (hχ.comp contDiff_fst)).contDiffAt).mul hk
    · have hn := (isClosed_tsupport χ).isOpen_compl.mem_nhds
        (show z.1 ∈ (tsupport χ)ᶜ from fun hz' => hz (hs hz'))
      apply (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually hn] with p hp
      rw [image_eq_zero_of_notMem_tsupport hp, Complex.ofReal_zero, zero_mul]
  compact_support _ _ := ⟨tsupport (ρ : Space → ℂ), hρ, fun a _ x hx => by
    have hz : ρ x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [joinPhysicalKernelFamily, hz, zero_mul, mul_zero]⟩

/-- Evaluation of the temporally localized physical join kernel. -/
@[simp] theorem localizedJoinKernel_apply (ρ : 𝓢(Space, ℂ))
    (hρ : HasCompactSupport (ρ : Space → ℂ)) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    (a : ℝ) (x : Space) :
    (localizedJoinKernel ρ hρ hh hχ hs).toFun (a, x) =
      (χ a : ℂ) * joinPhysicalKernelFamily ρ h δ (a, x) :=
  rfl

private theorem localizedJoinKernel_eventuallyEq (ρ : 𝓢(Space, ℂ))
    (hρ : HasCompactSupport (ρ : Space → ℂ)) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    {a : ℝ} (ha : ∀ᶠ b in 𝓝 a, χ b = 1) (x : Space) :
    (fun b => (localizedJoinKernel ρ hρ hh hχ hs).toFun (b, x)) =ᶠ[𝓝 a]
      fun b => joinPhysicalKernelFamily ρ h δ (b, x) := by
  filter_upwards [ha] with b hb
  rw [localizedJoinKernel_apply, hb, Complex.ofReal_one, one_mul]

/-- On a neighborhood where the temporal cutoff is one, the localized kernel
and its first two time derivatives are the physical kernel and its symbol jets. -/
theorem localizedJoinKernel_time_jets (ρ : 𝓢(Space, ℂ))
    (hρ : HasCompactSupport (ρ : Space → ℂ)) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    {a : ℝ} (ha : a ∈ joinAdmissibleTimes h δ) (hone : ∀ᶠ b in 𝓝 a, χ b = 1)
    (x : Space) :
    let k := localizedJoinKernel ρ hρ hh hχ hs
    k.toFun (a, x) = joinPhysicalKernelFamily ρ h δ (a, x) ∧
    k.dt.toFun (a, x) = ρ x * 𝓕⁻ (fun ξ : Space => (joinSymbolDt h δ (a, ξ) : ℂ)) x ∧
    k.dt.dt.toFun (a, x) = ρ x * 𝓕⁻ (fun ξ : Space => (joinSymbolDtt h δ (a, ξ) : ℂ)) x := by
  let k := localizedJoinKernel ρ hρ hh hχ hs
  have he := localizedJoinKernel_eventuallyEq ρ hρ hh hχ hs hone x
  have hdt (b : ℝ) : k.dt.toFun (b, x) = deriv (fun t => k.toFun (t, x)) b :=
    spacetimeDt_eq_deriv (k.contDiff.differentiable (by simp)) b x
  refine ⟨he.self_of_nhds, ?_, ?_⟩
  · rw [hdt a, he.deriv_eq]
    exact (hasDerivAt_joinPhysicalKernelFamily ρ hh ha x).deriv
  · change spacetimeDt k.dt.toFun (a, x) = _
    rw [spacetimeDt_eq_deriv (k.dt.contDiff.differentiable (by simp))]
    simp only [hdt]
    rw [he.deriv.deriv_eq]
    have hj := iteratedDeriv_two_joinPhysicalKernelFamily ρ hh ha x
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hj
    exact hj

/-- On the cutoff plateau the localized kernel represents the actual Schwartz
join kernel at each admissible time. -/
theorem localizedJoinKernel_eq_joinPhysicalKernel (ρ : 𝓢(Space, ℂ))
    (hρ : HasCompactSupport (ρ : Space → ℂ)) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    {a : ℝ} (ha : a ∈ joinAdmissibleTimes h δ) (hone : χ a = 1) (x : Space) :
    (localizedJoinKernel ρ hρ hh hχ hs).toFun (a, x) =
      joinPhysicalKernel ρ
        (joinSymbolSchwartz h δ a hh (log_inv_sourceScheduleScale_pos_of_admissible ha)) x := by
  rw [localizedJoinKernel_apply, hone, Complex.ofReal_one, one_mul]
  exact joinPhysicalKernelFamily_eq_joinPhysicalKernel ρ hh ha x

/-- For an even physical cutoff, the localized kernel equals its spatial
reflection and hence has the same kernel on the field and test sides. -/
theorem localizedJoinKernel_even (ρ : 𝓢(Space, ℂ))
    (hρ : HasCompactSupport (ρ : Space → ℂ)) (hρe : Function.Even (ρ : Space → ℂ)) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ) (a : ℝ) :
    Function.Even (fun x => (localizedJoinKernel ρ hρ hh hχ hs).toFun (a, x)) := by
  intro x
  let p : Space → ℂ := fun ξ => (joinSymbol h δ (a, ξ) : ℂ)
  have hp : (fun ξ => p (-ξ)) = p := by
    funext ξ
    simp only [p, joinSymbol, japaneseBracket_neg]
  have hi : 𝓕⁻ p (-x) = 𝓕⁻ p x := by
    rw [Real.fourierInv_eq_fourier_neg p (-x), neg_neg, Real.fourierInv_eq_fourier_comp_neg, hp]
  simp only [localizedJoinKernel_apply]
  change _ * (ρ (-x) * 𝓕⁻ p (-x)) = _ * (ρ x * 𝓕⁻ p x)
  rw [hρe x, hi]

private theorem convolveTest_eq_integral_of_time_support (k : CompactTimeKernel Space)
    (f : spacetimeTests Space) {T : Set ℝ}
    (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) {q : ST → ℂ}
    (hq : ∀ a ∈ T, ∀ y, k.toFun (a, y) = q (a, y)) (z : ST) :
    (k.convolveTest volume f : ST → ℂ) z =
      ∫ y, q (z.1, y) * (f : ST → ℂ) (z.1, z.2 - y) := by
  rw [CompactTimeKernel.convolveTest_apply, CompactTimeKernel.convolve]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change k.toFun (z.1, y) * (f : ST → ℂ) (z.1, z.2 - y) =
      q (z.1, y) * (f : ST → ℂ) (z.1, z.2 - y)
    by_cases ht : z.1 ∈ T
    · rw [hq z.1 ht y]
    · have hn : (z.1, z.2 - y) ∉ tsupport (f : ST → ℂ) :=
        fun hm => ht (hf ⟨(z.1, z.2 - y), hm, rfl⟩)
      rw [image_eq_zero_of_notMem_tsupport hn, mul_zero, mul_zero]

/-- The commutator with the second time derivative for the localized actual join,
tested against a compact smooth function. The field can be any linear functional
on the spacetime tests. For an even physical cutoff this is the field-side join. -/
theorem localizedJoinKernel_weak_commutator_apply (ρ : 𝓢(Space, ℂ))
    (hρ : HasCompactSupport (ρ : Space → ℂ)) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    (u : spacetimeTests Space →ₗ[ℂ] ℂ) (f : spacetimeTests Space) :
    let k := localizedJoinKernel ρ hρ hh hχ hs
    (weakSpacetimeDt (weakSpacetimeDt (k.transposeConvolve volume u)) -
      k.transposeConvolve volume (weakSpacetimeDt (weakSpacetimeDt u))) f =
      -(2 • u (k.dt.convolveTest volume (spacetimeTestDt f))) -
        u (k.dt.dt.convolveTest volume f) :=
  (localizedJoinKernel ρ hρ hh hχ hs).weakSpacetimeDt_sq_commutator_apply volume u f

private theorem integrable_field_test {ν : Measure ST} {w : ST → ℂ}
    (hw : LocallyIntegrable w ν) (f : spacetimeTests Space) :
    Integrable (fun z => w z * (f : ST → ℂ) z) ν :=
  hw.integrable_smul_right_of_hasCompactSupport f.property.1.continuous f.property.2

/-- A locally integrable field acts on compact tests by a bilinear integral. -/
@[expose] noncomputable def spacetimeFieldPairing {ν : Measure ST} {w : ST → ℂ}
    (hw : LocallyIntegrable w ν) : spacetimeTests Space →ₗ[ℂ] ℂ where
  toFun f := ∫ z, w z * (f : ST → ℂ) z ∂ν
  map_add' f g := by
    change (∫ z, w z * ((f : ST → ℂ) z + (g : ST → ℂ) z) ∂ν) = _
    simp only [mul_add, integral_add (integrable_field_test hw f) (integrable_field_test hw g)]
  map_smul' c f := by
    change (∫ z, w z * (c * (f : ST → ℂ) z) ∂ν) = c * ∫ z, w z * (f : ST → ℂ) z ∂ν
    simp only [mul_left_comm (w _) c, integral_const_mul]

/-- Evaluation of the field pairing on a test. -/
@[simp] theorem spacetimeFieldPairing_apply {ν : Measure ST} {w : ST → ℂ}
    (hw : LocallyIntegrable w ν) (f : spacetimeTests Space) :
    spacetimeFieldPairing hw f = ∫ z, w z * (f : ST → ℂ) z ∂ν :=
  rfl

/-- The weak commutator on tests supported in a compact admissible time set
pairs the original field with the unmodified first and second symbol jets.
The spatial convolutions use Euclidean volume. -/
theorem localizedJoinKernel_weak_commutator_integral (ρ : 𝓢(Space, ℂ))
    (hρ : HasCompactSupport (ρ : Space → ℂ)) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    {T : Set ℝ} (hTU : T ⊆ joinAdmissibleTimes h δ) (hTχ : T ⊆ interior {a | χ a = 1})
    {ν : Measure ST} {w : ST → ℂ} (hw : LocallyIntegrable w ν)
    (f : spacetimeTests Space) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) :
    let k := localizedJoinKernel ρ hρ hh hχ hs
    let u := spacetimeFieldPairing hw
    (weakSpacetimeDt (weakSpacetimeDt (k.transposeConvolve volume u)) -
      k.transposeConvolve volume (weakSpacetimeDt (weakSpacetimeDt u))) f =
    -(2 • (∫ z, w z * (∫ y : Space,
      (ρ y * 𝓕⁻ (fun ξ : Space => (joinSymbolDt h δ (z.1, ξ) : ℂ)) y) *
        spacetimeDt f (z.1, z.2 - y)) ∂ν)) -
      ∫ z, w z * (∫ y : Space,
        (ρ y * 𝓕⁻ (fun ξ : Space => (joinSymbolDtt h δ (z.1, ξ) : ℂ)) y) *
          (f : ST → ℂ) (z.1, z.2 - y)) ∂ν := by
  let k := localizedJoinKernel ρ hρ hh hχ hs
  have hj (a : ℝ) (ha : a ∈ T) (y : Space) :=
    localizedJoinKernel_time_jets ρ hρ hh hχ hs (hTU ha)
      (mem_interior_iff_mem_nhds.mp (hTχ ha)) y
  have hf' : Prod.fst '' tsupport (spacetimeTestDt f : ST → ℂ) ⊆ T :=
    (image_mono (tsupport_spacetimeDt_subset (f : ST → ℂ))).trans hf
  have hfirst := convolveTest_eq_integral_of_time_support k.dt (spacetimeTestDt f) hf'
    (q := fun z => ρ z.2 * 𝓕⁻ (fun ξ : Space => (joinSymbolDt h δ (z.1, ξ) : ℂ)) z.2)
    (fun a ha y => (hj a ha y).2.1)
  have hsecond := convolveTest_eq_integral_of_time_support k.dt.dt f hf
    (q := fun z => ρ z.2 * 𝓕⁻ (fun ξ : Space => (joinSymbolDtt h δ (z.1, ξ) : ℂ)) z.2)
    (fun a ha y => (hj a ha y).2.2)
  dsimp only
  rw [localizedJoinKernel_weak_commutator_apply ρ hρ hh hχ hs]
  change -(2 • (∫ z, w z * (k.dt.convolveTest volume (spacetimeTestDt f) : ST → ℂ) z ∂ν)) -
    (∫ z, w z * (k.dt.dt.convolveTest volume f : ST → ℂ) z ∂ν) = _
  simp only [hfirst, hsecond, spacetimeTestDt_apply]

end NLW
