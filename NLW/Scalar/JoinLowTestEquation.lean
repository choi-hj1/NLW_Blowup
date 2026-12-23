module

public import NLW.Scalar.JoinTestExpansion
public import NLW.Scalar.JoinLowField
public import NLW.Scalar.JoinWaveSelection
public import NLW.Scalar.WeightedFourierPhysical

/-! # The tested low equation on the interior ball -/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Convolution FourierTransform InnerProductSpace
  Pointwise SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Tests" => spacetimeTests Space
local notation "ν[" a "]" => Measure.restrict (volume : Measure ℝ) (Ioi a)
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "J[" k "]" => CompactTimeKernel.convolveTest volume (CompactTimeKernel.reflectSpace k)

private theorem join_low_tail_prod (a : ℝ) :
    μ[a] = (ν[a]).prod (volume : Measure Space) := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]

private theorem inverse_fourier_conj (f : Space → ℂ) (ξ : Space) :
    𝓕⁻ (fun x ↦ conj (f x)) ξ = conj (𝓕 f ξ) := by
  rw [Real.fourierInv_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    simp only [smul_eq_mul, ← Complex.exp_conj, Complex.ofReal_neg, neg_mul,
      map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]

private theorem reflected_kernel_support (k : CompactTimeKernel Space)
    {r : ℝ} {t : ℝ} (hk : tsupport (fun x ↦ k.toFun (t, x)) ⊆ Metric.closedBall 0 r) :
    tsupport (fun x ↦ k.toFun (t, -x)) ⊆ Metric.closedBall 0 r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hm := hk (subset_closure (show -x ∈ Function.support (fun y ↦ k.toFun (t, y)) from hx))
  simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hm

private theorem inverse_fourier_reflected_join (k : CompactTimeKernel Space)
    {r : ℝ} (hk : ∀ t, tsupport (fun x ↦ k.toFun (t, x)) ⊆ Metric.closedBall 0 r)
    (f : Tests) (t : ℝ) (ξ : Space) :
    𝓕⁻ (fun x ↦ (J[k] f).val (t, x)) ξ =
      𝓕 (fun x ↦ k.toFun (t, x)) ξ * 𝓕⁻ (fun x ↦ f.val (t, x)) ξ := by
  have hkr : Integrable (fun x ↦ k.toFun (t, -x)) := by
    apply (k.contDiff.continuous.comp (continuous_const (y := t).prodMk continuous_neg)).integrable_of_hasCompactSupport
    exact (isCompact_closedBall (0 : Space) r).of_isClosed_subset (isClosed_tsupport _)
      (reflected_kernel_support k (hk t))
  have hf : Integrable (fun x ↦ f.val (t, x)) :=
    (joinSpatialTestSlice f t).integrable
  have he : (fun x ↦ (J[k] f).val (t, x)) =
      (fun x ↦ k.toFun (t, -x)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x ↦ f.val (t, x)) := by
    funext x
    rw [convolution_def]
    rfl
  rw [he, Real.fourierInv_eq_fourier_neg, Real.fourier_mul_convolution_eq hkr hf,
    ← Real.fourierInv_eq_fourier_neg (fun x ↦ k.toFun (t, -x)), Real.fourierInv_eq_fourier_comp_neg]
  simp only [neg_neg, Real.fourierInv_eq_fourier_neg]

private theorem join_low_symbol_eq (ρ : 𝓢(Space, ℂ)) (h δ : ℝ) (z : ST) :
    localizedJoinSymbol ρ h δ z.1 z.2 = joinLowSymbol ρ h δ z := by
  rw [localizedJoinSymbol_eq, joinLowSymbol_eq_complexConvolution]

private theorem tsupport_reflected_join (k : CompactTimeKernel Space)
    (f : Tests) {r : ℝ} {T : Set ℝ} {S : Set Space}
    (hT : IsClosed T) (hS : IsCompact S)
    (hk : ∀ t, tsupport (fun x ↦ k.toFun (t, x)) ⊆ Metric.closedBall 0 r)
    (hf : tsupport (f : ST → ℂ) ⊆ T ×ˢ S) :
    tsupport (J[k] f : ST → ℂ) ⊆ T ×ˢ (Metric.closedBall 0 r + S) :=
  tsupport_joinSpacetimeTest_subset hT hS (fun t ↦ reflected_kernel_support k (hk t)) hf

private theorem localized_join_inverse_fourier {h δ r : ℝ} (hh : 0 < h)
    (ρ : 𝓢(Space, ℂ)) (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (hρc : HasCompactSupport (ρ : Space → ℂ)) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hcs : tsupport c ⊆ joinAdmissibleTimes h δ)
    (f : Tests) {T : Set ℝ} (hTf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T)
    (hlate : ∀ t ∈ T, 1 < Real.log (sourceScheduleScale h δ t)⁻¹)
    (hone : T ⊆ interior {t | c t = 1}) (t : ℝ) (ξ : Space) :
    let k := localizedJoinKernel ρ hρc hh hc hcs
    𝓕⁻ (fun x ↦ (J[k] f).val (t, x)) ξ =
      localizedJoinSymbol ρ h δ t ξ * 𝓕⁻ (fun x ↦ f.val (t, x)) ξ := by
  intro k
  rw [inverse_fourier_reflected_join k
    (fun s ↦ (tsupport_localizedJoinKernel_slice_subset ρ hρc hh hc hcs s).trans hρ)]
  by_cases ht : t ∈ T
  · have he : (fun x ↦ k.toFun (t, x)) = fun x ↦ joinPhysicalKernelFamily ρ h δ (t, x) := by
      funext x
      have hct : c t = 1 := interior_subset (hone ht)
      change (localizedJoinKernel ρ hρc hh hc hcs).toFun (t, x) = _
      rw [localizedJoinKernel_apply, hct, Complex.ofReal_one, one_mul]
    rw [he, join_low_symbol_eq ρ h δ (t, ξ),
      joinLowSymbol_eq_fourier_joinPhysicalKernelFamily ρ hh (t, ξ) (hlate t ht)]
  · have hz : (fun x ↦ f.val (t, x)) = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (hTf ⟨(t, x), hm, rfl⟩))
    rw [hz, Real.fourierInv_eq']
    simp only [Pi.zero_apply, smul_zero, integral_zero, mul_zero]

/-- The source tested against the reflected low kernel is the low-source
pairing of JoinWaveSelection, with the source reconstructed from its
square-integrable order-minus-one profile. -/
theorem joinLow_source_test_pairing {a h δ r : ℝ} (hh : 0 < h)
    (ρ : 𝓢(Space, ℂ)) (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (hρc : HasCompactSupport (ρ : Space → ℂ)) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hcs : tsupport c ⊆ joinAdmissibleTimes h δ)
    (f : Tests) {T : Set ℝ} (hTf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T)
    (hlate : ∀ t ∈ T, 1 < Real.log (sourceScheduleScale h δ t)⁻¹)
    (hone : T ⊆ interior {t | c t = 1})
    {F : ST → ℂ} {G : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hG : ∀ᵐ t ∂ν[a], G t =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile F (t, ξ))
    {H : ℝ → ℝ} {W : ST → ℝ} (hH : Measurable H) (hW : Measurable W)
    {C : ℝ} (hC : 0 < C) (hlo : ∀ᵐ q ∂μ[a], C ≤ sourceTimeWeight H q.1 * W q)
    (hF : MemLp (sourceX0Profile H W F) 2 μ[a]) :
    let k := localizedJoinKernel ρ hρc hh hc hcs
    let g := J[k] f
    let p := fun q : ST ↦ conj (g.val q)
    let hp : ContDiff ℝ ∞ p := contDiff_weightedPhysicalTest_conj g.property.1
    let hpc := hasCompactSupport_weightedPhysicalTest_conj g.property.2
    Integrable (physicalHnegOneTest G hp hpc) ν[a] ∧
      (∫ t, physicalHnegOneTest G hp hpc t ∂ν[a]) =
        joinWaveSelectionPairing a (fun q ↦ conj (f.val q))
          (fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * F q) := by
  intro k g p hp hpc
  have hi := joinWaveSelection_integrable_sourcePairing hH hW hC hlo hF hp hpc
  rw [join_low_tail_prod] at hi
  have hphys := integral_fourier_eq_physicalHnegOneTest hp hpc hG
    (show Integrable (fun z ↦ F z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2))
      ((ν[a]).prod volume) from hi)
  refine ⟨hphys.1, hphys.2.symm.trans ?_⟩
  rw [joinWaveSelectionPairing, join_low_tail_prod]
  apply integral_congr_ae
  exact ae_of_all _ fun z ↦ by
    change F z * conj (𝓕 (fun x ↦ conj (g.val (z.1, x))) z.2) =
      (localizedJoinSymbol ρ h δ z.1 z.2 * F z) *
        conj (𝓕 (fun x ↦ conj (f.val (z.1, x))) z.2)
    rw [← inverse_fourier_conj, ← inverse_fourier_conj]
    simp only [starRingEnd_self_apply]
    rw [localized_join_inverse_fourier hh ρ hρ hρc hc hcs f hTf hlate hone]
    ac_rfl

private theorem reflected_join_eq_physical {h δ : ℝ} (hh : 0 < h)
    (ρ : 𝓢(Space, ℂ)) (hρc : HasCompactSupport (ρ : Space → ℂ))
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hcs : tsupport c ⊆ joinAdmissibleTimes h δ)
    (f : Tests) {T : Set ℝ} (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T)
    (hone : T ⊆ interior {t | c t = 1}) :
    (J[localizedJoinKernel ρ hρc hh hc hcs] f : ST → ℂ) =
      joinSpacetimeTest (fun t x ↦ joinPhysicalKernelFamily ρ h δ (t, -x)) f := by
  funext z
  apply integral_congr_ae
  exact ae_of_all _ fun y ↦ by
    change (localizedJoinKernel ρ hρc hh hc hcs).toFun (z.1, -y) *
        f.val (z.1, z.2 - y) =
      joinPhysicalKernelFamily ρ h δ (z.1, -y) * f.val (z.1, z.2 - y)
    by_cases ht : z.1 ∈ T
    · have hz : c z.1 = 1 := interior_subset (hone ht)
      rw [localizedJoinKernel_apply, hz, Complex.ofReal_one, one_mul]
    · have hz : f.val (z.1, z.2 - y) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (hf ⟨_, hm, rfl⟩))
      rw [hz, mul_zero, mul_zero]

private theorem closedBall_add_subset_ball (x : Space) {r R₁ R₂ : ℝ} (hR : r + R₁ < R₂) :
    Metric.closedBall (0 : Space) r + Metric.closedBall x R₁ ⊆ Metric.ball x R₂ := by
  rintro _ ⟨y, hy, z, hz, rfl⟩
  rw [Metric.mem_ball]
  have hy' : ‖y‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hz' : ‖z - x‖ ≤ R₁ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  rw [dist_eq_norm, add_sub_assoc]
  exact (norm_add_le _ _).trans_lt ((add_le_add hy' hz').trans_lt hR)

/-- The tested equation for the physical low convolution on the inner ball.
The left side acts by kernel duality on the scalar transpose test. The source
is the low Fourier pairing and the error is the physical weak commutator with
the input cutoff. The larger ball is used only for the given weak equation. -/
theorem joinLow_test_equation_on_ball {a h δ r R₁ R₂ : ℝ} (hh : 0 < h)
    (hr : 0 ≤ r) (hR : r + R₁ < R₂) (x₀ : Space)
    (ρ : 𝓢(Space, ℂ)) (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (T₁ T₂ : JoinDifferentialOperator) {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U)
    {w F : ST → ℂ} {G : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hw : LocallyIntegrable w μ[a])
    (hG : ∀ᵐ t ∂ν[a], G t =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile F (t, ξ))
    {H : ℝ → ℝ} {W : ST → ℝ} (hH : Measurable H) (hW : Measurable W)
    {C : ℝ} (hC : 0 < C) (hlo : ∀ᵐ q ∂μ[a], C ≤ sourceTimeWeight H q.1 * W q)
    (hF : MemLp (sourceX0Profile H W F) 2 μ[a])
    (hweak : ∀ g : Tests, tsupport (g : ST → ℂ) ⊆ Ioi a ×ˢ Metric.ball x₀ R₂ →
      (∫ q, w q * (joinScalarOperator T₁ T₂ hU).transpose.apply g q ∂μ[a]) =
        ∫ t, physicalHnegOneTest G (contDiff_weightedPhysicalTest_conj g.property.1)
          (hasCompactSupport_weightedPhysicalTest_conj g.property.2) t ∂ν[a])
    {χ₁ : Space → ℂ}
    (hχ₁ : ∀ x ∈ Metric.closedBall x₀ R₁, ∀ y ∈ Metric.closedBall x (2 * r), χ₁ y = 1)
    (f : Tests) (hf : tsupport (f : ST → ℂ) ⊆ Ioi a ×ˢ Metric.closedBall x₀ R₁)
    (hlate : ∀ t ∈ Ioi a, 1 < Real.log (sourceScheduleScale h δ t)⁻¹) :
    let L := joinScalarOperator T₁ T₂ hU
    let K := fun t x ↦ joinPhysicalKernelFamily ρ h δ (t, x)
    (∫ q, w q * joinSpacetimeTest (fun t x ↦ K t (-x)) (L.transpose.apply f) q ∂μ[a]) =
      joinWaveSelectionPairing a (fun q ↦ conj (f.val q))
        (fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * F q) +
      L.weakJoinCommutator K (fun q ↦ χ₁ q.2 * w q) f := by
  intro L K
  let T := Prod.fst '' tsupport (f : ST → ℂ)
  have hT : IsCompact T := f.property.2.image continuous_fst
  have hTa : T ⊆ Ioi a := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hf hq).1
  have hTlate : ∀ t ∈ T, 1 < Real.log (sourceScheduleScale h δ t)⁻¹ :=
    fun t ht ↦ hlate t (hTa ht)
  have hTA : T ⊆ joinAdmissibleTimes h δ := by
    intro t ht
    have hpos : 0 < sourceScheduleScale h δ t := mul_pos hh (Real.exp_pos _)
    exact ⟨hpos, (one_lt_inv₀ hpos).mp
      ((Real.log_pos_iff (inv_nonneg.mpr hpos.le)).mp (zero_lt_one.trans (hTlate t ht)))⟩
  obtain ⟨c, hc, _, _, hcs, hone⟩ := exists_join_time_cutoff hT hTA
  have hρc : HasCompactSupport (ρ : Space → ℂ) :=
    (isCompact_closedBall (0 : Space) r).of_isClosed_subset (isClosed_tsupport _) hρ
  let k := localizedJoinKernel ρ hρc hh hc hcs
  have hk : ∀ t, tsupport (fun x ↦ k.toFun (t, x)) ⊆ Metric.closedBall 0 r :=
    fun t ↦ (tsupport_localizedJoinKernel_slice_subset ρ hρc hh hc hcs t).trans hρ
  have hK : ∀ t, tsupport (K t) ⊆ Metric.closedBall 0 r :=
    fun t ↦ (tsupport_joinPhysicalKernelFamily_slice_subset ρ h δ t).trans hρ
  have hfT : tsupport (f : ST → ℂ) ⊆ T ×ˢ Metric.closedBall x₀ R₁ :=
    fun q hq ↦ ⟨⟨q, hq, rfl⟩, (hf hq).2⟩
  let g := J[k] f
  have hg := tsupport_reflected_join k f hT.isClosed (isCompact_closedBall x₀ R₁) hk hfT
  have hg₂ : tsupport (g : ST → ℂ) ⊆ Ioi a ×ˢ Metric.ball x₀ R₂ :=
    fun q hq ↦ ⟨hTa (hg hq).1, closedBall_add_subset_ball x₀ hR (hg hq).2⟩
  have hsrc := (joinLow_source_test_pairing hh ρ hρ hρc hc hcs f
    (T := T) subset_rfl hTlate hone hG hH hW hC hlo hF).2
  have hbase := (hweak g hg₂).trans hsrc
  let u := spacetimeFieldPairing hw
  have hcomm : L.weakBracket k u f = L.weakJoinCommutator K w f := by
    rw [JoinDifferentialOperator.weakBracket_apply]
    change (∫ q, w q * (L.bracketOnTests k f : ST → ℂ) q ∂μ[a]) = _
    have he := L.bracketOnTests_eq_of_time_support k f (T := T) subset_rfl
      (q := fun z ↦ K z.1 z.2) (fun t ht y ↦ by
        have hz : c t = 1 := interior_subset (hone ht)
        change (localizedJoinKernel ρ hρc hh hc hcs).toFun (t, y) = _
        rw [localizedJoinKernel_apply, hz, Complex.ofReal_one, one_mul])
    have hm : μ[a] = (volume : Measure ST).restrict (Ioi a ×ˢ univ) := by
      rw [join_low_tail_prod, Measure.volume_eq_prod ℝ Space, ← Measure.prod_restrict,
        Measure.restrict_univ]
    rw [he, JoinDifferentialOperator.weakJoinCommutator, hm]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    apply mul_eq_zero_of_right
    apply image_eq_zero_of_notMem_tsupport
    intro hq'
    exact hq ⟨hTa ((L.tsupport_joinCommutatorTest_subset hT.isClosed
      (isCompact_closedBall x₀ R₁) hK hfT hq').1), mem_univ _⟩
  have hcut := L.weakJoinCommutator_cutoff_eq (w := w) hr hT.isClosed
    (isCompact_closedBall x₀ R₁) hK hfT hχ₁
  have htrans := L.transpose.tsupport_apply_subset f
  have hfadj : Prod.fst '' tsupport (L.transpose.onTests f : ST → ℂ) ⊆ T := by
    rw [JoinDifferentialOperator.onTests_apply]
    exact image_mono htrans
  have hleft := reflected_join_eq_physical hh ρ hρc hc hcs _ hfadj hone
  rw [JoinDifferentialOperator.onTests_apply] at hleft
  have hp : u (L.transpose.onTests g) =
      joinWaveSelectionPairing a (fun q ↦ conj (f.val q))
        (fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * F q) := by
    change (∫ q, w q * (L.transpose.onTests g : ST → ℂ) q ∂μ[a]) = _
    rw [JoinDifferentialOperator.onTests_apply]
    exact hbase
  have hdiff : L.weakBracket k u f =
      u (J[k] (L.transpose.onTests f)) - u (L.transpose.onTests g) := rfl
  calc
    _ = u (J[k] (L.transpose.onTests f)) := by
      exact congrArg (fun ψ : ST → ℂ ↦ ∫ q, w q * ψ q ∂μ[a]) hleft.symm
    _ = u (L.transpose.onTests g) + L.weakBracket k u f := by
      rw [hdiff, add_comm, sub_add_cancel]
    _ = _ := by rw [hp, hcomm, hcut]

end NLW
