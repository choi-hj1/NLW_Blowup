module

public import NLW.Acoustic.GraphJoinBranches
public import NLW.Acoustic.GraphTestRealization
public import NLW.Scalar.TemporalAssembled

import NLW.Scalar.JoinWaveCutoffVelocity

/-! # Weak time realization of the graph join

The backward graph supplies the terminal velocity. The temporal Sobolev
curve supplies the low velocity, including the time jet of the low symbol.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "Tests" => spacetimeTests Space
local notation "λ₀" => japaneseBracket
local notation "Dt" => backwardWavePhysicalTimeDerivative

private theorem graphJoin_time_tail_prod (a : ℝ) :
    backwardSourceMeasure a = (ν[a]).prod (volume : Measure Space) :=
  (backwardSourceMeasure_eq_sourceTailMeasure a).trans rfl

private theorem graphJoin_ae_slices {a : ℝ} {p r : ST → ℂ}
    (h : p =ᵐ[backwardSourceMeasure a] r) :
    ∀ᵐ s ∂ν[a], ∀ᵐ ξ ∂(volume : Measure Space), p (s, ξ) = r (s, ξ) := by
  rw [graphJoin_time_tail_prod] at h
  exact Measure.ae_ae_of_ae_prod h

private theorem graphJoin_inverse_test_swap {v p : Space → ℂ}
    (hv : Integrable v) (hp : Integrable p) :
    (∫ x, 𝓕⁻ v x * p x) = ∫ ξ, v ξ * 𝓕⁻ p ξ := by
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -innerₗ Space) Real.continuous_fourierChar continuous_inner.neg hv hp
  have hsym : (-innerₗ Space).flip = -innerₗ Space := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  rw [hsym] at he
  change (∫ ξ, 𝓕⁻ v ξ • p ξ) = ∫ x, v x • 𝓕⁻ p x at he
  simpa only [smul_eq_mul] using he

private theorem graphJoin_inverse_conj (f : Space → ℂ) (ξ : Space) :
    𝓕⁻ (fun x ↦ conj (f x)) ξ = conj (𝓕 f ξ) := by
  rw [Real.fourierInv_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    simp only [smul_eq_mul, ← Complex.exp_conj, Complex.ofReal_neg, neg_mul,
      map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]

private theorem graphJoin_test_integral_eq_pairing {a : ℝ} {q : ℝ → Space → ℂ}
    (hq₂ : MemLp (uncurry q) 2 (backwardSourceMeasure a))
    (hq₁ : ∀ᵐ s ∂ν[a], Integrable (q s))
    (f : Tests) :
    joinWaveSelectionPairing a (fun x ↦ conj (f.val x)) (uncurry q) =
      ∫ s, (∫ x, 𝓕⁻ (q s) x * f.val (s, x)) ∂ν[a] := by
  have hi := joinWaveSelection_integrable_fieldPairing
    (contDiff_weightedPhysicalTest_conj f.property.1)
    (hasCompactSupport_weightedPhysicalTest_conj f.property.2) hq₂
  rw [graphJoin_time_tail_prod] at hi
  rw [joinWaveSelectionPairing, graphJoin_time_tail_prod, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hq₁] with s hs
  symm
  refine (graphJoin_inverse_test_swap hs (joinSpatialTestSlice f s).integrable).trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun ξ ↦ by
    simp only [RCLike.inner_apply, backwardWaveSpatialFourier, uncurry_apply_pair]
    have htest : (fun x ↦ conj (conj (f.val (s, x)))) =
        (joinSpatialTestSlice f s : Space → ℂ) :=
      funext fun x ↦ starRingEnd_self_apply (f.val (s, x))
    rw [← graphJoin_inverse_conj, htest]

private theorem graphJoin_order_three_slice {a : ℝ} {u : ST → ℂ} (hu : Measurable u)
    (h₃ : MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • u x) 2 (backwardSourceMeasure a)) :
    ∀ᵐ s ∂ν[a], Integrable (fun ξ ↦ u (s, ξ)) := by
  rw [graphJoin_time_tail_prod] at h₃
  have hm : Measurable (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • u x) :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const _).smul hu
  filter_upwards [((memLp_two_prod_iff_slice hm).mp h₃).1] with s hs
  apply integrable_fourier_of_memLp_japaneseBracket_cube_weighted
  simpa only [show (3 : ℤ) = ((3 : ℕ) : ℤ) by decide, zpow_natCast] using hs

private theorem graphJoin_symbol_slice {h δ s : ℝ} (hh : 0 < h)
    (ρ : 𝓢(Space, ℂ)) (hρ : HasCompactSupport (ρ : Space → ℂ))
    (hs : 1 < Real.log (sourceScheduleScale h δ s)⁻¹) :
    ∃ p dp : 𝓢(Space, ℂ), (∀ ξ, p ξ = joinLowSymbol ρ h δ (s, ξ)) ∧
      (∀ ξ, dp ξ = joinLowSymbolDt ρ h δ (s, ξ)) := by
  have hp : 0 < sourceScheduleScale h δ s := mul_pos hh (Real.exp_pos _)
  have hA : s ∈ joinAdmissibleTimes h δ :=
    ⟨hp, (one_lt_inv₀ hp).mp
      ((Real.log_pos_iff (inv_nonneg.mpr hp.le)).mp (zero_lt_one.trans hs))⟩
  obtain ⟨c, hc, _, _, hcs, hone⟩ :=
    exists_join_time_cutoff (isCompact_singleton (x := s)) (singleton_subset_iff.mpr hA)
  let k := localizedJoinKernel ρ hρ hh hc hcs
  obtain ⟨K, hK, hKz⟩ := k.common_tsupport_dt_dt (isCompact_singleton (x := s))
  have hks := hKz s (mem_singleton s)
  let p (l : CompactTimeKernel Space) (hl : tsupport (fun x ↦ l.toFun (s, x)) ⊆ K) :
      𝓢(Space, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := fun x ↦ l.toFun (s, x))
      (hK.of_isClosed_subset (isClosed_tsupport _) hl)
      (l.contDiff.comp (contDiff_const.prodMk contDiff_id))
  refine ⟨𝓕 (p k hks.1), 𝓕 (p k.dt hks.2.1), ?_, ?_⟩
  · intro ξ
    rw [SchwartzMap.fourier_coe]
    exact (fourier_localizedJoinKernel_first_jet ρ hρ hh hc hcs hs
      (mem_interior_iff_mem_nhds.mp (hone (mem_singleton s))) ξ).1
  · intro ξ
    rw [SchwartzMap.fourier_coe]
    exact (fourier_localizedJoinKernel_first_jet ρ hρ hh hc hcs hs
      (mem_interior_iff_mem_nhds.mp (hone (mem_singleton s))) ξ).2

private theorem graphJoin_slice_mul_integrable {p : Space → ℂ} (hp : Integrable p)
    (f : 𝓢(Space, ℂ)) : Integrable (fun ξ ↦ p ξ * f ξ) :=
  hp.mul_bdd f.continuous.aestronglyMeasurable (ae_of_all _ (f.norm_le_seminorm ℝ))

private theorem graphJoin_cutoff_slice_inverse (ψ : 𝓢(Space, ℂ)) {s : ℝ}
    {p : ST → ℂ} {q : Space → ℂ} (hp : Integrable (fun ξ ↦ p (s, ξ)))
    (hq : q =ᵐ[volume] fun ξ ↦ joinRegularCutoff ψ p (s, ξ)) :
    Integrable q ∧ ∀ x, 𝓕⁻ q x = ψ x * 𝓕⁻ (fun ξ ↦ p (s, ξ)) x := by
  refine ⟨(integrable_complexConvolution (𝓕 ψ : 𝓢(Space, ℂ)).integrable hp).congr hq.symm, ?_⟩
  intro x
  exact (Real.fourierInv_congr_ae hq x).trans (fourierInv_scalarSpatialCutoffFourier ψ hp x)

private theorem graphJoin_cutoff_test_slice (ψ : 𝓢(Space, ℂ)) {s : ℝ}
    {p : ST → ℂ} {q : Space → ℂ} (hp : Integrable (fun ξ ↦ p (s, ξ)))
    (hq : q =ᵐ[volume] fun ξ ↦ joinRegularCutoff ψ p (s, ξ)) (f : Tests) :
    (∫ x, 𝓕⁻ q x * f.val (s, x)) =
      ∫ ξ, p (s, ξ) *
        (𝓕⁻ (joinSpatialTestSlice (joinTestMul (ψ.smooth'.comp contDiff_snd) f) s) :
          𝓢(Space, ℂ)) ξ := by
  obtain ⟨_, hInv⟩ := graphJoin_cutoff_slice_inverse ψ hp hq
  let g := joinSpatialTestSlice (joinTestMul (ψ.smooth'.comp contDiff_snd) f) s
  rw [SchwartzMap.fourierInv_coe, ← graphJoin_inverse_test_swap hp g.integrable]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    change 𝓕⁻ q x * f.val (s, x) = _ * (ψ x * f.val (s, x))
    rw [hInv, mul_left_comm, mul_assoc]

private theorem graphJoin_low_slices {h δ s : ℝ} (hh : 0 < h)
    (ρ : 𝓢(Space, ℂ)) (hρ : HasCompactSupport (ρ : Space → ℂ))
    (hs : 1 < Real.log (sourceScheduleScale h δ s)⁻¹)
    {W V : L²} {w dw : ST → ℂ}
    (hw : W =ᵐ[volume] fun ξ ↦ w (s, ξ))
    (hdw : V =ᵐ[volume] fun ξ ↦ (λ₀ ξ)⁻¹ • dw (s, ξ)) :
    Integrable (fun ξ ↦ joinLowSymbol ρ h δ (s, ξ) * w (s, ξ)) ∧
    Integrable (fun ξ ↦ joinLowSymbol ρ h δ (s, ξ) * dw (s, ξ)) ∧
    Integrable (fun ξ ↦ joinLowSymbolDt ρ h δ (s, ξ) * w (s, ξ)) ∧
    (∀ᵐ ξ ∂(volume : Measure Space), (λ₀ ξ : ℂ) * V ξ = dw (s, ξ)) := by
  obtain ⟨p, dp, hp, hdp⟩ := graphJoin_symbol_slice hh ρ hρ hs
  have hmul : ∀ᵐ ξ ∂(volume : Measure Space), (λ₀ ξ : ℂ) * V ξ = dw (s, ξ) := by
    filter_upwards [hdw] with ξ hξ
    rw [hξ, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (japaneseBracket_pos ξ).ne'), one_mul]
  have hb : Function.HasTemperateGrowth (fun ξ : Space ↦ (λ₀ ξ : ℂ)) := by
    have hreal : Function.HasTemperateGrowth (fun ξ : Space ↦ λ₀ ξ) := by
      simp_rw [japaneseBracket, Real.sqrt_eq_rpow]
      fun_prop
    exact Complex.hasTemperateGrowth_ofReal.comp hreal
  let pV := SchwartzMap.smulLeftCLM ℂ (fun ξ : Space ↦ (λ₀ ξ : ℂ)) p
  have hint (g : 𝓢(Space, ℂ)) (F : L²) :
      Integrable (fun ξ ↦ g ξ * F ξ) :=
    (g.memLp 2 (by norm_num) (volume : Measure Space)).integrable_mul (Lp.memLp F)
  refine ⟨(hint p W).congr
    (hw.mono fun ξ hξ ↦ by
      change p ξ * W ξ = joinLowSymbol ρ h δ (s, ξ) * w (s, ξ)
      rw [hp, hξ]), ?_,
    (hint dp W).congr
      (hw.mono fun ξ hξ ↦ by
        change dp ξ * W ξ = joinLowSymbolDt ρ h δ (s, ξ) * w (s, ξ)
        rw [hdp, hξ]), hmul⟩
  refine (hint pV V).congr ?_
  filter_upwards [hmul] with ξ hξ
  rw [SchwartzMap.smulLeftCLM_apply_apply hb, smul_eq_mul, mul_comm (λ₀ ξ : ℂ), mul_assoc, hp, hξ]

private theorem graphJoin_Dt_ofReal {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Dt (fun x ↦ (φ x : ℂ)) = fun x ↦ (spacetimeBasisPartial 0 φ x : ℂ) := by
  funext x
  change fderiv ℝ (Complex.ofRealCLM ∘ φ) x (1, 0) = _
  rw [Complex.ofRealCLM.fderiv_comp_left (hφ.differentiable (by simp) x),
    ContinuousLinearMap.comp_apply, spacetimeBasisPartial, spacetimeBasisDirection_zero]
  rfl

section Backward

variable {a h δ : ℝ} {A t : ℕ → ℝ}
  (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (hAn : ∀ i, 0 ≤ A i)
  (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
  (ha : 0 ≤ a) (hlog : Real.log h / δ < a)
  {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
  (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
  (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
  {G : L[a] →L[ℝ] (L[a] × L[a])}
  (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
    (backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht hA hlog z,
      (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA hlog z,
        backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA hlog z)))) =
    (fun y ↦ G y).graph)
  (y : L[a])

local notation "U" => backwardWaveWeight h δ (100 * δ) A t
local notation "Z" => backwardDecode U 0 (@Prod.fst L[a] L[a] (G y))
local notation "DZ" => backwardDecode U 1 (@Prod.snd L[a] L[a] (G y))

include ht hA in
private theorem graphJoin_backward_measurable (j : ℤ) (g : L[a]) :
    Measurable (backwardDecode U j g) :=
  (measurable_backwardTotalWeight (loss := j) fun p _ ↦
    measurable_backwardWaveWeight ht hA p.2).inv.smul (Lp.stronglyMeasurable g).measurable

include hs hAn hh hδ ht hA ha hlog in
private theorem graphJoin_backward_order_three_decode
    (hlate : ∀ s ∈ Ioi a, 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹) :
    MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • Z x) 2 (backwardSourceMeasure a) ∧
    MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • DZ x) 2 (backwardSourceMeasure a) := by
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure
    (γ := 100 * δ) (A := A) (t := t) hh hδ hlog
  obtain ⟨hz, hdz, _⟩ := backwardDecode_d4_memLp_and_lpNorm_le
    (fun p _ ↦ measurable_backwardWaveWeight ht hA p.2) hpos (G y)
  exact graphJoin_backward_order_three hs hAn hh ht hδ ha hlate
    (graphJoin_backward_measurable ht hA 0 (Prod.fst (G y)))
    (graphJoin_backward_measurable ht hA 1 (Prod.snd (G y))) hz hdz

include hs hAn hh hδ ht hA ha hlog b hB hd hsym hgraph in
/-- The actual exterior cutoff of the decoded backward pair satisfies the
terminal weak time identity on smooth compactly supported interior tests. -/
theorem graphJoin_localized_terminal_time
    (hlate : ∀ s ∈ Ioi a, 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹)
    (ψ : 𝓢(Space, ℂ)) {φ : ST → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ Ioi a ×ˢ (univ : Set Space)) :
    joinWaveSelectionPairing a (Dt φ) (joinRegularCutoff ψ Z) =
      -joinWaveSelectionPairing a φ (joinRegularCutoff ψ DZ) :=
  graphJoin_localized_backward_time hs hAn hh hδ ht hA ha hlog hlate
    b hB hd hsym hgraph y ψ hφ hc hφsupp

include hs hAn hh hδ ht hA ha hlog b hB hd hsym hgraph in
/-- The localized terminal displacement and velocity satisfy the physical weak
time equation on real compact interior tests. Both fields use the same
backward inverse and the same exterior spatial cutoff. -/
theorem graphJoin_localized_terminal_time_real
    (hlate : ∀ s ∈ Ioi a, 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹)
    (ψ : 𝓢(Space, ℂ)) {φ : ST → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ Ioi a ×ˢ (univ : Set Space)) :
    (∫ x, realSpatialJet (scalarSpatialCutoffFourier ψ Z) [] x * spacetimeBasisPartial 0 φ x) =
      -(∫ x, realSpatialJet (scalarSpatialCutoffFourier ψ DZ) [] x * φ x) := by
  obtain ⟨hz₃, hdz₃⟩ :=
    graphJoin_backward_order_three_decode hs hAn hh hδ ht hA ha hlog y hlate
  have hcut {v : ST → ℂ} (hv : Measurable v)
      (hv₃ : MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • v x) 2 (backwardSourceMeasure a)) :
      Measurable (uncurry (scalarSpatialCutoffFourier ψ v)) ∧
      MemLp (uncurry (scalarSpatialCutoffFourier ψ v)) 2 (backwardSourceMeasure a) ∧
      (∀ᵐ s ∂ν[a], Integrable (scalarSpatialCutoffFourier ψ v s)) := by
    have hm := measurable_scalarSpatialCutoffFourier ψ hv
    have hw : MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) •
        scalarSpatialCutoffFourier ψ v x.1 x.2) 2 (backwardSourceMeasure a) := by
      rw [graphJoin_time_tail_prod] at hv₃ ⊢
      exact memLp_scalarSpatialCutoffFourier ψ hv 3 hv₃
    refine ⟨hm, hw.mono hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_),
      graphJoin_order_three_slice hm hw⟩
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos x.2).le _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_japaneseBracket x.2))
  obtain ⟨hzm, hz₂, hz₁⟩ := hcut (graphJoin_backward_measurable ht hA 0 (G y).1) hz₃
  obtain ⟨hdzm, hdz₂, hdz₁⟩ := hcut (graphJoin_backward_measurable ht hA 1 (G y).2) hdz₃
  have hdφ : ContDiff ℝ ∞ (spacetimeBasisPartial 0 φ) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hdφc := hc.fderiv_apply ℝ (spacetimeBasisDirection 0)
  have hdφsupp : tsupport (spacetimeBasisPartial 0 φ) ⊆ Ioi a ×ˢ (univ : Set Space) :=
    (tsupport_fderiv_apply_subset ℝ (spacetimeBasisDirection 0)).trans hφsupp
  have hφs : tsupport (fun x ↦ (φ x : ℂ)) ⊆ tsupport φ :=
    tsupport_comp_subset (g := Complex.ofRealCLM) rfl φ
  have he := graphJoin_localized_terminal_time hs hAn hh hδ ht hA ha hlog b hB hd hsym hgraph y
    hlate ψ (φ := fun x ↦ (φ x : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ) (hc.of_isClosed_subset (isClosed_tsupport _) hφs)
    (hφs.trans hφsupp)
  have hp := (joinWaveSelectionPairing_realSpatialJet_integrals hzm hz₂ hz₁ hdφ hdφc hdφsupp).2
  have hdp := (joinWaveSelectionPairing_realSpatialJet_integrals hdzm hdz₂ hdz₁ hφ hc hφsupp).2
  rw [← hp, ← hdp, ← graphJoin_Dt_ofReal hφ]
  change (joinWaveSelectionPairing a (Dt (fun x ↦ (φ x : ℂ))) (joinRegularCutoff ψ Z)).re =
    -(joinWaveSelectionPairing a (fun x ↦ (φ x : ℂ)) (joinRegularCutoff ψ DZ)).re
  simpa only [Complex.neg_re] using congrArg Complex.re he

include hs hAn hh hδ ht hA ha hlog b hB hd hsym hgraph in
/-- The low temporal curve and the decoded backward wave satisfy a single
weak time identity on compact spacetime tests with the actual outer cutoff. -/
theorem graphJoin_full_time_test
    (hlate : ∀ s ∈ Ioi a, 1 < Real.log (sourceScheduleScale h δ s)⁻¹)
    (ρ ψ : 𝓢(Space, ℂ)) (hρ : HasCompactSupport (ρ : Space → ℂ))
    {W W₂ u V : ℝ → L²}
    (hW₂ : W₂ =ᵐ[ν[a]] fun s ↦ backwardBesselLower 2 (W s))
    (hac : ∀ r, a < r → AbsolutelyContinuousOnInterval W₂ a r)
    (hder : ∀ᵐ s ∂ν[a], HasDerivAt W₂ (u s) s)
    (huloc : ∀ r, a < r → MemLp u 2 (volume.restrict (Ioo a r)))
    (hV : ∀ᵐ s ∂ν[a], backwardBesselLower 1 (V s) = u s)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a) :
    let M := joinTestMul (ψ.smooth'.comp contDiff_snd)
    let P := joinLowFourierTestPair (joinLowSymbol ρ h δ) W (M (spacetimeTestDt f))
    let Q := joinLowFourierTestPair (fun x ↦ joinLowSymbol ρ h δ x * (λ₀ x.2 : ℂ)) V (M f)
    let J := joinLowFourierTestPair (joinLowSymbolDt ρ h δ) W (M f)
    let T := fun s ↦ ∫ x, ψ x * 𝓕⁻ (fun ξ ↦ Z (s, ξ)) x * (spacetimeTestDt f).val (s, x)
    let dT := fun s ↦ ∫ x, ψ x * 𝓕⁻ (fun ξ ↦ DZ (s, ξ)) x * f.val (s, x)
    Integrable (fun s ↦ P s + T s) ν[a] ∧
      Integrable (fun s ↦ (Q s + J s) + dT s) ν[a] ∧
      (∫ s, P s + T s ∂ν[a]) = -(∫ s, (Q s + J s) + dT s ∂ν[a]) := by
  obtain ⟨hz, hdz⟩ := graphJoin_backward_order_three_decode hs hAn hh hδ ht hA ha hlog y
    (fun s hs ↦ (hlate s hs).le)
  have hlow := temporal_velocity_join_tests hW₂ hac hder huloc hV
  exact joinWaveCutoffVelocity_joinLow_weak_test_identity hh ρ ψ hρ hlate W V
    (fun p hp ↦ (hlow p hp).1) (fun p hp ↦ (hlow p hp).2.1) (fun p hp ↦ (hlow p hp).2.2)
    (graphJoin_backward_measurable ht hA 0 (Prod.fst (G y)))
    (graphJoin_backward_measurable ht hA 1 (Prod.snd (G y))) hz hdz
    (fun _ hp hpc hps ↦ (graphJoin_backward_pairings hh hδ ht hA hlog b hB hd
      hgraph hsym y hp hpc hps).1) f hf

section Selected

variable (hlate : ∀ s ∈ Ioi a, 1 < Real.log (sourceScheduleScale h δ s)⁻¹)
  (ρ ψ : 𝓢(Space, ℂ)) (hρ : HasCompactSupport (ρ : Space → ℂ))
  {W W₂ u V : ℝ → L²}
  (hW₂ : W₂ =ᵐ[ν[a]] fun s ↦ backwardBesselLower 2 (W s))
  (hac : ∀ r, a < r → AbsolutelyContinuousOnInterval W₂ a r)
  (hder : ∀ᵐ s ∂ν[a], HasDerivAt W₂ (u s) s)
  (huloc : ∀ r, a < r → MemLp u 2 (volume.restrict (Ioo a r)))
  (hV : ∀ᵐ s ∂ν[a], backwardBesselLower 1 (V s) = u s)
  {w dw : ST → ℂ}
  (hw : ∀ᵐ s ∂ν[a], W s =ᵐ[volume] fun ξ ↦ w (s, ξ))
  (hdw : ∀ᵐ s ∂ν[a], V s =ᵐ[volume] fun ξ ↦ (λ₀ ξ)⁻¹ • dw (s, ξ))
  {q dq : ℝ → Space → ℂ}
  (hq : uncurry q =ᵐ[backwardSourceMeasure a]
    joinRegularCutoff ψ (graphJoinUncutPair ρ h δ w dw
      (backwardDecode (backwardWaveWeight h δ (100 * δ) A t) 0 ((G y).1 : L[a]))
      (backwardDecode (backwardWaveWeight h δ (100 * δ) A t) 1 ((G y).2 : L[a]))).1)
  (hdq : uncurry dq =ᵐ[backwardSourceMeasure a]
    joinRegularCutoff ψ (graphJoinUncutPair ρ h δ w dw
      (backwardDecode (backwardWaveWeight h δ (100 * δ) A t) 0 ((G y).1 : L[a]))
      (backwardDecode (backwardWaveWeight h δ (100 * δ) A t) 1 ((G y).2 : L[a]))).2)
  (hq₂ : MemLp (uncurry q) 2 (backwardSourceMeasure a))
  (hdq₂ : MemLp (uncurry dq) 2 (backwardSourceMeasure a))

local notation "P" => (fun x : ST ↦ joinLowSymbol ρ h δ x * w x)
local notation "Q" => (fun x : ST ↦ joinLowSymbol ρ h δ x * dw x)
local notation "J" => (fun x : ST ↦ joinLowSymbolDt ρ h δ x * w x)
local notation "M" => joinTestMul (ψ.smooth'.comp contDiff_snd)

include hs hAn hh hδ ht hA ha hlog hlate hρ hw hdw hq hdq in
private theorem graphJoin_selected_time_slices :
    ∀ᵐ s ∂ν[a], Integrable (q s) ∧ Integrable (dq s) ∧
      (∀ f : Tests, (∫ x, 𝓕⁻ (q s) x * f.val (s, x)) =
        joinLowFourierTestPair (joinLowSymbol ρ h δ) W (M f) s +
          ∫ x, ψ x * 𝓕⁻ (fun ξ ↦ Z (s, ξ)) x * f.val (s, x)) ∧
      ∀ f : Tests, (∫ x, 𝓕⁻ (dq s) x * f.val (s, x)) =
        (joinLowFourierTestPair (fun x ↦ joinLowSymbol ρ h δ x * (λ₀ x.2 : ℂ)) V (M f) s +
          joinLowFourierTestPair (joinLowSymbolDt ρ h δ) W (M f) s) +
          ∫ x, ψ x * 𝓕⁻ (fun ξ ↦ DZ (s, ξ)) x * f.val (s, x) := by
  obtain ⟨hz, hdz⟩ := graphJoin_backward_order_three_decode hs hAn hh hδ ht hA ha hlog y
    (fun s hs ↦ (hlate s hs).le)
  have hz₁ := graphJoin_order_three_slice (graphJoin_backward_measurable ht hA 0 (G y).1) hz
  have hdz₁ := graphJoin_order_three_slice (graphJoin_backward_measurable ht hA 1 (G y).2) hdz
  filter_upwards [graphJoin_ae_slices hq, graphJoin_ae_slices hdq, hw, hdw, hz₁, hdz₁,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := a))]
    with s hqs hdqs hws hdws hzs hdzs hs
  obtain ⟨hP, hQ, hJ, hmul⟩ := graphJoin_low_slices hh ρ hρ (hlate s hs) hws hdws
  have hp : Integrable (fun ξ ↦ (graphJoinUncutPair ρ h δ w dw Z DZ).1 (s, ξ)) :=
    hP.add hzs
  have hp' : Integrable (fun ξ ↦ (graphJoinUncutPair ρ h δ w dw Z DZ).2 (s, ξ)) :=
    (hQ.add hJ).add hdzs
  refine ⟨(graphJoin_cutoff_slice_inverse ψ hp hqs).1,
    (graphJoin_cutoff_slice_inverse ψ hp' hdqs).1, ?_, ?_⟩
  · intro f
    let g := joinSpatialTestSlice (M f) s
    let F : 𝓢(Space, ℂ) := 𝓕⁻ g
    have h₁ : (∫ ξ, P (s, ξ) * F ξ) =
        joinLowFourierTestPair (joinLowSymbol ρ h δ) W (M f) s := by
      exact integral_congr_ae (hws.mono fun ξ hξ ↦ by
        change (joinLowSymbol ρ h δ (s, ξ) * w (s, ξ)) * F ξ =
          (joinLowSymbol ρ h δ (s, ξ) * W s ξ) * F ξ
        rw [hξ])
    have h₂ : (∫ ξ, Z (s, ξ) * F ξ) = ∫ x, ψ x *
        𝓕⁻ (fun ξ ↦ Z (s, ξ)) x * f.val (s, x) := by
      rw [show F = 𝓕⁻ g from rfl, SchwartzMap.fourierInv_coe,
        ← graphJoin_inverse_test_swap hzs g.integrable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        change _ * (ψ x * f.val (s, x)) = _
        ac_rfl)
    rw [graphJoin_cutoff_test_slice ψ (q := q s) hp hqs f]
    change (∫ ξ, (P (s, ξ) + Z (s, ξ)) * F ξ) = _
    simp_rw [add_mul]
    rw [integral_add (graphJoin_slice_mul_integrable hP F)
      (graphJoin_slice_mul_integrable hzs F), h₁, h₂]
  · intro f
    let g := joinSpatialTestSlice (M f) s
    let F : 𝓢(Space, ℂ) := 𝓕⁻ g
    have h₁ : (∫ ξ, Q (s, ξ) * F ξ) =
        joinLowFourierTestPair (fun x ↦ joinLowSymbol ρ h δ x * (λ₀ x.2 : ℂ)) V (M f) s := by
      exact integral_congr_ae (hmul.mono fun ξ hξ ↦ by
        change (joinLowSymbol ρ h δ (s, ξ) * dw (s, ξ)) * F ξ =
          ((joinLowSymbol ρ h δ (s, ξ) * (λ₀ ξ : ℂ)) * V s ξ) * F ξ
        rw [mul_assoc (joinLowSymbol ρ h δ (s, ξ)) (λ₀ ξ : ℂ) (V s ξ), hξ])
    have h₂ : (∫ ξ, J (s, ξ) * F ξ) =
        joinLowFourierTestPair (joinLowSymbolDt ρ h δ) W (M f) s := by
      exact integral_congr_ae (hws.mono fun ξ hξ ↦ by
        change (joinLowSymbolDt ρ h δ (s, ξ) * w (s, ξ)) * F ξ =
          (joinLowSymbolDt ρ h δ (s, ξ) * W s ξ) * F ξ
        rw [hξ])
    have h₃ : (∫ ξ, DZ (s, ξ) * F ξ) = ∫ x, ψ x *
        𝓕⁻ (fun ξ ↦ DZ (s, ξ)) x * f.val (s, x) := by
      rw [show F = 𝓕⁻ g from rfl, SchwartzMap.fourierInv_coe,
        ← graphJoin_inverse_test_swap hdzs g.integrable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        change _ * (ψ x * f.val (s, x)) = _
        ac_rfl)
    rw [graphJoin_cutoff_test_slice ψ (q := dq s) hp' hdqs f]
    change (∫ ξ, (Q (s, ξ) + J (s, ξ) + DZ (s, ξ)) * F ξ) = _
    simp_rw [add_mul]
    have hQF := graphJoin_slice_mul_integrable hQ F
    have hJF := graphJoin_slice_mul_integrable hJ F
    have hsum :
        (∫ ξ, Q (s, ξ) * F ξ + J (s, ξ) * F ξ + DZ (s, ξ) * F ξ) =
          (∫ ξ, Q (s, ξ) * F ξ + J (s, ξ) * F ξ) +
            ∫ ξ, DZ (s, ξ) * F ξ :=
      integral_add (hQF.add hJF) (graphJoin_slice_mul_integrable hdzs F)
    rw [hsum, integral_add hQF hJF, h₁, h₂, h₃]

include hs hAn hh hδ ht hA ha hlog b hB hd hsym hgraph hlate hρ hW₂ hac hder huloc hV
  hw hdw hq hdq hq₂ hdq₂ in
/-- The selected displacement and velocity have the full weak time pairing on
every smooth compact complex test supported in the open time tail. -/
theorem graphJoin_full_time_pairing {φ : ST → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ioi a ×ˢ (univ : Set Space)) :
    joinWaveSelectionPairing a (Dt φ) (uncurry q) =
      -joinWaveSelectionPairing a φ (uncurry dq) := by
  let f : Tests := ⟨fun x ↦ conj (φ x), contDiff_weightedPhysicalTest_conj hφ,
    hasCompactSupport_weightedPhysicalTest_conj hc⟩
  have hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a := by
    rintro _ ⟨x, hx, rfl⟩
    have hsub : tsupport (f : ST → ℂ) ⊆ tsupport φ := by
      apply closure_mono
      intro x hx hzero
      exact hx (by change conj (φ x) = 0; rw [show φ x = 0 from hzero, map_zero])
    exact (hsupp (hsub hx)).1
  have hφeq : (fun x ↦ conj (f.val x)) = φ :=
    funext fun x ↦ starRingEnd_self_apply (φ x)
  have hDφ : (fun x ↦ conj ((spacetimeTestDt f).val x)) = Dt φ := by
    funext x
    have he := congrArg (fun D : ST →L[ℝ] ℂ ↦ D (1, 0))
      (Complex.conjCLE.comp_fderiv (f := φ) (x := x))
    change Dt (fun x ↦ conj (φ x)) x = conj (Dt φ x) at he
    change conj (Dt (fun x ↦ conj (φ x)) x) = Dt φ x
    rw [he, starRingEnd_self_apply]
  have hslice := graphJoin_selected_time_slices hs hAn hh hδ ht hA ha hlog y
    hlate ρ ψ hρ hw hdw hq hdq
  have hdis := graphJoin_test_integral_eq_pairing hq₂ (hslice.mono fun _ hs ↦ hs.1)
    (spacetimeTestDt f)
  have hvel := graphJoin_test_integral_eq_pairing hdq₂ (hslice.mono fun _ hs ↦ hs.2.1) f
  rw [hDφ] at hdis
  rw [hφeq] at hvel
  rw [hdis, hvel, integral_congr_ae (hslice.mono fun _ hs ↦ hs.2.2.1 (spacetimeTestDt f)),
    integral_congr_ae (hslice.mono fun _ hs ↦ hs.2.2.2 f)]
  exact (graphJoin_full_time_test hs hAn hh hδ ht hA ha hlog b hB hd hsym hgraph y
    hlate ρ ψ hρ hW₂ hac hder huloc hV f hf).2.2

include hs hAn hh hδ ht hA ha hlog b hB hd hsym hgraph hlate hρ hW₂ hac hder huloc hV
  hw hdw hq hdq hq₂ hdq₂ in
/-- On an interior domain, the physical inverse Fourier field of the selected
velocity is the weak time derivative of the selected displacement. -/
theorem graphJoin_hasWeakSpacetimePartial {D : Set ST}
    (hD : D ⊆ Ioi a ×ˢ (univ : Set Space))
    (hqm : Measurable (uncurry q)) (hdqm : Measurable (uncurry dq))
    (hqL : LocallyIntegrableOn (realSpatialJet q []) D volume)
    (hdqL : LocallyIntegrableOn (realSpatialJet dq []) D volume) :
    HasWeakSpacetimePartialOn D 0 (realSpatialJet q []) (realSpatialJet dq []) := by
  have hslice := graphJoin_selected_time_slices hs hAn hh hδ ht hA ha hlog y
    hlate ρ ψ hρ hw hdw hq hdq
  refine hasWeakSpacetimePartialOn_realSpatialJet_of_joinWaveSelectionPairing hD hqm hdqm
    hq₂ hdq₂ (hslice.mono fun _ hs ↦ hs.1) (hslice.mono fun _ hs ↦ hs.2.1) hqL hdqL ?_
  intro φ hφ hc hφs
  have hφz : ContDiff ℝ ∞ (fun x ↦ (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hsupport : tsupport (fun x ↦ (φ x : ℂ)) ⊆ tsupport φ :=
    tsupport_comp_subset (g := Complex.ofRealCLM) rfl φ
  have hφzc := hc.of_isClosed_subset (isClosed_tsupport _) hsupport
  have he := graphJoin_full_time_pairing hs hAn hh hδ ht hA ha hlog b hB hd hsym hgraph y
    hlate ρ ψ hρ hW₂ hac hder huloc hV hw hdw hq hdq hq₂ hdq₂
    hφz hφzc (hsupport.trans (hφs.trans hD))
  rwa [graphJoin_Dt_ofReal hφ] at he

end Selected

end Backward

end NLW
