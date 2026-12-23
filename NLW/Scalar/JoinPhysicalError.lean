module

public import NLW.Scalar.JoinFullSpectral
public import NLW.Scalar.JoinLowTestEquation
public import NLW.Scalar.JoinErrorOperator
public import NLW.Scalar.JoinOuterCutoff

import NLW.Scalar.BackwardProductTests
import NLW.Scalar.JoinMainLinear
import NLW.Scalar.JoinTruncationBracket
import NLW.Scalar.JoinTruncationTransport
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Physical test pairing of the joining error

Compact time windows suffice for the spectral calculation. The spatial
cutoff on the error acts on the physical test and disappears on its plateau.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap Convolution

namespace NLW

local notation "ST" => ℝ × Space
local notation "Tests" => spacetimeTests Space
local notation "S" => 𝓢(Space, ℂ)
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "ν[" a "]" => Measure.restrict (volume : Measure ℝ) (Ioi a)
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "νT[" T "]" => Measure.restrict (volume : Measure ℝ) T
local notation "μT[" T "]" => Measure.prod (νT[T]) dx
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))

private theorem join_physical_error_tail_eq (a : ℝ) : μ[a] = μT[Ioi a] := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]

private theorem join_physical_error_window_eq {a : ℝ} {T : Set ℝ}
    (hT : MeasurableSet T) (hTa : T ⊆ Ioi a) :
    μT[T] = (μ[a]).restrict (T ×ˢ (univ : Set Space)) := by
  rw [join_physical_error_tail_eq, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict hT, inter_eq_left.mpr hTa]

private theorem join_physical_error_volume_eq (T : Set ℝ) :
    μT[T] = (volume : Measure ST).restrict (T ×ˢ univ) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem join_physical_error_integral_window {T : Set ℝ} {a : ℝ}
    (hT : MeasurableSet T) (hTa : T ⊆ Ioi a) {g : ST → ℂ}
    (hg : ∀ q, q.1 ∉ T → g q = 0) :
    (∫ q, g q ∂μT[T]) = ∫ q, g q ∂μ[a] := by
  rw [join_physical_error_window_eq hT hTa]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦
    hg q (fun ht ↦ hq ⟨ht, mem_univ _⟩)

private theorem join_fourier_test_zero_off_window {T : Set ℝ} {f : Tests}
    (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) {q : ST} (hq : q.1 ∉ T) :
    joinSpacetimeFourierTest f q = 0 := by
  have hz : joinSpatialTestSlice f q.1 = 0 := by
    ext x
    change f.val (q.1, x) = 0
    exact image_eq_zero_of_notMem_tsupport (fun hx ↦ hq (hf ⟨(q.1, x), hx, rfl⟩))
  rw [joinSpacetimeFourierTest, hz, fourierInv_zero, zero_apply]

private theorem join_fourier_test_conj (f : Tests) (q : ST) :
    joinSpacetimeFourierTest f q =
      conj (backwardWaveSpatialFourier (fun z ↦ conj (f.val z)) q) := by
  rw [joinSpacetimeFourierTest, SchwartzMap.fourierInv_coe]
  change 𝓕⁻ (fun x ↦ f.val (q.1, x)) q.2 = conj (𝓕 (fun x ↦ conj (f.val (q.1, x))) q.2)
  rw [Real.fourierInv_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    simp only [smul_eq_mul, ← Complex.exp_conj, Complex.ofReal_neg, neg_mul,
      map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg,
      starRingEnd_self_apply]

private theorem join_error_pairing_bilinear (a : ℝ) (f : Tests) (E : ST → ℂ) :
    joinWaveSelectionPairing a (fun q ↦ conj (f.val q)) E =
      ∫ q, joinSpacetimeFourierTest f q * E q ∂μ[a] := by
  unfold joinWaveSelectionPairing
  apply integral_congr_ae
  exact ae_of_all _ fun q ↦ by
    dsimp only
    rw [join_fourier_test_conj, RCLike.inner_apply, mul_comm]

private theorem join_error_pair_integrable {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    {E : ST → ℂ} (hE : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ • E q) 2 (ν.prod dx))
    (f : Tests) : Integrable (fun q ↦ joinSpacetimeFourierTest f q * E q) (ν.prod dx) := by
  refine ((memLp_joinSpacetimeFourierTest (ν := ν) 1 f).integrable_mul hE).congr
    (ae_of_all _ fun q ↦ ?_)
  change (((japaneseBracket q.2 ^ (1 : ℤ) : ℝ) : ℂ) * joinSpacetimeFourierTest f q) *
    ((japaneseBracket q.2)⁻¹ • E q) = _
  rw [zpow_one, Complex.real_smul, mul_mul_mul_comm, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (japaneseBracket_pos _).ne', Complex.ofReal_one, one_mul]

/-- On the cutoff plateau, the outer convolution leaves the tested error
unchanged. Both profiles can have spatial order minus one. -/
theorem joinWaveSelection_pairing_joinOuterCutoff_on_plateau {a : ℝ}
    (χ : S) (f : Tests) (hχ : ∀ q ∈ tsupport (f : ST → ℂ), χ q.2 = 1)
    {E : ST → ℂ}
    (hpre : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ • E q) 2 μ[a])
    (hpost : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ • joinOuterCutoff χ E q) 2 μ[a]) :
    joinWaveSelectionPairing a (fun q ↦ conj (f.val q)) (joinOuterCutoff χ E) =
      joinWaveSelectionPairing a (fun q ↦ conj (f.val q)) E := by
  rw [join_physical_error_tail_eq] at hpre hpost
  have hm : AEStronglyMeasurable E (μT[Ioi a]) := by
    have h := (lipschitzWith_japaneseBracket.continuous.measurable.comp (measurable_snd : Measurable (Prod.snd : ST → Space)))
    refine (h.aestronglyMeasurable.smul hpre.aestronglyMeasurable).congr (ae_of_all _ fun q ↦ ?_)
    exact smul_inv_smul₀ (japaneseBracket_pos q.2).ne' _
  let E₀ := hm.mk E
  have hEq := hm.ae_eq_mk
  have heq (u v : ST → ℂ) (h : u =ᵐ[μT[Ioi a]] v) :
      (fun q ↦ (japaneseBracket q.2)⁻¹ • u q) =ᵐ[μT[Ioi a]]
        (fun q ↦ (japaneseBracket q.2)⁻¹ • v q) :=
    h.mono fun q hq ↦ congrArg ((japaneseBracket q.2)⁻¹ • ·) hq
  have hcut := joinOuterCutoff_congr_ae χ hEq
  have hp := hpre.ae_eq (heq _ _ hEq)
  have hq := hpost.ae_eq (heq _ _ hcut)
  rw [join_error_pairing_bilinear, join_error_pairing_bilinear, join_physical_error_tail_eq]
  rw [integral_congr_ae (hcut.mono fun q h ↦ congrArg (joinSpacetimeFourierTest f q * ·) h),
    integral_congr_ae (hEq.mono fun q h ↦ congrArg (joinSpacetimeFourierTest f q * ·) h),
    integral_prod _ (join_error_pair_integrable hq f),
    integral_prod _ (join_error_pair_integrable hp f)]
  have hi := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  apply integral_congr_ae
  filter_upwards [hp.aestronglyMeasurable.prodMk_left,
    ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1] with t hmeas hint
  let p := joinSpatialTestSlice f t
  have hs : MemLp (fun x ↦ (japaneseBracket x)⁻¹ • E₀ (t, x)) 2 dx :=
    (memLp_two_iff_integrable_sq_norm hmeas).mpr hint
  have hmove := (joinOuterCutoff_weak_fourier_product χ p
    (hm.measurable_mk.comp (measurable_const.prodMk measurable_id)) hs).2.2
  have hplateau : SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ p = p := by
    ext x
    rw [SchwartzMap.pairing_apply_apply]
    change χ x * f.val (t, x) = f.val (t, x)
    by_cases hx : (t, x) ∈ tsupport (f : ST → ℂ)
    · rw [hχ _ hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  rw [hplateau] at hmove
  change (∫ x, joinOuterCutoff χ E₀ (t, x) * (𝓕⁻ p : S) x) =
    ∫ x, E₀ (t, x) * (𝓕⁻ p : S) x at hmove
  change (∫ x, (𝓕⁻ p : S) x * joinOuterCutoff χ E₀ (t, x)) = ∫ x, (𝓕⁻ p : S) x * E₀ (t, x)
  simpa only [mul_comm ((𝓕⁻ p : S) _)] using hmove


/-- The main and truncation terms in the joining error before the outer cutoff. -/
@[expose] def joinLowPreCutoffError (ρ : S) (h δ : ℝ)
    (U₁ : I₁ → ST → ℝ) (U₂ : I₂ → ST → ℝ) (b₁ : I₁ → ℝ → ℝ) (b₂ : I₂ → ℝ → ℝ)
    (W V : ST → ℂ) : ST → ℂ :=
  let c₁ := fun i ↦ joinRealCycleDensity (joinT1Monomial i).order (U₁ i) (b₁ i)
  let c₂ := fun i ↦ joinRealCycleDensity (joinT2Monomial i).order (U₂ i) (b₂ i)
  let b := fun i t ↦ joinTransportCoefficientScale i * b₁ i t
  joinMainCommutator h δ c₁ c₂ (fun i t ↦ (b i t : ℂ)) W V +
    joinTruncationCommutator ρ h δ c₁ c₂ b W V

/-- The error operator is the outer spatial convolution of the two pre-cutoff profiles. -/
theorem joinLowError_eq_joinOuterCutoff (χ ρ : S) (h δ : ℝ)
    (U₁ : I₁ → ST → ℝ) (U₂ : I₂ → ST → ℝ) (b₁ : I₁ → ℝ → ℝ) (b₂ : I₂ → ℝ → ℝ)
    (W V : ST → ℂ) :
    joinLowError χ ρ h δ U₁ U₂ b₁ b₂ W V =
      joinOuterCutoff χ (joinLowPreCutoffError ρ h δ U₁ U₂ b₁ b₂ W V) := by
  have h₁ (i : I₁) : (joinT1Monomial i).order = i.elim 0 (fun _ ↦ 1) := by
    cases i <;> rfl
  have h₂ (i : I₂) : (joinT2Monomial i).order =
      i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2)) := by
    rcases i with _ | (i | ⟨i, j⟩) <;> rfl
  simp only [joinLowError, joinLowPreCutoffError, joinFullCommutator, h₁, h₂]

private theorem join_spectral_slot_data {T : Set ℝ} {K : Set Space}
    {H : ℝ → ℝ} {U : ST → ℝ} {b : ℝ → ℝ}
    (hK : IsCompact K) (hT : IsCompact T) (hH : ∀ t ∈ T, H t ∈ Ioc (0 : ℝ) 1)
    (hU : Measurable U) (hb : ContinuousOn b T)
    (hj : JoinCoefficientJetBounds K T H 0 (fun t x ↦ U (t, x)) b)
    (d : JoinSpatialMonomial) (s : ℤ) (hs : (s - (d.order : ℤ)).natAbs ≤ 16)
    (A : ℝ → TemporalCoefficientSlice)
    (hphys : ∀ t ∈ T, ∀ x, (A t).physical x = (U (t, x) : ℂ)) :
      AEStronglyMeasurable (fun q : ST ↦ (A q.1).joinDensity d q.2) μT[T] ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ T, backwardBesselMoment (s - (d.order : ℤ))
        ((A t).joinDensity d) ≤ M) := by
  have hdens (t : ℝ) (ht : t ∈ T) :=
    (A t).joinDensity_eq_joinRealCycleDensity hj hK ht d (hphys t ht)
  have hbmeas : AEStronglyMeasurable b νT[T] := hb.aestronglyMeasurable hT.isClosed.measurableSet
  let b₀ := hbmeas.mk b
  have hb₀ : Measurable b₀ := hbmeas.measurable_mk
  have heq := hbmeas.ae_eq_mk
  have hmeas : AEStronglyMeasurable (fun q : ST ↦ (A q.1).joinDensity d q.2) μT[T] := by
    refine (measurable_joinRealCycleDensity d.order hU hb₀).aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem hT.isClosed.measurableSet), Measure.quasiMeasurePreserving_fst.ae heq]
      with q ht he
    rw [congrFun (hdens q.1 ht) q.2]
    simp only [joinRealCycleDensity, joinCycleDensity, he, b₀]
  exact ⟨hmeas, TemporalCoefficientSlice.exists_joinDensity_moment_bound hj hK hH d s hs A hphys⟩

local notation "tab₁[" hs "]" => joinSpatialTableOperator Finset.univ joinT1Monomial hs
local notation "tab₂[" hs "]" => joinSpatialTableOperator Finset.univ joinT2Monomial hs
local notation "κ[" ρ "," h "," δ "]" => (fun t x ↦ joinPhysicalKernelFamily ρ h δ (t, x))

local notation "tier₁[" b "," P "]" => (fun i t ↦ temporalT1Coefficients b (fun j ↦ P j t) i)
local notation "tier₂[" b "," P "," Pt "," D "," Q "]" =>
  (fun i t ↦ temporalT2Coefficients b (fun j ↦ P j t) (fun j ↦ Pt j t)
    (fun j k ↦ D j k t) (Q t) (joinT2TemporalIndex i))

private theorem join_chart_const {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ}
    {U : ST → ℝ} {b : ℝ → ℝ}
    (hK : IsCompact K) (hj : JoinCoefficientJetBounds K T H 0 (fun t x ↦ U (t, x)) b)
    {t : ℝ} (ht : t ∈ T) (A : TemporalCoefficientSlice)
    (hphys : ∀ x, A.physical x = (U (t, x) : ℂ)) : A.constant = (b t : ℂ) := by
  have he : (fun _ : Space ↦ (b t : ℂ) - A.constant) =ᶠ[cocompact Space] (𝓕⁻ A.profile : S) := by
    filter_upwards [hK.compl_mem_cocompact] with x hx
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    change (b t : ℂ) = A.physical x
    rw [hphys, hj.exterior t ht x hx]
  exact (sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.congr' he)
    (SchwartzMap.tendsto_cocompact (𝓕⁻ A.profile : S)))).symm

/-- The physical commutator on the full tail has the exact main and truncation
profile used by the error operator. The calculation uses only the compact
projection of the test support in time. -/
theorem weakJoinCommutator_eq_joinLowError_pairing
    {a h δ r : ℝ} (hh : 0 < h) (ρ χ : S)
    (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (U₁ : I₁ → ST → ℝ) (U₂ : I₂ → ST → ℝ) (b₁ : I₁ → ℝ → ℝ) (b₂ : I₂ → ℝ → ℝ)
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (U₁ i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (U₂ i q : ℂ)))
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U)
    {w W G : ST → ℂ} {v g : ℝ → L²}
    (hw : MemLp w 2 μ[a]) (hW : MemLp W 2 μ[a]) (hG : MemLp G 2 μ[a])
    (hv : ∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun x ↦ w (t, x))
    (hFourier : ∀ᵐ t ∂ν[a], (𝓕 (v t) : L²) =ᵐ[dx] fun x ↦ W (t, x))
    (hg : ∀ᵐ t ∂ν[a], g t =ᵐ[dx] fun x ↦ G (t, x))
    (hweak : ∀ p : Tests, Prod.fst '' tsupport (p : ST → ℂ) ⊆ Ioi a →
      (∫ q, w q * (spacetimeTestDt p).val q ∂μ[a]) =
        -(∫ t, physicalHnegOneSlice (g t) (joinSpatialTestSlice p t) ∂ν[a]))
    (hlate : ∀ t ∈ Ioi a, 1 < Real.log (sourceScheduleScale h δ t)⁻¹)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a)
    (hχ : ∀ q ∈ tsupport (f : ST → ℂ), χ q.2 = 1)
    {K : Set Space} (hK : IsCompact K)
    (hj₁ : ∀ i, JoinCoefficientJetBounds K (Prod.fst '' tsupport (f : ST → ℂ))
      (sourceScheduleScale h δ) 0 (fun t x ↦ U₁ i (t, x)) (b₁ i))
    (hj₂ : ∀ i, JoinCoefficientJetBounds K (Prod.fst '' tsupport (f : ST → ℂ))
      (sourceScheduleScale h δ) 0 (fun t x ↦ U₂ i (t, x)) (b₂ i))
    (hb₁ : ∀ i, ContinuousOn (b₁ i) (Prod.fst '' tsupport (f : ST → ℂ)))
    (hb₂ : ∀ i, ContinuousOn (b₂ i) (Prod.fst '' tsupport (f : ST → ℂ)))
    (shift : ℝ) (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
    (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice) (Q : ℝ → TemporalCoefficientSlice)
    (hp₁ : ∀ i t, t ∈ Prod.fst '' tsupport (f : ST → ℂ) →
      ∀ x, (tier₁[shift,P] i t).physical x = (U₁ i (t, x) : ℂ))
    (hp₂ : ∀ i t, t ∈ Prod.fst '' tsupport (f : ST → ℂ) →
      ∀ x, (tier₂[shift,P,Pt,D,Q] i t).physical x = (U₂ i (t, x) : ℂ))
    (hpre : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ •
      joinLowPreCutoffError ρ h δ U₁ U₂ b₁ b₂ W (fun z ↦ (japaneseBracket z.2 : ℂ) * G z) q)
      2 μ[a])
    (hpost : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ •
      joinLowError χ ρ h δ U₁ U₂ b₁ b₂ W (fun z ↦ (japaneseBracket z.2 : ℂ) * G z) q) 2 μ[a]) :
    (joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU).weakJoinCommutator κ[ρ,h,δ] w f =
      joinWaveSelectionPairing a (fun q ↦ conj (f.val q))
        (joinLowError χ ρ h δ U₁ U₂ b₁ b₂ W (fun z ↦ (japaneseBracket z.2 : ℂ) * G z)) := by
  classical
  let T := Prod.fst '' tsupport (f : ST → ℂ)
  have hT : IsCompact T := f.property.2.image continuous_fst
  have hTm := hT.isClosed.measurableSet
  have hTlate t ht := hlate t (hf ht)
  have hTA : T ⊆ joinAdmissibleTimes h δ := by
    intro t ht
    have hp : 0 < sourceScheduleScale h δ t := mul_pos hh (Real.exp_pos _)
    exact ⟨hp, (one_lt_inv₀ hp).mp
      ((Real.log_pos_iff (inv_nonneg.mpr hp.le)).mp (zero_lt_one.trans (hTlate t ht)))⟩
  obtain ⟨c, hc, _, _, hcs, hone⟩ := exists_join_time_cutoff hT hTA
  have hH t ht : sourceScheduleScale h δ t ∈ Ioc (0 : ℝ) 1 :=
    ⟨(hTA ht).1, (hTA ht).2.le⟩
  have hρc : HasCompactSupport (ρ : Space → ℂ) :=
    (isCompact_closedBall (0 : Space) r).of_isClosed_subset isClosed_closure hρ
  have hU₁ i : Measurable (U₁ i) := by
    have hm := Complex.continuous_re.measurable.comp (hs₁ i).continuous.measurable
    have he : Complex.re ∘ (fun q ↦ (U₁ i q : ℂ)) = U₁ i :=
      funext fun _ ↦ Complex.ofReal_re _
    rwa [he] at hm
  have hU₂ i : Measurable (U₂ i) := by
    have hm := Complex.continuous_re.measurable.comp (hs₂ i).continuous.measurable
    have he : Complex.re ∘ (fun q ↦ (U₂ i q : ℂ)) = U₂ i :=
      funext fun _ ↦ Complex.ofReal_re _
    rwa [he] at hm
  have hslot₁ (i : I₁) : ((-1 : ℤ) - ((joinT1Monomial i).order : ℤ)).natAbs ≤ 16 := by
    cases i <;> decide +revert
  have hslot₂ (i : I₂) : ((0 : ℤ) - ((joinT2Monomial i).order : ℤ)).natAbs ≤ 16 := by
    rcases i with _ | (i | ⟨i, j⟩) <;> decide +revert
  let A₁ := tier₁[shift,P]
  let A₂ := tier₂[shift,P,Pt,D,Q]
  choose hm₁ hM₁ using fun i ↦
    join_spectral_slot_data hK hT hH (hU₁ i) (hb₁ i) (hj₁ i) _ _ (hslot₁ i) (A₁ i) (hp₁ i)
  choose hm₂ hM₂ using fun i ↦
    join_spectral_slot_data hK hT hH (hU₂ i) (hb₂ i) (hj₂ i) _ _ (hslot₂ i) (A₂ i) (hp₂ i)
  let b (i : I₁) (t : ℝ) := joinTransportCoefficientScale i * b₁ i t
  have hb i : ContinuousOn (b i) T := continuousOn_const.mul (hb₁ i)
  have hconst i t (ht : t ∈ T) :
      joinCyclesCoefficient (joinT1Monomial i).order (A₁ i t).constant = (b i t : ℂ) := by
    rw [join_chart_const hK (hj₁ i) ht _ (hp₁ i t ht)]
    cases i <;> simp only [joinT1Monomial, JoinSpatialMonomial.order, joinCyclesCoefficient,
      pow_zero, pow_one, one_smul, b, joinTransportCoefficientScale, Option.elim_none,
      Option.elim_some, Complex.ofReal_mul, Complex.real_smul, one_mul]
  have hmon : μT[T] ≤ μ[a] := by
    rw [join_physical_error_window_eq hTm hf]
    exact Measure.restrict_le_self
  have hmon' : νT[T] ≤ ν[a] := Measure.restrict_mono_set _ hf
  have hweakT (p : Tests) (hp : Prod.fst '' tsupport (p : ST → ℂ) ⊆ T) :
      (∫ q, w q * (spacetimeTestDt p).val q ∂μT[T]) =
        -(∫ t in T, physicalHnegOneSlice (g t) (joinSpatialTestSlice p t)) := by
    have hdt := (JoinDifferentialOperator.direction ((1, 0) : ST)).tsupport_apply_subset p
    rw [join_physical_error_integral_window hTm hf
      (fun q hq ↦ mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (f := (spacetimeTestDt p : ST → ℂ)) fun hs ↦ hq (hp ⟨q, hdt hs, rfl⟩)))]
    have hmeq : (ν[a]).restrict T = νT[T] := by
      rw [Measure.restrict_restrict hTm, inter_eq_left.mpr hf]
    rw [hweak p (hp.trans hf), ← hmeq]
    congr 1
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hp₀ : joinSpatialTestSlice p t = 0 := by
      ext x
      change p.val (t, x) = 0
      exact image_eq_zero_of_notMem_tsupport (fun hx ↦ ht (hp ⟨(t, x), hx, rfl⟩))
    rw [hp₀]
    exact map_zero _
  obtain ⟨_, hspec⟩ := joinScalarOperator_full_spectral shift P Pt D Q
    hh ρ hρc hT hTlate hc hcs hone hs₁ hs₂
    (fun i t ht x ↦ (hp₁ i t ht x).symm)
    (fun i t ht x ↦ (hp₂ i t ht x).symm)
    b hb hconst hm₁ hm₂ hM₁ hM₂ (hw.mono_measure hmon) (hW.mono_measure hmon) (hG.mono_measure hmon)
    ((ae_mono hmon') hv) ((ae_mono hmon') hFourier) ((ae_mono hmon') hg) hweakT hU f subset_rfl
  let L := joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU
  let V : ST → ℂ := fun q ↦ (japaneseBracket q.2 : ℂ) * G q
  let E := joinLowPreCutoffError ρ h δ U₁ U₂ b₁ b₂ W V
  have hE (t : ℝ) (ht : t ∈ T) (x : Space) :
      (joinMainCommutator h δ
        (fun i q ↦ (A₁ i q.1).joinDensity (joinT1Monomial i) q.2)
        (fun i q ↦ (A₂ i q.1).joinDensity (joinT2Monomial i) q.2)
        (fun i s ↦ (b i s : ℂ)) W V +
       joinTruncationCommutator ρ h δ
        (fun i q ↦ (A₁ i q.1).joinDensity (joinT1Monomial i) q.2)
        (fun i q ↦ (A₂ i q.1).joinDensity (joinT2Monomial i) q.2) b W V) (t, x) = E (t, x) := by
    have h₁ i := (A₁ i t).joinDensity_eq_joinRealCycleDensity (hj₁ i) hK ht
      (joinT1Monomial i) (hp₁ i t ht)
    have h₂ i := (A₂ i t).joinDensity_eq_joinRealCycleDensity (hj₂ i) hK ht
      (joinT2Monomial i) (hp₂ i t ht)
    simp only [E, joinLowPreCutoffError, b, Pi.add_apply, joinMainCommutator,
      joinMainTimeTerms_eq_add_transport, joinT1T2Bracket, joinTruncationCommutator,
      joinSpatialCommutator, joinTruncationBracket, joinTruncationTransport, joinMainTransportTerm,
      joinMainTransportSymbol, joinMainShiftCoefficient,
      Finset.sum_apply, h₁, h₂]
  have hKρ : ∀ t, tsupport (κ[ρ,h,δ] t) ⊆ Metric.closedBall 0 r := fun t ↦
    (tsupport_joinPhysicalKernelFamily_slice_subset ρ h δ t).trans hρ
  let S₀ := Prod.snd '' tsupport (f : ST → ℂ)
  have hS₀ : IsCompact S₀ := f.property.2.image continuous_snd
  have hfprod : tsupport (f : ST → ℂ) ⊆ T ×ˢ S₀ := fun q hq ↦
    ⟨⟨q, hq, rfl⟩, ⟨q, hq, rfl⟩⟩
  have hleft : L.weakJoinCommutator κ[ρ,h,δ] w f =
      ∫ q, w q * L.joinCommutatorTest κ[ρ,h,δ] f q ∂μT[T] := by
    rw [JoinDifferentialOperator.weakJoinCommutator, join_physical_error_volume_eq]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun hmem ↦ hq
      ⟨(L.tsupport_joinCommutatorTest_subset hT.isClosed hS₀ hKρ hfprod hmem).1, mem_univ _⟩)
  change (∫ q, w q * L.joinCommutatorTest κ[ρ,h,δ] f q ∂μT[T]) = _ at hspec
  rw [hleft, hspec, joinLowError_eq_joinOuterCutoff]
  rw [joinLowError_eq_joinOuterCutoff] at hpost
  rw [joinWaveSelection_pairing_joinOuterCutoff_on_plateau χ f hχ hpre hpost,
    join_error_pairing_bilinear]
  refine (integral_congr_ae ?_).trans (join_physical_error_integral_window hTm hf
    (fun q hq ↦ mul_eq_zero_of_left (join_fourier_test_zero_off_window subset_rfl hq) _))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hTm)] with q hq
  exact congrArg (joinSpacetimeFourierTest f q * ·) (hE q.1 hq q.2)


private theorem join_error_test_convolution_fourier {a h δ : ℝ} (hh : 0 < h) (ρ : S)
    (hρ : HasCompactSupport (ρ : Space → ℂ))
    (hlate : ∀ t ∈ Ioi a, 1 < Real.log (sourceScheduleScale h δ t)⁻¹)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a) :
    ∃ p : Tests, p.val = joinSpacetimeTest (fun t x ↦ κ[ρ,h,δ] t (-x)) f ∧
      ∀ q : ST, joinSpacetimeFourierTest p q =
        localizedJoinSymbol ρ h δ q.1 q.2 * joinSpacetimeFourierTest f q := by
  let T := Prod.fst '' tsupport (f : ST → ℂ)
  have hT : IsCompact T := f.property.2.image continuous_fst
  have hTA : T ⊆ joinAdmissibleTimes h δ := by
    intro t ht
    have hp : 0 < sourceScheduleScale h δ t := mul_pos hh (Real.exp_pos _)
    exact ⟨hp, (one_lt_inv₀ hp).mp
      ((Real.log_pos_iff (inv_nonneg.mpr hp.le)).mp (zero_lt_one.trans (hlate t (hf ht))))⟩
  obtain ⟨c, hc, _, _, hcs, hone⟩ := exists_join_time_cutoff hT hTA
  let k := localizedJoinKernel ρ hρ hh hc hcs
  let p := k.reflectSpace.convolveTest dx f
  have he (t : ℝ) (ht : t ∈ T) (x : Space) : k.toFun (t, x) = κ[ρ,h,δ] t x := by
    change (localizedJoinKernel ρ hρ hh hc hcs).toFun (t, x) = _
    rw [localizedJoinKernel_apply, interior_subset (hone ht), Complex.ofReal_one, one_mul]
  have hp : p.val = joinSpacetimeTest (fun t x ↦ κ[ρ,h,δ] t (-x)) f := by
    funext q
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change k.toFun (q.1, -x) * f.val (q.1, q.2 - x) =
        κ[ρ,h,δ] q.1 (-x) * f.val (q.1, q.2 - x)
      by_cases ht : q.1 ∈ T
      · rw [he _ ht]
      · have hf₀ : f.val (q.1, q.2 - x) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hx ↦ ht ⟨_, hx, rfl⟩)
        rw [hf₀, mul_zero, mul_zero]
  refine ⟨p, hp, fun q ↦ ?_⟩
  by_cases ht : q.1 ∈ T
  · have hk : Integrable (fun x ↦ k.toFun (q.1, -x)) := by
      apply (k.contDiff.continuous.comp (continuous_const (y := q.1).prodMk continuous_neg)).integrable_of_hasCompactSupport
      obtain ⟨K, hK, hz⟩ := k.compact_support {q.1} isCompact_singleton
      have hK' : IsCompact ((fun x : Space ↦ -x) '' K) := hK.image continuous_neg
      refine hK'.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK'.isClosed)
      intro x hx
      by_contra hn
      exact hx (hz q.1 (mem_singleton _) (-x) (fun h ↦ hn ⟨-x, h, neg_neg _⟩))
    have hconv : (joinSpatialTestSlice p q.1 : Space → ℂ) =
        (fun x ↦ k.toFun (q.1, -x)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (joinSpatialTestSlice f q.1) := by
      funext x
      rw [convolution_def]
      rfl
    rw [joinSpacetimeFourierTest, joinSpacetimeFourierTest,
      SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, hconv,
      Real.fourierInv_eq_fourier_neg, Real.fourier_mul_convolution_eq hk (joinSpatialTestSlice f q.1).integrable,
      ← Real.fourierInv_eq_fourier_neg (fun x ↦ k.toFun (q.1, -x)),
      Real.fourierInv_eq_fourier_comp_neg]
    simp only [neg_neg]
    rw [show (fun x ↦ k.toFun (q.1, x)) = κ[ρ,h,δ] q.1 from funext (he _ ht),
      localizedJoinSymbol_eq, ← joinLowSymbol_eq_complexConvolution,
      joinLowSymbol_eq_fourier_joinPhysicalKernelFamily ρ hh q (hlate q.1 (hf ht)),
      Real.fourierInv_eq_fourier_neg]
  · have hz : joinSpatialTestSlice p q.1 = 0 := by
      ext x
      change p.val (q.1, x) = 0
      rw [hp]
      unfold joinSpacetimeTest complexConvolution
      have hh₀ (y : Space) : f.val (q.1, x - y) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hy ↦ ht ⟨_, hy, rfl⟩)
      simp only [hh₀, mul_zero, integral_zero]
    rw [join_fourier_test_zero_off_window subset_rfl ht, mul_zero,
      joinSpacetimeFourierTest, hz, fourierInv_zero, zero_apply]

private theorem join_error_field_pairing {a : ℝ}
    {w W : ST → ℂ} {v : ℝ → L²} (hw : MemLp w 2 μ[a]) (hW : MemLp W 2 μ[a])
    (hv : ∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun x ↦ w (t, x))
    (hFourier : ∀ᵐ t ∂ν[a], (𝓕 (v t) : L²) =ᵐ[dx] fun x ↦ W (t, x))
    (p : Tests) :
    (∫ q, w q * p.val q ∂μ[a]) = ∫ q, joinSpacetimeFourierTest p q * W q ∂μ[a] := by
  rw [join_physical_error_tail_eq] at hw hW ⊢
  have hp : MemLp p.val 2 μT[Ioi a] :=
    p.property.1.continuous.memLp_of_hasCompactSupport p.property.2
  have htest : MemLp (joinSpacetimeFourierTest p) 2 μT[Ioi a] := by
    simpa only [zpow_zero, Complex.ofReal_one, one_mul] using
      memLp_joinSpacetimeFourierTest (ν := ν[a]) 0 p
  have hwp : Integrable (fun q ↦ w q * p.val q) μT[Ioi a] := hw.integrable_mul hp
  have htp : Integrable (fun q ↦ joinSpacetimeFourierTest p q * W q) μT[Ioi a] :=
    htest.integrable_mul hW
  rw [integral_prod _ hwp, integral_prod _ htp]
  apply integral_congr_ae
  filter_upwards [hv, hFourier] with t ht hFt
  let θ := joinSpatialTestSlice p t
  have he : (𝓕⁻ ((𝓕 (v t) : L²) : 𝓢'(Space, ℂ))) = (v t : 𝓢'(Space, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, fourierInv_fourier_eq]
  have heval := congrArg (fun u : 𝓢'(Space, ℂ) ↦ u θ) he
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at heval
  calc
    (∫ x, w (t, x) * p.val (t, x)) = ∫ x, θ x • v t x := by
      exact integral_congr_ae (ht.mono fun x hx ↦ by
        change w (t, x) * θ x = θ x • v t x
        rw [smul_eq_mul, hx, mul_comm])
    _ = ∫ x, (𝓕⁻ θ : S) x • (𝓕 (v t) : L²) x := heval.symm
    _ = _ := integral_congr_ae (hFt.mono fun x hx ↦ by
      change (𝓕⁻ θ : S) x • (𝓕 (v t) : L²) x = (𝓕⁻ θ : S) x * W (t, x)
      rw [smul_eq_mul, hx])

/-- Pairing the reflected physical convolution with the localized field gives
the low multiplier acting on its Fourier displacement. -/
theorem joinLow_physical_pairing {a h δ : ℝ} (hh : 0 < h) (ρ : S)
    (hρ : HasCompactSupport (ρ : Space → ℂ))
    (hlate : ∀ t ∈ Ioi a, 1 < Real.log (sourceScheduleScale h δ t)⁻¹)
    {w W : ST → ℂ} {v : ℝ → L²} (hw : MemLp w 2 μ[a]) (hW : MemLp W 2 μ[a])
    (hv : ∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun x ↦ w (t, x))
    (hFourier : ∀ᵐ t ∂ν[a], (𝓕 (v t) : L²) =ᵐ[dx] fun x ↦ W (t, x))
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a) :
    (∫ q, w q * joinSpacetimeTest (fun t x ↦ κ[ρ,h,δ] t (-x)) f q ∂μ[a]) =
      joinWaveSelectionPairing a (fun q ↦ conj (f.val q))
        (fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * W q) := by
  obtain ⟨p, hp, hFourierTest⟩ := join_error_test_convolution_fourier hh ρ hρ hlate f hf
  rw [← hp, join_error_field_pairing hw hW hv hFourier, join_error_pairing_bilinear]
  apply integral_congr_ae
  exact ae_of_all _ fun q ↦ by
    dsimp only
    rw [hFourierTest, mul_assoc, mul_left_comm]


local notation "graph₁[" b "," B "," d "," W "]" =>
  (fun i q ↦ JoinTemporalCoefficient.coefficient (joinT1JetIndex i) b B d W (Prod.fst q) (Prod.snd q))
local notation "graph₂[" b "," B "," d "," W "]" =>
  (fun i q ↦ joinT2JetSlot (fun j ↦ j.coefficient b B d W (Prod.fst q) (Prod.snd q)) i)
local notation "ext₁[" b "," β "," βt "," D "," Q "]" =>
  (fun i ↦ JoinTemporalCoefficient.exteriorConstant (joinT1JetIndex i) b β βt D Q)
local notation "ext₂[" b "," β "," βt "," D "," Q "]" =>
  (fun i t ↦ joinT2JetSlot (fun j ↦ j.exteriorConstant b β βt D Q t) i)

private theorem join_low_cutoff_test_eq {a h δ r R : ℝ} (ρ : S) (x₀ : Space)
    (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (hr : 0 ≤ r) {χ₁ : Space → ℂ}
    (hχ₁ : ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.closedBall x (2 * r), χ₁ y = 1)
    (f : Tests) (hf : tsupport (f : ST → ℂ) ⊆ Ioi a ×ˢ Metric.closedBall x₀ R)
    (w : ST → ℂ) (q : ST) :
    (χ₁ q.2 * w q) * joinSpacetimeTest (fun t x ↦ κ[ρ,h,δ] t (-x)) f q =
      w q * joinSpacetimeTest (fun t x ↦ κ[ρ,h,δ] t (-x)) f q := by
  let k := fun t x ↦ κ[ρ,h,δ] t (-x)
  have hk (t : ℝ) : tsupport (k t) ⊆ Metric.closedBall 0 r := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have he := (tsupport_joinPhysicalKernelFamily_slice_subset ρ h δ t).trans hρ
      (subset_tsupport _ (show κ[ρ,h,δ] t (-x) ≠ 0 from hx))
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using he
  let T := Prod.fst '' tsupport (f : ST → ℂ)
  have hT : IsCompact T := f.property.2.image continuous_fst
  have hsub : tsupport (f : ST → ℂ) ⊆ T ×ˢ Metric.closedBall x₀ R :=
    fun z hz ↦ ⟨⟨z, hz, rfl⟩, (hf hz).2⟩
  change (χ₁ q.2 * w q) * joinSpacetimeTest k f q = w q * joinSpacetimeTest k f q
  by_cases hq : q ∈ tsupport (joinSpacetimeTest k f)
  · have hy := (tsupport_joinSpacetimeTest_subset hT.isClosed
      (isCompact_closedBall x₀ R) hk hsub hq).2
    obtain ⟨y, hy, x, hx, hsum⟩ := hy
    have hd : q.2 ∈ Metric.closedBall x (2 * r) := by
      rw [Metric.mem_closedBall, ← hsum, dist_eq_norm, add_sub_cancel_right]
      exact (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy :
        ‖y‖ ≤ r).trans (by linarith only [hr])
    rw [hχ₁ x hx q.2 hd, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, mul_zero]

/-- The graph low branch tested inside the ball, with the exact regular
joining error. The outer cutoff on the transpose test is one on its support. -/
theorem joinGraphLow_test_equation_on_ball
    {a h δ r R₁ R₂ : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hR : r + R₁ < R₂)
    (x₀ : Space) (ρ χ : S)
    (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (b : ℝ) (B : ST → Space) (d : Fin 3 → Fin 3 → ST → ℝ) (W₀ : ℝ → Space → ℝ)
    (β βt : Fin 3 → ℝ → ℝ) (dInf : Fin 3 → Fin 3 → ℝ → ℝ) (WInf : ℝ → ℝ)
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[b,B,d,W₀] i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[b,B,d,W₀] i q : ℂ)))
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U)
    {w W G F : ST → ℂ} {v g GF : ℝ → L²}
    (hw : LocallyIntegrable w μ[a])
    {χ₁ : Space → ℂ}
    (hχ₁ : ∀ x ∈ Metric.closedBall x₀ R₁, ∀ y ∈ Metric.closedBall x (2 * r), χ₁ y = 1)
    (hw₁ : MemLp (fun q ↦ χ₁ q.2 * w q) 2 μ[a])
    (hW : MemLp W 2 μ[a]) (hG : MemLp G 2 μ[a])
    (hv : ∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun x ↦ χ₁ x * w (t, x))
    (hFourier : ∀ᵐ t ∂ν[a], (𝓕 (v t) : L²) =ᵐ[dx] fun x ↦ W (t, x))
    (hg : ∀ᵐ t ∂ν[a], g t =ᵐ[dx] fun x ↦ G (t, x))
    (hvelocity : ∀ p : Tests, Prod.fst '' tsupport (p : ST → ℂ) ⊆ Ioi a →
      (∫ q, (χ₁ q.2 * w q) * (spacetimeTestDt p).val q ∂μ[a]) =
        -(∫ t, physicalHnegOneSlice (g t) (joinSpatialTestSlice p t) ∂ν[a]))
    (hGF : ∀ᵐ t ∂ν[a], GF t =ᵐ[dx] fun ξ ↦ sourceHnegOneProfile F (t, ξ))
    {H : ℝ → ℝ} {S₀ : ST → ℝ} (hH : Measurable H) (hS₀ : Measurable S₀)
    {C : ℝ} (hC : 0 < C) (hlo : ∀ᵐ q ∂μ[a], C ≤ sourceTimeWeight H q.1 * S₀ q)
    (hF : MemLp (sourceX0Profile H S₀ F) 2 μ[a])
    (hweak : ∀ p : Tests, tsupport (p : ST → ℂ) ⊆ Ioi a ×ˢ Metric.ball x₀ R₂ →
      (∫ q, w q * (joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU).transpose.apply p q ∂μ[a]) =
        ∫ t, physicalHnegOneTest GF (contDiff_weightedPhysicalTest_conj p.property.1)
          (hasCompactSupport_weightedPhysicalTest_conj p.property.2) t ∂ν[a])
    (hlate : ∀ t ∈ Ioi a, 1 < Real.log (sourceScheduleScale h δ t)⁻¹)
    (f : Tests) (hf : tsupport (f : ST → ℂ) ⊆ Ioi a ×ˢ Metric.closedBall x₀ R₁)
    (hχ : ∀ x ∈ Metric.closedBall x₀ R₁, χ x = 1)
    {K : Set Space} (hK : IsCompact K)
    (hjets : ∀ j : JoinTemporalCoefficient,
      JoinCoefficientJetBounds K (Prod.fst '' tsupport (f : ST → ℂ))
        (sourceScheduleScale h δ) 0 (j.coefficient b B d W₀) (j.exteriorConstant b β βt dInf WInf))
    (hb₁ : ∀ i, ContinuousOn (ext₁[b,β,βt,dInf,WInf] i) (Prod.fst '' tsupport (f : ST → ℂ)))
    (hb₂ : ∀ i, ContinuousOn (ext₂[b,β,βt,dInf,WInf] i) (Prod.fst '' tsupport (f : ST → ℂ)))
    (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
    (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice) (Q : ℝ → TemporalCoefficientSlice)
    (hP : ∀ t ∈ Prod.fst '' tsupport (f : ST → ℂ), ∀ i,
      (P i t).physical = fun x ↦ (B (t, x) i : ℂ))
    (hPt : ∀ t ∈ Prod.fst '' tsupport (f : ST → ℂ), ∀ i,
      (Pt i t).physical = fun x ↦ ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hD : ∀ t ∈ Prod.fst '' tsupport (f : ST → ℂ), ∀ i j,
      (D i j t).physical = fun x ↦ (d j i (t, x) : ℂ))
    (hQ : ∀ t ∈ Prod.fst '' tsupport (f : ST → ℂ),
      (Q t).physical = fun x ↦ (W₀ t x : ℂ))
    (hpre : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ •
      joinLowPreCutoffError ρ h δ graph₁[b,B,d,W₀] graph₂[b,B,d,W₀]
        ext₁[b,β,βt,dInf,WInf] ext₂[b,β,βt,dInf,WInf]
        W (fun z ↦ (japaneseBracket z.2 : ℂ) * G z) q) 2 μ[a])
    (hpost : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ •
      joinGraphLowError χ ρ h δ b B d W₀ β βt dInf WInf
        W (fun z ↦ (japaneseBracket z.2 : ℂ) * G z) q) 2 μ[a]) :
    let L := joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU
    let wLow := fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * W q
    let pF := fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * F q
    let E₁ := joinGraphLowError χ ρ h δ b B d W₀ β βt dInf WInf
      W (fun z ↦ (japaneseBracket z.2 : ℂ) * G z)
    joinWaveSelectionPairing a (fun q ↦ χ q.2 * conj (L.transpose.apply f q)) wLow =
      joinWaveSelectionPairing a (fun q ↦ conj (f.val q)) pF +
      joinWaveSelectionPairing a (fun q ↦ conj (f.val q)) E₁ := by
  intro L wLow pF E₁
  let T := Prod.fst '' tsupport (f : ST → ℂ)
  have hfT : T ⊆ Ioi a := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hf hq).1
  have hscale (t : ℝ) (ht : t ∈ T) : sourceScheduleScale h δ t ∈ Ioc (0 : ℝ) 1 := by
    have hp : 0 < sourceScheduleScale h δ t := mul_pos hh (Real.exp_pos _)
    exact ⟨hp, ((one_lt_inv₀ hp).mp
      ((Real.log_pos_iff (inv_nonneg.mpr hp.le)).mp (zero_lt_one.trans (hlate t (hfT ht))))).le⟩
  have hcomm := weakJoinCommutator_eq_joinLowError_pairing hh ρ χ hρ
    graph₁[b,B,d,W₀] graph₂[b,B,d,W₀] ext₁[b,β,βt,dInf,WInf] ext₂[b,β,βt,dInf,WInf]
    hs₁ hs₂ hU hw₁ hW hG hv hFourier hg hvelocity hlate f hfT (fun q hq ↦ hχ _ (hf hq).2)
    hK (fun i ↦ hjets (joinT1JetIndex i)) (joinT2JetSlot_bounds hscale hjets)
    hb₁ hb₂ b P Pt D Q
    (fun i t ht ↦ temporalT1Coefficients_physical_eq_joinJet b t B d W₀ _ (hP t ht) i)
    (fun i t ht ↦ temporalT2Coefficients_physical_eq_joinJet b t B d W₀ _ _ _ _
      (hP t ht) (hPt t ht) (hD t ht) (hQ t ht) i) hpre hpost
  change L.weakJoinCommutator κ[ρ,h,δ] (fun q ↦ χ₁ q.2 * w q) f =
    joinWaveSelectionPairing a (fun q ↦ conj (f.val q)) E₁ at hcomm
  have hlow := joinLow_test_equation_on_ball hh hr hR x₀ ρ hρ tab₁[hs₁] tab₂[hs₂] hU
    hw hGF hH hS₀ hC hlo hF hweak hχ₁ f hf hlate
  let p := L.transpose.onTests f
  have hp : (p : ST → ℂ) = L.transpose.apply f := JoinDifferentialOperator.onTests_apply _ _
  have hps : tsupport (p : ST → ℂ) ⊆ Ioi a ×ˢ Metric.closedBall x₀ R₁ := by
    rw [hp]
    exact (L.transpose.tsupport_apply_subset _).trans hf
  have hpt : Prod.fst '' tsupport (p : ST → ℂ) ⊆ Ioi a := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hps hq).1
  have hρc : HasCompactSupport (ρ : Space → ℂ) :=
    (isCompact_closedBall (0 : Space) r).of_isClosed_subset isClosed_closure hρ
  have hpair := joinLow_physical_pairing hh ρ hρc hlate hw₁ hW hv hFourier p hpt
  have hchange : (∫ q, (χ₁ q.2 * w q) *
      joinSpacetimeTest (fun t x ↦ κ[ρ,h,δ] t (-x)) p q ∂μ[a]) =
      ∫ q, w q * joinSpacetimeTest (fun t x ↦ κ[ρ,h,δ] t (-x)) p q ∂μ[a] :=
    integral_congr_ae (ae_of_all _ (join_low_cutoff_test_eq (h := h) (δ := δ) ρ x₀ hρ hr hχ₁ p hps w))
  have hcut : (fun q ↦ χ q.2 * conj (p.val q)) = fun q ↦ conj (p.val q) := by
    funext q
    by_cases hq : q ∈ tsupport (p : ST → ℂ)
    · rw [hχ _ (hps hq).2, one_mul]
    · rw [show p.val q = 0 from image_eq_zero_of_notMem_tsupport hq, map_zero, mul_zero]
  have htest : (fun q ↦ χ q.2 * conj (L.transpose.apply f q)) = fun q ↦ conj (p.val q) := by
    rw [← hp, hcut]
  rw [htest, ← hpair, hchange, hp]
  exact hlow.trans (congrArg (joinWaveSelectionPairing a (fun q ↦ conj (f.val q)) pF + ·) hcomm)


section GraphTranspose

local notation "eₐ" => ((1, 0) : ST)
local notation "eₓ[" i "]" => ((0, EuclideanSpace.single i 1) : ST)
local notation "D[" e "]" => (fun (f : ST → ℂ) q ↦ fderiv ℝ f q e)

private theorem join_diff_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ST → E} (hf : ContDiff ℝ ∞ f) (e : ST) :
    ContDiff ℝ ∞ (fun q ↦ fderiv ℝ f q e) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem join_diff_mul {f g : ST → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (q : ST) (e : ST) :
    D[e] (fun z ↦ f z * g z) q = D[e] f q * g q + f q * D[e] g q := by
  change fderiv ℝ (f * g) q e = _
  rw [fderiv_mul (hf.differentiable (by simp) q) (hg.differentiable (by simp) q)]
  change f q * fderiv ℝ g q e + g q * fderiv ℝ f q e = _
  ring

private theorem join_diff_sum {ι : Type*} [Fintype ι] {f : ι → ST → ℂ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (q : ST) (e : ST) :
    D[e] (fun z ↦ ∑ i, f i z) q = ∑ i, D[e] (f i) q := by
  dsimp only
  rw [fderiv_fun_sum (fun i _ ↦ (hf i).differentiable (by simp) q)]
  exact map_sum (ContinuousLinearMap.apply ℝ ℂ e) _ _

private theorem join_diff_add {f g : ST → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (q : ST) (e : ST) :
    D[e] (fun z ↦ f z + g z) q = D[e] f q + D[e] g q := by
  change fderiv ℝ (f + g) q e = _
  rw [fderiv_add (hf.differentiable (by simp) q) (hg.differentiable (by simp) q)]
  rfl

private theorem join_diff_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ST → E} (hf : ContDiff ℝ ∞ f) (q e : ST) :
    fderiv ℝ (fun z ↦ L (f z)) q e = L (fderiv ℝ f q e) :=
  congrArg (fun A : ST →L[ℝ] F ↦ A e)
    (L.hasFDerivAt.comp q (hf.differentiable (by simp) q).hasFDerivAt).fderiv

private theorem join_diff_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ST → E} (hf : ContDiff ℝ ∞ f) (q e u : ST) :
    fderiv ℝ (fun z ↦ fderiv ℝ f z u) q e = fderiv ℝ (fun z ↦ fderiv ℝ f z e) q u := by
  have h (v w : ST) :
      fderiv ℝ (fun z ↦ fderiv ℝ f z w) q v = fderiv ℝ (fderiv ℝ f) q v w :=
    join_diff_linear (ContinuousLinearMap.apply ℝ E w) (hf.fderiv_right (m := ∞) (by simp)) q v
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq e u

private theorem join_slice_partial_eq {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (q : ST) (i : Fin 3) :
    temporalSlicePartial i (fun x ↦ f (q.1, x)) q.2 = fderiv ℝ f q eₓ[i] := by
  let A : Space →L[ℝ] ST := (0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)
  have hA : HasFDerivAt (fun x : Space ↦ (q.1, x)) A q.2 :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2
  change fderiv ℝ (f ∘ fun x ↦ (q.1, x)) q.2 (EuclideanSpace.basisFun (Fin 3) ℝ i) = _
  rw [((hf.differentiable (by simp) q).hasFDerivAt.comp q.2 hA).fderiv,
    ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply]
  rfl

private theorem join_drift_div_eq {B : ST → Space} (hB : ContDiff ℝ ∞ B) (q : ST) :
    joinDriftDiv B q.1 q.2 = ∑ i : Fin 3, (fderiv ℝ B q eₓ[i]) i := by
  change (∑ i : Fin 3, temporalSlicePartial i (fun x ↦ B (q.1, x) i) q.2) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (join_slice_partial_eq
    (f := fun z ↦ B z i) ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB) q i).trans
    (join_diff_linear (EuclideanSpace.proj (𝕜 := ℝ) i) hB q eₓ[i])

private theorem join_transport_sum (B : ST → Space) (c : ST → ℝ) (f : ST → ℂ) :
    backwardShiftedTransport B c f = fun q ↦
      D[eₐ] f q + (∑ i : Fin 3, (B q i : ℂ) * D[eₓ[i]] f q) + (c q : ℂ) * f q := by
  funext q
  have hB : ∑ i : Fin 3, B q i • eₓ[i] = (0, B q) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
    · simpa only [Prod.snd_sum, Prod.smul_snd, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (B q)
  have heq : (1, B q) = eₐ + ∑ i : Fin 3, B q i • eₓ[i] := by
    rw [hB]
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [backwardShiftedTransport, heq, map_add, map_sum]
  simp only [ContinuousLinearMap.map_smul, Complex.real_smul]

private theorem join_table_apply {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (d : ι → JoinSpatialMonomial) {c : ι → ST → ℂ} (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (f : ST → ℂ) (q : ST) :
    (joinSpatialTableOperator I d hc).apply f q =
      ∑ i ∈ I, ((d i).coefficientOperator (hc i)).apply f q := by
  unfold joinSpatialTableOperator
  rw [← Finset.sum_map_toList]
  induction I.toList with
  | nil => exact zero_mul _
  | cons i is ih =>
      simp only [List.map_cons, joinSpatialOperator, JoinDifferentialOperator.apply, Pi.add_apply,
        List.sum_cons, ih]


private theorem join_diff_ofReal {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (q e : ST) : D[e] (fun z ↦ (f z : ℂ)) q = (fderiv ℝ f q e : ℂ) :=
  join_diff_linear Complex.ofRealCLM hf q e

private theorem join_graph_forward_apply (b : ℝ) {B : ST → Space}
    {d : Fin 3 → Fin 3 → ST → ℝ} {W : ℝ → Space → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[b,B,d,W] i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[b,B,d,W] i q : ℂ)))
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) {f : ST → ℂ} (hf : ContDiff ℝ ∞ f) :
    (joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU).apply f =
      fun q ↦ backwardTestWave B (backwardHalfDivergenceShift B (-b)) (fun i j ↦ d j i) f q +
        ((W q.1 q.2 : ℂ) + U q.1) * f q := by
  let c : ST → ℝ := backwardHalfDivergenceShift B (-b)
  let β (i : Fin 3) : ST → ℝ := fun q ↦ B q i
  let βt (i : Fin 3) : ST → ℝ := fun q ↦ (fderiv ℝ B q eₐ) i
  let βc (i : Fin 3) : ST → ℂ := fun q ↦ (β i q : ℂ)
  let cc : ST → ℂ := fun q ↦ (c q : ℂ)
  have hβ (i : Fin 3) : ContDiff ℝ ∞ (β i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB
  have hβc (i : Fin 3) : ContDiff ℝ ∞ (βc i) := Complex.ofRealCLM.contDiff.comp (hβ i)
  have hc : ContDiff ℝ ∞ c := contDiff_backwardHalfDivergenceShift hB (-b)
  have hcc : ContDiff ℝ ∞ cc := Complex.ofRealCLM.contDiff.comp hc
  have hcform (q : ST) :
      ((1 / 2 : ℝ) • joinDriftDiv B q.1 + (fun _ : Space ↦ b)) q.2 = c q := by
    change (1 / 2 : ℝ) * joinDriftDiv B q.1 q.2 + b = backwardHalfDivergenceShift B (-b) q
    rw [backwardHalfDivergenceShift,
      ← join_drift_div_eq hB q]
    ring
  have hβt (i : Fin 3) : ContDiff ℝ ∞ (βt i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (join_diff_smooth hB eₐ)
  have hβtime (q : ST) (i : Fin 3) : fderiv ℝ (β i) q eₐ = βt i q :=
    join_diff_linear (EuclideanSpace.proj (𝕜 := ℝ) i) hB q eₐ
  have hctime (q : ST) :
      fderiv ℝ c q eₐ = (1 / 2 : ℝ) * ∑ i : Fin 3, fderiv ℝ (βt i) q eₓ[i] := by
    have he : c = fun z ↦ (1 / 2 : ℝ) * (∑ i : Fin 3, fderiv ℝ (β i) z eₓ[i]) + b := by
      funext z
      rw [← hcform z, joinDriftDiv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2
      change (∑ i : Fin 3, temporalSlicePartial i (fun x ↦ β i (z.1, x)) z.2) = _
      exact Finset.sum_congr rfl fun i _ ↦ join_slice_partial_eq (hβ i) z i
    have hder : ContDiff ℝ ∞ (fun z ↦ ∑ i : Fin 3, fderiv ℝ (β i) z eₓ[i]) :=
      ContDiff.sum fun i _ ↦ join_diff_smooth (hβ i) eₓ[i]
    rw [he, fderiv_add_const, fderiv_const_mul (hder.differentiable (by simp) q),
      fderiv_fun_sum (fun i _ ↦ ((join_diff_smooth (hβ i) eₓ[i]).differentiable (by simp)) q)]
    change (1 / 2 : ℝ) * (∑ i : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ (β i) z eₓ[i]) q) eₐ = _
    rw [show (∑ i : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ (β i) z eₓ[i]) q) eₐ =
      ∑ i : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ (β i) z eₓ[i]) q eₐ from
      map_sum (ContinuousLinearMap.apply ℝ ℝ eₐ)
        (fun i : Fin 3 ↦ fderiv ℝ (fun z ↦ fderiv ℝ (β i) z eₓ[i]) q) Finset.univ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [join_diff_comm (hβ i)]
    exact congrArg (fun u : ST → ℝ ↦ fderiv ℝ u q eₓ[i]) (funext fun z ↦ hβtime z i)
  have hdiff (q e : ST) :
      D[e] (backwardShiftedTransport B c f) q =
        D[e] (D[eₐ] f) q +
        (∑ i : Fin 3, (D[e] (βc i) q * D[eₓ[i]] f q + βc i q * D[e] (D[eₓ[i]] f) q)) +
        (D[e] cc q * f q + cc q * D[e] f q) := by
    have hsum : ContDiff ℝ ∞ (fun z ↦ ∑ i : Fin 3, βc i z * D[eₓ[i]] f z) :=
      ContDiff.sum fun i _ ↦ (hβc i).mul (join_diff_smooth hf eₓ[i])
    rw [join_transport_sum B c f]
    change D[e] (fun z ↦ D[eₐ] f z + (∑ i : Fin 3, βc i z * D[eₓ[i]] f z) + cc z * f z) q = _
    rw [join_diff_add ((join_diff_smooth hf eₐ).add hsum) (hcc.mul hf) q e,
      join_diff_add (join_diff_smooth hf eₐ) hsum q e,
      join_diff_mul hcc hf q e,
      join_diff_sum (fun i ↦ (hβc i).mul (join_diff_smooth hf eₓ[i])) q e]
    simp only [join_diff_mul (hβc _) (join_diff_smooth hf _)]
  have hmetric (q : ST) (i : Fin 3) :
      D[eₓ[i]] (fun z ↦ ∑ j : Fin 3, d j i z • D[eₓ[j]] f z) q =
        ∑ j : Fin 3, ((fderiv ℝ (d j i) q eₓ[i] : ℂ) * D[eₓ[j]] f q +
          (d j i q : ℂ) * D[eₓ[i]] (D[eₓ[j]] f) q) := by
    simp only [Complex.real_smul]
    have hs (j : Fin 3) : ContDiff ℝ ∞ (fun z ↦ (d j i z : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hd j i)
    calc
      D[eₓ[i]] (fun z ↦ ∑ j : Fin 3, (d j i z : ℂ) * D[eₓ[j]] f z) q =
          ∑ j : Fin 3, D[eₓ[i]] (fun z ↦ (d j i z : ℂ) * D[eₓ[j]] f z) q :=
        join_diff_sum (fun j ↦ (hs j).mul (join_diff_smooth hf eₓ[j])) q eₓ[i]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        exact (join_diff_mul (hs j) (join_diff_smooth hf eₓ[j]) q eₓ[i]).trans
          (congrArg (fun z : ℂ ↦ z * D[eₓ[j]] f q + (d j i q : ℂ) * D[eₓ[i]] (D[eₓ[j]] f) q)
            (join_diff_ofReal (hd j i) q eₓ[i]))
  funext q
  have hscalar : (graph₁[b,B,d,W] none q : ℂ) = 2 * cc q := by
    change ((joinDriftDiv B q.1 q.2 + 2 * b : ℝ) : ℂ) = 2 * (c q : ℂ)
    have he : joinDriftDiv B q.1 q.2 + 2 * b = 2 * c q := by
      rw [← hcform q]
      change _ = 2 * ((1 / 2 : ℝ) * joinDriftDiv B q.1 q.2 + b)
      ring
    rw [he, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [joinScalarOperator]
  simp only [JoinDifferentialOperator.apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  rw [join_table_apply, join_table_apply, backwardTestWave, join_transport_sum B c
    (backwardShiftedTransport B c f)]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    joinT1Monomial, joinT2Monomial, JoinSpatialMonomial.coefficientOperator,
    JoinDifferentialOperator.apply, Pi.mul_apply, hscalar, hdiff, hmetric]
  have hspβ (i j : Fin 3) :
      temporalSlicePartial i (fun x ↦ B (q.1, x) j) q.2 = fderiv ℝ (β j) q eₓ[i] :=
    join_slice_partial_eq (hβ j) q i
  have hspβt (i : Fin 3) : temporalSlicePartial i (fun x ↦ (fderiv ℝ B (q.1, x) eₐ) i) q.2 =
      fderiv ℝ (βt i) q eₓ[i] := join_slice_partial_eq (hβt i) q i
  have hspc (i : Fin 3) :
      temporalSlicePartial i ((1 / 2 : ℝ) • joinDriftDiv B q.1 + (fun _ : Space ↦ b)) q.2 =
        fderiv ℝ c q eₓ[i] := by
    rw [show ((1 / 2 : ℝ) • joinDriftDiv B q.1 + (fun _ : Space ↦ b)) =
      (fun x ↦ c (q.1, x)) from funext fun x ↦ hcform (q.1, x)]
    exact join_slice_partial_eq hc q i
  have hspd (i j : Fin 3) :
      temporalSlicePartial i (fun x ↦ d j i (q.1, x)) q.2 = fderiv ℝ (d j i) q eₓ[i] :=
    join_slice_partial_eq (hd j i) q i
  have hdβ (i : Fin 3) (e : ST) : D[e] (βc i) q = (fderiv ℝ (β i) q e : ℂ) :=
    join_diff_ofReal (hβ i) q e
  have hdc (e : ST) : D[e] cc q = (fderiv ℝ c q e : ℂ) := join_diff_ofReal hc q e
  have hmixed (i : Fin 3) : D[eₐ] (D[eₓ[i]] f) q = D[eₓ[i]] (D[eₐ] f) q :=
    join_diff_comm hf q eₐ eₓ[i]
  simp only [joinT1JetIndex, joinT2JetSlot, JoinTemporalCoefficient.coefficient, Pi.smul_apply,
    Pi.add_apply, Pi.mul_apply, smul_eq_mul, hcform q, hspβ, hspβt, hspc, hspd,
    hdβ, hdc, hmixed, hβtime, hctime, join_transport_sum B c f, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_div, Complex.ofReal_one, Fin.sum_univ_three, β, βt, βc, cc, Prod.eta]
  ring


private def join_sum_operator : List JoinDifferentialOperator → JoinDifferentialOperator
  | [] => .mul 0 contDiff_const
  | A :: As => .add A (join_sum_operator As)

private theorem join_sum_operator_apply (As : List JoinDifferentialOperator) (f : ST → ℂ) (q : ST) :
    (join_sum_operator As).apply f q = (As.map fun A ↦ A.apply f q).sum := by
  induction As with
  | nil => exact zero_mul _
  | cons A As ih =>
      simp only [join_sum_operator, JoinDifferentialOperator.apply, Pi.add_apply, List.map_cons,
        List.sum_cons, ih]

private theorem join_sum_operator_transpose (As : List JoinDifferentialOperator)
    (f : ST → ℂ) (q : ST) :
    (join_sum_operator As).transpose.apply f q = (As.map fun A ↦ A.transpose.apply f q).sum := by
  induction As with
  | nil => exact zero_mul _
  | cons A As ih =>
      simp only [join_sum_operator, JoinDifferentialOperator.transpose, JoinDifferentialOperator.apply,
        Pi.add_apply, List.map_cons, List.sum_cons, ih]

private theorem join_graph_wave_pairing (b : ℝ) {B : ST → Space}
    {d : Fin 3 → Fin 3 → ST → ℝ} {W : ℝ → Space → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW : ContDiff ℝ ∞ (Function.uncurry W))
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) {f u : ST → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hu : ContDiff ℝ ∞ u) :
    (∫ q, (backwardTestWave B (backwardHalfDivergenceShift B (-b)) (fun i j ↦ d j i) u q +
        ((W q.1 q.2 : ℂ) + U q.1) * u q) * f q) =
      ∫ q, u q * (backwardTestWave B (backwardHalfDivergenceShift B b) d f q +
        ((W q.1 q.2 : ℂ) + U q.1) * f q) := by
  let c := backwardHalfDivergenceShift B (-b)
  let c' := backwardHalfDivergenceShift B b
  let β (i : Fin 3) : ST → ℝ := fun q ↦ B q i
  let βc (i : Fin 3) : ST → ℂ := fun q ↦ (β i q : ℂ)
  have hβ (i : Fin 3) : ContDiff ℝ ∞ (β i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB
  have hβc (i : Fin 3) : ContDiff ℝ ∞ (βc i) := Complex.ofRealCLM.contDiff.comp (hβ i)
  have hc : ContDiff ℝ ∞ c := contDiff_backwardHalfDivergenceShift hB (-b)
  let R (i : Fin 3) : JoinDifferentialOperator :=
    .comp (.mul (βc i) (hβc i)) (.direction eₓ[i])
  let A := JoinDifferentialOperator.add
    (.add (.direction eₐ) (join_sum_operator (Finset.univ.toList.map R)))
    (.mul (fun q ↦ (c q : ℂ)) (Complex.ofRealCLM.contDiff.comp hc))
  have hA (v : ST → ℂ) : A.apply v = backwardShiftedTransport B c v := by
    rw [join_transport_sum]
    funext q
    simp only [A, JoinDifferentialOperator.apply, Pi.add_apply, Pi.mul_apply,
      join_sum_operator_apply, List.map_map, Finset.sum_map_toList, R, Function.comp_def, βc, β]
  have hAt (v : ST → ℂ) (hv : ContDiff ℝ ∞ v) :
      A.transpose.apply v = fun q ↦ -backwardShiftedTransport B c' v q := by
    rw [join_transport_sum]
    funext q
    have hterm (i : Fin 3) : (R i).transpose.apply v q =
        -(D[eₓ[i]] (βc i) q * v q + βc i q * D[eₓ[i]] v q) := by
      change (-1 : ℂ) * D[eₓ[i]] (fun z ↦ βc i z * v z) q = _
      rw [join_diff_mul (hβc i) hv q eₓ[i], neg_one_mul]
    have hdβ (i : Fin 3) : D[eₓ[i]] (βc i) q = ((fderiv ℝ B q eₓ[i]) i : ℂ) := by
      rw [show D[eₓ[i]] (βc i) q = (fderiv ℝ (β i) q eₓ[i] : ℂ) from join_diff_ofReal (hβ i) q eₓ[i]]
      exact congrArg Complex.ofReal (join_diff_linear (EuclideanSpace.proj (𝕜 := ℝ) i) hB q eₓ[i])
    simp only [A, JoinDifferentialOperator.transpose, JoinDifferentialOperator.apply,
      Pi.add_apply, Pi.mul_apply, join_sum_operator_transpose, List.map_map, Finset.sum_map_toList,
      Function.comp_def, hterm, hdβ, βc, β, c, c', backwardHalfDivergenceShift, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Fin.sum_univ_three]
    ring
  let flux (ij : Fin 3 × Fin 3) : JoinDifferentialOperator :=
    .comp (.direction eₓ[ij.1]) (.comp
      (.mul (fun q ↦ -(d ij.2 ij.1 q : ℂ)) (Complex.ofRealCLM.contDiff.comp (hd ij.2 ij.1)).neg)
      (.direction eₓ[ij.2]))
  let M := join_sum_operator (Finset.univ.toList.map flux)
  have hM (v : ST → ℂ) (hv : ContDiff ℝ ∞ v) (q : ST) : M.apply v q =
      -∑ i : Fin 3, D[eₓ[i]] (fun z ↦ ∑ j : Fin 3, d j i z • D[eₓ[j]] v z) q := by
    have hterm (ij : Fin 3 × Fin 3) : (flux ij).apply v q =
        -D[eₓ[ij.1]] (fun z ↦ (d ij.2 ij.1 z : ℂ) * D[eₓ[ij.2]] v z) q := by
      change fderiv ℝ ((fun z ↦ -(d ij.2 ij.1 z : ℂ)) * D[eₓ[ij.2]] v) q eₓ[ij.1] = _
      have he : (fun z ↦ -(d ij.2 ij.1 z : ℂ)) * D[eₓ[ij.2]] v =
          -(fun z ↦ (d ij.2 ij.1 z : ℂ) * D[eₓ[ij.2]] v z) :=
        funext fun z ↦ neg_mul _ _
      rw [he, fderiv_neg]
      rfl
    simp only [M, join_sum_operator_apply, List.map_map, Finset.sum_map_toList, Function.comp_def,
      Fintype.sum_prod_type, hterm, Finset.sum_neg_distrib, Complex.real_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (join_diff_sum (fun j ↦ (Complex.ofRealCLM.contDiff.comp (hd j i)).mul
      (join_diff_smooth hv eₓ[j])) q eₓ[i]).symm
  have hMt (v : ST → ℂ) (hv : ContDiff ℝ ∞ v) (q : ST) : M.transpose.apply v q =
      -∑ i : Fin 3, D[eₓ[i]] (fun z ↦ ∑ j : Fin 3, d i j z • D[eₓ[j]] v z) q := by
    have hterm (ij : Fin 3 × Fin 3) : (flux ij).transpose.apply v q =
        -D[eₓ[ij.2]] (fun z ↦ (d ij.2 ij.1 z : ℂ) * D[eₓ[ij.1]] v z) q := by
      change (-1 : ℂ) * D[eₓ[ij.2]]
        (fun z ↦ -(d ij.2 ij.1 z : ℂ) * ((-1 : ℂ) * D[eₓ[ij.1]] v z)) q = _
      simp only [neg_one_mul, neg_mul_neg]
    simp only [M, join_sum_operator_transpose, List.map_map, Finset.sum_map_toList, Function.comp_def,
      Fintype.sum_prod_type, hterm, Finset.sum_neg_distrib, Complex.real_smul]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (join_diff_sum (fun j ↦ (Complex.ofRealCLM.contDiff.comp (hd i j)).mul
      (join_diff_smooth hv eₓ[j])) q eₓ[i]).symm
  let L := JoinDifferentialOperator.add (.add (.comp A A) M)
    (.mul (fun q ↦ (W q.1 q.2 : ℂ) + U q.1)
      ((Complex.ofRealCLM.contDiff.comp hW).add (hU.comp contDiff_fst)))
  have hconjNeg (v : ST → ℂ) (q : ST) :
      backwardShiftedTransport B c' (fun z ↦ -v z) q = -backwardShiftedTransport B c' v q := by
    change fderiv ℝ (-v) q (1, B q) + c' q • -v q = _
    rw [fderiv_neg]
    change -fderiv ℝ v q (1, B q) + c' q • -v q =
      -(fderiv ℝ v q (1, B q) + c' q • v q)
    rw [smul_neg, neg_add]
  have hleft (q : ST) : L.apply u q =
      backwardTestWave B c (fun i j ↦ d j i) u q + ((W q.1 q.2 : ℂ) + U q.1) * u q := by
    simp only [L, JoinDifferentialOperator.apply, Pi.add_apply, Pi.mul_apply, hA, hM u hu, backwardTestWave]
    ring
  have hright (q : ST) : L.transpose.apply f q =
      backwardTestWave B c' d f q + ((W q.1 q.2 : ℂ) + U q.1) * f q := by
    change A.transpose.apply (A.transpose.apply f) q + M.transpose.apply f q +
      ((W q.1 q.2 : ℂ) + U q.1) * f q = _
    rw [hAt _ (A.transpose.contDiff_apply hf), hAt f hf]
    dsimp only
    rw [hconjNeg (backwardShiftedTransport B c' f) q, neg_neg, hMt f hf]
    unfold backwardTestWave
    ring
  simpa only [hleft, hright] using L.integral_apply_mul_eq_integral_mul_transpose hu hf hfc


/-- The formal transpose of the graph table reverses the transport shift and
the order of the metric indices. The graph table uses the signed shift. -/
theorem joinGraphScalarOperator_transpose_apply (b : ℝ) {B : ST → Space}
    {d : Fin 3 → Fin 3 → ST → ℝ} {W : ℝ → Space → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW : ContDiff ℝ ∞ (Function.uncurry W))
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[b,B,d,W] i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[b,B,d,W] i q : ℂ)))
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (f : Tests) :
    (joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU).transpose.apply f =
      fun q ↦ backwardTestWave B (backwardHalfDivergenceShift B b) d f q +
        ((W q.1 q.2 : ℂ) + U q.1) * f.val q := by
  let L := joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU
  let exactTest : ST → ℂ := fun q ↦ backwardTestWave B (backwardHalfDivergenceShift B b) d f q +
    ((W q.1 q.2 : ℂ) + U q.1) * f.val q
  let diff := L.transpose.apply f - exactTest
  have hex : ContDiff ℝ ∞ exactTest :=
    (contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB b) hd f.property.1).add
      (((Complex.ofRealCLM.contDiff.comp hW).add (hU.comp contDiff_fst)).mul f.property.1)
  have hexc : HasCompactSupport exactTest :=
    (hasCompactSupport_backwardTestWave B (backwardHalfDivergenceShift B b) d f.property.2).add
      f.property.2.mul_left
  have hdif := (L.transpose.contDiff_apply f.property.1).sub hex
  have hdifc := (L.transpose.hasCompactSupport_apply f.property.2).sub hexc
  let u : ST → ℂ := fun q ↦ conj (diff q)
  have hu : ContDiff ℝ ∞ u := contDiff_weightedPhysicalTest_conj hdif
  have he : (∫ q, u q * L.transpose.apply f q) = ∫ q, u q * exactTest q := by
    have hpart : (∫ q, L.apply u q * f.val q) = ∫ q, u q * L.transpose.apply f q :=
      L.integral_apply_mul_eq_integral_mul_transpose hu f.property.1 f.property.2
    have hforward := join_graph_forward_apply (f := u) b hB hd hs₁ hs₂ hU hu
    exact hpart.symm.trans ((congrArg (fun A : ST → ℂ ↦ ∫ q, A q * f.val q) hforward).trans
      (join_graph_wave_pairing (u := u) b hB hd hW hU f.property.1 f.property.2 hu))
  have hleft : Integrable (fun q ↦ u q * L.transpose.apply f q) :=
    (hu.continuous.mul (L.transpose.contDiff_apply f.property.1).continuous).integrable_of_hasCompactSupport
      (L.transpose.hasCompactSupport_apply f.property.2).mul_left
  have hright : Integrable (fun q ↦ u q * exactTest q) :=
    (hu.continuous.mul hex.continuous).integrable_of_hasCompactSupport hexc.mul_left
  have hzero : (∫ q, u q * diff q) = 0 := by
    simp only [diff, Pi.sub_apply, mul_sub]
    rw [integral_sub hleft hright, he, sub_self]
  have hprod : Integrable (fun q ↦ u q * diff q) :=
    (hu.continuous.mul hdif.continuous).integrable_of_hasCompactSupport hdifc.mul_left
  have hre : (fun q ↦ (u q * diff q).re) = fun q ↦ Complex.normSq (diff q) := by
    funext q
    simp only [u, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hn : (∫ q, Complex.normSq (diff q)) = 0 := by
    rw [← hre]
    change (∫ q, RCLike.re (u q * diff q)) = 0
    rw [integral_re hprod, hzero]
    rfl
  funext q
  by_contra hq
  have hne : Complex.normSq (diff q) ≠ 0 :=
    fun hz ↦ hq (sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz))
  have hpos : 0 < ∫ q, Complex.normSq (diff q) := by
    have hc : Continuous (fun q ↦ Complex.normSq (diff q)) := Complex.continuous_normSq.comp hdif.continuous
    have hs : HasCompactSupport (fun q ↦ Complex.normSq (diff q)) :=
      hdifc.comp_left Complex.normSq_zero
    exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs (fun q ↦ Complex.normSq_nonneg _) hne
  exact hpos.ne' hn

end GraphTranspose

/-- The graph low branch tested inside the ball, with the exact regular
joining error. The selection adjoint uses the positive parameter convention. The signed
forward shift in the error and in the coefficient table is its negative. -/
theorem joinWaveSelection_low_eq_on_ball
    {a h δ r R₁ R₂ : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hR : r + R₁ < R₂)
    (x₀ : Space) (ρ χ : S)
    (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (b : ℝ) (B : ST → Space) (d : Fin 3 → Fin 3 → ST → ℝ) (W₀ : ℝ → Space → ℝ)
    (β βt : Fin 3 → ℝ → ℝ) (dInf : Fin 3 → Fin 3 → ℝ → ℝ) (WInf : ℝ → ℝ)
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : ContDiff ℝ ∞ (Function.uncurry W₀))
    (hχreal : ∀ x, (χ x).im = 0)
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[-b,B,d,W₀] i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[-b,B,d,W₀] i q : ℂ)))
    (V₀ : ℝ → ℝ)
    (hU : ContDiff ℝ ∞ (fun t ↦ ((sourceScheduleScale h δ t ^ (-2 : ℤ) * V₀ t : ℝ) : ℂ)))
    {w W G F : ST → ℂ} {v g GF : ℝ → L²}
    (hw : LocallyIntegrable w μ[a])
    {χ₁ : Space → ℂ}
    (hχ₁ : ∀ x ∈ Metric.closedBall x₀ R₁, ∀ y ∈ Metric.closedBall x (2 * r), χ₁ y = 1)
    (hw₁ : MemLp (fun q ↦ χ₁ q.2 * w q) 2 μ[a])
    (hW : MemLp W 2 μ[a]) (hG : MemLp G 2 μ[a])
    (hv : ∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun x ↦ χ₁ x * w (t, x))
    (hFourier : ∀ᵐ t ∂ν[a], (𝓕 (v t) : L²) =ᵐ[dx] fun x ↦ W (t, x))
    (hg : ∀ᵐ t ∂ν[a], g t =ᵐ[dx] fun x ↦ G (t, x))
    (hvelocity : ∀ p : Tests, Prod.fst '' tsupport (p : ST → ℂ) ⊆ Ioi a →
      (∫ q, (χ₁ q.2 * w q) * (spacetimeTestDt p).val q ∂μ[a]) =
        -(∫ t, physicalHnegOneSlice (g t) (joinSpatialTestSlice p t) ∂ν[a]))
    (hGF : ∀ᵐ t ∂ν[a], GF t =ᵐ[dx] fun ξ ↦ sourceHnegOneProfile F (t, ξ))
    {H : ℝ → ℝ} {S₀ : ST → ℝ} (hH : Measurable H) (hS₀ : Measurable S₀)
    {C : ℝ} (hC : 0 < C) (hlo : ∀ᵐ q ∂μ[a], C ≤ sourceTimeWeight H q.1 * S₀ q)
    (hF : MemLp (sourceX0Profile H S₀ F) 2 μ[a])
    (hweak : ∀ p : Tests, tsupport (p : ST → ℂ) ⊆ Ioi a ×ˢ Metric.ball x₀ R₂ →
      (∫ q, w q * (joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU).transpose.apply p q ∂μ[a]) =
        ∫ t, physicalHnegOneTest GF (contDiff_weightedPhysicalTest_conj p.property.1)
          (hasCompactSupport_weightedPhysicalTest_conj p.property.2) t ∂ν[a])
    (hlate : ∀ t ∈ Ioi a, 1 < Real.log (sourceScheduleScale h δ t)⁻¹)
    (f : Tests) (hf : tsupport (f : ST → ℂ) ⊆ Ioi a ×ˢ Metric.closedBall x₀ R₁)
    (hχ : ∀ x ∈ Metric.closedBall x₀ R₁, χ x = 1)
    {K : Set Space} (hK : IsCompact K)
    (hjets : ∀ j : JoinTemporalCoefficient,
      JoinCoefficientJetBounds K (Prod.fst '' tsupport (f : ST → ℂ))
        (sourceScheduleScale h δ) 0 (j.coefficient (-b) B d W₀) (j.exteriorConstant (-b) β βt dInf WInf))
    (hb₁ : ∀ i, ContinuousOn (ext₁[-b,β,βt,dInf,WInf] i) (Prod.fst '' tsupport (f : ST → ℂ)))
    (hb₂ : ∀ i, ContinuousOn (ext₂[-b,β,βt,dInf,WInf] i) (Prod.fst '' tsupport (f : ST → ℂ)))
    (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
    (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice) (Q : ℝ → TemporalCoefficientSlice)
    (hP : ∀ t ∈ Prod.fst '' tsupport (f : ST → ℂ), ∀ i,
      (P i t).physical = fun x ↦ (B (t, x) i : ℂ))
    (hPt : ∀ t ∈ Prod.fst '' tsupport (f : ST → ℂ), ∀ i,
      (Pt i t).physical = fun x ↦ ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hD : ∀ t ∈ Prod.fst '' tsupport (f : ST → ℂ), ∀ i j,
      (D i j t).physical = fun x ↦ (d j i (t, x) : ℂ))
    (hQ : ∀ t ∈ Prod.fst '' tsupport (f : ST → ℂ),
      (Q t).physical = fun x ↦ (W₀ t x : ℂ))
    (hpre : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ •
      joinLowPreCutoffError ρ h δ graph₁[-b,B,d,W₀] graph₂[-b,B,d,W₀]
        ext₁[-b,β,βt,dInf,WInf] ext₂[-b,β,βt,dInf,WInf]
        W (fun z ↦ (japaneseBracket z.2 : ℂ) * G z) q) 2 μ[a])
    (hpost : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ •
      joinGraphLowError χ ρ h δ (-b) B d W₀ β βt dInf WInf
        W (fun z ↦ (japaneseBracket z.2 : ℂ) * G z) q) 2 μ[a]) :
    let wLow := fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * W q
    let pF := fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * F q
    let E₁ := joinGraphLowError χ ρ h δ (-b) B d W₀ β βt dInf WInf
      W (fun z ↦ (japaneseBracket z.2 : ℂ) * G z)
    let φ := fun q ↦ conj (f.val q)
    let adj := joinWaveSelectionAdjoint B b d (sourceScheduleScale h δ) V₀
      (Function.uncurry W₀) φ
    joinWaveSelectionPairing a (fun q ↦ ((χ q.2).re : ℂ) * adj q) wLow =
      joinWaveSelectionPairing a (fun q ↦ conj (f.val q)) pF +
      joinWaveSelectionPairing a (fun q ↦ conj (f.val q)) E₁ := by
  intro wLow pF E₁ φ adj
  have hlow := joinGraphLow_test_equation_on_ball hh hr hR x₀ ρ χ hρ (-b) B d W₀ β βt dInf WInf
    hs₁ hs₂ hU hw hχ₁ hw₁ hW hG hv hFourier hg hvelocity hGF hH hS₀ hC hlo hF hweak hlate
    f hf hχ hK hjets hb₁ hb₂ P Pt D Q hP hPt hD hQ hpre hpost
  let L := joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU
  change joinWaveSelectionPairing a (fun q ↦ χ q.2 * conj (L.transpose.apply f q)) wLow =
    joinWaveSelectionPairing a φ pF + joinWaveSelectionPairing a φ E₁ at hlow
  have hadj : (fun q ↦ conj (L.transpose.apply f q)) = adj := by
    funext q
    have eq := congrFun (joinGraphScalarOperator_transpose_apply (-b) hB hd hW₀ hs₁ hs₂ hU f) q
    change L.transpose.apply f q = _ at eq
    rw [eq]
    simp only [adj, φ, joinWaveSelectionAdjoint, backwardTestWave_conj, map_add, map_mul,
      Complex.conj_ofReal, Complex.ofReal_add]
    rw [show Function.uncurry W₀ q = W₀ q.1 q.2 from rfl]
    ring
  have htest : (fun q ↦ χ q.2 * conj (L.transpose.apply f q)) = fun q ↦ χ q.2 * adj q :=
    congrArg (fun p : ST → ℂ ↦ fun q ↦ χ q.2 * p q) hadj
  rw [htest] at hlow
  have hre (x : Space) : ((χ x).re : ℂ) = χ x := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im, hχreal]
  simpa only [hre] using hlow

end NLW
