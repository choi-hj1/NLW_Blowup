module

public import NLW.Scalar.JoinPhysicalError
public import NLW.Scalar.TemporalJoinVelocity
public import NLW.Scalar.TemporalPhysicalEquation
public import NLW.Scalar.WeightedLowTemporal

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Physical low-join tests for the decoded weighted inverse -/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)
local notation "Tests" => spacetimeTests Space
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "ν[" a "]" => (Measure.restrict (volume : Measure ℝ) (Ioi a))
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "graph₁[" b "," B "," d "," W "]" =>
  (fun i q ↦ JoinTemporalCoefficient.coefficient (joinT1JetIndex i) b B d W (Prod.fst q) (Prod.snd q))
local notation "graph₂[" b "," B "," d "," W "]" =>
  (fun i q ↦ joinT2JetSlot (fun j ↦ j.coefficient b B d W (Prod.fst q) (Prod.snd q)) i)
local notation "tab₁[" hs "]" => joinSpatialTableOperator Finset.univ joinT1Monomial hs
local notation "tab₂[" hs "]" => joinSpatialTableOperator Finset.univ joinT2Monomial hs

private theorem integrable_fourier_pair {a : ℝ} {u p : ST → ℂ}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (j : ℤ) (hj : j ≤ 4)
    (hu : MemLp (fun z ↦ (japaneseBracket z.2 ^ (-j)) • u z) 2 (sourceTailMeasure a)) :
    Integrable (fun z : ST ↦ u z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2))
      (sourceTailMeasure a) := by
  have ht := memLp_weighted_spatial_fourier_wave hp hpc a (w := fun _ ↦ (1 : ℝ))
    measurable_const continuousOn_const (j := j) hj
  rw [backwardSourceMeasure_eq_sourceTailMeasure] at ht
  have hc : MemLp (fun z : ST ↦ conj ((japaneseBracket z.2 ^ j) •
      𝓕 (fun x ↦ p (z.1, x)) z.2)) 2 (sourceTailMeasure a) := by
    apply (Complex.conjCLE.toContinuousLinearMap.comp_memLp' ht).ae_eq
    exact ae_of_all _ fun z ↦ by
      simp only [Function.comp_apply, one_mul]
      rfl
  apply (hu.integrable_mul hc).congr
  exact ae_of_all _ fun z ↦ by
    simp only [Pi.mul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← zpow_add₀ (japaneseBracket_pos z.2).ne',
      neg_add_cancel, zpow_zero, Complex.ofReal_one, one_mul]

private theorem reconstruct_zero (u : L²) :
    backwardBesselReconstruct 0 u = ((𝓕⁻ u : L²) : 𝓢'(Space, ℂ)) := by
  simpa only [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] using
    besselPotential_backwardBesselReconstruct 0 u

private theorem fourierInv_cutoff_slice (χ₁ : S) {u : L²} {U : ST → ℂ} {t : ℝ}
    (hu : u =ᵐ[dx] fun ξ ↦ U (t, ξ)) :
    let W := (temporalPhysicalCutoffCoefficient χ₁).applyCutoff U
    (𝓕⁻ (jointSpatialSlice W t) : L²) =ᵐ[dx] fun x ↦ χ₁ x * (𝓕⁻ u : L²) x := by
  intro W
  let k : S := 𝓕 χ₁
  let v := backwardBesselCoefficient 0 0 k u
  have hχ : backwardBesselPhysicalCoefficient 0 k = (χ₁ : Space → ℂ) := by
    funext x
    change (0 : ℂ) + (𝓕⁻ (𝓕 χ₁) : S) x = χ₁ x
    rw [fourierInv_fourier_eq, zero_add]
  have hz : temporalPDECutoff 0 χ₁ u = v := by
    apply backwardBesselReconstruct_injective 0
    have hcut := backwardBesselReconstruct_temporalPDECutoff 0 χ₁ u
    simp only [Int.cast_zero] at hcut
    rw [hcut]
    have he := backwardBesselReconstruct_coefficient 0 0 k u
    simp only [Int.cast_zero, hχ] at he
    exact he.symm
  have hprofile : v =ᵐ[dx] fun ξ ↦ W (t, ξ) := by
    have h := temporalPDECutoff_fourier_profile 0 χ₁
      (show u =ᵐ[dx] fun ξ ↦ ((japaneseBracket ξ ^ (0 : ℤ) : ℝ) : ℂ) * U (t, ξ) by
        simpa only [zpow_zero, Complex.ofReal_one, one_mul] using hu)
    rw [hz] at h
    simpa only [W, zpow_zero, Complex.ofReal_one, one_mul] using h
  have hv : jointSpatialSlice W t = v :=
    Lp.ext ((jointSpatialSlice_ae ((Lp.memLp v).ae_eq hprofile)).trans hprofile.symm)
  let hb : MemLp (χ₁ : Space → ℂ) ∞ dx := χ₁.memLp_top
  have hprod : (𝓕⁻ v : L²) = hb.toLp _ • (𝓕⁻ u : L²) := by
    have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ dx 2) :=
      LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
    apply hinj
    change ((𝓕⁻ v : L²) : 𝓢'(Space, ℂ)) =
      ((hb.toLp _ • (𝓕⁻ u : L²) : L²) : 𝓢'(Space, ℂ))
    rw [Lp.toTemperedDistribution_smul_eq χ₁.hasTemperateGrowth hb,
      ← reconstruct_zero v, ← reconstruct_zero u]
    simpa only [v, Int.cast_zero, hχ] using backwardBesselReconstruct_coefficient 0 0 k u
  rw [hv, hprod]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hb.toLp _) (𝓕⁻ u : L²), hb.coeFn_toLp]
    with x hx hb'
  exact hx.trans (congrArg (fun z : ℂ ↦ z * (𝓕⁻ u : L²) x) hb')

/-- The temporal cutoff profile of an order-zero inverse has the physical
representative obtained by multiplying the unlocalized displacement by the cutoff. -/
theorem join_low_cutoff_inverse_slice {a : ℝ} {U w : ST → ℂ} {u : ℝ → L²}
    (χ₁ : S) (hu : ∀ᵐ t ∂ν[a], u t =ᵐ[dx] fun x ↦ w (t, x))
    (hU : ∀ᵐ t ∂ν[a], (𝓕 (u t) : L²) =ᵐ[dx] fun ξ ↦ U (t, ξ)) :
    ∀ᵐ t ∂ν[a], (𝓕⁻ (jointSpatialSlice ((temporalPhysicalCutoffCoefficient χ₁).applyCutoff U) t)
      : L²) =ᵐ[dx] fun x ↦ χ₁ x * w (t, x) := by
  filter_upwards [hu, hU] with t hut hUt
  have h := fourierInv_cutoff_slice χ₁ hUt
  dsimp only at h
  rw [fourierInv_fourier_eq] at h
  exact h.trans (hut.mono fun x hx ↦ congrArg (χ₁ x * ·) hx)

section Equation

variable {a b h δ R₂ : ℝ} {x₀ : Space}
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable {W₀ : ℝ → Space → ℝ} {V₀ : ℝ → ℝ}

local notation "potential" =>
  (fun q : ST ↦ W₀ (Prod.fst q) (Prod.snd q) +
    sourceScheduleScale h δ (Prod.fst q) ^ (-2 : ℤ) * V₀ (Prod.fst q))
local notation "shift" => backwardHalfDivergenceShift B (-b)
local notation "domain" => Set.prod (Ioi a) (Metric.ball x₀ R₂)
local notation "adjoint[" hB "," hc "," hd "]" =>
  weightedLevelWaveAdjoint domain (V := potential) hB hc hd

/-- The real compact-test pairing for the decoded weighted inverse at a
Hermitian source gives the full physical weak equation on the larger ball.
The source slices are the order-minus-one Fourier coordinates of that source. -/
theorem join_low_inverse_weak_equation
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : ContDiff ℝ ∞ (Function.uncurry W₀))
    (hV : ContDiff ℝ ∞ potential)
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[-b,B,d,W₀] i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[-b,B,d,W₀] i q : ℂ)))
    (hU : ContDiff ℝ ∞ (fun t ↦ ((sourceScheduleScale h δ t ^ (-2 : ℤ) * V₀ t : ℝ) : ℂ)))
    {U F' w : ST → ℂ} {u : ℝ → L²}
    (hU₀ : MemLp U 2 (sourceTailMeasure a))
    (hF₁ : MemLp (sourceHnegOneProfile F') 2 (sourceTailMeasure a))
    (hw : MemLp w 2 (sourceTailMeasure a))
    (hu : ∀ᵐ t ∂ν[a], u t =ᵐ[dx] fun x ↦ w (t, x))
    (huF : ∀ᵐ t ∂ν[a], (𝓕 (u t) : L²) =ᵐ[dx] fun ξ ↦ U (t, ξ))
    (hUreal : joint_hermitian_ae (sourceTailMeasure a) U)
    (hFreal : joint_hermitian_ae (sourceTailMeasure a) F')
    (hpair : ∀ p : weightedLevelCompactTests domain,
      let adj := adjoint[hB,contDiff_backwardHalfDivergenceShift hB (-b),hd]
      let l := fun q ↦ U q * conj (weightedLevelTestFourier (adj p) q)
      let r := fun q ↦ F' q * conj (weightedLevelTestFourier (p : ST → ℝ) q)
      Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
      (∫ q, (l q).re ∂sourceTailMeasure a) = ∫ q, (r q).re ∂sourceTailMeasure a) :
    let GF := jointSpatialSlice (sourceHnegOneProfile F')
    (∀ᵐ t ∂ν[a], GF t =ᵐ[dx] fun ξ ↦ sourceHnegOneProfile F' (t, ξ)) ∧
    ∀ p : Tests, tsupport (p : ST → ℂ) ⊆ domain →
      (∫ q, w q * (joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU).transpose.apply p q ∂μ[a]) =
        ∫ t, physicalHnegOneTest GF (contDiff_weightedPhysicalTest_conj p.property.1)
          (hasCompactSupport_weightedPhysicalTest_conj p.property.2) t ∂ν[a] := by
  intro GF
  have hGF := (memLp_jointSpatialSlice hF₁).2.1
  refine ⟨hGF, fun p hps ↦ ?_⟩
  let L := joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU
  let q : ST → ℂ := fun z ↦ conj (p.val z)
  let A : ST → ℂ := fun z ↦ conj (L.transpose.apply p z)
  have hq := contDiff_weightedPhysicalTest_conj p.property.1
  have hqc := hasCompactSupport_weightedPhysicalTest_conj p.property.2
  have hqs : tsupport q ⊆ domain :=
    (tsupport_comp_subset (map_zero (starRingEnd ℂ)) p.val).trans hps
  have hA := contDiff_weightedPhysicalTest_conj (L.transpose.contDiff_apply p.property.1)
  have hAc := hasCompactSupport_weightedPhysicalTest_conj
    (L.transpose.hasCompactSupport_apply p.property.2)
  have htranspose (t : ℝ) :
      (fun x ↦ backwardTestWave B shift d q (t, x) + potential (t, x) • q (t, x)) =
        fun x ↦ A (t, x) := by
    funext x
    let z : ST := (t, x)
    change backwardTestWave B shift d q z + potential z • q z = A z
    have he := congrFun (joinGraphScalarOperator_transpose_apply (-b) hB hd hW₀ hs₁ hs₂ hU p) z
    change L.transpose.apply p z = _ at he
    simp only [A, he, q, backwardTestWave_conj, map_add, map_mul, Complex.conj_ofReal,
      Complex.real_smul, Complex.ofReal_add]
  have hc := contDiff_backwardHalfDivergenceShift hB (-b)
  have h := weighted_level_complex_adjoint_pairing hB hc hd hV adjoint[hB,hc,hd]
    (weightedLevelWaveAdjoint_apply hB hc hd) hUreal hFreal hpair hq hqc hqs
  change (∫ z : ST, U z * conj (𝓕 (fun x ↦
      backwardTestWave B shift d q (z.1, x) + potential (z.1, x) • q (z.1, x)) z.2)
        ∂sourceTailMeasure a) =
    ∫ z : ST, F' z * conj (𝓕 (fun x ↦ q (z.1, x)) z.2) ∂sourceTailMeasure a at h
  simp only [htranspose] at h
  have : IsFiniteMeasureOnCompacts (sourceTailMeasure a) := by
    rw [← backwardSourceMeasure_eq_sourceTailMeasure]
    infer_instance
  have ht : MemLp (fun z ↦ conj (A z)) 2 (sourceTailMeasure a) :=
    (contDiff_weightedPhysicalTest_conj hA).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_weightedPhysicalTest_conj hAc)
  have hi := hw.integrable_mul ht
  have hIA := integrable_fourier_pair hA hAc 0 (by decide)
    (by simpa only [neg_zero, zpow_zero, one_smul] using hU₀)
  have hFchart : MemLp (fun z : ST ↦ (japaneseBracket z.2)⁻¹ • F' z) 2 (sourceTailMeasure a) :=
    hF₁
  have hIq := integrable_fourier_pair hq hqc 1 (by decide)
    (by simpa only [zpow_neg, zpow_one] using hFchart)
  have hphys := integral_physical_eq_fourier_of_slice hA hAc hu huF hi hIA
  have hsrc := (integral_fourier_eq_physicalHnegOneTest hq hqc hGF hIq).2
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]
  simpa only [A, L, GF, starRingEnd_self_apply] using hphys.trans (h.trans hsrc)

/-- The decoded weighted inverse and the localized temporal branch supply the
physical field, source and velocity representatives used by the low join.
The graph weak equation holds for every test on the larger ball. -/
theorem exists_join_low_inverse_tests
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : ContDiff ℝ ∞ (Function.uncurry W₀))
    (hV : ContDiff ℝ ∞ potential)
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[-b,B,d,W₀] i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[-b,B,d,W₀] i q : ℂ)))
    (hU : ContDiff ℝ ∞ (fun t ↦ ((sourceScheduleScale h δ t ^ (-2 : ℤ) * V₀ t : ℝ) : ℂ)))
    {U F' V : ST → ℂ} (χ₁ : S)
    {P P' : ℝ → L²}
    (hW : MemLp ((temporalPhysicalCutoffCoefficient χ₁).applyCutoff U) 2 (sourceTailMeasure a))
    (hVel : MemLp (fun q ↦ ((japaneseBracket q.2 ^ (-1 : ℤ) : ℝ) : ℂ) * V q)
      2 (sourceTailMeasure a))
    (hprim : P =ᵐ[ν[a]] jointSpatialSlice
      (temporalHnegTwoProfile ((temporalPhysicalCutoffCoefficient χ₁).applyCutoff U)))
    (hP' : ∀ᵐ t ∂ν[a], P' t =ᵐ[dx] fun ξ ↦ temporalHnegTwoProfile V (t, ξ))
    (hAC : ∀ r, a ≤ r → AbsolutelyContinuousOnInterval P a r)
    (hDeriv : ∀ᵐ t ∂ν[a], HasDerivAt P (P' t) t)
    (hU₀ : MemLp U 2 (sourceTailMeasure a))
    (hF₁ : MemLp (sourceHnegOneProfile F') 2 (sourceTailMeasure a))
    (hUreal : joint_hermitian_ae (sourceTailMeasure a) U)
    (hFreal : joint_hermitian_ae (sourceTailMeasure a) F')
    (hpair : ∀ p : weightedLevelCompactTests domain,
      let adj := adjoint[hB,contDiff_backwardHalfDivergenceShift hB (-b),hd]
      let l := fun q ↦ U q * conj (weightedLevelTestFourier (adj p) q)
      let r := fun q ↦ F' q * conj (weightedLevelTestFourier (p : ST → ℝ) q)
      Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
      (∫ q, (l q).re ∂sourceTailMeasure a) = ∫ q, (r q).re ∂sourceTailMeasure a) :
    let W := (temporalPhysicalCutoffCoefficient χ₁).applyCutoff U
    let v := fun t ↦ (𝓕⁻ (jointSpatialSlice W t) : L²)
    let G := sourceHnegOneProfile V
    let g := jointSpatialSlice (fun q ↦ ((japaneseBracket q.2 ^ (-1 : ℤ) : ℝ) : ℂ) * V q)
    let GF := jointSpatialSlice (sourceHnegOneProfile F')
    ∃ w : ST → ℂ, Measurable w ∧ LocallyIntegrable w μ[a] ∧
      MemLp (fun q ↦ χ₁ q.2 * w q) 2 μ[a] ∧ MemLp W 2 μ[a] ∧ MemLp G 2 μ[a] ∧
      (∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun x ↦ χ₁ x * w (t, x)) ∧
      (∀ᵐ t ∂ν[a], (𝓕 (v t) : L²) =ᵐ[dx] fun ξ ↦ W (t, ξ)) ∧
      (∀ᵐ t ∂ν[a], g t =ᵐ[dx] fun ξ ↦ G (t, ξ)) ∧
      (∀ᵐ t ∂ν[a], GF t =ᵐ[dx] fun ξ ↦ sourceHnegOneProfile F' (t, ξ)) ∧
      (∀ p : Tests, Prod.fst '' tsupport (p : ST → ℂ) ⊆ Ioi a →
        (∫ q, (χ₁ q.2 * w q) * (spacetimeTestDt p).val q ∂μ[a]) =
          -(∫ t, physicalHnegOneSlice (g t) (joinSpatialTestSlice p t) ∂ν[a])) ∧
      ∀ p : Tests, tsupport (p : ST → ℂ) ⊆ domain →
        (∫ q, w q * (joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU).transpose.apply p q ∂μ[a]) =
          ∫ t, physicalHnegOneTest GF (contDiff_weightedPhysicalTest_conj p.property.1)
            (hasCompactSupport_weightedPhysicalTest_conj p.property.2) t ∂ν[a] := by
  intro W v G g GF
  obtain ⟨w, u, hwm, hw, hu, huF⟩ := exists_temporal_join_physical_field hU₀
  obtain ⟨hGF, hweak⟩ :=
    join_low_inverse_weak_equation hB hd hW₀ hV hs₁ hs₂ hU hU₀ hF₁ hw hu huF hUreal hFreal hpair
  have hv : ∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun x ↦ χ₁ x * w (t, x) :=
    join_low_cutoff_inverse_slice χ₁ hu huF
  have hvF : ∀ᵐ t ∂ν[a], (𝓕 (v t) : L²) =ᵐ[dx] fun ξ ↦ W (t, ξ) := by
    filter_upwards [(memLp_jointSpatialSlice hW).2.1] with t ht
    change (𝓕 (𝓕⁻ (jointSpatialSlice W t) : L²) : L²) =ᵐ[dx] _
    rw [fourier_fourierInv_eq]
    exact ht
  have hχ : MemLp (fun q : ST ↦ χ₁ q.2) ∞ (sourceTailMeasure a) :=
    memLp_top_of_bound (χ₁.continuous.comp continuous_snd).aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 χ₁) (ae_of_all _ fun q ↦ SchwartzMap.norm_le_seminorm ℝ χ₁ q.2)
  have hw₁ : MemLp (fun q ↦ χ₁ q.2 * w q) 2 (sourceTailMeasure a) :=
    hχ.mul hw
  obtain ⟨hg, _, hvelocity⟩ :=
    temporal_join_physical_weak_velocity hW hVel hprim hP' hAC hDeriv hw₁ hv hvF
  have hGl : MemLp G 2 (sourceTailMeasure a) := by
    change MemLp (fun q : ST ↦ (japaneseBracket q.2)⁻¹ • V q) 2 (sourceTailMeasure a)
    simpa only [zpow_neg, zpow_one, Complex.real_smul] using hVel
  have hg' : ∀ᵐ t ∂ν[a], g t =ᵐ[dx] fun ξ ↦ G (t, ξ) := by
    simpa only [g, G, sourceHnegOneProfile, zpow_neg, zpow_one, Complex.real_smul] using hg
  refine ⟨w, hwm, ?_, ?_, ?_, ?_, hv, hvF, hg', hGF, ?_, hweak⟩
  · have hw' : MemLp w 2 μ[a] := by rwa [backwardSourceMeasure_eq_sourceTailMeasure]
    exact hw'.locallyIntegrable (by norm_num)
  · rwa [backwardSourceMeasure_eq_sourceTailMeasure]
  · rwa [backwardSourceMeasure_eq_sourceTailMeasure]
  · rwa [backwardSourceMeasure_eq_sourceTailMeasure]
  · intro p hp
    rw [backwardSourceMeasure_eq_sourceTailMeasure]
    exact (hvelocity p hp).2

end Equation

end NLW
