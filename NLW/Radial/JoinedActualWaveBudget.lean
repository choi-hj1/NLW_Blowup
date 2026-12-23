module

public import NLW.Radial.JoinedNativeBasic
public import NLW.Angular.IncidentRapid

import all NLW.Angular.ChartOperators
import all NLW.Radial.JoinedShellAverages
import all NLW.Radial.JoinedNativeBasic
import all NLW.Radial.JoinedPhysicalCompletion
import all NLW.Radial.JoinedCompatibleSpace
import Mathlib.Topology.ContinuousMap.Compact

/-! # Native chart operators for the joined wave budget

The chart sum acts at fixed phase on full-line spatial fibres. Its compression
back to the real shell uses the adjoint of the native slicing isometry.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

namespace NLW

section PhaseLift

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
local notation "H" => Lp G 2 outerTorusMeasure

private theorem memLp_joinedActualWavePhase (A : C(OuterTorus, G →L[ℂ] G)) (u : H) :
    MemLp (fun θ => A θ (u θ)) 2 outerTorusMeasure := by
  apply (Lp.memLp u).of_le_mul
  · exact (continuous_fst.clm_apply continuous_snd : Continuous (fun p : (G →L[ℂ] G) × G => p.1 p.2)).comp_aestronglyMeasurable
      (A.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))
  · exact Filter.Eventually.of_forall fun θ => (A θ).le_of_opNorm_le
      (ContinuousMap.norm_coe_le_norm A θ) _

private theorem phaseLift_norm_bound (A : C(OuterTorus, G →L[ℂ] G)) {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ θ, ‖A θ‖ ≤ c) (u : H) :
    ‖(memLp_joinedActualWavePhase A u).toLp _‖ ≤ c * ‖u‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (memLp_joinedActualWavePhase A u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => (A θ).le_of_opNorm_le (hA θ) (u θ)) 2
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) h).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc])

/-- The bounded operator acting by the given family at each phase. -/
noncomputable def joinedActualWavePhaseLift (A : C(OuterTorus, G →L[ℂ] G)) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_joinedActualWavePhase A u).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(memLp_joinedActualWavePhase A (u + v)).coeFn_toLp,
          (memLp_joinedActualWavePhase A u).coeFn_toLp, (memLp_joinedActualWavePhase A v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((memLp_joinedActualWavePhase A u).toLp _)
            ((memLp_joinedActualWavePhase A v).toLp _)] with θ h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, map_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(memLp_joinedActualWavePhase A (c • u)).coeFn_toLp,
          (memLp_joinedActualWavePhase A u).coeFn_toLp, Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((memLp_joinedActualWavePhase A u).toLp _)] with θ h₁ h₂ h₃ h₄
        rw [RingHom.id_apply, h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, map_smul] }
    ‖A‖ (phaseLift_norm_bound A ((norm_nonneg (A (0 : OuterTorus))).trans
      (ContinuousMap.norm_coe_le_norm A 0)) (ContinuousMap.norm_coe_le_norm A))

/-- Readback of the phase lift, without any differentiation of `L²` representatives. -/
theorem joinedActualWavePhaseLift_ae (A : C(OuterTorus, G →L[ℂ] G)) (u : H) :
    joinedActualWavePhaseLift A u =ᵐ[outerTorusMeasure] fun θ => A θ (u θ) :=
  (memLp_joinedActualWavePhase A u).coeFn_toLp

theorem norm_joinedActualWavePhaseLift_le (A : C(OuterTorus, G →L[ℂ] G)) {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ θ, ‖A θ‖ ≤ c) : ‖joinedActualWavePhaseLift A‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc (phaseLift_norm_bound A hc hA)

end PhaseLift

section Native

variable {a b J : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b J
local notation "Shell" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)
local notation "PhaseShell" => Lp Shell 2 outerTorusMeasure

/-- Section 5.4, (5.40): the finite density-coordinate chart sum, before compression to the real
shell. The middle operator can depend on phase. -/
noncomputable def joinedActualWaveChartFamily {ι : Type*} (I : Finset ι)
    (B : ι → Shell →L[ℂ] PlaneL2) (A : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2)) :
    C(OuterTorus, Shell →L[ℂ] Shell) :=
  ⟨fun θ => chartOperatorSum I B (fun i => A i θ), by
    unfold chartOperatorSum
    exact continuous_finsetSum _ fun i _ => continuous_const.clm_comp
      ((A i).continuous.clm_comp continuous_const)⟩

/-- Section 5.4, (5.40): compress the phasewise chart operator to the native shell. The adjoint
incorporates both restriction in radius and projection to real fields. The same construction applies
to the test and its principal multiplier. -/
noncomputable def joinedActualWaveCompression (A : C(OuterTorus, Shell →L[ℂ] Shell)) :
    Hx →L[ℝ] Hx := by
  let instJoinedActualWaveBudgetReal : InnerProductSpace ℝ PhaseShell :=
    InnerProductSpace.rclikeToReal ℂ _
  let P := (joinedNativePhaseSliceLine a b J).toContinuousLinearMap
  exact P.adjoint ∘L (joinedActualWavePhaseLift A).restrictScalars ℝ ∘L P

/-- Section 5.4, (5.40): the native compression realizes the chart pairing exactly, even if the
complex planar outputs have not been shown real. -/
theorem inner_joinedActualWaveCompression (A : C(OuterTorus, Shell →L[ℂ] Shell))
    (u v : Hx) :
    ⟪joinedActualWaveCompression A u, v⟫_ℝ =
      (⟪joinedActualWavePhaseLift A (joinedNativePhaseSliceLine a b J u),
        joinedNativePhaseSliceLine a b J v⟫_ℂ).re := by
  let instJoinedActualWaveBudgetReal : InnerProductSpace ℝ PhaseShell :=
    InnerProductSpace.rclikeToReal ℂ _
  exact ContinuousLinearMap.adjoint_inner_left
    (joinedNativePhaseSliceLine a b J).toContinuousLinearMap v _

/-- Section 5.4, (5.40): sum the physical chart tests at the native averaged load and field. An
order-zero factorization of the load defect is enough: square summation spends its operator norm
only once. The two native operators are constructed, not additional matching assumptions. -/
theorem abs_inner_joinedActualWaveBudget_le {ι : Type*} (I : Finset ι) (hJ : 0 < J)
    (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ) (hχ : ∀ i, Measurable (χ i))
    (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea J).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A W : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (L U : Hx) (τ : ℝ) (Ω : ℝ × ℝ) (flux : C(OuterTorus, ℝ))
    (jet : ι → C(OuterTorus, ℝ))
    (hflux : ∀ θ, HasDerivAt (fun t => flux (θ + outerPhaseShift Ω t)) (∑ i ∈ I, jet i θ) 0)
    (v : OuterTorus → ι → PlaneL2) (R : OuterTorus → ι → PlaneL2 →L[ℂ] PlaneL2)
    {σ B₀ d r : ℝ} (hB₀ : 0 ≤ B₀) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hJ (y i)) (χ i) (hχ i) (hχb i)
    let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
    let W₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B W)
    let avg := joinedShellAverage a b J τ
    let l := joinedNativePhaseSliceLine a b J (avg L)
    let u := joinedNativePhaseSliceLine a b J (avg U)
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖A i θ‖ ≤ B₀ ∧ ‖R θ i‖ ≤ d ∧
      B i (l θ) = v θ i + R θ i (B i (u θ)) ∧
      |(⟪v θ i, A i θ (B i (u θ))⟫_ℂ).re +
        σ * (⟪W i θ (B i (u θ)), B i (u θ)⟫_ℂ).re - jet i θ / 2| ≤ r * ‖B i (u θ)‖ ^ 2) →
    |⟪L, joinedPairingMultiplier avg S₀ U⟫_ℝ +
      σ * ⟪joinedPairingMultiplier avg W₀ U, U⟫_ℝ| ≤ (r + B₀ * d) * ‖U‖ ^ 2 := by
  intro B S₀ W₀ avg l u hlocal
  let F := joinedActualWaveChartFamily I B A
  let G := joinedActualWaveChartFamily I B W
  let T := joinedActualWavePhaseLift F u
  let V := joinedActualWavePhaseLift G u
  have h := abs_re_inner_integrated_physicalShellWave_add_le I hJ y χ hχ hχb hk
    (fun θ i => A i θ) (fun θ i => W i θ) (ContinuousLinearMap.id ℂ Shell)
    (fun _ _ => rfl) ContinuousLinearMap.norm_id_le l T V u v
    (fun θ i => R θ i (B i (u θ))) jet (σ := σ) hB₀ hr hd Ω flux hflux
  have h' := h (by
    filter_upwards [joinedActualWavePhaseLift_ae F u, joinedActualWavePhaseLift_ae G u] with θ ht hv
    exact ⟨ht, hv⟩) (by
    filter_upwards [hlocal] with θ hθ
    refine ⟨fun i hi => (hθ i hi).1, ?_, fun i hi => (hθ i hi).2.2.1,
      fun i hi => (hθ i hi).2.2.2⟩
    exact sum_norm_sq_joinedWave_load_defect_le I hJ y χ hχ hχb hk
      (ContinuousLinearMap.id ℂ Shell) ContinuousLinearMap.norm_id_le (R θ)
      (fun i hi => (hθ i hi).2.1) (u θ))
  change |(⟪l, T⟫_ℂ).re + σ * (⟪V, u⟫_ℂ).re| ≤ _ at h'
  have hL : ⟪L, joinedPairingMultiplier avg S₀ U⟫_ℝ = (⟪l, T⟫_ℂ).re := by
    rw [← real_inner_comm L, joinedPairingMultiplier, ContinuousLinearMap.comp_apply,
      joinedShellAverage_symm a b J τ]
    exact (inner_joinedActualWaveCompression F (avg U) (avg L)).trans (inner_re_symm (𝕜 := ℂ) T l)
  have hW : ⟪joinedPairingMultiplier avg W₀ U, U⟫_ℝ = (⟪V, u⟫_ℂ).re := by
    rw [joinedPairingMultiplier, ContinuousLinearMap.comp_apply, joinedShellAverage_symm a b J τ]
    exact inner_joinedActualWaveCompression G (avg U) (avg U)
  rw [hL, hW]
  apply h'.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show ‖u‖ = ‖avg U‖ from (joinedNativePhaseSliceLine a b J).norm_map _]
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [one_mul] using avg.le_of_opNorm_le (norm_joinedShellAverage_le a b J τ) U) 2

end Native

section AverageReadback

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem compLpL_shellRestrictedTranslate {s : Set ℝ} (hs : MeasurableSet s)
    (D : E →L[ℝ] F) (t : ℝ) (u : Lp E 2 (volume.restrict s)) :
    D.compLpL 2 (volume.restrict s) (shellRestrictedTranslate s hs t u) =
      shellRestrictedTranslate s hs t (D.compLpL 2 (volume.restrict s) u) := by
  apply Lp.ext
  have hD := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae
    ((ae_restrict_iff' hs).1 (D.coeFn_compLpL u : _ =ᵐ[volume.restrict s] _))
  filter_upwards [D.coeFn_compLpL (shellRestrictedTranslate s hs t u),
    shellRestrictedTranslate_ae s hs t u,
    shellRestrictedTranslate_ae s hs t (D.compLpL 2 (volume.restrict s) u),
    ae_mono Measure.restrict_le_self hD] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  by_cases hx : x + t ∈ s
  · simp only [indicator_of_mem hx]
    exact (h₄ hx).symm
  · simp only [indicator_of_notMem hx, map_zero]

/-- Section 5.4, (5.37): radial averaging commutes exactly with bounded transverse maps between
different fibre spaces. This does not commute a radial derivative with zero extension. -/
theorem compLpL_shellRestrictedKernel {s : Set ℝ} (hs : MeasurableSet s)
    (D : E →L[ℝ] F) (k : ℝ → ℝ) (hk : Integrable k) (τ : ℝ) (u : Lp E 2 (volume.restrict s)) :
    D.compLpL 2 (volume.restrict s) (shellRestrictedKernel s hs k hk τ u) =
      shellRestrictedKernel s hs k hk τ (D.compLpL 2 (volume.restrict s) u) := by
  rw [shellRestrictedKernel_apply_integral, shellRestrictedKernel_apply_integral,
    ← (D.compLpL 2 (volume.restrict s)).integral_comp_comm
      (integrable_shellRestrictedKernel s hs k hk τ u)]
  congr 1
  funext v
  rw [map_smul, compLpL_shellRestrictedTranslate hs]

end AverageReadback

section ModalReadback

variable {R a b J : ℝ}
local notation "Amp" => Lp ℂ 2 (shellIntervalMeasure a b)

/-- The two radial amplitude classes used for the averaged modal wave load. -/
noncomputable def JoinedSmoothJetMode.joinedWaveValueAmplitudeLp (p : JoinedSmoothJetMode R a b) : Amp :=
  (joined_shell_memLp_of_continuousOn p.shell_smooth.continuousOn).toLp p.shellValue

noncomputable def JoinedSmoothJetMode.joinedWaveRadialAmplitudeLp (p : JoinedSmoothJetMode R a b)
    (hab : a < b) : Amp :=
  (joined_shell_memLp_of_continuousOn (p.shellRadial_continuousOn hab)).toLp p.shellRadial

/-- Section 5.4, (5.40), (5.37): on an actual smooth native mode, radial averaging of the wave load
is exactly the sum of the phase frequency applied to the averaged radial amplitude and the spherical
eigenvalue applied to the averaged value amplitude. No radial derivative is taken on an extended
function. -/
theorem JoinedSmoothJetMode.joinedShellAverage_nativeWaveLoad (p : JoinedSmoothJetMode R a b)
    (hab : a < b) (ε τ : ℝ) (Ω : ℝ × ℝ) :
    let av : Amp →L[ℝ] Amp := shellRestrictedKernel (V := ℂ) (Ioc a b) measurableSet_Ioc
      joinedShellKernel integrable_joinedShellKernel τ
    let D := (ContinuousLinearMap.lsmul ℝ ℂ
      (Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ))).compLpL 2 (shellIntervalMeasure a b)
    let lam₀ := (J ^ 2)⁻¹ / 4 * (-(p.degree : ℝ) * (p.degree + 1))
    joinedShellAverage a b J τ (p.nativeWaveLoad hab ε J Ω) =
      (p.shellSlice J).compLpL 2 (shellIntervalMeasure a b)
        (D (av (p.joinedWaveRadialAmplitudeLp hab)) + lam₀ • av p.joinedWaveValueAmplitudeLp) := by
  intro av D lam₀
  let C := p.shellSlice J
  let C₂ := C.compLpL 2 (shellIntervalMeasure a b)
  let V := p.joinedWaveValueAmplitudeLp
  let U := p.joinedWaveRadialAmplitudeLp hab
  have hV : V =ᵐ[shellIntervalMeasure a b] p.shellValue := MemLp.coeFn_toLp _
  have hU : U =ᵐ[shellIntervalMeasure a b] p.shellRadial := MemLp.coeFn_toLp _
  have hload : p.nativeWaveLoad hab ε J Ω = C₂ (D U + lam₀ • V) := by
    apply Lp.ext
    filter_upwards [(MemLp.coeFn_toLp _ : p.nativeWaveLoad hab ε J Ω =ᵐ[shellIntervalMeasure a b]
      p.shellSlice J ∘ p.nativeWaveLoadAmplitude ε J Ω),
      C.coeFn_compLpL (D U + lam₀ • V), Lp.coeFn_add (D U) (lam₀ • V),
      (ContinuousLinearMap.lsmul ℝ ℂ
        (Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ))).coeFn_compLpL U,
      Lp.coeFn_smul lam₀ V, hU, hV] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [show p.nativeWaveLoad hab ε J Ω x = _ from h₁,
      show C₂ (D U + lam₀ • V) x = _ from h₂, h₃, Pi.add_apply,
      show D U x = _ from h₄, h₅, Pi.smul_apply, h₆, h₇]
    rfl
  rw [hload]
  have hC := compLpL_shellRestrictedKernel measurableSet_Ioc C joinedShellKernel
    integrable_joinedShellKernel τ (D U + lam₀ • V)
  change C₂ (av (D U + lam₀ • V)) = joinedShellAverage a b J τ (C₂ (D U + lam₀ • V)) at hC
  rw [← hC, map_add, map_smul]
  have hD := compLpL_shellRestrictedKernel measurableSet_Ioc
    (ContinuousLinearMap.lsmul ℝ ℂ (Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ)))
    joinedShellKernel integrable_joinedShellKernel τ U
  change D (av U) = av (D U) at hD
  rw [hD]

end ModalReadback

private theorem joined_actual_wave_damping_le {b κ : ℝ}
    (hb : 1 / 16 ≤ b) (hκ : 0 ≤ κ) (hsmall : -b * (κ - 1) ≤ 1) :
    κ ^ 2 * Real.exp (-b * (κ - 1)) ≤ 512 * Real.exp 1 := by
  by_cases h : κ ≤ 1
  · have hsq := pow_le_pow_left₀ hκ h 2
    calc
      _ ≤ 1 ^ 2 * Real.exp 1 :=
        mul_le_mul hsq (Real.exp_le_exp.mpr hsmall) (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by nlinarith only [Real.exp_pos 1]
  · have ht : 0 ≤ κ - 1 := sub_nonneg.mpr (le_of_not_ge h)
    have hh := Real.pow_div_factorial_le_exp (κ / 16) (by positivity) 2
    have hbase : κ ^ 2 ≤ 512 * Real.exp (κ / 16) := by
      norm_num at hh
      linarith only [hh]
    calc
      _ ≤ 512 * Real.exp (κ / 16) * Real.exp (-b * (κ - 1)) :=
        mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le
      _ = 512 * Real.exp (κ / 16 + -b * (κ - 1)) := by rw [Real.exp_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right hb ht])) (by norm_num)

/-- Section 5.1, (5.6): the actual incoming Burgers coefficient and its fast derivative satisfy the
weighted bound on a common slab. The numerical constant is independent of the cone count and
wave-vector scale. -/
theorem exists_joinedActualWave_incident_profile_bound {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ (i : AngularIndex N) (κ : ℝ), 1 - δ ≤ κ → ∀ y z,
        let q := fun w => incidentWave N Λ lam i (κ, y, w)
        κ ^ 2 * (|q z| + |deriv q z|) ≤ (573440 * (512 * Real.exp 1)) / (Λ ^ 2 * (N : ℝ)) := by
  obtain ⟨δ₀, hδ₀, hquarter⟩ := exists_incident_common_slab hΛ hN
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hΛp : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  have hΛsq : 16 ≤ Λ ^ 2 := by
    exact (show (16 : ℝ) = 4 ^ 2 by norm_num) ▸ pow_le_pow_left₀ (by norm_num) hΛ 2
  have hden : 0 < Λ ^ 2 * (N : ℝ) := mul_pos (pow_pos hΛp 2) (Nat.cast_pos.mpr (by omega))
  let δ := min δ₀ (min 1 (1 / (5 * Λ ^ 2)))
  refine ⟨δ, lt_min hδ₀ (lt_min zero_lt_one (by positivity)), ?_⟩
  intro lam hlam i κ hκ y z
  let a := incidentAmplitude N Λ lam
  let b := angularDamping N Λ i
  let n := angularTemporal N i
  let v := incidentVelocity N Λ i
  have hA (w : ℝ × ℝ) : |a w| ≤ 245760 / (Λ ^ 2 * (N : ℝ)) := by
    rw [show a w = 245760 * lam w / (Λ ^ 2 * (N : ℝ)) from rfl, abs_div,
      abs_of_pos hden, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 245760),
      abs_of_nonneg (hlam w).1]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (hlam w).2) hden.le
  have hκ₀ : 1 - δ₀ ≤ κ := (sub_le_sub_left (min_le_left _ _) 1).trans hκ
  have hκp : 0 ≤ κ := by
    have hδ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hκ, hδ]
  have hb := angular_damping_bounds hN₁ Λ i
  have hb₀ : 1 / 16 ≤ b := by linarith only [hb.1, hΛsq]
  have hexp : -b * (κ - 1) ≤ 1 := by
    have hδ : δ ≤ 1 / (5 * Λ ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    have hδp : 0 ≤ δ := (lt_min hδ₀ (lt_min zero_lt_one (by positivity))).le
    have hprod := (le_div_iff₀ (show 0 < 5 * Λ ^ 2 by positivity)).mp hδ
    calc
      _ = b * (1 - κ) := by ring
      _ ≤ b * δ := mul_le_mul_of_nonneg_left (by linarith only [hκ]) (by linarith only [hb₀])
      _ ≤ (5 * Λ ^ 2) * δ := mul_le_mul_of_nonneg_right hb.2 hδp
      _ ≤ 1 := by rwa [mul_comm]
  have hq := abs_burgWave_add_abs_deriv_angle_le
    (v := v) (y := y) (a := a) (n := n) (b := b)
    (hquarter i (hA (y - (κ - 1) • v)) hκ₀) z
  change κ ^ 2 * (|burgWave b n v a (κ, y, z)| +
    |deriv (fun w => burgWave b n v a (κ, y, w)) z|) ≤ _
  calc
    _ ≤ κ ^ 2 * ((7 / 3) * |a (y - (κ - 1) • v)| * Real.exp (-b * (κ - 1))) :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = ((7 / 3) * |a (y - (κ - 1) • v)|) * (κ ^ 2 * Real.exp (-b * (κ - 1))) := by ring
    _ ≤ ((7 / 3) * (245760 / (Λ ^ 2 * (N : ℝ)))) * (512 * Real.exp 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hA _) (by norm_num))
        (joined_actual_wave_damping_le hb₀ hκp hexp) (by positivity) (by positivity)
    _ = _ := by ring

/-- Section 5.1, (5.6): the actual tapered principal wave term has pointwise size `C/N` on each
incident line. The estimate is independent of phase, cutoffs of magnitude at most one, and the
separation of the directions. -/
theorem exists_joinedActualWave_incident_multiplier_bound {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ (i : AngularIndex N) (κ : ℝ), 1 - δ ≤ κ → ∀ y z (c : ℝ), |c| ≤ 1 →
        |(-angularRadial N Λ i) * (c * (κ ^ 2 *
          deriv (fun w => incidentWave N Λ lam i (κ, y, w)) z))| ≤
          (5 * (573440 * (512 * Real.exp 1))) / (N : ℝ) := by
  obtain ⟨δ, hδ, hbound⟩ := exists_joinedActualWave_incident_profile_bound hN hΛ
  refine ⟨δ, hδ, fun lam hlam i κ hκ y z c hc => ?_⟩
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hΛp : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  obtain ⟨hrs, hrb⟩ := angular_radial_bounds hN₁ Λ i
  have hr₀ : 0 ≤ angularRadial N Λ i := le_trans (by positivity) hrs
  let q := fun w => incidentWave N Λ lam i (κ, y, w)
  have hq : κ ^ 2 * |deriv q z| ≤ (573440 * (512 * Real.exp 1)) / (Λ ^ 2 * (N : ℝ)) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg (q z))) (sq_nonneg κ)).trans
      (hbound lam hlam i κ hκ y z)
  change |(-angularRadial N Λ i) * (c * (κ ^ 2 * deriv q z))| ≤ _
  rw [abs_mul, abs_neg, abs_of_nonneg hr₀, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg κ)]
  calc
    _ ≤ (5 * Λ ^ 2) * ((573440 * (512 * Real.exp 1)) / (Λ ^ 2 * (N : ℝ))) :=
      mul_le_mul hrb ((mul_le_of_le_one_left (by positivity) hc).trans hq) (by positivity) (by positivity)
    _ = _ := by
      field_simp [hΛp.ne', Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]

/-- Section 5.3, Lemma 5.5: the incident labels meet the cardinality, dispersion, and separation
inputs of the separated-cone construction. -/
theorem joinedActualWave_incident_cone_data {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : 0 < Λ) :
    let s := angularRadial N Λ
    let k := angularWaveVector N Λ
    Fintype.card (AngularIndex N) ≤ 4 * N ∧
      (∀ i, s i ≠ 0) ∧
      (∀ i, 4 * angularTemporal N i * s i = (k i).1 ^ 2 + (k i).2 ^ 2) ∧
      (∀ i, (k i).1 ≠ 0 ∨ (k i).2 ≠ 0) ∧
      Function.Injective (fun i => ((k i).1 / s i, (k i).2 / s i)) := by
  intro s k
  have hs (i : AngularIndex N) : s i ≠ 0 :=
    ((show 0 < Λ ^ 2 / 32 by positivity).trans_le (angular_radial_bounds hN Λ i).1).ne'
  have hn (i : AngularIndex N) : angularTemporal N i ≠ 0 :=
    (zero_lt_one.trans_le (angular_temporal_bounds hN i).1).ne'
  have hdisp (i : AngularIndex N) : 4 * angularTemporal N i * s i = (k i).1 ^ 2 + (k i).2 ^ 2 := by
    change 4 * angularTemporal N i * (((k i).1 ^ 2 + (k i).2 ^ 2) / (4 * angularTemporal N i)) = _
    exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (hn i))
  refine ⟨(card_angular_index hN).le.trans (Nat.sub_le _ _), hs, hdisp, ?_, ?_⟩
  · intro i
    by_contra! hh
    have h := hdisp i
    rw [hh.1, hh.2] at h
    exact mul_ne_zero (mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) (hn i)) (hs i)
      (h.trans (by norm_num))
  · intro i j hij
    by_contra hnij
    have h₁ := (div_eq_div_iff (hs i) (hs j)).mp (congrArg Prod.fst hij)
    have h₂ := (div_eq_div_iff (hs i) (hs j)).mp (congrArg Prod.snd hij)
    have hz : (k i).1 * (k j).2 - (k i).2 * (k j).1 = 0 := by
      apply (mul_eq_zero.mp (show ((k i).1 * (k j).2 - (k i).2 * (k j).1) * s j = 0 by
        linear_combination (k j).2 * h₁ - (k j).1 * h₂)).resolve_right (hs j)
    let d := Λ / (10 * (N : ℝ))
    have hd : d ≠ 0 := (div_pos hΛ (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))).ne'
    have hcoords (u : AngularIndex N) :
        k u = (d * ((angularLabel N u).1 : ℝ), d * ((angularLabel N u).2 : ℝ)) := by
      change (Λ * (((angularLabel N u).1 : ℝ) / (10 * (N : ℝ))),
        Λ * (((angularLabel N u).2 : ℝ) / (10 * (N : ℝ)))) = _
      simp only [d, div_eq_mul_inv]
      congr 1 <;> ring
    rw [hcoords i, hcoords j] at hz
    have he : d ^ 2 * (((angularLabel N i).1 : ℝ) * ((angularLabel N j).2 : ℝ) -
        ((angularLabel N i).2 : ℝ) * ((angularLabel N j).1 : ℝ)) = 0 := by
      linear_combination hz
    have hz' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd)
    apply angular_label_det_ne_zero hN hnij
    rw [mul_comm ((angularLabel N j).1)]
    exact_mod_cast hz'

/-- The actual single-line harmonic amplitudes before spatial scaling and tapering. -/
noncomputable def joinedActualWaveIncidentHarmonic (N : ℕ) (Λ : ℝ) (lam : ℝ × ℝ → ℝ)
    (i : AngularIndex N) (l : ℤ) (z : ProfilePoint) : ℂ :=
  AddCircle.fourierCoeffOn Real.two_pi_pos
    (fun θ => (incidentWave N Λ lam i (z.1, z.2, θ + angularOffset N i) : ℂ)) l

/-- Section 5.1, (5.6): fixed slow-coordinate jets of the actual single-line harmonics have
arbitrary polynomial decay in the harmonic number, uniformly across the slab. The slow weights
include polynomial radial growth and distance from the envelope. -/
theorem exists_joinedActualWave_incident_harmonic_jets {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ i : AngularIndex N,
      (∀ l, ContDiffOn ℝ ∞ (joinedActualWaveIncidentHarmonic N Λ lam i l) (profileDomain (1 - δ))) ∧
      ∀ n j b c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain (1 - δ), ∀ l : ℤ,
        ((1 + |(l : ℝ)|) ^ j * profileSlowWeight (tsupport lam) b c z) *
          ‖iteratedFDerivWithin ℝ n (joinedActualWaveIncidentHarmonic N Λ lam i l)
            (profileDomain (1 - δ)) z‖ ≤ C := by
  obtain ⟨δ, hδ, hquarter⟩ := exists_incident_common_slab hΛ hN
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hΛp : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  have hden : 0 < Λ ^ 2 * (N : ℝ) := mul_pos (pow_pos hΛp 2) (Nat.cast_pos.mpr (by omega))
  refine ⟨δ, hδ, fun lam hlam hcompact hrange i => ?_⟩
  let A := incidentAmplitude N Λ lam
  have hAeq : A = fun y => (245760 / (Λ ^ 2 * (N : ℝ))) • lam y := by
    funext y
    change 245760 * lam y / (Λ ^ 2 * (N : ℝ)) = _
    rw [smul_eq_mul]
    ring
  have hA : ContDiff ℝ ∞ A := hAeq.symm ▸ hlam.const_smul _
  have hAs : tsupport A ⊆ tsupport lam := by
    rw [hAeq]
    exact tsupport_smul_subset_right _ _
  have hAc : HasCompactSupport A := hcompact.of_isClosed_subset (isClosed_tsupport A) hAs
  have hAj (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m A y‖ ≤ C := by
    obtain ⟨C, hC, hh⟩ := hAc.exists_bound_iteratedFDeriv hA m
    exact ⟨C, hC, hh m le_rfl⟩
  have hAb (y : ℝ × ℝ) : |A y| ≤ 245760 / (Λ ^ 2 * (N : ℝ)) := by
    rw [show A y = (245760 / (Λ ^ 2 * (N : ℝ))) • lam y from congrFun hAeq y,
      smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 245760 / (Λ ^ 2 * (N : ℝ))),
      abs_of_nonneg (hrange y).1]
    exact mul_le_of_le_one_right (by positivity) (hrange y).2
  let q : WaveLattice := ((1, 0), (0, 0))
  have hq : q.1 ≠ 0 := by decide
  have hrap := rapid_profile_burgWave_line (q := q) (φ := angularOffset N i)
    (n := angularTemporal N i) (v := incidentVelocity N Λ i) hq
    ((show 0 < Λ ^ 2 / 256 by positivity).trans_le (angular_damping_bounds hN₁ Λ i).1)
    hA hAs hAj (a := 1 - δ) (fun z hz => hquarter i (hAb _) hz.1)
  have he (l : ℤ) :
      (fun z : ProfilePoint => lineWaveCoefficients q (fun θ =>
        (burgWave (angularDamping N Λ i) (angularTemporal N i) (incidentVelocity N Λ i) A
          (z.1, z.2, θ + angularOffset N i) : ℂ)) (l • q)) =
      joinedActualWaveIncidentHarmonic N Λ lam i l :=
    funext fun _ => line_wave_coefficients_apply_zsmul hq _ l
  have hw (l : ℤ) : latticeWeight (l • q) = 1 + |(l : ℝ)| := by
    have h := lattice_weight_sub_one_zsmul l q
    have hq' : latticeWeight q = 2 := by norm_num [q, latticeWeight, quadHeight]
    rw [hq', show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h
    linarith only [h]
  refine ⟨fun l => ?_, fun n j b c => ?_⟩
  · simpa only [he] using hrap.1 (l • q)
  · obtain ⟨C, hC⟩ := hrap.2 n j b c
    exact ⟨C, fun z hz l => by simpa only [he, hw] using hC z hz (l • q)⟩

end NLW
