module

public import NLW.Radial.JoinedActualWaveBudget
public import NLW.Angular.FrameSupport

import all NLW.Radial.JoinedActualWaveBudget
import all NLW.Angular.ChartOperators
import all NLW.Radial.JoinedIntegratedWave
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.NoncommRing

/-! # Physical chart transfer for the joined wave test

The spatial localization is on the facing hemisphere, not on the two-sided
projection to a coordinate plane. Square summation costs no chart count.
-/

public section

open MeasureTheory Set Metric
open scoped InnerProductSpace

namespace NLW

/-- Lemma 5.5: the closed `5D` planar localization disks, lifted on the facing hemispheres, have
disjoint physical supports. -/
theorem AngularPacketGeometry.pairwise_disjoint_waveChartSupport {J D d : ℝ}
    (hJ : 0 < J) (hD : 0 < D) (hDJ : 5 * D < J) {n : ℕ}
    {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S) :
    Pairwise fun i j => Disjoint (frameChartSupport (p i) J (5 * D))
      (frameChartSupport (p j) J (5 * D)) := by
  have hnear (i : Fin n) (x : PhysicalSphere J)
      (hx : x ∈ frameChartSupport (p i) J (5 * D)) :
      dist x (sphereDilation hJ (p i)) < 10 * D := by
    obtain ⟨y, hy, he⟩ := (mem_frameChartSupport_iff hDJ).mp hx
    change ‖(x : Space) - J • (p i : Space)‖ < 10 * D
    rw [← he]
    apply lt_of_not_ge
    intro h
    have h₁ := pow_le_pow_left₀ (show 0 ≤ 10 * D by positivity) h 2
    have h₂ := norm_frameChart_sub_center_sq_le (p i) (hy.trans hDJ.le)
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) hy 2
    nlinarith only [h₁, h₂, h₃, sq_pos_of_pos hD]
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  have h₁ := hnear i x hi
  rw [dist_comm] at h₁
  linarith only [h₁, hnear j x hj, hgeom.physical_outer_separated hJ hij,
    dist_triangle (sphereDilation hJ (p i)) x (sphereDilation hJ (p j))]

/-- Lemma 5.5: angularly supported physical cutoffs have squared overlap at most one, even after
multiplication by radial cutoffs. -/
theorem AngularPacketGeometry.sum_sq_joinedWave_cutoff_le_one {J D d : ℝ}
    (hJ : 0 < J) (hD : 0 < D) (hDJ : 5 * D < J) {n : ℕ}
    {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S)
    (I : Finset (Fin n)) (χ : Fin n → UnitSphere × ℝ → ℝ)
    (hb : ∀ i z, |χ i z| ≤ 1)
    (hs : ∀ i ∈ I, ∀ z, χ i z ≠ 0 →
      sphereDilation hJ z.1 ∈ frameChartSupport (p i) J (5 * D))
    (z : UnitSphere × ℝ) : ∑ i ∈ I, (χ i z) ^ 2 ≤ 1 := by
  by_cases h : ∃ i ∈ I, χ i z ≠ 0
  · obtain ⟨i, hi, hni⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => ?_)]
    · rw [← sq_abs (χ i z)]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb i z) 2
    · have hz : χ j z = 0 := by
        by_contra hn
        exact Set.disjoint_left.mp (hgeom.pairwise_disjoint_waveChartSupport hJ hD hDJ hji)
          (hs j hj z hn) (hs i hi z hni)
      rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · push Not at h
    rw [Finset.sum_eq_zero (f := fun i => (χ i z) ^ 2) (fun i hi => by rw [h i hi]; norm_num)]
    exact zero_le_one

/-- Lemma 5.5: a planar `4D`–`5D` bump with a real radial factor, pulled to the physical chart and
set to zero on its opposite side. -/
noncomputable def joinedWavePhysicalCutoff {J D : ℝ} (p : UnitSphere)
    (hD : 0 < D) (ζ : ℝ → ℝ) : UnitSphere × ℝ → ℝ :=
  let bump : ContDiffBump (0 : ℝ) := ⟨4 * D, 5 * D, by positivity, by linarith⟩
  (frameChartUnitHemisphere p ×ˢ univ).indicator
    (fun z => ζ z.2 * bump (frameChartPlanarNorm (frameProjection p (J • (z.1 : Space)))))

/-- The physical cutoff is measurable and bounded, and its nonzero set
lies in the required facing chart. -/
theorem joinedWavePhysicalCutoff_spec {J D : ℝ} (p : UnitSphere) (hJ : 0 < J)
    (hD : 0 < D) (ζ : ℝ → ℝ) (hm : Measurable ζ) (hb : ∀ x, |ζ x| ≤ 1) :
    let χ := joinedWavePhysicalCutoff (J := J) p hD ζ
    Measurable χ ∧ (∀ z, |χ z| ≤ 1) ∧
      (∀ z, χ z ≠ 0 → sphereDilation hJ z.1 ∈ frameChartSupport p J (5 * D)) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨4 * D, 5 * D, by positivity, by linarith⟩
  let V : Set (UnitSphere × ℝ) := frameChartUnitHemisphere p ×ˢ univ
  let ρ := fun z : UnitSphere × ℝ => frameChartPlanarNorm (frameProjection p (J • (z.1 : Space)))
  change Measurable (V.indicator (fun z => ζ z.2 * bump (ρ z))) ∧ _ ∧ _
  have hρ : Continuous ρ := by
    have hp : Continuous (fun z : UnitSphere × ℝ => frameProjection p (J • (z.1 : Space))) :=
      by
        have hc : Continuous (fun z : UnitSphere × ℝ => sphereFrame p (J • (z.1 : Space))) :=
          (sphereFrame p).continuous.comp ((continuous_subtypeVal.comp continuous_fst).const_smul J)
        exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp hc).prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp hc)
    have h : ρ = fun z => Real.sqrt (((frameProjection p (J • (z.1 : Space))).1) ^ 2 +
        ((frameProjection p (J • (z.1 : Space))).2) ^ 2) := by
      funext z
      rw [← frameChart_pair_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [h]
    exact Real.continuous_sqrt.comp ((hp.fst.pow 2).add (hp.snd.pow 2))
  refine ⟨((hm.comp measurable_snd).mul (bump.continuous.measurable.comp hρ.measurable)).indicator
    ((measurableSet_frameChartUnitHemisphere p).prod MeasurableSet.univ), ?_, ?_⟩
  · intro z
    change |V.indicator (fun z => ζ z.2 * bump (ρ z)) z| ≤ 1
    by_cases hz : z ∈ V
    · rw [indicator_of_mem hz, abs_mul, abs_of_nonneg bump.nonneg]
      exact (mul_le_mul (hb z.2) bump.le_one bump.nonneg zero_le_one).trans_eq (one_mul _)
    · rw [indicator_of_notMem hz, abs_zero]
      exact zero_le_one
  · intro z hz
    change V.indicator (fun z => ζ z.2 * bump (ρ z)) z ≠ 0 at hz
    have hmem : z ∈ V := by
      by_contra hn
      exact hz (indicator_of_notMem hn _)
    have hp : 0 < sphereFrame p (z.1 : Space) 2 := hmem.1
    refine ⟨⟨mem_sphere_zero_iff_norm.mp (sphereDilation hJ z.1).property, ?_⟩, ?_⟩
    · change 0 < sphereFrame p (J • (z.1 : Space)) 2
      rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      exact mul_pos hJ hp
    · change ρ z ≤ 5 * D
      apply le_of_not_gt
      intro h
      apply hz
      have hzero : bump (ρ z) = 0 := bump.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ρ z from norm_nonneg _)]
        exact h.le)
      rw [indicator_of_mem hmem, hzero, mul_zero]

/-- The physical bumps give the overlap hypothesis of the native wave budget
pointwise, hence also for physical area times radial Lebesgue measure. -/
theorem AngularPacketGeometry.ae_sum_sq_joinedWavePhysicalCutoff_le_one {J D d : ℝ}
    (hJ : 0 < J) (hD : 0 < D) (hDJ : 5 * D < J) {n : ℕ}
    {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S) (I : Finset (Fin n))
    (ζ : ℝ → ℝ) (hm : Measurable ζ) (hb : ∀ x, |ζ x| ≤ 1) :
    ∀ᵐ z ∂(physicalSphereArea J).prod (volume : Measure ℝ),
      ∑ i ∈ I, (joinedWavePhysicalCutoff (J := J) (p i) hD ζ z) ^ 2 ≤ 1 :=
  Filter.Eventually.of_forall <| hgeom.sum_sq_joinedWave_cutoff_le_one hJ hD hDJ I _
    (fun i => (joinedWavePhysicalCutoff_spec (p i) hJ hD ζ hm hb).2.1)
    (fun i _ => (joinedWavePhysicalCutoff_spec (p i) hJ hD ζ hm hb).2.2)

section Norm

variable {a b J : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b J
local notation "Shell" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)

/-- Lemma 5.5: compression to the native real shell preserves a uniform bound on the chart sum. -/
theorem norm_joinedActualWaveCompression_le (A : C(OuterTorus, Shell →L[ℂ] Shell))
    {c : ℝ} (hc : 0 ≤ c) (hA : ∀ θ, ‖A θ‖ ≤ c) :
    ‖joinedActualWaveCompression (a := a) (b := b) A‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro u
  let v : Hx := joinedActualWaveCompression A u
  change ‖v‖ ≤ c * ‖u‖
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    positivity
  have h := inner_joinedActualWaveCompression A u v
  change ⟪v, v⟫_ℝ = _ at h
  rw [real_inner_self_eq_norm_sq] at h
  let P := joinedNativePhaseSliceLine a b J
  have h₀ : ‖v‖ ^ 2 ≤ (c * ‖u‖) * ‖v‖ := calc
    _ = (⟪joinedActualWavePhaseLift A (P u), P v⟫_ℂ).re := h
    _ ≤ ‖⟪joinedActualWavePhaseLift A (P u), P v⟫_ℂ‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖joinedActualWavePhaseLift A (P u)‖ * ‖P v‖ := norm_inner_le_norm _ _
    _ ≤ _ := by
      rw [P.norm_map v, ← P.norm_map u]
      exact mul_le_mul_of_nonneg_right
        ((joinedActualWavePhaseLift A).le_of_opNorm_le (norm_joinedActualWavePhaseLift_le A hc hA) _)
        (norm_nonneg _)
  rw [pow_two] at h₀
  exact le_of_mul_le_mul_right h₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

/-- Proposition 5.7, (5.40): a uniform bound on the planar tests transfers to `S₀` with no factor
from the size of the chart cover. -/
theorem norm_joinedActualWaveChartCompression_le {ι : Type*} (I : Finset ι)
    (hJ : 0 < J) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea J).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2)) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ θ, ∀ i ∈ I, ‖A i θ‖ ≤ c) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hJ (y i)) (χ i) (hχ i) (hχb i)
    ‖joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)‖ ≤ c := by
  intro B
  apply norm_joinedActualWaveCompression_le _ hc
  intro θ
  change ‖chartOperatorSum I B (fun i => A i θ)‖ ≤ c
  apply norm_chartOperatorSum_le I B _ hc (hA θ)
  intro u
  simpa only [one_mul] using sum_norm_sq_l2ShellWaveChart_le I hJ y χ hχ hχb hk u

end Norm

section LocalCancellation

local notation "S" => SchwartzMap Space ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "End" => Module.End ℂ S
local notation "p" => schwartzWaveSeminorm
local notation "j" => shellWaveEmbedding

/-- Lemma 5.5: gain of order two on the middle operator gives one common bound for the localized
sandwiches, independently of chart count. -/
theorem exists_joinedWaveTransfer_sandwiches {ι : Type*} (x : Space) (C M : ι → End)
    {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hC : ∀ i, WaveGain p 0 c (C i)) (hM : ∀ i, WaveGain p 2 b (M i)) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    ∃ A : ι → Op, (∀ i, ‖A i‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * (c * b * c)) ∧
      ∀ i v, A i (j v) = j ((X * (C i * M i * C i) * X) v) := by
  dsimp only
  choose A hA hcore using fun i => exists_waveMomentumSandwich_extension x
    (show 0 ≤ c * b * c by positivity) (((hC i).comp (hM i) hc).comp (hC i) (mul_nonneg hc hb))
  exact ⟨A, hA, hcore⟩

/-- Lemma 5.5: in the flux-corrected commutator the spatial cutoff and metric cost is separate from
the two radial Leibniz terms in localizing the phase derivative. -/
theorem wave_gain_joinedWaveTransfer_corrected_cutoff (x : Space)
    (M K M₁ C E : End) {b b₁ a β δ c k : ℝ}
    (hb : 0 ≤ b) (hb₁ : 0 ≤ b₁) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hC : WaveGain p 0 c C) (hK : WaveGain p (-2) k K)
    (hM : WaveGain p 2 b M) (hM₁ : WaveGain p 2 b₁ M₁)
    (hKC : WaveGain p (-1) β (K * C - C * K))
    (hE : WaveGain p 0 δ (waveSpatialDifference
      (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap (C * M * C) E)) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    let s := 2 * Real.pi * ‖x‖
    WaveGain p 0 a (X * C - C * X) →
    WaveGain p 0 (2 * b * c * a * s + (2 * b * c * (a * k + s * β) + δ) / 4 + 2 * b₁ * c * a * s)
      (waveTestCommutator X (C * M * C) (K + E) 0 - X * (C * M₁ * C) * X -
        C * (waveTestCommutator X M K 0 - X * M₁ * X) * C) := by
  intro X s hXC
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hz : WaveGain p 2 b (M * 0 - 0 * M) := by
    simp only [mul_zero, zero_mul, sub_zero]
    intro t z
    simp only [LinearMap.zero_apply, map_zero]
    positivity
  have hsp := wave_gain_shell_chart_transfer hb ha hβ hc hk hs (Commute.zero_right C)
    hC (wave_gain_momentum x) hK hM hz hXC hKC hE
  have h₁ := ((hXC.comp hM₁ ha).comp hC (by positivity)).comp (wave_gain_momentum x) (by positivity)
  have h₂ := ((hC.comp (wave_gain_momentum x) hc).comp hM₁ (by positivity)).comp hXC (by positivity)
  have hph' : WaveGain p 1 (2 * b₁ * c * a * s)
      ((X * C - C * X) * M₁ * C * X - C * X * M₁ * (X * C - C * X)) := by
    convert h₁.sub h₂ using 1
    · rfl
    · dsimp only [s]
      ring
  have hph : WaveGain p 0 (2 * b₁ * c * a * s)
      ((X * C - C * X) * M₁ * C * X - C * X * M₁ * (X * C - C * X)) := by
    intro t z
    exact (schwartzWaveSeminorm_mono (by omega) _).trans (hph' t z)
  convert hsp.sub hph using 1
  dsimp only [X]
  noncomm_ring

/-- Lemma 5.5: pass the planar cancellation to a chart with its metric and cutoff discrepancy
measured on the common smooth core. The derivative of the test is subtracted before applying the
planar bound; no time integration by parts at fixed phase is used. -/
theorem abs_re_inner_joinedWaveTransfer_local_le
    (X M K M₁ G : End) (D F₀ W P : Op) {δ r q σ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∀ z : S, D (j z) = j ((X * M₁ * X) z))
    (hF₀ : ∀ z : S, F₀ (j z) = j (G z))
    (hg : WaveGain p 0 δ (waveTestCommutator X M K 0 - X * M₁ * X - G))
    (hF : ‖F₀ - ((-2 * σ : ℝ) : ℂ) • (W - P)‖ ≤ r)
    (hX : ∀ a b, ⟪j (X a), j b⟫_ℂ = ⟪j a, j (X b)⟫_ℂ)
    (hM : ∀ a b, ⟪j (M a), j b⟫_ℂ = ⟪j a, j (M b)⟫_ℂ)
    (hK : ∀ a b, ⟪j (K a), j b⟫_ℂ = ⟪j a, j (K b)⟫_ℂ)
    (hXK : Commute X K) {f u : S} (hf : X f = -Complex.I • u)
    {A : ℝ → Op} {w : ℝ → L²} {t : ℝ} {v : L²}
    (hA : HasDerivAt A D t) (hw : HasDerivAt w v t)
    (hs : ∀ a b : L², ⟪A t a, b⟫_ℂ = ⟪a, A t b⟫_ℂ)
    (hwu : w t = j u) (hAu : A t (j u) = j ((X * M * X) u))
    (hP : ‖⟪P (j u), j u⟫_ℂ‖ ≤ q * ‖j u‖ ^ 2) :
    |(⟪v - (1 / 4 : ℂ) • j (K f), A t (j u)⟫_ℂ).re + σ * (⟪W (j u), j u⟫_ℂ).re -
      (2 * (⟪v, A t (j u)⟫_ℂ).re + (⟪j u, D (j u)⟫_ℂ).re) / 2| ≤
      ((r + δ) / 2 + |σ| * q) * ‖j u‖ ^ 2 := by
  obtain ⟨F, hFn, hFc⟩ := exists_joinedWaveCorrectedCommutator_of_planar X M K M₁ G
    D F₀ W P hδ hD hF₀ hg hF
  have hd := (hasDerivAt_joinedWavePhaseFlux hA hw hs).deriv
  rw [hwu] at hd
  rw [← hd]
  exact abs_re_inner_joinedFibreWave_sub_phaseFlux_le X M K hX hM hK hXK hf
    hA hw hs hwu hAu hFc hFn hP

end LocalCancellation

section Flux

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²

/-- The individual real flux jets used in the physical chart budget. -/
noncomputable def joinedWaveTransferFluxJet {ι : Type*}
    (A D : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, L²))
    (i : ι) : C(OuterTorus, ℝ) :=
  ⟨fun θ => 2 * (⟪v i θ, A i θ (u i θ)⟫_ℂ).re + (⟪u i θ, D i θ (u i θ)⟫_ℂ).re,
    (continuous_const.mul (Complex.continuous_re.comp
      ((v i).continuous.inner ((A i).continuous.clm_apply (u i).continuous)))).add
      (Complex.continuous_re.comp ((u i).continuous.inner ((D i).continuous.clm_apply
        (u i).continuous)))⟩

/-- Lemma 5.5: the pointwise phase derivative needed by the native chart budget is the sum of the
same jets as the strong orbit derivative. -/
theorem hasDerivAt_joinedWaveTransfer_chartFlux {ι : Type*} (I : Finset ι)
    (Ω : ℝ × ℝ) (A D : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, L²))
    (hA : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (D i θ) 0)
    (hu : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0)
    (hs : ∀ i ∈ I, ∀ θ x y, ⟪A i θ x, y⟫_ℂ = ⟪x, A i θ y⟫_ℂ) (θ : OuterTorus) :
    HasDerivAt (fun t => joinedWaveChartFlux I A u (θ + outerPhaseShift Ω t))
      (∑ i ∈ I, joinedWaveTransferFluxJet A D u v i θ) 0 := by
  have hz : θ + outerPhaseShift Ω 0 = θ := by
    rw [show outerPhaseShift Ω 0 = (0 : OuterTorus) by
      change outerPhaseShift Ω 0 = (0, 0); simp [outerPhaseShift], add_zero]
  apply HasDerivAt.fun_sum
  intro i hi
  simpa only [joinedWaveTransferFluxJet, ContinuousMap.coe_mk, hz] using
    hasDerivAt_joinedWavePhaseFlux (hA i hi θ) (hu i hi θ)
      (fun x y => by rw [hz]; exact hs i hi θ x y)

end Flux

section Jets

open scoped ContDiff

private theorem norm_joinedWaveTransfer_comp_jet_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set F} (L : E →L[ℝ] F) {f : F → ℂ} (hf : ContDiffOn ℝ ∞ f s)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ (L ⁻¹' s))
    {x : E} (hx : L x ∈ s) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (f ∘ L) (L ⁻¹' s) x‖ ≤
      ‖iteratedFDerivWithin ℝ n f s (L x)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDerivWithin_comp_right hf hs ht hx (by simp)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDerivWithin ℝ n f s (L x)) (fun _ => L)

/-- Section 5.1, (5.6): after pullback to fast coordinates, each Leibniz term spends one scale
factor per derivative. The taper and the slow amplitude can have different scales, both bounded by
`η`. The slow jet budget `B` can carry a harmonic weight. -/
theorem norm_joinedWaveTransfer_tapered_jet_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (T : E →L[ℝ] E) {s : Set F} {f : F → ℂ} {χ : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f s) (hχ : ContDiff ℝ ∞ χ)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ (L ⁻¹' s))
    {η A B : ℝ} (hL : ‖L‖ ≤ η) (hT : ‖T‖ ≤ η) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {x : E} (hx : L x ∈ s) (n : ℕ)
    (hχj : ∀ j ≤ n, ‖iteratedFDeriv ℝ j χ (T x)‖ ≤ A)
    (hfj : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j f s (L x)‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (fun y => χ (T y) * f (L y)) (L ⁻¹' s) x‖ ≤
      (2 : ℝ) ^ n * (A * B) * η ^ n := by
  have hη := (norm_nonneg L).trans hL
  have hχT : ContDiff ℝ ∞ (χ ∘ T) := hχ.comp T.contDiff
  have hχb (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j (χ ∘ T) (L ⁻¹' s) x‖ ≤ A * η ^ j := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv ht (hχT.contDiffAt.of_le (by simp)) hx,
      T.iteratedFDeriv_comp_right hχ (x := x) (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hχj j hj) (pow_le_pow_left₀ (norm_nonneg _) hT j) (by positivity) hA
  have hfb (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j (f ∘ L) (L ⁻¹' s) x‖ ≤ B * η ^ j :=
    (norm_joinedWaveTransfer_comp_jet_le L hf hs ht hx j).trans
      (mul_le_mul (hfj j hj) (pow_le_pow_left₀ (norm_nonneg _) hL j) (by positivity) hB)
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        ‖iteratedFDerivWithin ℝ j (χ ∘ T) (L ⁻¹' s) x‖ *
        ‖iteratedFDerivWithin ℝ (n - j) (f ∘ L) (L ⁻¹' s) x‖ :=
      norm_iteratedFDerivWithin_mul_le hχT.contDiffOn (hf.comp L.contDiff.contDiffOn
        (fun _ hy => hy)) ht hx (by simp)
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((A * B) * η ^ n) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range_succ_iff.mp hj
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine (mul_le_mul (hχb j hj') (hfb (n - j) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hj']
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- Section 5.1, (5.6): actual incident harmonics retain any prescribed harmonic decay after a
linearly rescaled pullback and multiplication by a rescaled smooth taper. The taper bounds are
measured before rescaling. -/
theorem exists_joinedWaveTransfer_incident_tapered_jets {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (m k : ℕ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → HasCompactSupport lam →
    (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ i : AngularIndex N, ∃ B ≥ (0 : ℝ),
      ∀ (L : Space →L[ℝ] ProfilePoint) (T : Space →L[ℝ] Space) (χ : Space → ℂ)
        (_hχ : ContDiff ℝ ∞ χ) {x : Space} {A η : ℝ},
        UniqueDiffOn ℝ (L ⁻¹' profileDomain (1 - δ)) → L x ∈ profileDomain (1 - δ) →
        ‖L‖ ≤ η → ‖T‖ ≤ η → 0 ≤ A →
        (∀ j ≤ m, ‖iteratedFDeriv ℝ j χ (T x)‖ ≤ A) →
        ∀ n ≤ m, ∀ l : ℤ,
          ‖iteratedFDerivWithin ℝ n (fun y => χ (T y) *
            joinedActualWaveIncidentHarmonic N Λ lam i l (L y))
            (L ⁻¹' profileDomain (1 - δ)) x‖ ≤
          (2 : ℝ) ^ n * (A * (B / (1 + |(l : ℝ)|) ^ k)) * η ^ n := by
  obtain ⟨δ, hδ, hjets⟩ := exists_joinedActualWave_incident_harmonic_jets hN hΛ
  refine ⟨δ, hδ, fun lam hlam hcompact hrange i => ?_⟩
  obtain ⟨hf, hB⟩ := hjets lam hlam hcompact hrange i
  choose C hC using fun j => hB j k 0 0
  let B := ∑ j ∈ Finset.range (m + 1), max 0 (C j)
  refine ⟨B, Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro L T χ hχ x A η ht hx hL hT hA hcut n hn l
  have hB₀ : 0 ≤ B := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  let w := (1 + |(l : ℝ)|) ^ k
  have hw : 0 < w := by dsimp only [w]; positivity
  refine norm_joinedWaveTransfer_tapered_jet_le L T (hf l) hχ
    (uniqueDiffOn_profile_domain _) ht hL hT hA (div_nonneg hB₀ hw.le) hx n
    (fun j hj => hcut j (hj.trans hn)) (fun j hj => ?_)
  apply (le_div_iff₀ hw).2
  have hweight := one_le_profile_slow_weight (tsupport lam) 0 0 (L x)
  have h₁ := hC j (L x) hx l
  have h₂ : C j ≤ B := (le_max_right _ _).trans (Finset.single_le_sum
    (fun b _ => le_max_left 0 (C b)) (Finset.mem_range_succ_iff.mpr (hj.trans hn)))
  rw [mul_comm]
  exact ((mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right hw.le hweight)) (norm_nonneg _)).trans h₁).trans h₂

end Jets

section Integrated

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²

/-- Proposition 5.7, (5.40): integrate the actual chart budget with a flux constructed from the
phase families. This gives the integrated wave premise for the compressed operators without claiming
that their compressions have pointwise chart-sum readback on every phase fibre. -/
theorem abs_inner_joinedWaveTransfer_integrated_le {ι : Type*} (I : Finset ι)
    {a b J : ℝ} (hJ : 0 < J) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea J).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A D W : ι → C(OuterTorus, Op)) (L U : JoinedPhysicalShellScalarL2 a b J)
    (u v : ι → C(OuterTorus, L²)) (load : OuterTorus → ι → L²)
    (R : OuterTorus → ι → Op) (Ω : ℝ × ℝ) (τ : ℝ)
    (hA : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (D i θ) 0)
    (hu : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0)
    (hs : ∀ i ∈ I, ∀ θ x y, ⟪A i θ x, y⟫_ℂ = ⟪x, A i θ y⟫_ℂ)
    {ε Cwave rWave B₀ d r : ℝ} {j m N : ℕ}
    (hε : 0 ≤ ε) (hC : 0 ≤ Cwave) (hj : j ≤ m)
    (hB₀ : 0 ≤ B₀) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hbudget : r + B₀ * d ≤ Cwave * ((j : ℝ) + 1 / 2) / Real.sqrt N + rWave) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hJ (y i)) (χ i) (hχ i) (hχb i)
    let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
    let W₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B W)
    let avg := joinedShellAverage a b J τ
    let l := joinedNativePhaseSliceLine a b J (avg L)
    let u₀ := joinedNativePhaseSliceLine a b J (avg U)
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖A i θ‖ ≤ B₀ ∧ ‖R θ i‖ ≤ d ∧
      B i (l θ) = load θ i + R θ i (B i (u₀ θ)) ∧
      |(⟪load θ i, A i θ (B i (u₀ θ))⟫_ℂ).re +
        ((j : ℝ) + 1 / 2) * (⟪W i θ (B i (u₀ θ)), B i (u₀ θ)⟫_ℂ).re -
        joinedWaveTransferFluxJet A D u v i θ / 2| ≤ r * ‖B i (u₀ θ)‖ ^ 2) →
    |⟪L, ε • joinedPairingMultiplier avg S₀ U⟫_ℝ +
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W₀ U, U⟫_ℝ| ≤
      ε * (Cwave * (m + 1) / Real.sqrt N + rWave) * ‖U‖ ^ 2 := by
  intro B S₀ W₀ avg l u₀ hlocal
  have h := abs_inner_joinedActualWaveBudget_le I hJ y χ hχ hχb hk A W L U τ Ω
    (joinedWaveChartFlux I A u) (joinedWaveTransferFluxJet A D u v)
    (hasDerivAt_joinedWaveTransfer_chartFlux I Ω A D u v hA hu hs)
    load R hB₀ hd hr hlocal
  change |⟪L, joinedPairingMultiplier avg S₀ U⟫_ℝ +
    ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W₀ U, U⟫_ℝ| ≤ _ at h
  have hj' : (j : ℝ) + 1 / 2 ≤ (m : ℝ) + 1 := by
    have hc : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj
    linarith only [hc]
  have hbudget' := hbudget.trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj' hC) (Real.sqrt_nonneg (N : ℝ))) (le_refl rWave))
  have ht := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right hbudget' (sq_nonneg ‖U‖))) hε
  rw [real_inner_smul_right, mul_assoc ε ((j : ℝ) + 1 / 2), ← mul_add,
    abs_mul, abs_of_nonneg hε]
  exact ht.trans_eq (mul_assoc _ _ _).symm

end Integrated

end NLW
