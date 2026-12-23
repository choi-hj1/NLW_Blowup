module

public import NLW.Scalar.LevelGapFastClock
public import NLW.Scalar.LevelGapOperatorAssembly
public import NLW.Scalar.LevelGapPhysicalLowerBound
public import NLW.Scalar.LevelGapDriftSlowBound

import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelGapPhysicalEvolution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Physical level-gap pairings and compact test support -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The rapid potential of the physical adjoint uses the fast phase of the
Hill generator. The equality is pointwise and preserves the initial phase. -/
theorem AdjointProfiles.V₀_eq_level_gap_fast_phase
    {n : ℕ} {P : ℝ} (F : AdjointProfiles n P) (δ h t : ℝ) :
    F.V₀ δ h t = F.rapidPotential (levelGapFastPhase h δ t) := by
  simp only [AdjointProfiles.V₀, levelGapFastPhase, carrierScale, sourceScheduleScale, one_div]

/-- A compact physical test supplies an upper endpoint for every spatial
operator whose time support is contained in the time support of the test. -/
theorem exists_level_gap_window_of_compact_test {R a₀ : ℝ} {x₀ : Space}
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) :
    ∃ b > a₀, tsupport (w : ST → ℝ) ⊆ Icc a₀ b ×ˢ Metric.closedBall x₀ R := by
  obtain ⟨u, hu⟩ := (w.property.2.1.image continuous_fst).bddAbove
  use max a₀ u + 1
  constructor
  · exact lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  · intro x hx
    have h := w.property.2.2 hx
    exact ⟨⟨h.1.le, (hu ⟨x, hx, rfl⟩).trans ((le_max_right _ _).trans
      (le_add_of_nonneg_right zero_le_one))⟩, h.2⟩

/-- With the sharp active-level indicator the compact-window integral
is the restriction of the active-tail integral. -/
theorem level_gap_active_window_integral_le {a b : ℝ} (hab : a ≤ b)
    {S : Set ℝ} (hS : MeasurableSet S) {d : ℝ → ℝ}
    (hd : Integrable d ((volume.restrict (Ioi a)).restrict S))
    (hd₀ : ∀ t, 0 ≤ d t) :
    (∫ t in a..b, S.indicator d t) ≤ ∫ t in S, d t ∂(volume.restrict (Ioi a)) := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_indicator hS]
  change (∫ t, d t ∂volume.restrict (Ioc a b ∩ S)) ≤ _
  rw [Measure.restrict_restrict hS, inter_comm S (Ioi a)]
  exact integral_mono_measure
    (Measure.restrict_mono (inter_subset_inter_left _ Ioc_subset_Ioi_self) le_rfl)
    (.of_forall hd₀) (by simpa only [Measure.restrict_restrict hS, inter_comm S (Ioi a)] using hd)

/-- The number of started cutoffs is a measurable stage index. -/
theorem measurable_level_gap_count {A : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) :
    Measurable (delayedLevelCount A hs) :=
  (monotone_delayedLevelCount hs).measurable

/-- The prefix sum pays for both neighboring rows at any active stage,
including the first row at level zero. -/
theorem level_gap_neighbor_cost_le_prefix {C : ℕ → ℝ}
    (hC : ∀ i, 0 ≤ C i) {j N : ℕ} (hN : max j 1 ≤ N)
    (hzero : N = j → C j = 0) :
    2 * ((if j = 0 then 0 else C (j - 1)) + C j) ≤
      2 * ∑ i ∈ Finset.range N, C i := by
  classical
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hjN : j ≤ N := (le_max_left _ _).trans hN
  have hN₁ : 1 ≤ N := (le_max_right _ _).trans hN
  by_cases hj : j = 0
  · subst j
    simp only [ite_true, zero_add]
    exact Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_range.mpr hN₁)
  · rw [ite_eq_right hj]
    have hprev : j - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rcases hjN.eq_or_lt with heq | hlt
    · rw [hzero heq.symm, add_zero]
      exact Finset.single_le_sum (fun i _ ↦ hC i) hprev
    · have hsub : ({j - 1, j} : Finset ℕ) ⊆ Finset.range N := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hprev
        · exact Finset.mem_range.mpr hlt
      have hne : j - 1 ≠ j := by omega
      simpa only [Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
        using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ hC i)

/-- The integral of an error supported on a compact part of the active
tail is exactly its integral on the full active tail. -/
theorem level_gap_integral_eq_active_tail_of_support
    {a b : ℝ} (hab : a ≤ b) {S : Set ℝ} {d : ℝ → ℝ}
    (hi : IntervalIntegrable d volume a b)
    (hactive : ∀ t ∈ Ioi a, t ∉ S → d t = 0)
    (hend : ∀ t > b, d t = 0) :
    Integrable d ((volume.restrict (Ioi a)).restrict S) ∧
      (∫ t in a..b, d t) = ∫ t in S, d t ∂(volume.restrict (Ioi a)) := by
  have hcut : d =ᵐ[volume.restrict (Ioi a)] (Ioc a b).indicator d := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    by_cases htb : t ≤ b
    · rw [indicator_of_mem (show t ∈ Ioc a b from ⟨ht, htb⟩)]
    · rw [indicator_of_notMem (show t ∉ Ioc a b from fun h ↦ htb h.2), hend t (lt_of_not_ge htb)]
  have hdi : Integrable d (volume.restrict (Ioi a)) := by
    apply Integrable.congr _ hcut.symm
    rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact hi.1
  have hs : ∀ᵐ t ∂(volume.restrict (Ioi a) : Measure ℝ), t ∉ S → d t = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact hactive t ht
  constructor
  · exact hdi.mono_measure Measure.restrict_le_self
  · rw [intervalIntegral.integral_of_le hab]
    calc
      _ = ∫ t in Ioc a b, d t ∂volume.restrict (Ioi a) := by
        have hm : (volume.restrict (Ioi a)).restrict (Ioc a b) =
            (volume : Measure ℝ).restrict (Ioc a b) := by
          rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
        exact congrArg (fun μ : Measure ℝ ↦ ∫ t, d t ∂μ) hm.symm
      _ = ∫ t, d t ∂volume.restrict (Ioi a) :=
        (integral_indicator (μ := volume.restrict (Ioi a)) measurableSet_Ioc).symm.trans
          (integral_congr_ae hcut.symm)
      _ = _ := (setIntegral_eq_integral_of_ae_compl_eq_zero hs).symm


/-- Below the active count the actual weighted commutator has zero Fourier
slice, so its norm can be integrated with the sharp active-level indicator. -/
theorem compact_level_gap_fourier_sq_eq_active_window
    {a b : ℝ} (hab : a ≤ b)
    {A : ℕ → ℝ} (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (j : ℕ) (F : ℝ → ℝ) (commutator : ℕ → ST → ℝ) :
    let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 * commutator i z
    let f := physicalLevelWeightedTest F ((if j = 0 then 0 else gap (j - 1)) - gap j)
    let S := {t | max j 1 ≤ delayedLevelCount A hs t}
    let d := fun t ↦ lpNorm (fun x : Space ↦ (f (t, x) : ℂ)) 2 volume ^ 2
    ContDiff ℝ ∞ f → HasCompactSupport f → (∀ t > b, ∀ x, f (t, x) = 0) →
    Integrable d ((volume.restrict (Ioi a)).restrict S) ∧
      lpNorm (weightedLevelTestFourier f) 2 (sourceTailMeasure a) ^ 2 =
        ∫ t in S, d t ∂(volume.restrict (Ioi a)) := by
  intro gap f S d hf hfc hend
  obtain ⟨hi, heq⟩ := compact_gap_fourier_sq_eq_interval hf hfc hab hend
  change IntervalIntegrable d volume a b at hi
  have hzero (t : ℝ) (ht : t ∉ S) : d t = 0 := by
    have hinactive : delayedLevelCount A hs t < max j 1 := lt_of_not_ge ht
    have hFourier := physical_level_gap_part_fourier_eq_zero_of_inactive_count
      hs hmono hA j hinactive F commutator
    let v := weightedPhysicalTestSlice (fun z : ST ↦ (f z : ℂ))
      (Complex.ofRealCLM.contDiff.comp hf) (hfc.comp_left Complex.ofReal_zero) t
    have hv : (v : Space → ℂ) = fun x ↦ (f (t, x) : ℂ) :=
      funext (weightedPhysicalTestSlice_apply _ _ t)
    have hp := (memLp_fourier_and_lpNorm_eq v.integrable (v.memLp 2 (by norm_num) volume)).2
    rw [hv] at hp
    change 𝓕 (fun x : Space ↦ (f (t, x) : ℂ)) = 0 at hFourier
    rw [hFourier] at hp
    change lpNorm (0 : Space → ℂ) 2 volume = _ at hp
    rw [lpNorm_zero] at hp
    simp only [d, ← hp, zero_pow (by decide : 2 ≠ 0)]
  have hdend (t : ℝ) (ht : t > b) : d t = 0 := by
    have hz : (fun x : Space ↦ (f (t, x) : ℂ)) = 0 :=
      funext fun x ↦ by rw [hend t ht x, Complex.ofReal_zero, Pi.zero_apply]
    simp only [d, hz, lpNorm_zero, zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨hd, hint⟩ := level_gap_integral_eq_active_tail_of_support hab hi
    (fun t _ ↦ hzero t) hdend
  exact ⟨hd, heq.trans hint⟩

/-- Plancherel transfers the ordered Hill adjoint, or any matrix Weyl
adjoint on its domain, from the reflected shift kernel to physical space. -/
theorem physical_gap_inner_eq_adjoint_kernel
    (a : GapMatrixShiftKernel) (z q Az AstarQz : GapL²)
    (u v : Fin 2 → Space → ℂ)
    (hz : ∀ i, (𝓕 (physicalGapRow z i) : L²) =ᵐ[volume] u i)
    (hq : ∀ i, (𝓕 (physicalGapRow q i) : L²) =ᵐ[volume] v i)
    (hAz : ∀ i, (𝓕 (physicalGapRow Az i) : L²) =ᵐ[volume] a.action u i)
    (hAstar : ∀ i, (𝓕 (physicalGapRow AstarQz i) : L²) =ᵐ[volume] a.adjoint.action v i)
    (hK : ∀ i j, Integrable (fun p : Space × Space ↦
      a.amplitude p.1 (p.2 - (1 / 2 : ℝ) • p.1) i j * u j (p.2 - p.1) * conj (v i p.2))
      (a.measure.prod volume))
    (hKstar : ∀ i j, Integrable (fun p : Space × Space ↦
      a.adjoint.amplitude p.1 (p.2 - (1 / 2 : ℝ) • p.1) i j * v j (p.2 - p.1) * conj (u i p.2))
      (a.adjoint.measure.prod volume)) :
    inner ℝ Az q = inner ℝ z AstarQz := by
  rw [real_inner_comm q Az,
    annular_gap_pairing_eq_fourier_integrals q Az (hq 0) (hq 1) (hAz 0) (hAz 1),
    annular_gap_pairing_eq_fourier_integrals z AstarQz (hz 0) (hz 1) (hAstar 0) (hAstar 1)]
  have he := congrArg Complex.re (a.action_adjoint_pairing u v hK hKstar)
  simpa only [Fin.sum_univ_two, Complex.conj_re] using he

/-- The two angular factors in the Hill generator are evaluated at cycles
covectors, and the potential is evaluated at the physical fast phase. -/
theorem level_gap_fast_clock_hill_kernel_inverse_symbol
    (h δ t : ℝ) (V₀ : ℝ → ℝ) (g₀ : Fin 3 → Fin 3 → ℂ)
    (g₁ : Fin 3 → Fin 3 → Sc) (g : Fin 3 → Fin 3 → ST → ℝ)
    (y ξ : Space) (hg : ∀ i j, (g i j (t, y) : ℂ) = g₀ i j + g₁ i j y)
    (hpos : ∀ ν : Space, 0 ≤ ∑ i, ∑ j, g i j (t, y) * ν i * ν j) :
    let H := sourceScheduleScale h δ
    let phase := levelGapFastPhase h δ t
    let k := levelGapAngularRadius (levelScheduleMetric g t y) (H t) ξ
    (annularHillMatrixKernel (H t) (V₀ phase) g₀ g₁).inverseSymbol y ξ =
      (levelGapGenerator V₀ (k, phase)).map Complex.ofReal := by
  intro H phase k
  have harg : ∀ ν : Space, ∑ i, ∑ j, g i j (t, y) * (H t * ν i) * (H t * ν j) =
      levelMetricSq (levelScheduleMetric g t y) (H t • ν) := by
    intro ν
    rw [levelScheduleMetric_sq]
    simp only [PiLp.smul_apply, smul_eq_mul]
  rw [annular_hill_matrix_kernel_inverse_symbol_eq_generator (H t) (V₀ phase) g₀ g₁
    (fun i j ↦ g i j (t, y)) y ξ hg,
    annularHillGenerator_physicalMagnitude]
  · change _ = (annularHillGenerator k (V₀ phase)).map Complex.ofReal
    rw [annularHillGenerator, show k ^ 2 =
      ∑ i, ∑ j, g i j (t, y) * (H t * ((2 * Real.pi) • ξ) i) *
        (H t * ((2 * Real.pi) • ξ) j) from by
        have hk := hpos (H t • ξ)
        rw [← levelScheduleMetric_sq] at hk
        dsimp only [k, levelGapAngularRadius]
        rw [mul_pow, Real.sq_sqrt hk, levelScheduleMetric_sq]
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring]
  · rw [harg]
    rw [levelScheduleMetric_sq]
    exact hpos _
  · rw [harg]
    rw [levelScheduleMetric_sq]
    exact hpos _

private theorem gap_conj_fourier_of_real_neg (f : Space → ℝ) (z : Space) :
    conj (𝓕 (fun y ↦ (f y : ℂ)) (-z)) = 𝓕 (fun y ↦ (f y : ℂ)) z := by
  simp only [Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact .of_forall fun y ↦ by
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      inner_neg_right, Complex.conj_I, mul_neg, neg_mul, neg_neg, Complex.ofReal_neg]

/-- The midpoint half-density drift is skew under reflection and
conjugation, with either scaled or unscaled momentum. -/
theorem conj_levelScaledGraphDriftAmplitude_neg (B : Fin 3 → ST → ℝ)
    (t H : ℝ) (z η : Space) :
    conj (levelScaledGraphDriftAmplitude B t H (-z) η) =
      -levelScaledGraphDriftAmplitude B t H z η := by
  simp only [levelScaledGraphDriftAmplitude, adjointGraphDriftAmplitude,
    MeasurableEquiv.symm_apply_apply, map_mul, map_sum, Complex.conj_ofReal,
    gap_conj_fourier_of_real_neg, Complex.conj_I, mul_neg, Finset.sum_neg_distrib]

/-- The physical transport acts on both rows with the same half-density
symbol. Its reflected matrix is the negative of the original symbol. -/
@[expose] def levelGapTransportKernel (B : Fin 3 → ST → ℝ) (t : ℝ) : GapMatrixShiftKernel :=
  ⟨volume, inferInstance, fun z η ↦
    levelScaledGraphDriftAmplitude B t 1 z η • (1 : Matrix (Fin 2) (Fin 2) ℂ)⟩

/-- Integration by parts for the two-row drift in its physical Fourier
representation. The integrability assumptions concern the shift integrals
on the two inputs in the operator's domain. -/
theorem physical_gap_drift_pairing
    (B : Fin 3 → ST → ℝ) (t : ℝ) (z q Bz BQz : GapL²)
    (u v : Fin 2 → Space → ℂ) :
    let a := levelGapTransportKernel B t
    (∀ i, (𝓕 (physicalGapRow z i) : L²) =ᵐ[volume] u i) →
    (∀ i, (𝓕 (physicalGapRow q i) : L²) =ᵐ[volume] v i) →
    (∀ i, (𝓕 (physicalGapRow Bz i) : L²) =ᵐ[volume] a.action u i) →
    (∀ i, (𝓕 (physicalGapRow BQz i) : L²) =ᵐ[volume] a.action v i) →
    (∀ i j, Integrable (fun p : Space × Space ↦
      a.amplitude p.1 (p.2 - (1 / 2 : ℝ) • p.1) i j * u j (p.2 - p.1) * conj (v i p.2))
      (volume.prod volume)) →
    (∀ i j, Integrable (fun p : Space × Space ↦
      a.amplitude p.1 (p.2 - (1 / 2 : ℝ) • p.1) i j * v j (p.2 - p.1) * conj (u i p.2))
      (volume.prod volume)) →
    inner ℝ Bz q = -inner ℝ z BQz := by
  intro a hz hq hBz hBQz hK hK'
  have hmeasure : a.adjoint.measure = (volume : Measure Space) :=
    (Measure.measurePreserving_neg (volume : Measure Space)).map_eq
  have hamp (z η : Space) (i j : Fin 2) :
      a.adjoint.amplitude z η i j = -a.amplitude z η i j := by
    by_cases hij : i = j
    · subst j
      simp only [a, levelGapTransportKernel, GapMatrixShiftKernel.adjoint,
        gapMatrixAdjointAmplitude, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, conj_levelScaledGraphDriftAmplitude_neg]
    · simp only [a, levelGapTransportKernel, GapMatrixShiftKernel.adjoint,
        gapMatrixAdjointAmplitude, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij),
        smul_eq_mul, mul_zero, map_zero, neg_zero]
  have ha (i : Fin 2) : a.adjoint.action v i = -a.action v i := by
    funext ξ
    have hvol : a.measure = (volume : Measure Space) := rfl
    simp only [GapMatrixShiftKernel.action, hmeasure, hvol, weylFourierOp, hamp, neg_mul,
      integral_neg, Finset.sum_neg_distrib, Pi.neg_apply]
  have hneg (i : Fin 2) :
      (𝓕 (physicalGapRow (-BQz) i) : L²) =ᵐ[volume] a.adjoint.action v i := by
    have he : physicalGapRow (-BQz) i = -physicalGapRow BQz i := by
      fin_cases i <;> rfl
    rw [he, FourierTransform.fourier_neg, ha]
    exact (Lp.coeFn_neg _).trans (hBQz i).neg
  have hKstar (i j : Fin 2) : Integrable (fun p : Space × Space ↦
      a.adjoint.amplitude p.1 (p.2 - (1 / 2 : ℝ) • p.1) i j * v j (p.2 - p.1) * conj (u i p.2))
      (a.adjoint.measure.prod volume) := by
    rw [hmeasure]
    exact (hK' i j).neg.congr (.of_forall fun p ↦ by simp only [Pi.neg_apply, hamp, neg_mul])
  simpa only [inner_neg_right] using
    physical_gap_inner_eq_adjoint_kernel a z q Bz (-BQz) u v hz hq hBz hneg hK hKstar

/-- At the fast phase, subtracting the Hill part of the physical
potential leaves exactly the evaluated slow coefficient. -/
theorem AdjointProfiles.physical_level_gap_potential_remainder
    {P : ℝ} (F : AdjointProfiles 3 P) (δ : ℝ) (Ω : Fin 2 → ℝ)
    (ε h : ℝ) (θ : Fin 2 → AddCircle P) (z : ST) :
    let x := levelPhysicalCoordinates.symm z
    let V := (carrierScale h δ x.1)⁻¹ ^ 2 * F.V₀ δ h x.1 + F.W₀ δ Ω ε h θ x
    V - (sourceScheduleScale h δ z.1)⁻¹ ^ 2 * F.rapidPotential (levelGapFastPhase h δ z.1) =
      F.W₀ δ Ω ε h θ x := by
  intro x V
  have hx : x.1 = z.1 := by
    rw [← levelPhysicalCoordinates.apply_symm_apply z]
    rfl
  dsimp only [V]
  rw [F.V₀_eq_level_gap_fast_phase, hx]
  rw [show carrierScale h δ z.1 = sourceScheduleScale h δ z.1 from rfl]
  ring

/-- The actual proper-kernel neighboring commutator has its exact Fourier
mass on the active part of the tail. Its endpoint is chosen from the
test support, and the identity neighbor is included at level zero. -/
theorem physical_level_gap_neighbor_fourier_sq_eq_active_tail
    {r R c b δ a₀ h : ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A t : ℕ → ℝ}
    (hr : 0 < r) (hh : 0 < h) (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) (j : ℕ) :
    let H := sourceScheduleScale h δ
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let Popp := physicalLevelOperator B g V b
    let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
    let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
      (Popp (Q i w) z - Q i (Popp w) z)
    let G := (if j = 0 then 0 else gap (j - 1)) - gap j
    let f := physicalLevelWeightedTest (smoothLevel (100 * δ) (δ / 32) A t j) G
    let S := {a | max j 1 ≤ delayedLevelCount A hs a}
    let d := fun a ↦ lpNorm (fun x : Space ↦ (f (a, x) : ℂ)) 2 volume ^ 2
    Integrable d ((volume.restrict (Ioi a₀)).restrict S) ∧
      lpNorm (weightedLevelTestFourier f) 2 (sourceTailMeasure a₀) ^ 2 =
        ∫ a in S, d a ∂(volume.restrict (Ioi a₀)) := by
  intro H kernels Popp Q gap G f S d
  obtain ⟨a₁, ha₁, hws⟩ := exists_level_gap_window_of_compact_test w
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have htime (i : ℕ) := contDiff_levelRamp (A i) (Real.sqrt (A i))
  let F := smoothLevel (100 * δ) (δ / 32) A t j
  have hF : ContDiff ℝ ∞ F := contDiff_smoothLevel _ _ _ _ _
  have he (i : ℕ) : ContDiff ℝ ∞ (physicalLevelWeightedTest F (gap i)) ∧
      HasCompactSupport (physicalLevelWeightedTest F (gap i)) ∧
      tsupport (physicalLevelWeightedTest F (gap i)) ⊆ Icc a₀ a₁ ×ˢ Metric.closedBall x₀ (R + r) := by
    have hbounds := levelTransition_bounds (hK i) (hwid i)
    have hlo : 0 ≤ levelTransitionLo K width i := (half_pos (hK i)).le.trans hbounds.1.le
    have hhi : levelTransitionLo K width i < levelTransitionHi K width i :=
      hbounds.2.1.trans hbounds.2.2.1
    have hk : ContDiff ℝ ∞ (kernels i) :=
      contDiff_levelMidpointLowKernel hH hHp hg hc hell hlo hhi
    have hkr : ∀ z x, r < dist z.2 x → kernels i (z, x) = 0 :=
      levelMidpointLowKernel_eq_zero_of_lt_dist hr H g _ _
    have h := physical_level_gap_commutator_test (b := b) hr.le isCompact_Icc hk hkr
      hB hg hV w.property.1 w.property.2.1 hws _ (hF.neg.exp.mul (htime i))
    have heq : physicalLevelWeightedTest F (gap i) = fun z : ST ↦
        (Real.exp (-F z.1) * levelRamp (A i) (Real.sqrt (A i)) z.1) *
          (Popp (Q i w) z - Q i (Popp w) z) :=
      funext fun _ ↦ (mul_assoc _ _ _).symm
    exact heq ▸ h
  let left := if j = 0 then (0 : ST → ℝ) else physicalLevelWeightedTest F (gap (j - 1))
  have hleft : ContDiff ℝ ∞ left ∧ HasCompactSupport left ∧
      tsupport left ⊆ Icc a₀ a₁ ×ˢ Metric.closedBall x₀ (R + r) := by
    by_cases hj : j = 0
    · simp only [left, hj, ite_true, tsupport_zero, empty_subset, and_true]
      exact ⟨contDiff_const, HasCompactSupport.zero⟩
    · simpa only [left, ite_eq_right hj] using he (j - 1)
  have hf : f = left - physicalLevelWeightedTest F (gap j) := by
    funext z
    by_cases hj : j = 0
    · simp only [f, G, left, F, hj, ite_true, physicalLevelWeightedTest,
        Pi.sub_apply, Pi.zero_apply, zero_sub, Pi.neg_apply, mul_neg]
    · simp only [f, G, left, F, ite_eq_right hj, physicalLevelWeightedTest,
        Pi.sub_apply, mul_sub]
  have hfs : tsupport f ⊆ Icc a₀ a₁ ×ˢ Metric.closedBall x₀ (R + r) := by
    rw [hf]
    exact (tsupport_sub _ _).trans (union_subset hleft.2.2 (he j).2.2)
  have hfd : ContDiff ℝ ∞ f := by rw [hf]; exact hleft.1.sub (he j).1
  have hfc : HasCompactSupport f := by rw [hf]; exact hleft.2.1.sub (he j).2.1
  exact compact_level_gap_fourier_sq_eq_active_window ha₁.le hs hmono hA j F
    (fun i ↦ Popp (Q i w) - Q i (Popp w)) hfd hfc
    (fun a ha x ↦ image_eq_zero_of_notMem_tsupport fun hx ↦ (not_le_of_gt ha) (hfs hx).1.2)

/-- The Fourier kernel of a physical matrix profile includes its exterior
value as an atom, so it uses the same normalization as the Weyl blocks. -/
@[expose] def levelGapPhysicalMatrixKernel (p : Space → Space → Mat) (y₀ : Space) :
    GapMatrixShiftKernel :=
  ⟨volume + Measure.dirac 0, inferInstance, fun z ξ ↦ Matrix.of fun i j ↦
    levelGapShiftAmplitude (fun y η ↦ (p y η i j : ℂ))
      (fun η ↦ (p y₀ η i j : ℂ)) z ξ⟩

/-- Spatial Fourier inversion recovers the full physical matrix profile,
including its constant exterior. -/
theorem level_gap_physical_matrix_kernel_inverse_symbol
    (p : Space → Space → Mat) (y₀ : Space)
    (hp : ∀ i j ξ, ContDiff ℝ 8 (fun y ↦ (p y ξ i j : ℂ) - (p y₀ ξ i j : ℂ)))
    (hpc : ∀ i j ξ, HasCompactSupport (fun y ↦ (p y ξ i j : ℂ) - (p y₀ ξ i j : ℂ)))
    (y ξ : Space) :
    (levelGapPhysicalMatrixKernel p y₀).inverseSymbol y ξ = (p y ξ).map Complex.ofReal := by
  ext i j
  exact integral_levelGapShiftAmplitude (fun x η ↦ (p x η i j : ℂ))
    (fun η ↦ (p y₀ η i j : ℂ)) y ξ (hp i j ξ) (hpc i j ξ)

/-- The common-midpoint products satisfy the fast-clock square pairing
on the physical slice. The Fourier representations in this identity
are those of the four ordered principal products and the fast derivative. -/
theorem physical_gap_fast_clock_principal_pairing
    (h δ t : ℝ) (V₀ : ℝ → ℝ) {P : ℝ → Mat} {χ : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hpos : ∀ k, χ k ≠ 0 → ∀ θ, (annularEnergyMatrix (P ∘ Prod.snd)
      (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef)
    (g : Fin 3 → Fin 3 → ST → ℝ) (y₀ : Space)
    (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → Sc)
    (hg : ∀ i j y, (g i j (t, y) : ℂ) = g₀ i j + g₁ i j y)
    (hmetric : ∀ y (ν : Space), 0 ≤ ∑ i, ∑ j, g i j (t, y) * ν i * ν j)
    (f : Fin 2 → Sc) (z zfast : GapL²) (p : Fin 4 → GapL²)
    (hz₁ : (𝓕 z.fst : L²) =ᵐ[volume] f 0) (hz₂ : (𝓕 z.snd : L²) =ᵐ[volume] f 1) :
    let H := sourceScheduleScale h δ
    let θ := levelGapFastPhase h δ
    let m := fun z : ST ↦ levelScheduleMetric g z.1 z.2
    let prof : Fin 4 → Space → Space → Mat := ![
      levelGapPhysicalProfile V₀ (deriv P) χ 0 m H θ t,
      levelGapPhysicalProfile V₀ P χ 0 m H θ t,
      levelGapPhysicalProfile V₀ P χ 1 m H θ t,
      levelGapPhysicalProfile V₀ P χ 2 m H θ t]
    let a := annularHillMatrixKernel (H t) (V₀ (θ t)) g₀ g₁
    let K := fun k ↦ levelGapPhysicalMatrixKernel (prof k) y₀
    let b := gapPrincipalAmplitude (K 0) a (K 1) (K 2) (K 3)
    let μ := gapPrincipalMeasure (K 0) a (K 1) (K 2) (K 3)
    let out : Fin 5 → GapL² := ![zfast, p 0, p 1, -p 2, -p 3]
    (∀ k i j ξ, ContDiff ℝ 8 (fun y ↦ (prof k y ξ i j : ℂ) - (prof k y₀ ξ i j : ℂ))) →
    (∀ k i j ξ, HasCompactSupport (fun y ↦ (prof k y ξ i j : ℂ) - (prof k y₀ ξ i j : ℂ))) →
    (∀ ξ i j, Integrable (fun s ↦ a.amplitude s ξ i j) a.measure) →
    (∀ k ξ i j, Integrable (fun s ↦ (K k).amplitude s ξ i j) (K k).measure) →
    (∀ k, (𝓕 (out k).fst : L²) =ᵐ[volume] fun ξ ↦ ∑ j, ∫ s : Space × Space,
      b k s (ξ - (1 / 2 : ℝ) • (s.1 + s.2)) 0 j * f j (ξ - (s.1 + s.2)) ∂(μ k)) →
    (∀ k, (𝓕 (out k).snd : L²) =ᵐ[volume] fun ξ ↦ ∑ j, ∫ s : Space × Space,
      b k s (ξ - (1 / 2 : ℝ) • (s.1 + s.2)) 1 j * f j (ξ - (s.1 + s.2)) ∂(μ k)) →
    (∀ k i j ξ, Integrable (fun s ↦ b k s ξ i j) (μ k)) →
    (∀ k i j, Integrable (fun s : (Space × Space) × Space ↦
      b k s.1 (s.2 - (1 / 2 : ℝ) • (s.1.1 + s.1.2)) i j *
        (f j (s.2 - (s.1.1 + s.1.2)) * conj (f i s.2))) ((μ k).prod volume)) →
    inner ℝ z (zfast + p 0 + p 1) = inner ℝ z (p 2 + p 3) := by
  intro H θ m prof a K b μ out hp hpc ha hK ho₁ ho₂ hb hpair
  let phase := fun y ξ ↦ (levelGapAngularRadius (m (t, y)) (H t) ξ, θ t)
  have hinv (k : Fin 4) (y ξ : Space) :
      (K k).inverseSymbol y ξ = (prof k y ξ).map Complex.ofReal :=
    level_gap_physical_matrix_kernel_inverse_symbol (prof k) y₀ (hp k) (hpc k) y ξ
  have hθd (x : ℝ × ℝ) :
      fderiv ℝ (P ∘ (Prod.snd : ℝ × ℝ → ℝ)) x (0, 1) = deriv P x.2 := by
    have hd := (hP.differentiable (by simp) x.2).hasFDerivAt.comp x
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    change HasFDerivAt (P ∘ Prod.snd) _ x at hd
    rw [hd.fderiv]
    rfl
  have hcancel := sum_gap_matrix_principal_pairings_eq_zero (K 0) a (K 1) (K 2) (K 3)
    (P ∘ Prod.snd) (levelGapGenerator V₀) (χ ∘ Prod.fst) phase
    (fun x hx ↦ hpos x.1 hx x.2) f z out hz₁ hz₂ ha (hK 1) (hK 2) (hK 3)
    (fun y ξ ↦ by
      exact ⟨by rw [hinv, hθd]; rfl,
        level_gap_fast_clock_hill_kernel_inverse_symbol h δ t V₀ g₀ g₁ g y ξ
          (fun i j ↦ hg i j y) (hmetric y),
        hinv 1 y ξ, hinv 2 y ξ, hinv 3 y ξ⟩) ho₁ ho₂ hb hpair
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, out, Matrix.cons_val_zero,
    Matrix.cons_val_succ, inner_neg_right] at hcancel
  simp only [inner_add_right]
  linarith only [hcancel]

/-- An integrable shift envelope gives physical representatives of both
rows of a common-midpoint action and absolute integrability of the
kernels used in their Schwartz pairings. -/
theorem exists_physical_gap_midpoint_rows {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [SFinite μ] (s : Z → Space) (hs : Measurable s)
    (b : Z → Space → Matrix (Fin 2) (Fin 2) ℂ)
    (hb : ∀ i j, Measurable (Function.uncurry fun p ξ ↦ b p ξ i j))
    (A : Z → ℝ) (hAm : Measurable A) (hA : Integrable A μ)
    (hA₀ : ∀ p, 0 ≤ A p) (hAb : ∀ i j p ξ, ‖b p ξ i j‖ ≤ A p)
    (f : Fin 2 → Sc) :
    let v := fun i ξ ↦ ∑ j, ∫ p, b p (ξ - (1 / 2 : ℝ) • s p) i j *
      f j (ξ - s p) ∂μ
    (∃ z : GapL², ∀ i, (𝓕 (physicalGapRow z i) : L²) =ᵐ[volume] v i) ∧
    (∀ i j ξ, Integrable (fun p ↦ b p ξ i j) μ) ∧
    (∀ i j, Integrable (fun p : Z × Space ↦
      b p.1 (p.2 - (1 / 2 : ℝ) • s p.1) i j * (f j (p.2 - s p.1) * conj (f i p.2)))
        (μ.prod volume)) := by
  intro v
  have hker (i j : Fin 2) : Measurable (fun p : Space × Z ↦
      b p.2 (p.1 - (1 / 2 : ℝ) • s p.2) i j * f j (p.1 - s p.2)) :=
    ((hb i j).comp (measurable_snd.prodMk (measurable_fst.sub
      ((hs.comp measurable_snd).const_smul (1 / 2 : ℝ))))).mul
      ((f j).continuous.measurable.comp (measurable_fst.sub (hs.comp measurable_snd)))
  have hmem (i j : Fin 2) : MemLp (fun ξ ↦
      ∫ p, b p (ξ - (1 / 2 : ℝ) • s p) i j * f j (ξ - s p) ∂μ) 2 volume :=
    (memLp_integral_of_norm_le_parametric_shift
      (K := fun ξ p ↦ b p (ξ - (1 / 2 : ℝ) • s p) i j * f j (ξ - s p))
      hs (hker i j) hAm hA hA₀
      (f j).continuous.measurable ((f j).memLp 2 (by norm_num) volume)
      (fun ξ p ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hAb i j p _) (norm_nonneg _))).2.1
  have hv (i : Fin 2) : MemLp (v i) 2 volume :=
    memLp_finsetSum Finset.univ fun j _ ↦ hmem i j
  let T := Lp.fourierTransformₗᵢ Space ℂ
  let z : GapL² := WithLp.toLp 2 (T.symm ((hv 0).toLp (v 0)), T.symm ((hv 1).toLp (v 1)))
  have hrow (i : Fin 2) : physicalGapRow z i = T.symm ((hv i).toLp (v i)) := by
    fin_cases i <;> rfl
  constructor
  · use z
    intro i
    change ⇑(T (physicalGapRow z i)) =ᵐ[volume] v i
    rw [hrow, LinearIsometryEquiv.apply_symm_apply]
    exact (hv i).coeFn_toLp
  constructor
  · exact fun i j ξ ↦ hA.mono'
      ((hb i j).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun p ↦ hAb i j p ξ)
  · intro i j
    let M := SchwartzMap.seminorm ℝ 0 0 (f j)
    have hM (x : Space) : ‖f j x‖ ≤ M := SchwartzMap.norm_le_seminorm ℝ (f j) x
    have hi := (hA.mul_const M).mul_prod ((f i).integrable (μ := (volume : Measure Space))).norm
    have hm := (((hker i j).comp measurable_swap).mul
      (Complex.continuous_conj.measurable.comp ((f i).continuous.measurable.comp
        (measurable_snd : Measurable (Prod.snd : Z × Space → Space))))).aestronglyMeasurable
        (μ := μ.prod (volume : Measure Space))
    have hm' : AEStronglyMeasurable (fun p : Z × Space ↦
        b p.1 (p.2 - (1 / 2 : ℝ) • s p.1) i j *
          (f j (p.2 - s p.1) * conj (f i p.2))) (μ.prod volume) :=
      hm.congr (.of_forall fun _ ↦ mul_assoc _ _ _)
    apply hi.mono' hm'
    exact .of_forall fun p ↦ by
      rw [norm_mul, norm_mul, Complex.norm_conj, ← mul_assoc]
      change _ ≤ (A p.1 * M) * ‖f i p.2‖
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hAb i j _ _) (hM _) (norm_nonneg _) (hA₀ _)) (norm_nonneg _)

/-- The actual cutoff and its first two time jets have fifth moments and
separated tails with constants fixed for the transition and the active
stage, before the activation times or the test are chosen. -/
theorem exists_level_gap_cutoff_stage_moments
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {K width : ℕ → ℝ} {i : ℕ} (hK : 0 < K i) (hw : 0 < width i)
    {c D₀ D ρ : ℝ} (hc : 0 < c) (hD₀ : 1 ≤ D₀) (hD : 1 ≤ D)
    (hρ : 0 < ρ) (δ : ℝ) (n : ℕ) (j : Fin 3) :
    ∃ L T : ℝ, ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (g₀ : Fin 3 → Fin 3 → ℝ) (h a : ℝ),
      0 < h → sourceScheduleScale h δ a ≤ 1 →
      (∀ i k, ContDiff ℝ ∞ (g i k)) →
      (∀ t x, x ∉ S → ∀ i k, g i k (t, x) = g₀ i k) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ (ξ x : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k (a, x) * ξ i * ξ k) →
      let H := sourceScheduleScale h δ
      let jet := fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ jet →
      (∀ k ≤ 10, ∀ x, ‖iteratedFDeriv ℝ k jet x‖ ≤ D₀ ^ k * D₀) →
      (∀ k ≤ 2 * (2 * n + 29), ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ D ^ k * D / Real.sqrt (H a) ^ k) →
      ∃ A : Space → ℝ, Measurable A ∧ (∀ q, 0 ≤ A q) ∧
        (∀ q ξ, ‖levelMetricComplementTimeJetAmplitude H g (levelTransitionLo K width i)
          (levelTransitionHi K width i) a y₀ (j : ℕ) q ξ‖ ≤ A q) ∧
        Integrable (fun q ↦ A q * (1 + ‖q‖) ^ 5) (volume + Measure.dirac 0) ∧
        (∫ q, A q * (1 + ‖q‖) ^ 5 ∂(volume + Measure.dirac 0)) ≤ L ∧
        (∫ q in {q : Space | (ρ / 3) / H a ≤ ‖q‖},
          A q * (1 + ‖q‖) ^ 5 ∂(volume + Measure.dirac 0)) ≤ T * (H a) ^ (2 * n + 20) := by
  let lo := levelTransitionLo K width i
  let hi := levelTransitionHi K width i
  obtain ⟨hl, hli, hui, _, _⟩ := levelTransition_bounds hK hw
  have hlo : 0 ≤ lo := (half_pos hK).le.trans hl.le
  have hhi : lo < hi := hli.trans hui
  have hR : 0 ≤ hi / Real.sqrt c := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hrad : hi ^ 2 ≤ c * (hi / Real.sqrt c) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  obtain ⟨L, T, henv⟩ := exists_level_gap_physical_time_jet_shift_envelope
    (ρ := ρ / 3) hS hy₀ hlo hhi hc hR hrad hD₀ hD (div_pos hρ (by norm_num))
    δ (2 * n + 20) j
  exact ⟨L, T, fun g g₀ h a hh hscale hg hext htime hell ↦
    henv g g₀ h a hh hscale hg hext htime (fun x ξ ↦ (levelScheduleMetric_sq g a x ξ).symm ▸ hell ξ x)⟩

/-- The measure of the physical Hill kernel retains the background atom.
For the actual fast potential its low and separated shift moments have
constants uniform on the whole tail. -/
theorem exists_level_gap_fast_clock_hill_moments
    {a₀ h δ ρ M : ℝ} {S : Set Space} (hS : IsCompact S) (hρ : 0 < ρ)
    {V₀ : ℝ → ℝ} (hV : ∀ θ, |V₀ θ| ≤ M)
    (g₀ : ℝ → Fin 3 → Fin 3 → ℂ) (g₁ : ℝ → Fin 3 → Fin 3 → Sc)
    (W : Fin 3 → Fin 3 → ST → ℝ)
    (hW : ∀ a > a₀, ∀ i j x, (W i j (a, x) : ℂ) = g₁ a i j x)
    (hWs : ∀ i j a x, x ∉ S → W i j (a, x) = 0)
    (h₀ : ∀ a > a₀, ∀ i j, ‖g₀ a i j‖ ≤ M)
    (hH : ∀ a > a₀, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    (hlo : ∀ i j, GraphAdjointGlobalJets a₀ (fun _ ↦ 1) 7 (W i j))
    (hhi : ∀ i j, GraphAdjointGlobalJets a₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (W i j))
    (n : ℕ) :
    ∃ L T : ℝ, 0 ≤ L ∧ 0 ≤ T ∧ ∀ a > a₀,
      let H := sourceScheduleScale h δ a
      let V := V₀ (levelGapFastPhase h δ a)
      let B := fun q ↦ if q = 0 then 1 + |V| + (2 * Real.pi) ^ 2 * ∑ i, ∑ j, ‖g₀ a i j‖
        else (2 * Real.pi) ^ 2 * ∑ i, ∑ j, ‖𝓕 (g₁ a i j) q‖
      let J := {q : Space | (ρ / 3) / H ≤ ‖q‖}
      Integrable (fun q ↦ B q * (1 + ‖q‖) ^ 5) (volume + Measure.dirac 0) ∧
      (∫ q, B q * (1 + ‖q‖) ^ 5 ∂(volume + Measure.dirac 0)) ≤ L ∧
      (∫ q in J, B q * (1 + ‖q‖) ^ 5 ∂(volume + Measure.dirac 0)) ≤ T * H ^ (2 * n + 20) := by
  choose L T hL hT hmoment using fun i j ↦
    (hlo i j).exists_level_gap_stage_fourier_moments hρ hS (hWs i j) hH (hhi i j) n
  let κ := (2 * Real.pi) ^ 2
  have hc : 0 ≤ κ := sq_nonneg _
  have hM : 0 ≤ M := (abs_nonneg _).trans (hV 0)
  use κ * (∑ i, ∑ j, L i j) + (1 + M + κ * (∑ _ : Fin 3, ∑ _ : Fin 3, M)),
    κ * (∑ i, ∑ j, T i j)
  constructor
  · exact add_nonneg
      (mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hL i j))
      (add_nonneg (add_nonneg zero_le_one hM)
        (mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hM)))
  constructor
  · exact mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hT i j)
  intro a ha H V B J
  let f (i j : Fin 3) (q : Space) := (1 + ‖q‖) ^ 5 * ‖𝓕 (g₁ a i j) q‖
  have hb (i j : Fin 3) : Integrable (f i j) volume ∧ (∫ q, f i j q) ≤ L i j ∧
      (∫ q in J, f i j q) ≤ T i j * H ^ (2 * n + 20) := by
    have he : (fun x ↦ (W i j (a, x) : ℂ)) = ⇑(g₁ a i j) :=
      funext (hW a ha i j)
    simpa only [he, ← SchwartzMap.fourier_coe] using hmoment i j a ha
  let E := 1 + |V| + κ * ∑ i, ∑ j, ‖g₀ a i j‖
  let v (q : Space) := κ * ∑ i, ∑ j, ‖𝓕 (g₁ a i j) q‖
  have hf (q : Space) : v q * (1 + ‖q‖) ^ 5 = κ * (∑ i, ∑ j, f i j q) := by
    simp only [v, f, mul_assoc, Finset.sum_mul, mul_comm ((1 + ‖q‖) ^ 5)]
  have hfi : Integrable (fun q ↦ v q * (1 + ‖q‖) ^ 5) volume := by
    simp only [hf]
    exact (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hb i j).1).const_mul _
  obtain ⟨hI, hmass, htail⟩ := level_gap_atomic_fifth_moment (hH a ha).1 hρ
    (E := E) hfi
  change Integrable (fun q ↦ B q * (1 + ‖q‖) ^ 5) _ at hI
  constructor
  · exact hI
  constructor
  · change (∫ q, B q * (1 + ‖q‖) ^ 5 ∂(volume + Measure.dirac 0)) = _ at hmass
    rw [hmass]
    simp only [hf, integral_const_mul]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hb i j).1)]
    simp_rw [integral_finsetSum _ fun j _ ↦ (hb _ j).1]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hb i j).2.1) hc
    · exact add_le_add (add_le_add_right (hV _) 1)
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h₀ a ha i j) hc)
  · change (∫ q in J, B q * (1 + ‖q‖) ^ 5 ∂(volume + Measure.dirac 0)) = _ at htail
    rw [htail]
    simp only [hf, integral_const_mul]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hb i j).1.integrableOn)]
    simp_rw [integral_finsetSum _ fun j _ ↦ (hb _ j).1.integrableOn]
    rw [mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ hc
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ (hb i j).2.2

/-- Below the start of a positive-width ramp every term of the
differentiated Hill energy vanishes, including the differentiated weight. -/
theorem physical_gap_signed_error_eq_zero_before_start
    (H F : ℝ → ℝ) (δ : ℝ) (z Az AstarQz Bz BQz u : ℝ → GapL²)
    (p : Fin 4 → ℝ → GapL²) (Q Qslow C Sroot : ℝ → GapL² →L[ℝ] GapL²)
    {A R t : ℝ} (hR : 0 < R) (ht : t ≤ A - R) :
    physicalGapSignedError H (levelRamp A R) F δ z Az AstarQz Bz BQz u p Q Qslow C Sroot t = 0 := by
  simp only [physicalGapSignedError, levelRamp_eq_zero hR ht, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_mul, sub_zero, add_zero]

/-- Every term in the energy error vanishes when the physical rows
vanish. This includes the pairing with the inhomogeneous source. -/
theorem physical_gap_signed_error_eq_zero_of_rows_eq_zero
    (H r F : ℝ → ℝ) (δ : ℝ) (z Az AstarQz Bz BQz u : ℝ → GapL²)
    (p : Fin 4 → ℝ → GapL²) (Q Qslow C Sroot : ℝ → GapL² →L[ℝ] GapL²)
    {t : ℝ} (hz : z t = 0) :
    physicalGapSignedError H r F δ z Az AstarQz Bz BQz u p Q Qslow C Sroot t = 0 := by
  simp only [physicalGapSignedError, hz, inner_zero_left, map_zero, inner_zero_right,
    add_zero, sub_zero, mul_zero]


/-- Both proper-kernel neighbors lose the same time-only potential in
their commutators. The removed factor uses the actual fast phase and the
reciprocal square of the physical scale. -/
theorem physical_level_gap_neighbors_eq_slow_potential
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {W w : ST → ℝ}
    {V₀ : ℝ → ℝ} {h δ b r c : ℝ} {K width A : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hc : 0 < c)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    (hW : ContDiff ℝ ∞ W) (hV₀ : ContDiff ℝ ∞ V₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i) (j : ℕ) :
    let H := sourceScheduleScale h δ
    let V := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
    let gap := fun U i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
      (physicalLevelOperator B g U b (Q i w) z - Q i (physicalLevelOperator B g U b w) z)
    (if j = 0 then 0 else gap V (j - 1)) - gap V j =
      (if j = 0 then 0 else gap W (j - 1)) - gap W j := by
  intro H V kernels Q gap
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  let v₀ := fun a ↦ (H a)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ a)
  have hv₀ : ContDiff ℝ ∞ v₀ :=
    ((hH.inv fun a ↦ (hHp a).ne').pow 2).mul (hV₀.comp (contDiff_levelGapFastPhase hh hδ))
  have hV : ContDiff ℝ ∞ V := (hv₀.comp contDiff_fst).add hW
  have hsub : (fun z : ST ↦ V z - v₀ z.1) = W := by
    funext z
    dsimp only [V, v₀]
    ring
  have he (i : ℕ) : gap V i = gap W i := by
    have hbounds := levelTransition_bounds (hK i) (hwid i)
    have hlo : 0 ≤ levelTransitionLo K width i := (half_pos (hK i)).le.trans hbounds.1.le
    have hhi : levelTransitionLo K width i < levelTransitionHi K width i :=
      hbounds.2.1.trans hbounds.2.2.1
    have hk : ContDiff ℝ ∞ (kernels i) :=
      contDiff_levelMidpointLowKernel hH hHp hg hc hell hlo hhi
    have hgapi := physical_level_gap_sub_time_potential B g V w v₀ b (kernels i)
      hv₀ hB hg hw hwc hk hV
    change physicalLevelOperator B g V b (Q i w) - Q i (physicalLevelOperator B g V b w) =
      physicalLevelOperator B g (fun z ↦ V z - v₀ z.1) b (Q i w) -
        Q i (physicalLevelOperator B g (fun z ↦ V z - v₀ z.1) b w) at hgapi
    rw [hsub] at hgapi
    funext z
    exact congrArg (fun u : ST → ℝ ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 * u z) hgapi
  simp only [he]

/-- The atomic and continuous Hill amplitude is jointly measurable in
shift and physical Fourier covector. -/
theorem measurable_level_gap_hill_kernel (H V₀ : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ)
    (g₁ : Fin 3 → Fin 3 → Sc) (i j : Fin 2) :
    Measurable (Function.uncurry fun q ξ ↦
      (annularHillMatrixKernel H V₀ g₀ g₁).amplitude q ξ i j) := by
  have hf (k l : Fin 3) : Continuous (fun q : Space ↦ 𝓕 (g₁ k l) q) :=
    (𝓕 (g₁ k l)).continuous
  have hsm : Continuous (fun p : Space × Space ↦ (2 * Real.pi : ℝ) • p.2) :=
    continuous_snd.const_smul (2 * Real.pi : ℝ)
  have hm (k : Fin 3) :
      Continuous (fun p : Space × Space ↦ (H * ((2 * Real.pi) • p.2) k : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ k).comp hsm))
  let v (p : Space × Space) (k : Fin 3) : ℂ := ((H * ((2 * Real.pi : ℝ) • p.2) k : ℝ) : ℂ)
  have hv (k : Fin 3) : Measurable (fun p ↦ v p k) := by
    simpa only [v, Complex.ofReal_mul] using (hm k).measurable
  let b₀ (p : Space × Space) : ℂ := -(∑ k, ∑ l, g₀ k l * v p k * v p l) - V₀
  let b₁ (p : Space × Space) : ℂ := -(∑ k, ∑ l, v p k * v p l * 𝓕 (g₁ k l) p.1)
  have hb₀ : Measurable b₀ := by
    exact ((Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
      (measurable_const.mul (hv k)).mul (hv l)).neg).sub measurable_const
  have hb₁ : Measurable b₁ :=
    (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
      ((hv k).mul (hv l)).mul ((hf k l).measurable.comp measurable_fst)).neg
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · change Measurable (fun p : Space × Space ↦ if p.1 = 0 then (0 : ℂ) else 0)
    simpa only [ite_self] using (measurable_const (a := (0 : ℂ)))
  · change Measurable (fun p : Space × Space ↦ if p.1 = 0 then (1 : ℂ) else 0)
    exact measurable_const.ite (measurableSet_singleton (0 : Space) |>.preimage measurable_fst)
      measurable_const
  · have he (p : Space × Space) : -((∑ k, ∑ l, g₀ k l * v p k * v p l) + (V₀ : ℂ)) =
        b₀ p := by dsimp only [b₀]; ring
    change Measurable (fun p : Space × Space ↦
      if p.1 = 0 then -((∑ k, ∑ l, g₀ k l * v p k * v p l) + (V₀ : ℂ)) else b₁ p)
    simp_rw [he]
    exact hb₀.ite (measurableSet_singleton (0 : Space) |>.preimage measurable_fst) hb₁
  · change Measurable (fun p : Space × Space ↦ if p.1 = 0 then (0 : ℂ) else 0)
    simpa only [ite_self] using (measurable_const (a := (0 : ℂ)))

/-- With the fifth moments of the cutoff and generator, either ordered
exterior Hill defect has a squared weighted bound at the active stage.
The generator uses the physical fast phase, including in its exterior atom. -/
theorem level_gap_fast_clock_ordered_hill_exterior_sq
    {σ : Measure Space} [SFinite σ] {h δ a ρ R : ℝ}
    {Astart : ℕ → ℝ} (hstart : Tendsto (fun i ↦ Astart i - Real.sqrt (Astart i)) atTop atTop)
    (hh : 0 < h) (hsmall : sourceScheduleScale h δ a ≤ Real.exp (-1))
    (hρ : 0 < ρ) (hR : 0 ≤ R)
    {G : Set Space} (hG : MeasurableSet G)
    (V₀ : ℝ → ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → Sc)
    (i j : Fin 2) (reverse : Bool)
    {q : Space → Space → ℂ} {E : Space → ℝ}
    (hqM : Measurable (Function.uncurry q)) (hEm : Measurable E)
    (hE : ∀ z, 0 ≤ E z) (hq : ∀ z y, ‖q z y‖ ≤ E z)
    (hs : ∀ z y, q z y ≠ 0 → sourceScheduleScale h δ a * ‖y‖ ≤ R)
    (hbuffer : ∀ x ∉ G, ∀ z t, ‖t - x‖ ≤ ρ / sourceScheduleScale h δ a → q z t = 0)
    {u : Space → ℂ} (hu : Measurable u) (hui : MemLp u 2 volume)
    {L₁ L₂ T₁ T₂ F₀ F C : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hF : F₀ ≤ F) {K Δ : ℕ → ℝ} {w dw U : Space → ℂ}
    (huMass : lpNorm u 2 volume ≤ annularTailMass w dw U) :
    let H := sourceScheduleScale h δ a
    let V := V₀ (levelGapFastPhase h δ a)
    let levels := sourceActiveLevels (fun i ↦ Astart i - Real.sqrt (Astart i)) hstart a
    let n := delayedLevelCount Astart hstart a
    let f := fun z η ↦ (annularHillMatrixKernel H V g₀ g₁).amplitude z η i j
    let B := fun z ↦ if z = 0 then 1 + |V| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖
      else (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖𝓕 (g₁ k l) z‖
    let P := fun z ↦ E z * (1 + ‖z‖) ^ 5
    let Q := fun z ↦ B z * (1 + ‖z‖) ^ 5
    let J := {z : Space | (ρ / 3) / H ≤ ‖z‖}
    Integrable P σ → Integrable Q (volume + Measure.dirac 0) →
    (∫ z, P z ∂σ) ≤ L₁ → (∫ z, Q z ∂(volume + Measure.dirac 0)) ≤ L₂ →
    (∫ z in J, P z ∂σ) ≤ T₁ * H ^ (2 * n + 20) →
    (∫ z in J, Q z ∂(volume + Measure.dirac 0)) ≤ T₂ * H ^ (2 * n + 20) →
    (∀ k ∈ levels, Δ k ≤ Real.log H⁻¹ / 32) →
    MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ • (japaneseBracket ξ • w ξ)) 2 volume →
    MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume →
    MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume →
    let d : Space × Space → Space → ℂ := fun p y ↦
      if reverse then weylComposeAmplitude f q p.2 p.1 y - f p.2 y * q p.1 y
      else weylComposeAmplitude q f p.1 p.2 y - q p.1 y * f p.2 y
    let s := fun p : Space × Space ↦ p.1 + p.2
    let v := levelMidpointShiftIntegral (σ.prod (volume + Measure.dirac 0)) s
      (fun p ↦ {y | y - (1 / 2 : ℝ) • s p ∉ G ∨
        y + (1 / 2 : ℝ) • s p ∉ G}.indicator (d p)) u
    let D := 2 * (1 + R) ^ 2 * (T₁ * L₂ + L₁ * T₂)
    MemLp v 2 volume ∧
      (Real.exp (-F) * (H ^ 2)⁻¹ * lpNorm v 2 volume) ^ 2 ≤
        8 * D ^ 2 * (H ^ (1 / 4 : ℝ) * (annularTailX levels K Δ F₀ C H w dw ^ 2 +
          annularTailY levels K Δ F₀ C H U ^ 2)) := by
  intro H V levels n f B P Q J hPi hQi hP hQ hPt hQt hΔ hw hdw hU d s v D
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  obtain ⟨hv, hb⟩ := level_gap_ordered_hill_exterior hH hH₁ hρ hR hG V g₀ g₁ i j reverse
    hqM hEm hE hq hs hbuffer hu hui n
    (measurable_level_gap_hill_kernel H V g₀ g₁ i j) hPi hQi hP hQ hPt hQt
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hcost := level_gap_product_tail_reweight_square (show levels.card = n from rfl)
    hH hsmall hF hD hΔ hw hdw hU huMass hb
  have hp : H ^ (2 : ℕ) ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  exact ⟨hv, hcost.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity))⟩

private theorem level_gap_im_metricCoordDeriv_eq_zero (k : Fin 3) (u : Sc)
    (hu : ∀ y, (u y).im = 0) (y : Space) : (metricCoordDeriv k u y).im = 0 := by
  have hz : (Complex.imCLM ∘ (u : Space → ℂ)) = 0 := funext hu
  have hd := Complex.imCLM.fderiv_comp_left (u.differentiableAt (x := y))
  rw [hz, fderiv_zero] at hd
  have he := congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1)) hd
  rw [metricCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact he.symm

/-- The two Schwartz outputs of the fast Hill action of the physical metric
are real. The quarter-divergence correction preserves this property. -/
theorem annular_physical_hill_action_fast_clock_real_part
    {g : Fin 3 → Fin 3 → ST → ℝ} {w₁ w₂ : ST → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw₁ : ContDiff ℝ ∞ w₁)
    (h δ t : ℝ) (V₀ : ℝ → ℝ) (y₀ : Space) (g₁ : Fin 3 → Fin 3 → Sc)
    (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (t, y) : ℂ) = (g i j (t, y₀) : ℂ) + g₁ i j y)
    (v₁ v₂ : Sc) (hv₁ : ∀ y, v₁ y = (w₁ (t, y) : ℂ)) (hv₂ : ∀ y, v₂ y = (w₂ (t, y) : ℂ)) :
    let M := annularPhysicalHillAction (sourceScheduleScale h δ t) (V₀ (levelGapFastPhase h δ t))
      (fun i j ↦ (g i j (t, y₀) : ℂ)) g₁ (v₁, v₂)
    annularRealSchwartzPart M.1 = M.1 ∧ annularRealSchwartzPart M.2 = M.2 := by
  intro M
  have him (i j : Fin 3) (y : Space) : (g₁ i j y).im = 0 := by
    have he := congrArg Complex.im (hg₁ i j y)
    simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using he.symm
  have hq (y : Space) : (annularPhysicalMetricCorrection g₁ y).im = 0 := by
    simp only [annularPhysicalMetricCorrection, Complex.im_sum, Complex.mul_im,
      Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, add_zero]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [level_gap_im_metricCoordDeriv_eq_zero i _ (level_gap_im_metricCoordDeriv_eq_zero j _ (him i j)),
      mul_zero]
  have hM (y : Space) : (M.2 y).im = 0 := by
    let H := sourceScheduleScale h δ t
    let V := V₀ (levelGapFastPhase h δ t)
    let g₀ := fun i j ↦ (g i j (t, y₀) : ℂ)
    change (((-(H : ℂ) ^ 2) • annularPhysicalWeylMetric g₀ g₁ v₁ - (V : ℂ) • v₁ : Sc) y).im = 0
    rw [sub_apply, smul_apply, smul_apply,
      annularPhysicalWeylMetric_apply,
      positiveMetricDivergence_eq_physical_slice hg hw₁ t g₀ g₁ v₁ hsym hg₁ hv₁ y, hv₁ y]
    simp only [smul_eq_mul, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
      ← Complex.ofReal_pow, Complex.neg_im, hq y, mul_zero, zero_mul, add_zero, sub_zero, neg_zero]
  constructor
  · ext y
    simp only [annularRealSchwartzPart_apply, M, annularPhysicalHillAction, hv₂, Complex.ofReal_re]
  · ext y
    rw [annularRealSchwartzPart_apply]
    exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, hM])

/-- The actual physical drift rows on Schwartz displacement and velocity
have the cycles-frequency half-density amplitude used in the gap pairing. -/
theorem fourier_level_gap_transport_rows {B : Fin 3 → ST → ℝ} {t : ℝ}
    (b : Fin 3 → Sc) (hb : ∀ i y, b i y = (B i (t, y) : ℂ)) (v₁ v₂ : Sc)
    (i : Fin 2) :
    let v := (![v₁, v₂] : Fin 2 → Sc)
    let out : GapL² := WithLp.toLp 2 ((adjointSpatialDriftSlice b v₁).toLp 2,
      (adjointSpatialDriftSlice b v₂).toLp 2)
    (𝓕 (physicalGapRow out i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action (fun j ↦ (𝓕 (v j) : Sc)) i := by
  intro v out
  have hrow : physicalGapRow out i = (adjointSpatialDriftSlice b (v i)).toLp 2 := by
    fin_cases i <;> rfl
  rw [hrow, ← one_smul ℂ (adjointSpatialDriftSlice b (v i))]
  apply (level_gap_scaled_drift_fourier_compact_row (H := 1) b hb (v i)).trans
  apply Filter.Eventually.of_forall
  intro ξ
  have hz (u : Sc) : weylFourierOp volume (fun _ _ ↦ 0) u ξ = 0 := by simp only [weylFourierOp, zero_mul, integral_zero]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · simp only [GapMatrixShiftKernel.action, levelGapTransportKernel, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one, Fin.sum_univ_two,
      smul_eq_mul, mul_one, mul_zero, hz, add_zero]
  · simp only [GapMatrixShiftKernel.action, levelGapTransportKernel, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm Fin.zero_ne_one), Fin.sum_univ_two,
      smul_eq_mul, mul_one, mul_zero, hz, zero_add]

/-- The real Hill output appearing in the compact physical evolution
has the Fourier representation of the full fast-clock Hill kernel. -/
theorem fourier_physical_gap_fast_clock_hill_rows
    {g : Fin 3 → Fin 3 → ST → ℝ} {w₁ w₂ : ST → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw₁ : ContDiff ℝ ∞ w₁)
    (h δ t : ℝ) (V₀ : ℝ → ℝ) (y₀ : Space) (g₁ : Fin 3 → Fin 3 → Sc)
    (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (t, y) : ℂ) = (g i j (t, y₀) : ℂ) + g₁ i j y)
    (v₁ v₂ : Sc) (hv₁ : ∀ y, v₁ y = (w₁ (t, y) : ℂ)) (hv₂ : ∀ y, v₂ y = (w₂ (t, y) : ℂ))
    (i : Fin 2) :
    let H := sourceScheduleScale h δ t
    let V := V₀ (levelGapFastPhase h δ t)
    let g₀ := fun i j ↦ (g i j (t, y₀) : ℂ)
    let f : Fin 2 → Sc := ![𝓕 v₁, 𝓕 v₂]
    let M := annularPhysicalHillAction H V g₀ g₁ (v₁, v₂)
    let out : GapL² := WithLp.toLp 2
      ((annularRealSchwartzPart M.1).toLp 2, (annularRealSchwartzPart M.2).toLp 2)
    (𝓕 (physicalGapRow out i) : L²) =ᵐ[volume]
      (annularHillMatrixKernel H V g₀ g₁).action (fun j ↦ (f j : Space → ℂ)) i := by
  intro H V g₀ f M out
  obtain ⟨h₁, h₂⟩ := annular_physical_hill_action_fast_clock_real_part
    hg hw₁ h δ t V₀ y₀ g₁ hsym hg₁ v₁ v₂ hv₁ hv₂
  let m : Fin 2 → Sc := ![M.1, M.2]
  have h₁' : annularRealSchwartzPart M.1 = M.1 := h₁
  have h₂' : annularRealSchwartzPart M.2 = M.2 := h₂
  have hrow : physicalGapRow out i = (m i).toLp 2 volume := by
    rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> decide) with rfl | rfl
    · change (annularRealSchwartzPart M.1).toLp 2 volume = M.1.toLp 2 volume
      rw [h₁']
    · change (annularRealSchwartzPart M.2).toLp 2 volume = M.2.toLp 2 volume
      rw [h₂']
  rw [hrow, SchwartzMap.toLp_fourier_eq]
  apply ((𝓕 (m i) : Sc).coeFn_toLp two_ne_zero volume).trans
  apply Filter.Eventually.of_forall
  intro ξ
  have h := fourier_annular_physical_hill_action_matrix H V g₀ g₁ (v₁, v₂) ξ i
  change (𝓕 (m i) : Sc) ξ = _
  rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> decide) with rfl | rfl <;> exact h

/-- Integrable shift envelopes realize the four principal products in
physical space and give their fast-clock cancellation with the given
Fourier representative of the fast derivative. -/
theorem exists_physical_gap_fast_clock_principal_rows
    (h δ t : ℝ) (V₀ : ℝ → ℝ) {P : ℝ → Mat} {χ : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hpos : ∀ k, χ k ≠ 0 → ∀ θ, (annularEnergyMatrix (P ∘ Prod.snd)
      (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef)
    (g : Fin 3 → Fin 3 → ST → ℝ) (y₀ : Space)
    (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → Sc)
    (hg : ∀ i j y, (g i j (t, y) : ℂ) = g₀ i j + g₁ i j y)
    (hmetric : ∀ y (ν : Space), 0 ≤ ∑ i, ∑ j, g i j (t, y) * ν i * ν j)
    (f : Fin 2 → Sc) (z zfast : GapL²)
    (hz₁ : (𝓕 z.fst : L²) =ᵐ[volume] f 0) (hz₂ : (𝓕 z.snd : L²) =ᵐ[volume] f 1) :
    let H := sourceScheduleScale h δ
    let θ := levelGapFastPhase h δ
    let m := fun z : ST ↦ levelScheduleMetric g z.1 z.2
    let prof : Fin 4 → Space → Space → Mat := ![
      levelGapPhysicalProfile V₀ (deriv P) χ 0 m H θ t,
      levelGapPhysicalProfile V₀ P χ 0 m H θ t,
      levelGapPhysicalProfile V₀ P χ 1 m H θ t,
      levelGapPhysicalProfile V₀ P χ 2 m H θ t]
    let a := annularHillMatrixKernel (H t) (V₀ (θ t)) g₀ g₁
    let K := fun k ↦ levelGapPhysicalMatrixKernel (prof k) y₀
    let b := gapPrincipalAmplitude (K 0) a (K 1) (K 2) (K 3)
    let μ := gapPrincipalMeasure (K 0) a (K 1) (K 2) (K 3)
    (∀ k i j ξ, ContDiff ℝ 8 (fun y ↦ (prof k y ξ i j : ℂ) - (prof k y₀ ξ i j : ℂ))) →
    (∀ k i j ξ, HasCompactSupport (fun y ↦ (prof k y ξ i j : ℂ) - (prof k y₀ ξ i j : ℂ))) →
    (∀ ξ i j, Integrable (fun s ↦ a.amplitude s ξ i j) a.measure) →
    (∀ k ξ i j, Integrable (fun s ↦ (K k).amplitude s ξ i j) (K k).measure) →
    (∀ k i j, Measurable (Function.uncurry fun s ξ ↦ b k s ξ i j)) →
    ∀ E : Fin 5 → Space × Space → ℝ,
      (∀ k, Measurable (E k)) →
      (∀ k, Integrable (E k) (μ k)) →
      (∀ k s, 0 ≤ E k s) →
      (∀ k i j s ξ, ‖b k s ξ i j‖ ≤ E k s) →
      let v := fun k i ξ ↦ ∑ j, ∫ s : Space × Space,
        b k s (ξ - (1 / 2 : ℝ) • (s.1 + s.2)) i j * f j (ξ - (s.1 + s.2)) ∂(μ k)
      (∀ i, (𝓕 (physicalGapRow zfast i) : L²) =ᵐ[volume] v 0 i) →
      ∃ p : Fin 4 → GapL²,
        let out : Fin 5 → GapL² := ![zfast, p 0, p 1, -p 2, -p 3]
        (∀ k i, (𝓕 (physicalGapRow (out k) i) : L²) =ᵐ[volume] v k i) ∧
          inner ℝ z (zfast + p 0 + p 1) = inner ℝ z (p 2 + p 3) := by
  intro H θ m prof a K b μ hp hpc ha hK hbm E hEm hEi hE hEb v hfast
  let (k : Fin 5) : SFinite (μ k) := by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> decide
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp [μ, gapPrincipalMeasure] <;> infer_instance
  have hrep (k : Fin 5) := exists_physical_gap_midpoint_rows (μ := μ k)
    (fun s : Space × Space ↦ s.1 + s.2) (measurable_fst.add measurable_snd)
    (b k) (hbm k) (E k) (hEm k) (hEi k) (hE k) (hEb k) f
  choose x hx using fun k ↦ (hrep k).1
  let p : Fin 4 → GapL² := ![x 1, x 2, -x 3, -x 4]
  let out : Fin 5 → GapL² := ![zfast, p 0, p 1, -p 2, -p 3]
  have ho (k : Fin 5) (i : Fin 2) :
      (𝓕 (physicalGapRow (out k) i) : L²) =ᵐ[volume] v k i := by
    have he : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> decide
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hfast i
    · exact hx 1 i
    · exact hx 2 i
    · change (𝓕 (physicalGapRow (-(-x 3)) i) : L²) =ᵐ[volume] v 3 i
      rw [neg_neg]
      exact hx 3 i
    · change (𝓕 (physicalGapRow (-(-x 4)) i) : L²) =ᵐ[volume] v 4 i
      rw [neg_neg]
      exact hx 4 i
  exact ⟨p, ho, physical_gap_fast_clock_principal_pairing h δ t V₀ hP hpos g y₀
    g₀ g₁ hg hmetric f z zfast p hz₁ hz₂ hp hpc ha hK
    (fun k ↦ ho k 0) (fun k ↦ ho k 1) (fun k ↦ (hrep k).2.1) (fun k ↦ (hrep k).2.2)⟩

/-- A compact factor localizes a common-midpoint product even when the
other factor has quadratic covector growth. The envelope is integrable
with just the two zeroth shift moments. -/
theorem level_gap_compact_principal_product_envelope
    (a b : GapMatrixShiftKernel) {H R : ℝ} (hH : 0 ≤ H)
    (A B : Space → ℝ) (hA : ∀ p, 0 ≤ A p) (hB : ∀ p, 0 ≤ B p)
    (hAi : Integrable A a.measure) (hBi : Integrable B b.measure)
    (ha : ∀ i j p ξ, ‖a.amplitude p ξ i j‖ ≤ A p)
    (hb : ∀ i j p ξ, ‖b.amplitude p ξ i j‖ ≤ B p * (1 + H * ‖ξ‖) ^ 2)
    (hs : ∀ i j p ξ, a.amplitude p ξ i j ≠ 0 → H * ‖ξ‖ ≤ R) :
    let E := fun p : Space × Space ↦ 2 * (1 + R) ^ 2 * (A p.1 * B p.2)
    Integrable E (a.measure.prod b.measure) ∧
      (∀ i j p ξ, ‖(a.amplitude p.1 ξ * b.amplitude p.2 ξ) i j‖ ≤ E p) ∧
      (∀ i j p ξ, ‖(b.amplitude p.2 ξ * a.amplitude p.1 ξ) i j‖ ≤ E p) := by
  intro E
  have hm (i k l j : Fin 2) (p : Space × Space) (ξ : Space) :
      ‖a.amplitude p.1 ξ i k * b.amplitude p.2 ξ l j‖ ≤
        (1 + R) ^ 2 * (A p.1 * B p.2) := by
    by_cases hz : a.amplitude p.1 ξ i k = 0
    · rw [hz, zero_mul, norm_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (hA _) (hB _))
    · rw [norm_mul]
      have hb' := (hb l j p.2 ξ).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (hs i k p.1 ξ hz) 1) 2) (hB p.2))
      exact (mul_le_mul (ha i k p.1 ξ) hb' (norm_nonneg _) (hA _)).trans_eq (by ring)
  have hsum (p : Space × Space) :
      (∑ _ : Fin 2, (1 + R) ^ 2 * (A p.1 * B p.2)) = E p := by
    simp only [Fin.sum_univ_two, E]
    ring
  refine ⟨(hAi.mul_prod hBi).const_mul _, fun i j p ξ ↦ by
      rw [Matrix.mul_apply]
      exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hm i k k j p ξ)).trans_eq
        (hsum p), fun i j p ξ ↦ by
      rw [Matrix.mul_apply]
      exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
        (mul_comm (b.amplitude p.2 ξ i k) (a.amplitude p.1 ξ k j)) ▸ hm k j i k p ξ)).trans_eq
        (hsum p)⟩

/-- A separated product acting on the physical lower rows can pay for the
displacement rescaling and the drift in the velocity. Its squared error
uses the source weights of the ordinary time derivative. -/
theorem level_gap_lower_rows_separated_product_sq
    {B : Fin 3 → ST → ℝ} {a H F₀ F C D : ℝ}
    {K Δ : ℕ → ℝ} {levels : Finset ℕ} {n : ℕ}
    (hcard : levels.card = n) (hH : 0 < H) (hsmall : H ≤ Real.exp (-1)) (hF : F₀ ≤ F)
    (hD : 0 ≤ D) (hΔ : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    (b : Fin 3 → Sc) (hb : ∀ i x, b i x = (B i (a, x) : ℂ)) (w wt U : Sc) :
    let T := Lp.fourierTransformₗᵢ Space ℂ
    let w₀ := T (w.toLp 2 volume)
    let w₁ := T (wt.toLp 2 volume)
    let U₀ := T (U.toLp 2 volume)
    let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
    MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ • (japaneseBracket ξ • w₀ ξ)) 2 volume →
    MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • w₁ ξ) 2 volume →
    MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U₀ ξ) 2 volume →
    ∀ {v : Space → ℂ},
    lpNorm v 2 volume ≤ D * H ^ (2 * n + 20) *
      (H⁻¹ * ‖w.toLp 2 volume‖ + ‖(wt + adjointSpatialDriftSlice b w).toLp 2 volume‖ +
        ‖U.toLp 2 volume‖) →
    (Real.exp (-F) * (H ^ 2)⁻¹ * lpNorm v 2 volume) ^ 2 ≤
      8 * (D * (1 + M)) ^ 2 * (H ^ (1 / 4 : ℝ) *
        (annularTailX levels K Δ F₀ C H w₀ w₁ ^ 2 + annularTailY levels K Δ F₀ C H U₀ ^ 2)) := by
  intro T w₀ w₁ U₀ M hw hwt hU v hv
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hmass := level_gap_lower_source_mass_le hH hH₁ b hb w wt U
  change _ ≤ (1 + M) * H⁻¹ * annularTailMass (⇑w₀) (⇑w₁) (⇑U₀) at hmass
  let X := annularTailX levels K Δ F₀ C H w₀ w₁
  let Y := annularTailY levels K Δ F₀ C H U₀
  have hM : 0 ≤ M := mul_nonneg two_pos.le
    (integral_nonneg fun z ↦ mul_nonneg
      (mul_nonneg Real.two_pi_pos.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (japaneseBracket_pos z).le)
  have hrew := (annular_tail_reweight 1 hH hsmall hF hΔ hw hwt hU).2.2.2
  rw [hcard, pow_one] at hrew
  have hp : (H ^ 2)⁻¹ * (H ^ (2 * n + 20) * H⁻¹) ≤ H ^ (n + 3) := by
    have he : (H ^ 2)⁻¹ * (H ^ (2 * n + 20) * H⁻¹) = H ^ (2 * n + 17) := by
      have hh : 2 * n + 20 = (2 * n + 17) + 2 + 1 := by omega
      rw [hh, pow_add, pow_succ]
      field_simp [hH.ne']
      rw [pow_add, mul_comm]
    rw [he]
    exact pow_le_pow_of_le_one hH.le hH₁ (by omega)
  have hv' : Real.exp (-F) * (H ^ 2)⁻¹ * lpNorm v 2 volume ≤
      2 * (D * (1 + M)) * H * (X + Y) := by
    calc
      _ ≤ Real.exp (-F) * (H ^ 2)⁻¹ *
          (D * H ^ (2 * n + 20) * ((1 + M) * H⁻¹ * annularTailMass w₀ w₁ U₀)) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hmass (by positivity))) (by positivity)
      _ = (D * (1 + M) * Real.exp (-F) * annularTailMass w₀ w₁ U₀) *
          ((H ^ 2)⁻¹ * (H ^ (2 * n + 20) * H⁻¹)) := by ring
      _ ≤ (D * (1 + M) * Real.exp (-F) * annularTailMass w₀ w₁ U₀) * H ^ (n + 3) := by
        apply mul_le_mul_of_nonneg_left hp
        exact mul_nonneg (by positivity)
          (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg)
      _ = D * (1 + M) * (Real.exp (-F) * H ^ (n + 2 + 1) * annularTailMass w₀ w₁ U₀) := by
        rw [show n + 2 + 1 = n + 3 by omega]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hrew (by positivity)).trans_eq (by ring)
  have hscale : H ^ (2 : ℕ) ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  calc
    _ ≤ (2 * (D * (1 + M)) * H * (X + Y)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) lpNorm_nonneg) hv' 2
    _ = (4 * (D * (1 + M)) ^ 2) * (H ^ 2 * (X + Y) ^ 2) := by ring
    _ ≤ (4 * (D * (1 + M)) ^ 2) * (H ^ 2 * (2 * (X ^ 2 + Y ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg (X - Y)]) (sq_nonneg _)) (by positivity)
    _ ≤ (4 * (D * (1 + M)) ^ 2) * (H ^ (1 / 4 : ℝ) * (2 * (X ^ 2 + Y ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale (by positivity)) (by positivity)
    _ = _ := by ring

end NLW
