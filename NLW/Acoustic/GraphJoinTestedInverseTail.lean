module

public import NLW.Scalar.WeightedLowTemporal

import NLW.Acoustic.GraphJoinScheduledInverse
import NLW.Scalar.LevelPhysicalTests
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Restricting the tested graph-join inverse to later tails

Zero extension of the encoded source and restriction of the encoded solution
preserve the pairing with each later compact test in the original weights.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "J[" a "]" => jointConjReflection (ν[a])
local notation "strip[" a "]" => Set.prod (Ioi a) (univ : Set Space)

private theorem measurableSet_sourceTailStrip (a : ℝ) : MeasurableSet strip[a] :=
  measurableSet_Ioi.prod MeasurableSet.univ

private theorem sourceTailMeasure_restrict_strip {a₀ a : ℝ} (ha : a₀ ≤ a) :
    (sourceTailMeasure a₀).restrict strip[a] = sourceTailMeasure a := by
  calc
    (sourceTailMeasure a₀).restrict strip[a] =
        (ν[a₀].restrict (Ioi a)).prod ((volume : Measure Space).restrict univ) :=
      (Measure.prod_restrict (μ := ν[a₀]) (ν := (volume : Measure Space)) (Ioi a) univ).symm
    _ = sourceTailMeasure a := by
      rw [Measure.restrict_univ, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ha),
        sourceTailMeasure]

private theorem sourceTailMeasure_later_le {a₀ a : ℝ} (ha : a₀ ≤ a) :
    sourceTailMeasure a ≤ sourceTailMeasure a₀ :=
  sourceTailMeasure_restrict_strip ha ▸ Measure.restrict_le_self

private theorem ae_sourceTailStrip (a : ℝ) : ∀ᵐ z ∂sourceTailMeasure a, z ∈ strip[a] := by
  rw [← sourceTailMeasure_restrict_strip (le_rfl : a ≤ a)]
  exact ae_restrict_mem (measurableSet_sourceTailStrip a)

private theorem memLp_sourceTail_zeroExtension {a₀ a : ℝ} (ha : a₀ ≤ a) (f : E[a]) :
    MemLp (strip[a].indicator (⇑f)) 2 (sourceTailMeasure a₀) := by
  rw [memLp_indicator_iff_restrict (measurableSet_sourceTailStrip a).nullMeasurableSet,
    sourceTailMeasure_restrict_strip ha]
  exact Lp.memLp f

private theorem ae_on_sourceTailStrip {a₀ a : ℝ} (ha : a₀ ≤ a) {P : ST → Prop}
    (hP : ∀ᵐ z ∂sourceTailMeasure a, P z) :
    ∀ᵐ z ∂sourceTailMeasure a₀, z ∈ strip[a] → P z := by
  apply (ae_restrict_iff' (measurableSet_sourceTailStrip a)).mp
  rwa [sourceTailMeasure_restrict_strip ha]

private def sourceTailZeroExtensionLinear {a₀ a : ℝ} (ha : a₀ ≤ a) : E[a] →ₗ[ℝ] E[a₀] where
  toFun f := (memLp_sourceTail_zeroExtension ha f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_sourceTail_zeroExtension ha (f + g)).coeFn_toLp,
      (memLp_sourceTail_zeroExtension ha f).coeFn_toLp,
      (memLp_sourceTail_zeroExtension ha g).coeFn_toLp,
      Lp.coeFn_add ((memLp_sourceTail_zeroExtension ha f).toLp _)
        ((memLp_sourceTail_zeroExtension ha g).toLp _),
      ae_on_sourceTailStrip ha (Lp.coeFn_add f g)]
      with z hz hf hg hadd hfg
    rw [hz, hadd, Pi.add_apply, hf, hg]
    by_cases hs : z ∈ strip[a]
    · simp only [indicator_of_mem hs, hfg hs, Pi.add_apply]
    · simp only [indicator_of_notMem hs, add_zero]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_sourceTail_zeroExtension ha (c • f)).coeFn_toLp,
      (memLp_sourceTail_zeroExtension ha f).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_sourceTail_zeroExtension ha f).toLp _),
      ae_on_sourceTailStrip ha (Lp.coeFn_smul c f)]
      with z hz hf hsmul hcf
    rw [RingHom.id_apply, hz, hsmul, Pi.smul_apply, hf]
    by_cases hs : z ∈ strip[a]
    · simp only [indicator_of_mem hs, hcf hs, Pi.smul_apply]
    · simp only [indicator_of_notMem hs, smul_zero]

private theorem norm_sourceTailZeroExtensionLinear {a₀ a : ℝ} (ha : a₀ ≤ a) (f : E[a]) :
    ‖sourceTailZeroExtensionLinear ha f‖ = ‖f‖ := by
  change ‖(memLp_sourceTail_zeroExtension ha f).toLp _‖ = ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_sourceTailStrip a).nullMeasurableSet,
    sourceTailMeasure_restrict_strip ha]

/-- The isometric zero extension of the later encoded source to an earlier tail. -/
def sourceTailZeroExtension {a₀ a : ℝ} (ha : a₀ ≤ a) : E[a] →ₗᵢ[ℝ] E[a₀] :=
  ⟨sourceTailZeroExtensionLinear ha, norm_sourceTailZeroExtensionLinear ha⟩

/-- The zero extension is represented by the time-strip indicator. -/
theorem sourceTailZeroExtension_ae {a₀ a : ℝ} (ha : a₀ ≤ a) (f : E[a]) :
    sourceTailZeroExtension ha f =ᵐ[sourceTailMeasure a₀] strip[a].indicator (⇑f) :=
  (memLp_sourceTail_zeroExtension ha f).coeFn_toLp

private def sourceTailRestrictionLinear {a₀ a : ℝ} (ha : a₀ ≤ a) : E[a₀] →ₗ[ℝ] E[a] where
  toFun f := ((Lp.memLp f).mono_measure (sourceTailMeasure_later_le ha)).toLp f
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact (Lp.coeFn_add f g).filter_mono (ae_mono (sourceTailMeasure_later_le ha))
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    exact (Lp.coeFn_smul c f).filter_mono (ae_mono (sourceTailMeasure_later_le ha))

private theorem norm_sourceTailRestrictionLinear_le {a₀ a : ℝ} (ha : a₀ ≤ a) (f : E[a₀]) :
    ‖sourceTailRestrictionLinear ha f‖ ≤ 1 * ‖f‖ := by
  change ‖((Lp.memLp f).mono_measure (sourceTailMeasure_later_le ha)).toLp f‖ ≤ 1 * ‖f‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure _ (sourceTailMeasure_later_le ha))

/-- Contractive restriction of the encoded field to a later time tail. -/
def sourceTailRestriction {a₀ a : ℝ} (ha : a₀ ≤ a) : E[a₀] →L[ℝ] E[a] :=
  (sourceTailRestrictionLinear ha).mkContinuous 1 (norm_sourceTailRestrictionLinear_le ha)

/-- Restriction keeps the original representative almost everywhere on the later tail. -/
theorem sourceTailRestriction_ae {a₀ a : ℝ} (ha : a₀ ≤ a) (f : E[a₀]) :
    sourceTailRestriction ha f =ᵐ[sourceTailMeasure a] f :=
  ((Lp.memLp f).mono_measure (sourceTailMeasure_later_le ha)).coeFn_toLp

/-- Restriction has operator norm at most one. -/
theorem norm_sourceTailRestriction_le {a₀ a : ℝ} (ha : a₀ ≤ a) :
    ‖sourceTailRestriction ha‖ ≤ 1 :=
  (sourceTailRestrictionLinear ha).mkContinuous_norm_le zero_le_one
    (norm_sourceTailRestrictionLinear_le ha)

/-- Restricting the zero extension to the later tail recovers the encoded source. -/
theorem sourceTailRestriction_zeroExtension {a₀ a : ℝ} (ha : a₀ ≤ a) (f : E[a]) :
    sourceTailRestriction ha (sourceTailZeroExtension ha f) = f := by
  apply Lp.ext
  filter_upwards [sourceTailRestriction_ae ha (sourceTailZeroExtension ha f),
    (sourceTailZeroExtension_ae ha f).filter_mono (ae_mono (sourceTailMeasure_later_le ha)),
    ae_sourceTailStrip a] with z hr he hz
  rw [hr, he, indicator_of_mem hz]

/-- Restriction commutes with conjugation and spatial frequency reflection. -/
theorem sourceTailRestriction_jointConjReflection {a₀ a : ℝ} (ha : a₀ ≤ a) (f : E[a₀]) :
    sourceTailRestriction ha (J[a₀] f) = J[a] (sourceTailRestriction ha f) := by
  have hneg := (measurePreserving_joint_frequency_neg ν[a]).quasiMeasurePreserving.ae
    (sourceTailRestriction_ae ha f)
  apply Lp.ext
  filter_upwards [sourceTailRestriction_ae ha (J[a₀] f),
    (coeFn_jointConjReflection_ae f).filter_mono (ae_mono (sourceTailMeasure_later_le ha)),
    coeFn_jointConjReflection_ae (sourceTailRestriction ha f), hneg] with z hr hf hj hn
  exact hr.trans (hf.trans ((congrArg conj hn).symm.trans hj.symm))

/-- The time-strip zero extension commutes with conjugation and spatial frequency reflection. -/
theorem sourceTailZeroExtension_jointConjReflection {a₀ a : ℝ} (ha : a₀ ≤ a) (f : E[a]) :
    sourceTailZeroExtension ha (J[a] f) = J[a₀] (sourceTailZeroExtension ha f) := by
  have hJ : ∀ᵐ z ∂sourceTailMeasure a, J[a] f z = conj (f (z.1, -z.2)) :=
    coeFn_jointConjReflection_ae f
  have hneg := (measurePreserving_joint_frequency_neg ν[a₀]).quasiMeasurePreserving.ae
    (sourceTailZeroExtension_ae ha f)
  apply Lp.ext
  filter_upwards [sourceTailZeroExtension_ae ha (J[a] f),
    coeFn_jointConjReflection_ae (sourceTailZeroExtension ha f), hneg,
    ae_on_sourceTailStrip ha hJ] with z he hj hn hf
  refine he.trans ((?_ : _ = conj (strip[a].indicator (⇑f) (z.1, -z.2))).trans
    ((congrArg conj hn).symm.trans hj.symm))
  by_cases hz : z ∈ strip[a]
  · have hnz : (z.1, -z.2) ∈ strip[a] := ⟨hz.1, mem_univ _⟩
    rw [indicator_of_mem hz, indicator_of_mem hnz]
    exact hf hz
  · have hnz : (z.1, -z.2) ∉ strip[a] := fun h ↦ hz ⟨h.1, mem_univ _⟩
    simp only [indicator_of_notMem hz, indicator_of_notMem hnz, map_zero]

private theorem weightedLevelTestFourier_eq_zero_of_tail_support {a : ℝ} {Ω : Set Space}
    {w : ST → ℝ} (hw : tsupport w ⊆ Ioi a ×ˢ Ω) {z : ST} (hz : z.1 ≤ a) :
    weightedLevelTestFourier w z = 0 := by
  have hs : (fun y : Space ↦ (w (z.1, y) : ℂ)) = 0 := by
    funext y
    have hy : (z.1, y) ∉ tsupport w := fun h ↦ (not_lt_of_ge hz) (hw h).1
    simp only [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, Pi.zero_apply]
  rw [weightedLevelTestFourier, hs, Real.fourier_eq']
  simp only [Pi.zero_apply, smul_zero, integral_zero]

section WeightedAdjoint

variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
variable (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) (b : ℝ)
variable {Ω : Set Space}

local notation "adj[" a "]" => weightedLevelWaveAdjoint (Set.prod (Ioi a) Ω) (V := V) hB
  (contDiff_backwardHalfDivergenceShift hB (-b)) hd

/-- The endpoint's actual signed adjoint has the same topological time support inclusion as
the compact test. The support estimate uses the full physical operator, including its potential. -/
theorem tsupport_weightedLevelWaveAdjoint_subset {a : ℝ}
    (hV : ContDiff ℝ ∞ V) (test : weightedLevelCompactTests (Ioi a ×ˢ Ω)) :
    tsupport (adj[a] test) ⊆ tsupport (test : ST → ℝ) := by
  rw [weightedLevelWaveAdjoint_eq_physicalLevelOperator hB hd b]
  have hcoord (i : Fin 3) : ContDiff ℝ ∞ (fun z ↦ B z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB
  exact (physicalLevelOperator_test hcoord hd hV b test.property.1).2

/-- Spatial Fourier transformation of the actual adjoint vanishes at and before the test tail. -/
theorem weightedLevelWaveAdjoint_fourier_eq_zero_of_le {a : ℝ}
    (hV : ContDiff ℝ ∞ V) (test : weightedLevelCompactTests (Ioi a ×ˢ Ω))
    {z : ST} (hz : z.1 ≤ a) :
    weightedLevelTestFourier (adj[a] test) z = 0 :=
  weightedLevelTestFourier_eq_zero_of_tail_support
    ((tsupport_weightedLevelWaveAdjoint_subset hB hd b hV test).trans test.property.2.2) hz

/-- From a single tested contraction, its compression by zero extension and restriction gives
a tested contraction on any later tail with the same two weights and the same logarithmic factor. -/
theorem graphJoin_testedInverse_later_tail
    (hV : ContDiff ℝ ∞ V) {h δ a₀ a : ℝ} (ha : a₀ ≤ a) (plus minus : ST → ℝ)
    (S₀ : E[a₀] →L[ℝ] E[a₀]) (hS₀ : ‖S₀‖ ≤ 1)
    (hJ₀ : ∀ F, S₀ (J[a₀] F) = J[a₀] (S₀ F))
    (hpair₀ : ∀ F (test : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω)),
      let l := fun z ↦ ((minus z)⁻¹ • S₀ F z) * conj (weightedLevelTestFourier (adj[a₀] test) z)
      let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z) *
        conj (weightedLevelTestFourier (test : ST → ℝ) z)
      Integrable l (sourceTailMeasure a₀) ∧ Integrable r (sourceTailMeasure a₀) ∧
        (∫ z, (l z).re ∂sourceTailMeasure a₀) = ∫ z, (r z).re ∂sourceTailMeasure a₀) :
    let S := (sourceTailRestriction ha).comp (S₀.comp (sourceTailZeroExtension ha).toContinuousLinearMap)
    ‖S‖ ≤ 1 ∧ (∀ F, S (J[a] F) = J[a] (S F)) ∧
      ∀ F (test : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
        let l := fun z ↦ ((minus z)⁻¹ • S F z) * conj (weightedLevelTestFourier (adj[a] test) z)
        let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z) *
          conj (weightedLevelTestFourier (test : ST → ℝ) z)
        Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
          (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a := by
  intro S
  have hS (F : E[a]) : S F = sourceTailRestriction ha (S₀ (sourceTailZeroExtension ha F)) := rfl
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun F ↦ ?_), ?_, ?_⟩
  · rw [hS]
    calc
      ‖sourceTailRestriction ha (S₀ (sourceTailZeroExtension ha F))‖
        ≤ ‖S₀ (sourceTailZeroExtension ha F)‖ := by
          exact ((sourceTailRestriction ha).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_sourceTailRestriction_le ha))
      _ ≤ 1 * ‖F‖ := by
        rw [← (sourceTailZeroExtension ha).norm_map F]
        exact (S₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right hS₀ (norm_nonneg _))
  · intro F
    have hE := congrArg (fun x : E[a₀] ↦ sourceTailRestriction ha (S₀ x))
      (sourceTailZeroExtension_jointConjReflection ha F)
    have hComm := congrArg (sourceTailRestriction ha) (hJ₀ (sourceTailZeroExtension ha F))
    have hR := sourceTailRestriction_jointConjReflection ha (S₀ (sourceTailZeroExtension ha F))
    exact (hS (J[a] F)).trans (hE.trans (hComm.trans hR))
  · intro F test l r
    let test₀ : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω) :=
      ⟨test, test.property.1, test.property.2.1,
        test.property.2.2.trans (Set.prod_mono (Ioi_subset_Ioi ha) subset_rfl)⟩
    have hadj : adj[a₀] test₀ = adj[a] test := by
      rw [weightedLevelWaveAdjoint_eq_physicalLevelOperator hB hd b,
        weightedLevelWaveAdjoint_eq_physicalLevelOperator hB hd b]
    let F₀ := sourceTailZeroExtension ha F
    let l₀ := fun z ↦ ((minus z)⁻¹ • S₀ F₀ z) * conj (weightedLevelTestFourier (adj[a₀] test₀) z)
    let r₀ := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F₀ z) *
      conj (weightedLevelTestFourier (test₀ : ST → ℝ) z)
    obtain ⟨hl₀, hr₀, hpair⟩ := hpair₀ F₀ test₀
    change Integrable l₀ (sourceTailMeasure a₀) at hl₀
    change Integrable r₀ (sourceTailMeasure a₀) at hr₀
    change (∫ z, (l₀ z).re ∂sourceTailMeasure a₀) =
      ∫ z, (r₀ z).re ∂sourceTailMeasure a₀ at hpair
    have hlae : l =ᵐ[sourceTailMeasure a] l₀ := by
      filter_upwards [sourceTailRestriction_ae ha (S₀ F₀)] with z hz
      change S F z = S₀ F₀ z at hz
      simp only [l, l₀, hz, hadj]
    have hrae : r =ᵐ[sourceTailMeasure a] r₀ := by
      filter_upwards [(sourceTailZeroExtension_ae ha F).filter_mono
        (ae_mono (sourceTailMeasure_later_le ha)), ae_sourceTailStrip a] with z hz hzs
      have hF₀ : F₀ z = F z := hz.trans (indicator_of_mem hzs _)
      simp only [r, r₀, hF₀]
      rfl
    have hintegral (f : ST → ℂ) (hf : ∀ z, z.1 ≤ a → f z = 0) :
        (∫ z, (f z).re ∂sourceTailMeasure a) = ∫ z, (f z).re ∂sourceTailMeasure a₀ := by
      rw [← sourceTailMeasure_restrict_strip ha]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [hf z (le_of_not_gt fun ht ↦ hz ⟨ht, mem_univ _⟩), Complex.zero_re]
    have hlInt := hintegral l₀ fun z hz ↦ by
      simp only [l₀, hadj, weightedLevelWaveAdjoint_fourier_eq_zero_of_le hB hd b hV test hz,
        map_zero, mul_zero]
    have hrInt := hintegral r₀ fun z hz ↦ by
      change (_ • F₀ z) * conj (weightedLevelTestFourier (test : ST → ℝ) z) = 0
      simp only [weightedLevelTestFourier_eq_zero_of_tail_support test.property.2.2 hz,
        map_zero, mul_zero]
    refine ⟨(integrable_congr hlae).2 (hl₀.mono_measure (sourceTailMeasure_later_le ha)),
      (integrable_congr hrae).2 (hr₀.mono_measure (sourceTailMeasure_later_le ha)), ?_⟩
    calc
      (∫ z, (l z).re ∂sourceTailMeasure a) =
          ∫ z, (l₀ z).re ∂sourceTailMeasure a := integral_congr_ae (hlae.mono fun _ hz ↦ congrArg Complex.re hz)
      _ = ∫ z, (l₀ z).re ∂sourceTailMeasure a₀ := hlInt
      _ = ∫ z, (r₀ z).re ∂sourceTailMeasure a₀ := hpair
      _ = ∫ z, (r₀ z).re ∂sourceTailMeasure a := hrInt.symm
      _ = ∫ z, (r z).re ∂sourceTailMeasure a :=
        integral_congr_ae (hrae.symm.mono fun _ hz ↦ congrArg Complex.re hz)

/-- One certified starting tail supplies the eventual tested-inverse premise of the selected
endpoint. The delay logarithm, Fourier weights, and physical coefficients are fixed across tails. -/
theorem graphJoin_eventually_tested_inverse_of_one_tail
    (hV : ContDiff ℝ ∞ V) {h δ a₀ : ℝ} (plus minus : ST → ℝ)
    (S₀ : E[a₀] →L[ℝ] E[a₀]) (hS₀ : ‖S₀‖ ≤ 1)
    (hJ₀ : ∀ F, S₀ (J[a₀] F) = J[a₀] (S₀ F))
    (hpair₀ : ∀ F (test : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω)),
      let l := fun z ↦ ((minus z)⁻¹ • S₀ F z) * conj (weightedLevelTestFourier (adj[a₀] test) z)
      let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z) *
        conj (weightedLevelTestFourier (test : ST → ℝ) z)
      Integrable l (sourceTailMeasure a₀) ∧ Integrable r (sourceTailMeasure a₀) ∧
        (∫ z, (l z).re ∂sourceTailMeasure a₀) = ∫ z, (r z).re ∂sourceTailMeasure a₀) :
    ∀ᶠ a in atTop,
      ∃ S : E[a] →L[ℝ] E[a], ‖S‖ ≤ 1 ∧ (∀ F, S (J[a] F) = J[a] (S F)) ∧
        ∀ F (test : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
          let l := fun z ↦ ((minus z)⁻¹ • S F z) * conj (weightedLevelTestFourier (adj[a] test) z)
          let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z) *
            conj (weightedLevelTestFourier (test : ST → ℝ) z)
          Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
            (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a :=
  (eventually_ge_atTop a₀).mono fun _ ha ↦
    ⟨_, graphJoin_testedInverse_later_tail hB hd b hV ha plus minus S₀ hS₀ hJ₀ hpair₀⟩

end WeightedAdjoint

end NLW
