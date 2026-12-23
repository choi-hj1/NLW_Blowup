module

public import NLW.Radial.WavePacketActualFlux
public import NLW.Radial.WavePacketActualSlice

import all NLW.Angular.ChartOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The wave test summed over the charts of the sphere

Lemma 5.5, (5.31). The charts lie over pairwise disjoint regions of the sphere. The region of a
chart is the part of the unit sphere whose points, multiplied by `R`, lie in the hemisphere of the
chart and have projected coordinates of norm less than `6d` (`wavePacketRegion`). Each chart carries
the amplitudes of its incident waves and a cutoff which is one on them. At every phase the test of
the sphere is the sum of the tests of the charts.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Shell[" J "]" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))

/-- Charts of the sphere of radius `R` over pairwise disjoint regions of radius `6d`
(measured in the projected coordinates on the sphere of radius `R`), with the amplitudes of the
incident waves of each chart and a cutoff which is one on them. The cutoffs are supported at
radial coordinates in `O`. -/
structure WavePacketAtlas (ι : Type*) (N : ℕ) (Λ D cW G η d R : ℝ) (O : Set ℝ) where
  /-- The center of a chart. -/
  center : ι → UnitSphere
  /-- The cutoff of a chart. -/
  cutoff : ι → Space → ℝ
  /-- The amplitudes of the waves of a chart at phase zero. -/
  amplitude : ι → AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ
  disjoint : Pairwise fun i j =>
    Disjoint (wavePacketRegion (center i) R (6 * d)) (wavePacketRegion (center j) R (6 * d))
  isCutoff : ∀ i, IsWavePacketCutoff G η d (cutoff i)
  isAmplitude : ∀ i, IsWavePacketAmplitude N Λ D cW η (amplitude i)
  one : ∀ i j l y, amplitude i j l y ≠ 0 → cutoff i y = 1
  radial : ∀ i, ∀ y ∈ tsupport (cutoff i), y 0 ∈ O

variable {ι : Type*} [Fintype ι] {N : ℕ} {Λ σ D cW G η d R CA κ : ℝ} {O : Set ℝ}

/-- The sum of the waves of the charts, as a function on the line, the torus and the sphere. It is
the real part of the sum of the waves `W_i` in (5.5). The atlas alone carries no coefficient `P₁`
and no comparison estimate: the bound of `∂ₓ P₁ - ε Re W`, with this sum `W`, is the separate
hypothesis `JoinedParams.IsWave.waves`. -/
@[expose] noncomputable def WavePacketAtlas.wave (X : WavePacketAtlas ι N Λ D cW G η d R O)
    (q : SmallLine) : ℝ :=
  ∑ i, (wavePacketRegion (X.center i) R (6 * d)).indicator (fun w =>
    (wavePacketWave N Λ (X.amplitude i) q.2.1
      (wavePacketCoordinates (X.center i) R (w, q.1))).re) q.2.2

/-- The test of the sphere at each phase, from the tests of the charts. -/
@[expose] noncomputable def wavePacketShellTest (hR : 0 < R) (d : ℝ) (y : ι → UnitSphere)
    (A : ι → C(OuterTorus, Op)) : C(OuterTorus, Shell[R] →L[ℂ] Shell[R]) :=
  ⟨fun θ => chartOperatorSum Finset.univ (fun i => wavePacketChart hR (y i) (6 * d))
    fun i => A i θ, by
    unfold chartOperatorSum
    exact continuous_finsetSum _ fun i _ => continuous_const.clm_comp
      ((A i).continuous.clm_comp continuous_const)⟩

theorem inner_wavePacketShellTest (hR : 0 < R) (y : ι → UnitSphere) (A : ι → C(OuterTorus, Op))
    (θ : OuterTorus) (u v : Shell[R]) :
    ⟪wavePacketShellTest hR d y A θ u, v⟫_ℂ =
      ∑ i, ⟪A i θ (wavePacketChart hR (y i) (6 * d) u), wavePacketChart hR (y i) (6 * d) v⟫_ℂ :=
  inner_chartOperatorSum _ _ _ u v

theorem continuous_wavePacketCoordinates (p : UnitSphere) (R : ℝ) :
    Continuous (wavePacketCoordinates p R) := by
  have h₁ : Continuous fun z : UnitSphere × ℝ => frameProjection p (R • (z.1 : Space)) :=
    (contDiff_frameProjection (n := 0) p).continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).const_smul R)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [continuous_snd, h₁.fst, h₁.snd]

namespace WavePacketAtlas

variable (X : WavePacketAtlas ι N Λ D cW G η d R O)

theorem sum_norm_sq_le (hR : 0 < R) (u : Shell[R]) :
    ∑ i, ‖wavePacketChart hR (X.center i) (6 * d) u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  sum_norm_sq_wavePacketChart_le Finset.univ hR X.center (fun _ _ _ _ h => X.disjoint h) u

theorem measurable_wave : Measurable X.wave := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have hc : Continuous fun q : SmallLine => (wavePacketWave N Λ (X.amplitude i) q.2.1
      (wavePacketCoordinates (X.center i) R (q.2.2, q.1))).re :=
    Complex.continuous_re.comp ((X.isAmplitude i).continuous_wave.comp
      ((continuous_fst.comp continuous_snd).prodMk ((continuous_wavePacketCoordinates _ _).comp
        ((continuous_snd.comp continuous_snd).prodMk continuous_fst))))
  exact hc.measurable.indicator ((isOpen_wavePacketRegion _ _ _).measurableSet.preimage
    (measurable_snd.comp measurable_snd))

theorem abs_wave_le (hcW : 0 ≤ cW) (q : SmallLine) :
    |X.wave q| ≤ ∑ _i : ι, ∑ _j : AngularIndex N, cW / N := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h₀ : 0 ≤ ∑ _j : AngularIndex N, cW / N := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hq : q.2.2 ∈ wavePacketRegion (X.center i) R (6 * d)
  · rw [indicator_of_mem hq]
    exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => (X.isAmplitude i).wave j _ _))
  · rwa [indicator_of_notMem hq, abs_zero]

/-- The form of the total wave at a phase is the sum of the forms over the regions. -/
theorem integral_wave (θ : OuterTorus) (u : Shell[R]) :
    ∫ z, X.wave (wavePacketLinePoint θ z) * ‖u z‖ ^ 2
        ∂(physicalSphereArea R).prod (volume : Measure ℝ) =
      ∑ i, ∫ z in wavePacketRegion (X.center i) R (6 * d) ×ˢ (univ : Set ℝ),
        (wavePacketWave N Λ (X.amplitude i) θ (wavePacketCoordinates (X.center i) R z)).re *
          ‖u z‖ ^ 2 ∂(physicalSphereArea R).prod (volume : Measure ℝ) := by
  have hu : Integrable (fun z => ‖u z‖ ^ 2) ((physicalSphereArea R).prod (volume : Measure ℝ)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  let W (i : ι) (z : UnitSphere × ℝ) : ℝ :=
    (wavePacketWave N Λ (X.amplitude i) θ (wavePacketCoordinates (X.center i) R z)).re
  have hW (i : ι) : Continuous (W i) := Complex.continuous_re.comp
    ((X.isAmplitude i).continuous_wave.comp
      (continuous_const.prodMk (continuous_wavePacketCoordinates _ _)))
  have hWb (i : ι) (z : UnitSphere × ℝ) : ‖W i z‖ ≤ ∑ _j : AngularIndex N, cW / N :=
    (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => (X.isAmplitude i).wave j _ _))
  have hA (i : ι) : MeasurableSet
      (wavePacketRegion (X.center i) R (6 * d) ×ˢ (univ : Set ℝ)) :=
    (isOpen_wavePacketRegion _ _ _).measurableSet.prod MeasurableSet.univ
  have hi (i : ι) : Integrable (fun z => W i z * ‖u z‖ ^ 2)
      ((physicalSphereArea R).prod (volume : Measure ℝ)) :=
    hu.bdd_mul (hW i).aestronglyMeasurable (Eventually.of_forall (hWb i))
  simp_rw [← integral_indicator (hA _)]
  rw [← integral_finsetSum _ fun i _ => (hi i).indicator (hA i)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (∑ i, _) * ‖u z‖ ^ 2 = ∑ i, _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : z.1 ∈ wavePacketRegion (X.center i) R (6 * d)
  · rw [indicator_of_mem (show z ∈ _ ×ˢ (univ : Set ℝ) from ⟨hz, mem_univ _⟩)]
    exact congrArg (· * ‖u z‖ ^ 2) (indicator_of_mem (s := wavePacketRegion (X.center i) R (6 * d))
      hz _)
  · rw [indicator_of_notMem (show z ∉ _ ×ˢ (univ : Set ℝ) from fun h => hz h.1)]
    exact (congrArg (· * ‖u z‖ ^ 2) (indicator_of_notMem
      (s := wavePacketRegion (X.center i) R (6 * d)) hz _)).trans (zero_mul _)

end WavePacketAtlas

end NLW
