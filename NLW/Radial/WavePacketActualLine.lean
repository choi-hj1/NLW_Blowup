module

public import NLW.Radial.WavePacketActualAtlas

import NLW.Radial.JoinedActualWaveBudget
import all NLW.Radial.JoinedWaveTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The wave test on the line, the phase torus and the sphere

Lemma 5.5, in the real space `L²` of the product of the radial line, the phase torus and the sphere.
The operator acts at each phase as the sum of the tests of the charts. For a smooth field `F` the
pairing of the load `∂_Ω ∂ₓ F + ¼ Δ_* F` with the test of `∂ₓ F` is minus `σ` times the form of the
waves, up to a small multiple of the norm of `∂ₓ F`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Shell[" J "]" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))
local notation "Line[" J "]" => Lp ℝ 2 (smallLineMeasure J)

/-- The operator on real fields which acts at each phase by the given family. -/
noncomputable def wavePacketLineLift {R : ℝ} (A : C(OuterTorus, Shell[R] →L[ℂ] Shell[R])) :
    Line[R] →L[ℝ] Line[R] := by
  let instWavePacketActualLineReal : InnerProductSpace ℝ (Lp Shell[R] 2 outerTorusMeasure) :=
    InnerProductSpace.rclikeToReal ℂ _
  let P := (wavePacketPhaseSlice R).toContinuousLinearMap
  exact P.adjoint ∘L (joinedActualWavePhaseLift A).restrictScalars ℝ ∘L P

/-- The pairings of the lifted operator are the real parts of the pairings of the slices. -/
theorem inner_wavePacketLineLift {R : ℝ} (A : C(OuterTorus, Shell[R] →L[ℂ] Shell[R]))
    (u v : Line[R]) :
    ⟪wavePacketLineLift A u, v⟫_ℝ = (⟪joinedActualWavePhaseLift A (wavePacketPhaseSlice R u),
      wavePacketPhaseSlice R v⟫_ℂ).re := by
  let instWavePacketActualLineReal : InnerProductSpace ℝ (Lp Shell[R] 2 outerTorusMeasure) :=
    InnerProductSpace.rclikeToReal ℂ _
  exact ContinuousLinearMap.adjoint_inner_left (wavePacketPhaseSlice R).toContinuousLinearMap v _

/-- The slicing preserves the real inner product. -/
theorem re_inner_wavePacketPhaseSlice {R : ℝ} (u v : Line[R]) :
    (⟪wavePacketPhaseSlice R u, wavePacketPhaseSlice R v⟫_ℂ).re = ⟪u, v⟫_ℝ := by
  let instWavePacketActualLineReal : InnerProductSpace ℝ (Lp Shell[R] 2 outerTorusMeasure) :=
    InnerProductSpace.rclikeToReal ℂ _
  exact LinearIsometry.inner_map_map (𝕜 := ℝ) (wavePacketPhaseSlice R) u v

theorem norm_wavePacketLineLift_le {R : ℝ} (A : C(OuterTorus, Shell[R] →L[ℂ] Shell[R])) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ θ, ‖A θ‖ ≤ C) : ‖wavePacketLineLift A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
  have h₁ : ‖wavePacketLineLift A u‖ ^ 2 ≤ C * ‖u‖ * ‖wavePacketLineLift A u‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_wavePacketLineLift]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [(wavePacketPhaseSlice R).norm_map]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine ((joinedActualWavePhaseLift A).le_of_opNorm_le
      (norm_joinedActualWavePhaseLift_le A hC hA) _).trans_eq ?_
    rw [(wavePacketPhaseSlice R).norm_map]
  rcases (norm_nonneg (wavePacketLineLift A u)).eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact le_of_mul_le_mul_right (by rwa [pow_two] at h₁) h

/-- A family of symmetric operators lifts to a symmetric operator. -/
theorem wavePacketLineLift_symm {R : ℝ} (A : C(OuterTorus, Shell[R] →L[ℂ] Shell[R]))
    (hA : ∀ θ u v, ⟪A θ u, v⟫_ℂ = ⟪u, A θ v⟫_ℂ) (u v : Line[R]) :
    ⟪wavePacketLineLift A u, v⟫_ℝ = ⟪u, wavePacketLineLift A v⟫_ℝ := by
  rw [inner_wavePacketLineLift, ← real_inner_comm, inner_wavePacketLineLift, ← inner_conj_symm,
    Complex.conj_re, L2.inner_def, L2.inner_def]
  refine congrArg Complex.re (integral_congr_ae ?_)
  filter_upwards [joinedActualWavePhaseLift_ae A (wavePacketPhaseSlice R u),
    joinedActualWavePhaseLift_ae A (wavePacketPhaseSlice R v)] with θ h₁ h₂
  rw [h₁, h₂, hA]

variable {ι : Type*} [Fintype ι] {N : ℕ} {Λ σ D cW G η d R CA κ : ℝ} {O : Set ℝ}
  (X : WavePacketAtlas ι N Λ D cW G η d R O) {A D' : ι → C(OuterTorus, Op)}

/-- The estimate at one phase: the sum of the estimates of the charts. -/
theorem WavePacketAtlas.abs_phase_le (hR : 0 < R) (hκ : 0 ≤ κ)
    (hf : ι → C(OuterTorus, ℝ)) (θ : OuterTorus) (w l : Shell[R])
    (h : ∀ i, |(⟪wavePacketChart hR (X.center i) (6 * d) l,
          A i θ (wavePacketChart hR (X.center i) (6 * d) w)⟫_ℂ).re +
        σ * (∫ z in wavePacketRegion (X.center i) R (6 * d) ×ˢ (univ : Set ℝ),
          (wavePacketWave N Λ (X.amplitude i) θ (wavePacketCoordinates (X.center i) R z)).re *
            ‖w z‖ ^ 2 ∂(physicalSphereArea R).prod (volume : Measure ℝ)) - hf i θ / 2| ≤
      κ / 2 * ‖wavePacketChart hR (X.center i) (6 * d) w‖ ^ 2) :
    |(⟪l, wavePacketShellTest hR d X.center A θ w⟫_ℂ).re +
        σ * (∫ z, X.wave (wavePacketLinePoint θ z) * ‖w z‖ ^ 2
          ∂(physicalSphereArea R).prod (volume : Measure ℝ)) - (∑ i, hf i θ) / 2| ≤
      κ / 2 * ‖w‖ ^ 2 := by
  have hsum : (⟪l, wavePacketShellTest hR d X.center A θ w⟫_ℂ).re =
      ∑ i, (⟪wavePacketChart hR (X.center i) (6 * d) l,
        A i θ (wavePacketChart hR (X.center i) (6 * d) w)⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re, inner_wavePacketShellTest, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← inner_conj_symm, Complex.conj_re]
  rw [hsum, X.integral_wave, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (X.sum_norm_sq_le hR w) (by positivity)

/-- Lemma 5.5, in `L²`. Assume given the tests of the charts. Their sum is an operator on real
fields. For a field `F` with `U = ∂ₓ F` and `V = ∂_Ω ∂ₓ F`, and square integrable `w`, `l` which
agree with `U` and with the load `V + ¼ Δ_* F` at the radial coordinates in `O`, the pairing of `l`
with the test of `w` is `-σ ∫ W w²` up to `κ / 2 * ‖w‖²`. -/
theorem WavePacketAtlas.abs_inner_lineLift_le (hO : IsOpen O) (hd : 1 ≤ d) (hdR : 12 * d ≤ R)
    (hR : 0 < R) (hκ : 0 ≤ κ) (hcW : 0 ≤ cW)
    (hA : ∀ i, IsWavePacketTest N Λ σ (X.amplitude i) R d (X.cutoff i) CA κ (A i) (D' i))
    {F U V : OuterTorus → ℝ × Space → ℝ}
    (hF : IsWavePacketField ((2 * Real.pi)⁻¹ • angularTime N) F U V) (w l : Line[R])
    (hw : ∀ᵐ q ∂smallLineMeasure R, q.1 ∈ O → w q = U q.2.1 (q.1, q.2.2))
    (hl : ∀ᵐ q ∂smallLineMeasure R, q.1 ∈ O →
      l q = wavePacketLoad R (F q.2.1) (V q.2.1) (q.2.2, q.1)) :
    |⟪l, wavePacketLineLift (wavePacketShellTest hR d X.center A) w⟫_ℝ +
        σ * ∫ q, X.wave q * w q ^ 2 ∂smallLineMeasure R| ≤ κ / 2 * ‖w‖ ^ 2 := by
  choose u v hu hflux using fun i => (hA i).exists_flux hκ (X.isAmplitude i) (X.isCutoff i)
    (X.one i) hd hdR hR hO (X.radial i) (X.center i) hF
  let T := wavePacketShellTest hR d X.center A
  let P := wavePacketPhaseSlice R
  have hWw : MemLp (fun q => X.wave q * w q) 2 (smallLineMeasure R) :=
    (Lp.memLp w).of_le_mul (X.measurable_wave.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w))
      (Eventually.of_forall fun q => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (X.abs_wave_le hcW q) (norm_nonneg _))
  let m : Line[R] := hWw.toLp _
  have hform : ∫ q, X.wave q * w q ^ 2 ∂smallLineMeasure R = (⟪P m, P w⟫_ℂ).re := by
    rw [show (⟪P m, P w⟫_ℂ).re = _ from re_inner_wavePacketPhaseSlice m w, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hWw.coeFn_toLp] with q hq
    rw [show m q = _ from hq]
    change _ = w q * (X.wave q * w q)
    ring
  have hT : ⟪l, wavePacketLineLift T w⟫_ℝ = (⟪P l, joinedActualWavePhaseLift T (P w)⟫_ℂ).re := by
    rw [← real_inner_comm, inner_wavePacketLineLift, ← inner_conj_symm, Complex.conj_re]
  rw [hform, hT, ← (wavePacketPhaseSlice R).norm_map w]
  refine abs_re_inner_add_le_of_ae_outerPhase_sub_flux (P l) (joinedActualWavePhaseLift T (P w))
    (P m) (P w) ((2 * Real.pi)⁻¹ • angularTime N) (joinedWaveChartFlux Finset.univ A u)
    (∑ i, joinedWaveTransferFluxJet A D' u v i) (fun θ => ?_) ?_
  · rw [sum_apply]
    exact hasDerivAt_joinedWaveTransfer_chartFlux Finset.univ _ A D' u v
      (fun i _ θ => (hA i).flow θ) (fun i _ θ => hu i θ) (fun i _ θ => (hA i).symm θ) θ
  · filter_upwards [joinedActualWavePhaseLift_ae T (P w), wavePacketPhaseSlice_ae w EventuallyEq.rfl,
      wavePacketPhaseSlice_ae l EventuallyEq.rfl, wavePacketPhaseSlice_ae m hWw.coeFn_toLp,
      ae_ae_wavePacketLine hw, ae_ae_wavePacketLine hl] with θ h₁ h₂ h₃ h₄ h₅ h₆
    have hWθ : (⟪P m θ, P w θ⟫_ℂ).re = ∫ z, X.wave (wavePacketLinePoint θ z) * ‖P w θ z‖ ^ 2
        ∂(physicalSphereArea R).prod (volume : Measure ℝ) := by
      rw [L2.inner_def]
      refine (integral_re (L2.integrable_inner (𝕜 := ℂ) (P m θ) (P w θ))).symm.trans
        (integral_congr_ae ?_)
      filter_upwards [h₂, h₄] with z hz₂ hz₄
      rw [show P m θ z = _ from hz₄, show P w θ z = _ from hz₂, RCLike.inner_apply]
      change ((w (wavePacketLinePoint θ z) : ℂ) * (starRingEnd ℂ) ((X.wave _ * w _ : ℝ) : ℂ)).re = _
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [h₁, hWθ, sum_apply]
    refine X.abs_phase_le hR hκ (joinedWaveTransferFluxJet A D' u v) θ _ _ fun i => ?_
    refine hflux i θ (P w θ) (P l θ) ?_ ?_
    · filter_upwards [h₂, h₅] with z hz₂ hz₅ hz
      rw [show P w θ z = _ from hz₂, hz₅ hz]
      rfl
    · filter_upwards [h₃, h₆] with z hz₃ hz₆ hz
      rw [show P l θ z = _ from hz₃, hz₆ hz]
      rfl

end NLW
