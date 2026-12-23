module

public import NLW.Radial.WavePacketActualLine
public import NLW.Radial.WavePacketActualShellLip

import NLW.Radial.JoinedActualWaveBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Commutators of a phase family with the flows on the line space

Lemma 5.5, the bound of the commutators `[Y, S₀]` (`S₀` is `𝒬` in the lemma). A continuous family of
operators on shell fields acts at each phase on the fields on the line, the torus and the sphere. If
the family is Lipschitz in the phase and its commutators with the translations and rotations are
bounded by the time on real fields, then the same holds for the operator, along every flow which
combines a phase shift with a translation and a rotation.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "μ[" J "]" => Measure.prod (physicalSphereArea J) (volume : Measure ℝ)
local notation "Shell[" J "]" => Lp ℂ 2 μ[J]
local notation "Line[" J "]" => Lp ℝ 2 (smallLineMeasure J)

/-- The Cauchy inequality for a scalar function bounded by two fields. -/
theorem norm_integral_le_of_norm_mul_le {Z E : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [NormedAddCommGroup E] (u w : Lp E 2 ν) {f : Z → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ᵐ θ ∂ν, ‖f θ‖ ≤ K * (‖w θ‖ * ‖u θ‖)) : ‖∫ θ, f θ ∂ν‖ ≤ K * (‖w‖ * ‖u‖) := by
  let U : Lp ℝ 2 ν := (Lp.memLp u).norm.toLp _
  let W : Lp ℝ 2 ν := (Lp.memLp w).norm.toLp _
  have hU : ‖U‖ = ‖u‖ := by rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u), ← Lp.norm_def]
  have hW : ‖W‖ = ‖w‖ := by rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable w), ← Lp.norm_def]
  have hae : (fun θ => ⟪U θ, W θ⟫_ℝ) =ᵐ[ν] fun θ => ‖w θ‖ * ‖u θ‖ := by
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (Lp.memLp w).norm.coeFn_toLp] with θ h₁ h₂
    change W θ * U θ = _
    rw [show U θ = _ from h₁, show W θ = _ from h₂]
  have hi : Integrable (fun θ => ‖w θ‖ * ‖u θ‖) ν :=
    (L2.integrable_inner (𝕜 := ℝ) U W).congr hae
  refine (norm_integral_le_of_norm_le (hi.const_mul K) hf).trans ?_
  rw [integral_const_mul, ← integral_congr_ae hae, ← L2.inner_def, mul_comm ‖w‖, ← hU, ← hW]
  exact mul_le_mul_of_nonneg_left (real_inner_le_norm U W) hK

variable {R a : ℝ} {v : Space} {Ω : ℝ × ℝ}

/-- The pairing of a field with the lifted operator is an integral over the phases. -/
theorem inner_lineLift_eq_integral (T : C(OuterTorus, Shell[R] →L[ℂ] Shell[R])) (w u : Line[R]) :
    ⟪w, wavePacketLineLift T u⟫_ℝ =
      (∫ θ, ⟪wavePacketPhaseSlice R w θ, T θ (wavePacketPhaseSlice R u θ)⟫_ℂ
        ∂outerTorusMeasure).re := by
  rw [← real_inner_comm, inner_wavePacketLineLift, ← inner_conj_symm, Complex.conj_re, L2.inner_def]
  refine congrArg Complex.re (integral_congr_ae ?_)
  filter_upwards [joinedActualWavePhaseLift_ae T (wavePacketPhaseSlice R u)] with θ h
  rw [h]

/-- The slices of a real field are real. -/
theorem wavePacketPhaseSlice_real (u : Line[R]) : ∀ᵐ θ ∂outerTorusMeasure,
    ∀ᵐ z ∂μ[R], wavePacketPhaseSlice R u θ z = ((wavePacketPhaseSlice R u θ z).re : ℂ) := by
  filter_upwards [wavePacketPhaseSlice_ae u EventuallyEq.rfl] with θ h
  filter_upwards [h] with z hz
  rw [hz, Complex.ofReal_re]

/-- The slices of a field moved by a flow. -/
theorem wavePacketPhaseSlice_act (φ : SmallPointFlow SmallLine (smallLineMeasure R))
    (hφ : ∀ t q, φ.map t q =
      (q.1 + a * t, q.2.1 + outerPhaseShift Ω t, (smallExpFlow R v).map t q.2.2))
    (t : ℝ) (u : Line[R]) : ∀ᵐ θ ∂outerTorusMeasure,
      wavePacketPhaseSlice R (φ.lpFlow.act t u) θ =
        wavePacketShellMove R a v t (wavePacketPhaseSlice R u (θ + outerPhaseShift Ω t)) := by
  filter_upwards [wavePacketPhaseSlice_ae (φ.lpFlow.act t u) (φ.lpFlow_ae t u),
    ((smallPhaseFlow Ω).measurePreserving t).quasiMeasurePreserving.ae
      (wavePacketPhaseSlice_ae u EventuallyEq.rfl)] with θ h₁ h₂
  refine Lp.ext ?_
  filter_upwards [h₁, wavePacketShellMove_ae (a := a) (v := v) t
      (wavePacketPhaseSlice R u (θ + outerPhaseShift Ω t)),
    ((wavePacketShellFlow R a v).measurePreserving t).quasiMeasurePreserving.ae_eq_comp h₂]
    with z h₃ h₄ h₅
  rw [h₃, h₄, hφ]
  exact h₅.symm

/-- The commutator of the operator with a flow combining a phase shift, a translation and a
rotation, from the bounds at each phase. -/
theorem smallLip_wavePacketLineLift {T : C(OuterTorus, Shell[R] →L[ℂ] Shell[R])} {P P' : ℝ}
    (hP : 0 ≤ P) (hP' : 0 ≤ P')
    (hshift : ∀ θ (t : ℝ) (w u : Shell[R]), ‖⟪w, T (θ + outerPhaseShift Ω t) u⟫_ℂ -
      ⟪w, T θ u⟫_ℂ‖ ≤ P * |t| * (‖w‖ * ‖u‖))
    (hmove : ∀ θ (t : ℝ) {w u : Shell[R]}, (∀ᵐ z ∂μ[R], w z = ((w z).re : ℂ)) →
      (∀ᵐ z ∂μ[R], u z = ((u z).re : ℂ)) →
      ‖⟪wavePacketShellMove R a v t w, T θ (wavePacketShellMove R a v t u)⟫_ℂ -
        ⟪w, T θ u⟫_ℂ‖ ≤ P' * |t| * (‖w‖ * ‖u‖))
    (φ : SmallPointFlow SmallLine (smallLineMeasure R))
    (hφ : ∀ t q, φ.map t q =
      (q.1 + a * t, q.2.1 + outerPhaseShift Ω t, (smallExpFlow R v).map t q.2.2)) :
    SmallLip φ.lpFlow (wavePacketLineLift T) (P + P') := by
  intro t u
  let F := φ.lpFlow
  let L := wavePacketLineLift T
  let Q := wavePacketPhaseSlice R
  let s : OuterTorus → OuterTorus := fun θ => θ + outerPhaseShift Ω t
  have hs : MeasurePreserving s outerTorusMeasure outerTorusMeasure :=
    (smallPhaseFlow Ω).measurePreserving t
  have key (w : Line[R]) : |⟪w, L u⟫_ℝ - ⟪F.act t w, L (F.act t u)⟫_ℝ| ≤
      (P + P') * |t| * (‖w‖ * ‖u‖) := by
    let g (θ : OuterTorus) : ℂ := ⟪Q w θ, T θ (Q u θ)⟫_ℂ
    let g' (θ : OuterTorus) : ℂ := ⟪Q (F.act t w) θ, T θ (Q (F.act t u) θ)⟫_ℂ
    have hi (w u : Line[R]) : Integrable (fun θ => ⟪Q w θ, T θ (Q u θ)⟫_ℂ) outerTorusMeasure := by
      refine (L2.integrable_inner (𝕜 := ℂ) (Q w) (joinedActualWavePhaseLift T (Q u))).congr ?_
      filter_upwards [joinedActualWavePhaseLift_ae T (Q u)] with θ h
      rw [h]
    have hgs : ∫ θ, g (s θ) ∂outerTorusMeasure = ∫ θ, g θ ∂outerTorusMeasure := by
      have h := integral_map (μ := outerTorusMeasure) hs.measurable.aemeasurable (f := g)
        (by rw [hs.map_eq]; exact (hi w u).aestronglyMeasurable)
      rw [← h, hs.map_eq]
    have hgi : Integrable (fun θ => g (s θ)) outerTorusMeasure :=
      hs.integrable_comp_of_integrable (hi w u)
    rw [inner_lineLift_eq_integral, inner_lineLift_eq_integral, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    change ‖(∫ θ, g θ ∂outerTorusMeasure) - ∫ θ, g' θ ∂outerTorusMeasure‖ ≤ _
    rw [← hgs, ← integral_sub hgi (hi _ _)]
    have hn (u : Line[R]) : ‖Q (F.act t u)‖ = ‖u‖ := by
      rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
    rw [← hn w, ← hn u]
    refine norm_integral_le_of_norm_mul_le _ _ (by positivity) ?_
    filter_upwards [wavePacketPhaseSlice_act φ hφ t w, wavePacketPhaseSlice_act φ hφ t u,
      hs.quasiMeasurePreserving.ae (wavePacketPhaseSlice_real w),
      hs.quasiMeasurePreserving.ae (wavePacketPhaseSlice_real u)] with θ h₁ h₂ h₃ h₄
    change ‖⟪Q w (s θ), T (s θ) (Q u (s θ))⟫_ℂ - ⟪Q (F.act t w) θ, T θ (Q (F.act t u) θ)⟫_ℂ‖ ≤ _
    rw [show Q (F.act t w) θ = wavePacketShellMove R a v t (Q w (s θ)) from h₁,
      show Q (F.act t u) θ = wavePacketShellMove R a v t (Q u (s θ)) from h₂]
    have h₅ := hshift θ t (Q w (s θ)) (Q u (s θ))
    have h₆ := hmove θ t h₃ h₄
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
    rw [norm_sub_rev] at h₆
    calc
      _ = ‖(⟪Q w (s θ), T (s θ) (Q u (s θ))⟫_ℂ - ⟪Q w (s θ), T θ (Q u (s θ))⟫_ℂ) +
          (⟪Q w (s θ), T θ (Q u (s θ))⟫_ℂ - ⟪wavePacketShellMove R a v t (Q w (s θ)),
            T θ (wavePacketShellMove R a v t (Q u (s θ)))⟫_ℂ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₅ h₆)
      _ = _ := by ring
  let x := F.act t (L u) - L (F.act t u)
  have hx := key (F.act (-t) x)
  have hinv : F.act t (F.act (-t) x) = x := by rw [← F.act_add, add_neg_cancel, F.act_zero]
  have hxx : ⟪F.act (-t) x, L u⟫_ℝ - ⟪F.act t (F.act (-t) x), L (F.act t u)⟫_ℝ = ‖x‖ ^ 2 := by
    rw [← (F.act t).inner_map_map (F.act (-t) x) (L u), hinv, ← inner_sub_right,
      real_inner_self_eq_norm_sq]
  rw [hxx, abs_of_nonneg (sq_nonneg _), LinearIsometry.norm_map] at hx
  change ‖x‖ ≤ _
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [← h]
    positivity
  · refine le_of_mul_le_mul_left ?_ h
    calc
      ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (pow_two _).symm
      _ ≤ _ := hx
      _ = _ := by ring

end NLW
