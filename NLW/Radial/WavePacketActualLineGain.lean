module

public import NLW.Radial.WavePacketActualLineLip

import NLW.Radial.JoinedActualWaveBudget
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commutator with a coefficient on the line space

Lemma 5.5, the bound of `[S₀, e] ∂ₓ` (`S₀` is `𝒬` in the lemma). A continuous family of operators on
shell fields acts at each phase on the fields on the line, the torus and the sphere. If at each
phase the commutator with a coefficient `E` is bounded on the differences of a field and its
translates along the line, then the commutator of the operator with `E` is bounded on the radial
derivatives of fields.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "μ[" J "]" => Measure.prod (physicalSphereArea J) (volume : Measure ℝ)
local notation "Shell[" J "]" => Lp ℂ 2 μ[J]
local notation "Line[" J "]" => Lp ℝ 2 (smallLineMeasure J)

variable {R B₀ K : ℝ} {E : SmallLine → ℝ}

/-- The slices of the product of a field with a coefficient. -/
theorem wavePacketPhaseSlice_mul (hE : SmallBounded E B₀) (u : Line[R]) :
    ∀ᵐ θ ∂outerTorusMeasure, wavePacketPhaseSlice R (smallMul (smallLineMeasure R) hE u) θ
      =ᵐ[μ[R]] fun z => (E (wavePacketLinePoint θ z) : ℂ) * wavePacketPhaseSlice R u θ z := by
  filter_upwards [wavePacketPhaseSlice_ae _ (smallMul_ae hE u),
    wavePacketPhaseSlice_ae u EventuallyEq.rfl] with θ h₁ h₂
  filter_upwards [h₁, h₂] with z h₃ h₄
  rw [h₃, h₄, Complex.ofReal_mul]

/-- The commutator on the difference of a field and a translate. -/
private theorem norm_commutator_sub_le {T : C(OuterTorus, Shell[R] →L[ℂ] Shell[R])} (hK : 0 ≤ K)
    (hE : SmallBounded E B₀)
    (hT : ∀ θ (t : ℝ) {w u wE yE : Shell[R]}, (∀ᵐ z ∂μ[R], w z = ((w z).re : ℂ)) →
      (∀ᵐ z ∂μ[R], u z = ((u z).re : ℂ)) →
      (wE =ᵐ[μ[R]] fun z => E (wavePacketLinePoint θ z) * w z) →
      (yE =ᵐ[μ[R]] fun z => E (wavePacketLinePoint θ z) * (wavePacketShellMove R 1 0 t u - u) z) →
      ‖⟪w, T θ yE⟫_ℂ - ⟪wE, T θ (wavePacketShellMove R 1 0 t u - u)⟫_ℂ‖ ≤
        K * |t| * (‖w‖ * ‖u‖))
    (φ : SmallPointFlow SmallLine (smallLineMeasure R)) (hφ : ∀ t q, φ.map t q = (q.1 + t, q.2))
    (t : ℝ) (u : Line[R]) :
    let y := φ.lpFlow.act t u - u
    ‖wavePacketLineLift T (smallMul _ hE y) - smallMul _ hE (wavePacketLineLift T y)‖ ≤
      K * |t| * ‖u‖ := by
  intro y
  let Q := wavePacketPhaseSlice R
  let m := smallMul (smallLineMeasure R) hE
  let L := wavePacketLineLift T
  have hφ' (t : ℝ) (q : SmallLine) : φ.map t q =
      (q.1 + 1 * t, q.2.1 + outerPhaseShift 0 t, (smallExpFlow R 0).map t q.2.2) := by
    have h₁ : q.2.1 + outerPhaseShift 0 t = q.2.1 := by
      simp [outerPhaseShift, Prod.mk_zero_zero]
    have h₂ : (smallExpFlow R 0).map t q.2.2 = q.2.2 := Subtype.ext (by
      change smallExp ((R⁻¹ * t) • 0) (q.2.2 : Space) = _
      rw [smul_zero, smallExp_zero])
    rw [hφ, one_mul, h₁, h₂]
  have hi (w u : Line[R]) : Integrable (fun θ => ⟪Q w θ, T θ (Q u θ)⟫_ℂ) outerTorusMeasure := by
    refine (L2.integrable_inner (𝕜 := ℂ) (Q w) (joinedActualWavePhaseLift T (Q u))).congr ?_
    filter_upwards [joinedActualWavePhaseLift_ae T (Q u)] with θ h
    rw [h]
  have key (w : Line[R]) : |⟪w, L (m y) - m (L y)⟫_ℝ| ≤ K * |t| * (‖w‖ * ‖u‖) := by
    rw [inner_sub_right, ← smallMul_symm hE w (L y), inner_lineLift_eq_integral,
      inner_lineLift_eq_integral, ← Complex.sub_re, ← integral_sub (hi _ _) (hi _ _)]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← (wavePacketPhaseSlice R).norm_map w, ← (wavePacketPhaseSlice R).norm_map u]
    refine norm_integral_le_of_norm_mul_le _ _ (by positivity) ?_
    filter_upwards [wavePacketPhaseSlice_mul hE w, wavePacketPhaseSlice_mul hE y,
      wavePacketPhaseSlice_act φ hφ' t u, wavePacketPhaseSlice_real w, wavePacketPhaseSlice_real u,
      Lp.coeFn_sub (Q (φ.lpFlow.act t u)) (Q u)] with θ h₁ h₂ h₃ h₄ h₅ h₆
    have hy : Q y θ = wavePacketShellMove R 1 0 t (Q u θ) - Q u θ := by
      rw [show Q y = Q (φ.lpFlow.act t u) - Q u from map_sub _ _ _, h₆, Pi.sub_apply, h₃]
      simp [outerPhaseShift, Prod.mk_zero_zero, Q]
    change ‖⟪Q w θ, T θ (Q (m y) θ)⟫_ℂ - ⟪Q (m w) θ, T θ (Q y θ)⟫_ℂ‖ ≤ _
    have h₇ : Q (m y) θ =ᵐ[μ[R]] fun z =>
        E (wavePacketLinePoint θ z) * (wavePacketShellMove R 1 0 t (Q u θ) - Q u θ) z := by
      rw [← hy]
      exact h₂
    rw [hy]
    exact hT θ t h₄ h₅ h₁ h₇
  let x := L (m y) - m (L y)
  have hx := key x
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hx
  change ‖x‖ ≤ _
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [← h]
    positivity
  · refine le_of_mul_le_mul_left ?_ h
    calc
      ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (pow_two _).symm
      _ ≤ _ := hx
      _ = _ := by ring

/-- Lemma 5.5, the bound of `[S₀, e] ∂ₓ`: the commutator of the operator with a coefficient on the
radial derivatives of fields, from the bounds at each phase. -/
theorem norm_wavePacketLineLift_commutator_le {T : C(OuterTorus, Shell[R] →L[ℂ] Shell[R])}
    (hK : 0 ≤ K) (hE : SmallBounded E B₀)
    (hT : ∀ θ (t : ℝ) {w u wE yE : Shell[R]}, (∀ᵐ z ∂μ[R], w z = ((w z).re : ℂ)) →
      (∀ᵐ z ∂μ[R], u z = ((u z).re : ℂ)) →
      (wE =ᵐ[μ[R]] fun z => E (wavePacketLinePoint θ z) * w z) →
      (yE =ᵐ[μ[R]] fun z => E (wavePacketLinePoint θ z) * (wavePacketShellMove R 1 0 t u - u) z) →
      ‖⟪w, T θ yE⟫_ℂ - ⟪wE, T θ (wavePacketShellMove R 1 0 t u - u)⟫_ℂ‖ ≤
        K * |t| * (‖w‖ * ‖u‖))
    (φ : SmallPointFlow SmallLine (smallLineMeasure R)) (hφ : ∀ t q, φ.map t q = (q.1 + t, q.2))
    {u u' : Line[R]} (hu : HasDerivAt (fun t => φ.lpFlow.act t u) u' 0) :
    ‖wavePacketLineLift T (smallMul _ hE u') - smallMul _ hE (wavePacketLineLift T u')‖ ≤
      K * ‖u‖ := by
  let m := smallMul (smallLineMeasure R) hE
  let L := wavePacketLineLift T
  let D : Line[R] →L[ℝ] Line[R] := L.comp m - m.comp L
  have hlim : Tendsto (fun t : ℝ => D (t⁻¹ • (φ.lpFlow.act t u - u))) (𝓝[≠] 0) (𝓝 (D u')) := by
    refine (D.continuous.tendsto u').comp ?_
    have h := hasDerivAt_iff_tendsto_slope_zero.1 hu
    simpa only [zero_add, φ.lpFlow.act_zero] using h
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < |t| := abs_pos.2 ht
  have h := norm_commutator_sub_le hK hE hT φ hφ t u
  rw [map_smul, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ ht₀]
  exact h.trans_eq (by ring)

end NLW
