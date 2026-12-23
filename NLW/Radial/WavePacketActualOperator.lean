module

public import NLW.Radial.WavePacketActualLineGain
public import NLW.Radial.WavePacketActualShellGain

import NLW.Radial.JoinedActualWaveBudget
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The operator of the wave test

Lemma 5.5. For the waves of finitely many charts over disjoint regions of the sphere there is, under
the hypotheses of `exists_isWavePacketOperator`, a symmetric operator on real fields on the line,
the torus and the sphere with a bound that depends on the angular construction, on `σ` and on the
constants `D`, `cW`, `G` of the amplitudes and the cutoffs. Its commutators with the flows of the
line, the torus and the scaled rotations are bounded, its commutator with a coefficient is bounded
on radial derivatives under the hypotheses of `IsWavePacketOperator.gain`, and its pairing with the
load `∂_Ω ∂ₓ F + ¼ Δ_* F` against `∂ₓ F` replaces the form of the waves.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "μ[" J "]" => Measure.prod (physicalSphereArea J) (volume : Measure ℝ)
local notation "Shell[" J "]" => Lp ℂ 2 μ[J]
local notation "Line[" J "]" => Lp ℝ 2 (smallLineMeasure J)

variable {ι : Type*} [Fintype ι] {N : ℕ} {Λ σ D cW G η d R CA κ P : ℝ} {O : Set ℝ}

/-- Lemma 5.5: the properties of the operator of the wave test for the waves of the atlas `X`
multiplied by `σ`. The number `P` bounds the operator and its commutators, and `κ` is the defect of
the pairing. -/
structure IsWavePacketOperator (X : WavePacketAtlas ι N Λ D cW G η d R O) (σ P κ : ℝ)
    (S₀ : Lp ℝ 2 (smallLineMeasure R) →L[ℝ] Lp ℝ 2 (smallLineMeasure R)) : Prop where
  norm_le : ‖S₀‖ ≤ P
  symm : ∀ u v, ⟪S₀ u, v⟫_ℝ = ⟪u, S₀ v⟫_ℝ
  /-- The commutators with the flows of the line, the torus and the scaled rotations. -/
  lip : ∀ {a : ℝ} {Ω : ℝ × ℝ} {v : Space}, |a| ≤ 1 → ‖v‖ ≤ 1 →
    ∀ φ : SmallPointFlow SmallLine (smallLineMeasure R), (∀ t q, φ.map t q =
      (q.1 + a * t, q.2.1 + outerPhaseShift Ω t, (smallExpFlow R v).map t q.2.2)) →
    SmallLip φ.lpFlow S₀ (P * (1 + |Ω.1| + |Ω.2|))
  /-- The commutator with a smooth coefficient absorbs one radial derivative. -/
  gain : ∀ {E : SmallLine → ℝ} {B δ : ℝ} (hE : SmallBounded E B), 0 ≤ δ →
    (∀ θ i, ∃ g, IsWavePacketExtension (X.center i) R δ (tsupport (X.cutoff i))
      (fun z => E (wavePacketLinePoint θ z)) g) →
    ∀ φ : SmallPointFlow SmallLine (smallLineMeasure R), (∀ t q, φ.map t q = (q.1 + t, q.2)) →
    ∀ {u u' : Lp ℝ 2 (smallLineMeasure R)}, HasDerivAt (fun t => φ.lpFlow.act t u) u' 0 →
      ‖S₀ (smallMul (smallLineMeasure R) hE u') - smallMul (smallLineMeasure R) hE (S₀ u')‖ ≤
        P * δ * ‖u‖
  /-- The operator reads its input only over the radial interval of the cutoffs. -/
  off : ∀ w : Lp ℝ 2 (smallLineMeasure R), (∀ᵐ q ∂smallLineMeasure R, q.1 ∈ O → w q = 0) →
    S₀ w = 0
  /-- The form bound of the wave test. -/
  form : ∀ {F U V : OuterTorus → ℝ × Space → ℝ},
    IsWavePacketField ((2 * Real.pi)⁻¹ • angularTime N) F U V →
    ∀ w l : Lp ℝ 2 (smallLineMeasure R),
      (∀ᵐ q ∂smallLineMeasure R, q.1 ∈ O → w q = U q.2.1 (q.1, q.2.2)) →
      (∀ᵐ q ∂smallLineMeasure R, q.1 ∈ O →
        l q = wavePacketLoad R (F q.2.1) (V q.2.1) (q.2.2, q.1)) →
      |⟪l, S₀ w⟫_ℝ + σ * ∫ q, X.wave q * w q ^ 2 ∂smallLineMeasure R| ≤ κ / 2 * ‖w‖ ^ 2

namespace WavePacketAtlas

variable (X : WavePacketAtlas ι N Λ D cW G η d R O) {A D' : ι → C(OuterTorus, Op)}

theorem norm_shellTest_le (hR : 0 < R) (hCA : 0 ≤ CA) (hA : ∀ i θ, ‖A i θ‖ ≤ CA)
    (θ : OuterTorus) : ‖wavePacketShellTest hR d X.center A θ‖ ≤ CA := by
  refine ContinuousLinearMap.opNorm_le_bound _ hCA fun u => ?_
  let T := wavePacketShellTest hR d X.center A θ
  have h₁ : ‖T u‖ ^ 2 ≤ CA * ‖u‖ * ‖T u‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_wavePacketShellTest]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((A i θ).le_of_opNorm_le (hA i θ) _) (norm_nonneg _))).trans ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (X.sum_norm_mul_le hR u (T u)) hCA
  rcases (norm_nonneg (T u)).eq_or_lt with h | h
  · change ‖T u‖ ≤ _
    rw [← h]
    positivity
  · exact le_of_mul_le_mul_right (by rwa [pow_two] at h₁) h

theorem shellTest_symm (hR : 0 < R) (hA : ∀ i θ u v, ⟪A i θ u, v⟫_ℂ = ⟪u, A i θ v⟫_ℂ)
    (θ : OuterTorus) (u v : Shell[R]) : ⟪wavePacketShellTest hR d X.center A θ u, v⟫_ℂ =
      ⟪u, wavePacketShellTest hR d X.center A θ v⟫_ℂ := by
  rw [inner_wavePacketShellTest, X.inner_shellTest hR]
  exact Finset.sum_congr rfl fun i _ => hA i θ _ _

/-- The test of the sphere vanishes on a field which vanishes over the radial interval of the
cutoffs. -/
theorem shellTest_eq_zero (hd : 1 ≤ d) (hdR : 12 * d ≤ R) (hR : 0 < R)
    (hA : ∀ i, IsWavePacketTest N Λ σ (X.amplitude i) R d (X.cutoff i) CA κ (A i) (D' i))
    (θ : OuterTorus) {u : Shell[R]} (hu : ∀ᵐ z ∂μ[R], z.2 ∈ O → u z = 0) :
    wavePacketShellTest hR d X.center A θ u = 0 := by
  have h₁ (i : ι) : A i θ (wavePacketChart hR (X.center i) (6 * d) u) = 0 := by
    refine (hA i).reads θ _ ?_
    filter_upwards [wavePacketChart_read (O := O) hR (r := 6 * d) (by linarith only [hd, hdR])
      (p := X.center i) u (f := fun _ => 0) hu] with y hy hyc
    rw [hy (X.radial i y hyc) (by linarith only [hd, (X.isCutoff i).angular y hyc]), mul_zero]
  refine ext_inner_right ℂ fun v => ?_
  rw [inner_wavePacketShellTest, inner_zero_left]
  exact Finset.sum_eq_zero fun i _ => by rw [h₁, inner_zero_left]

end WavePacketAtlas

/-- An operator which vanishes at almost every phase on the slices of `w` vanishes on `w`. -/
theorem wavePacketLineLift_eq_zero {T : C(OuterTorus, Shell[R] →L[ℂ] Shell[R])} {w : Line[R]}
    (h : ∀ᵐ θ ∂outerTorusMeasure, T θ (wavePacketPhaseSlice R w θ) = 0) :
    wavePacketLineLift T w = 0 := by
  have h₁ : joinedActualWavePhaseLift T (wavePacketPhaseSlice R w) = 0 := by
    refine Lp.ext ?_
    filter_upwards [joinedActualWavePhaseLift_ae T (wavePacketPhaseSlice R w), h,
      Lp.coeFn_zero Shell[R] 2 outerTorusMeasure] with θ h₂ h₃ h₄
    rw [h₂, h₃, h₄, Pi.zero_apply]
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_wavePacketLineLift, h₁, inner_zero_left, inner_zero_left, Complex.zero_re]

/-- The lift of the test of the sphere has all the properties of the wave test. -/
private theorem exists_operator_constant : ∃ C₀ ≥ (1 : ℝ), ∀ {ι : Type*} [Fintype ι] {N : ℕ}
    {Λ σ D cW G η d R CA κ : ℝ} {O : Set ℝ} (X : WavePacketAtlas ι N Λ D cW G η d R O)
    {A D' : ι → C(OuterTorus, Op)},
    (∀ i, IsWavePacketTest N Λ σ (X.amplitude i) R d (X.cutoff i) CA κ (A i) (D' i)) →
    (∀ i, IsWavePacketRegular CA (A i)) → 0 ≤ CA → 1 ≤ d → 12 * d ≤ R → 0 ≤ κ → 0 ≤ cW →
    IsOpen O → ∀ hR : 0 < R, IsWavePacketOperator X σ (C₀ * CA) κ
      (wavePacketLineLift (wavePacketShellTest hR d X.center A)) := by
  obtain ⟨C, hC, hmove⟩ := exists_wavePacketShell_move
  refine ⟨1 + C, le_add_of_nonneg_right hC, ?_⟩
  intro ι _ N Λ σ D cW G η d R CA κ O X A D' hA hr hCA hd hdR hκ hcW hO hR
  have hCA' : CA ≤ (1 + C) * CA := le_mul_of_one_le_left hCA (le_add_of_nonneg_right hC)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (norm_wavePacketLineLift_le _ hCA
      (X.norm_shellTest_le hR hCA fun i => (hA i).norm_le)).trans hCA'
  · exact wavePacketLineLift_symm _ (X.shellTest_symm hR fun i => (hA i).symm)
  · intro a Ω v ha hv φ hφ
    have h := smallLip_wavePacketLineLift (P := CA * (|Ω.1| + |Ω.2|)) (P' := C * CA) (Ω := Ω)
      (by positivity) (by positivity) (X.norm_inner_shellTest_shift_le hR hCA hr · Ω)
      (fun θ t _ _ hw hu => hmove X hA hr hCA hd hdR ha hv hR θ t hw hu) φ hφ
    refine h.mono ?_
    have h₁ : 0 ≤ C * CA * (|Ω.1| + |Ω.2|) := by positivity
    calc
      CA * (|Ω.1| + |Ω.2|) + C * CA ≤
          CA * (|Ω.1| + |Ω.2|) + C * CA + CA + C * CA * (|Ω.1| + |Ω.2|) := by
        linarith only [h₁, hCA]
      _ = (1 + C) * CA * (1 + |Ω.1| + |Ω.2|) := by ring
  · intro E B δ hE hδ hg φ hφ u u' hu
    refine (norm_wavePacketLineLift_commutator_le (K := CA * δ) (by positivity) hE
      (fun θ t _ _ _ _ hw hu hwE hyE => ?_) φ hφ hu).trans ?_
    · exact X.norm_inner_shellGain_le hA hr hCA hd hdR hR hδ
        (E := fun z => E (wavePacketLinePoint θ z)) (B₀ := B)
        ⟨hE.measurable.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)),
          fun z => hE.bound _⟩ (hg θ) θ t hw hu hwE hyE
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA' hδ) (norm_nonneg _)
  · intro w hw
    refine wavePacketLineLift_eq_zero ?_
    filter_upwards [wavePacketPhaseSlice_ae w EventuallyEq.rfl, ae_ae_wavePacketLine hw]
      with θ h₁ h₂
    refine X.shellTest_eq_zero hd hdR hR hA θ ?_
    filter_upwards [h₁, h₂] with z h₃ h₄ hz
    rw [h₃, h₄ hz, Complex.ofReal_zero]
  · intro F U V hF w l hw hl
    exact X.abs_inner_lineLift_le hO hd hdR hR hκ hcW hA hF w l hw hl

/-- Lemma 5.5. The bound `P` and the constant `R₁` depend on the angular construction, on `σ` and on
the constants of the amplitudes and the cutoffs, and not on `ε`, the number of the charts or the
radius of the sphere. The main part of the defect is a numerical multiple of `|σ| cW / √N`.
-/
theorem exists_isWavePacketOperator {N : ℕ} {Λ : ℝ} (hN : 1 ≤ N) (hΛ : 0 < Λ) (σ : ℝ)
    {D cW G : ℝ} (hD : 0 ≤ D) (hcW : 0 ≤ cW) (hG : 1 ≤ G) :
    ∃ P ≥ (0 : ℝ), ∃ R₁ ≥ (0 : ℝ), ∀ ε ∈ Icc (0 : ℝ) 1, ∀ {ι : Type*} [Fintype ι] {d R : ℝ}
      {O : Set ℝ}, 1 ≤ d → 12 * d ≤ R → (R ^ 2)⁻¹ * (1 + d) ^ 2 ≤ ε ^ (7 / 8 : ℝ) → IsOpen O →
      ∀ X : WavePacketAtlas ι N Λ D cW G (ε ^ (7 / 8 : ℝ)) d R O,
      ∃ S₀, IsWavePacketOperator X σ P
        (10 * |σ| * cW / Real.sqrt N + R₁ * ε ^ (7 / 8 : ℝ)) S₀ := by
  obtain ⟨CA, hCA, R₁, hR₁, htest⟩ := exists_wavePacketChartTest hN hΛ σ hD hcW hG
  obtain ⟨C₀, hC₀, hop⟩ := exists_operator_constant
  refine ⟨C₀ * CA, by positivity, R₁, hR₁, fun ε hε ι _ d R O hd hdR hη hO X => ?_⟩
  choose A D' h₁ h₂ h₃ h₄ h₅ h₆ using fun i =>
    htest ε hε (X.amplitude i) (X.isAmplitude i) hd hdR hη (X.isCutoff i) (X.one i)
  have hε₀ : 0 ≤ ε ^ (7 / 8 : ℝ) := Real.rpow_nonneg hε.1 _
  exact ⟨_, hop X (fun i => ⟨h₁ i, h₂ i, h₃ i, h₄ i, h₆ i⟩) h₅ hCA hd hdR (by positivity) hcW hO
    (by linarith only [hd, hdR])⟩

end NLW
