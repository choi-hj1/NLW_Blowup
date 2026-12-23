module

public import NLW.Radial.WavePacketActualRegular

import all NLW.Radial.JoinedWavePremise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The wave test summed over the harmonics of a chart

Lemma 5.5. For a family of middle multipliers with summable gains, opposite harmonics adjoint, the
localized wave test at the torus phase `θ` pairs with the wave load `-¼ K f` as the derivative along
the torus flow plus the sum of the localized flat commutators, up to an operator error proportional
to the derivatives of the cutoff and to the size of the chart metric. The primitive relation is used
only through the cutoff.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "e" => shellWaveEmbedding
local notation "p" => schwartzWaveSeminorm
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Harm" => {l : ℤ // l ≠ 0}
local notation "ω[" l "]" => (1 + |(l : ℝ)|)
local notation "𝒦[" R "," d "]" => (wavePacketK + wavePacketMetric wavePacketAngular R d)

/-- The temporal frequency factor of a harmonic. -/
@[expose] noncomputable def wavePacketTime (N : ℕ) (i : AngularIndex N) (l : ℤ) : ℂ :=
  ↑(angularTemporal N i * (l : ℝ)) * Complex.I

private theorem norm_wavePacketTime (N : ℕ) (i : AngularIndex N) (l : ℤ) :
    1 + ‖wavePacketTime N i l‖ ≤ (1 + |angularTemporal N i|) * ω[l] := by
  rw [wavePacketTime, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul]
  have h₁ := abs_nonneg (angularTemporal N i)
  have h₂ := abs_nonneg (l : ℝ)
  linarith only [h₁, h₂, show (1 + |angularTemporal N i|) * ω[l] =
    1 + |angularTemporal N i| * |(l : ℝ)| + |angularTemporal N i| + |(l : ℝ)| by ring]

/-- One harmonic of the wave test at a fixed torus phase, before the sum. -/
private theorem wavePacket_harmonic_form {M M' : End} {c : Space → ℂ}
    (hc : c.HasTemperateGrowth) (hcr : ∀ y, conj (c y) = c y)
    (hM : ∀ u v, ⟪e (M u), e v⟫_ℂ = ⟪e u, e (M' v)⟫_ℂ) {R d : ℝ} (hd : 1 ≤ d) (hR : 12 * d ≤ R)
    (hs : ∀ y ∈ tsupport c, ‖wavePacketAngular y‖ ≤ 5 * d) {T : Op}
    (hT : ∀ z : S, T (e z) = e ((wavePacketX * ((CM c).toLinearMap * M * (CM c).toLinearMap) *
      wavePacketX) z)) (t : ℂ) {f u : S}
    (hcut : CM c (𝒦[R, d] (wavePacketX f + Complex.I • u)) = 0) :
    ⟪e (-(1 / 4 : ℂ) • 𝒦[R, d] f), T (e u)⟫_ℂ + ⟪e u, T (e (-(1 / 4 : ℂ) • 𝒦[R, d] f))⟫_ℂ -
        ⟪e u, (t • T) (e u)⟫_ℂ =
      ⟪e u, e (wavePacketCommutator ((CM c).toLinearMap * M * (CM c).toLinearMap) 𝒦[R, d] t
        u)⟫_ℂ := by
  let C : End := (CM c).toLinearMap
  have hC (a b : S) : ⟪e (C a), e b⟫_ℂ = ⟪e a, e (C b)⟫_ℂ := inner_wavePacket_mul hc hcr a b
  have hadj (a b : S) : ⟪e ((C * M * C) a), e b⟫_ℂ = ⟪e a, e ((C * M' * C) b)⟫_ℂ := by
    change ⟪e (C (M (C a))), e b⟫_ℂ = ⟪e a, e (C (M' (C b)))⟫_ℂ
    rw [hC, hM, hC]
  have hzero (Q : End) : (C * Q * C) (𝒦[R, d] (wavePacketX f + Complex.I • u)) = 0 := by
    change C (Q (CM c (𝒦[R, d] (wavePacketX f + Complex.I • u)))) = 0
    rw [hcut, map_zero, map_zero]
  have h := inner_wavePacket_pairing_add e wavePacketX (C * M * C) (C * M' * C) 𝒦[R, d]
    inner_wavePacketX hadj (fun a b => inner_wavePacket_angular_cutoff hd hR hc hcr hs a _)
    (commute_wavePacketX_wavePacketK.add_right (commute_wavePacketX_wavePacketMetric
      norm_wavePacketAngular_le wavePacketAngular_radial hd hR)) (hzero M) (hzero M')
  rw [hT, hT, h]
  change _ - ⟪e u, t • T (e u)⟫_ℂ = _
  rw [hT, ← map_smul, ← inner_sub_right, ← map_sub]
  rfl

/-- Lemma 5.5, summed over the harmonics of a chart. The constant `B` is numerical. Assumed: middle
multipliers `M i l` with gains `b i l`, summable with the weight `|l|`, opposite harmonics adjoint;
a real cutoff `c` supported over the disk of radius `5d` with jets `G` and derivatives of size `G
η`. The conclusion holds for all Schwartz `f, u` whose primitive relation is satisfied on the
support of `c`. -/
theorem exists_wavePacketChartTest_form :
    ∃ B ≥ (0 : ℝ), ∀ {N : ℕ} (M : AngularIndex N → {l : ℤ // l ≠ 0} → End)
      (b : AngularIndex N → {l : ℤ // l ≠ 0} → ℝ), (∀ i l, WavePacketMiddleGains (M i l) (b i l)) →
      (∀ i, Summable fun l : Harm => ω[l.1] * b i l) →
      (∀ i l u v, ⟪e (M i l u), e v⟫_ℂ = ⟪e u, e (M i (wavePacketOpposite l) v)⟫_ℂ) →
      ∀ {c : Space → ℂ}, c.HasTemperateGrowth → (∀ y, conj (c y) = c y) → ∀ {G η : ℝ},
      0 ≤ η → η ≤ 1 → (∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j c y‖ ≤ G) →
      (∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ (j + 1) c y‖ ≤ G * η) → ∀ {R d : ℝ}, 1 ≤ d → 12 * d ≤ R →
      (∀ y ∈ tsupport c, ‖wavePacketAngular y‖ ≤ 5 * d) →
      ∃ A D : C(OuterTorus, Op),
        (∀ θ, ‖A θ‖ ≤ (2 * Real.pi) ^ 2 * 27 ^ 2 * G ^ 2 * ∑ i, ∑' l : Harm, b i l) ∧
        (∀ θ, HasDerivAt (fun t => A (θ + outerPhaseShift ((2 * Real.pi)⁻¹ • angularTime N) t))
          (D θ) 0) ∧
        (∀ θ u v, ⟪A θ u, v⟫_ℂ = ⟪u, A θ v⟫_ℂ) ∧
        (∀ θ (w : L²), (∀ᵐ y, y ∈ tsupport c → w y = 0) → A θ w = 0) ∧
        IsWavePacketRegular (3 * 27 ^ 3 * (2 * Real.pi) ^ 3 * G ^ 2 *
          ∑ i, (1 + |((angularLabel N i).1 : ℝ)| + |((angularLabel N i).2 : ℝ)|) *
            ∑' l : Harm, ω[l.1] * b i l) A ∧
        ∀ θ (f u : S), CM c (𝒦[R, d] (wavePacketX f + Complex.I • u)) = 0 →
          (∀ i, Summable fun l : Harm => ballTimeCharacter (l.1 • angularLabel N i) θ *
            ⟪e (CM c u), e (wavePacketCommutator (M i l) wavePacketK (wavePacketTime N i l.1)
              (CM c u))⟫_ℂ) ∧
          |2 * (⟪e (-(1 / 4 : ℂ) • 𝒦[R, d] f), A θ (e u)⟫_ℂ).re - (⟪e u, D θ (e u)⟫_ℂ).re -
            (∑ i, ∑' l : Harm, ballTimeCharacter (l.1 • angularLabel N i) θ *
              ⟪e (CM c u), e (wavePacketCommutator (M i l) wavePacketK (wavePacketTime N i l.1)
                (CM c u))⟫_ℂ).re| ≤
            B * (∑ i, (1 + |angularTemporal N i|) * ∑' l : Harm, ω[l.1] * b i l) * G ^ 2 *
              (η + (R ^ 2)⁻¹ * (1 + d) ^ 2) * ‖e u‖ ^ 2 := by
  obtain ⟨B, hB, hloc⟩ := exists_wavePacketCommutator_localized_le
  refine ⟨B, hB, ?_⟩
  intro N M b hM hb hadj c hc hcr G η hη hη₁ hc₀ hc₁ R d hd hR hs
  choose T hTn hT using fun i l => exists_wavePacketHarmonicOp (hM i l) hc hc₀
  have hG : 0 ≤ G := (norm_nonneg _).trans (hc₀ 0 (by norm_num) 0)
  have hb₀ (i : AngularIndex N) (l : Harm) : 0 ≤ b i l := (hM i l).nonneg
  have hω (l : Harm) : 1 ≤ ω[l.1] := le_add_of_nonneg_right (abs_nonneg _)
  have hsb (i : AngularIndex N) : Summable (b i) := (hb i).of_nonneg_of_le (hb₀ i)
    fun l => le_mul_of_one_le_left (hb₀ i l) (hω l)
  let κ : ℝ := (2 * Real.pi) ^ 2 * 27 ^ 2 * G ^ 2
  have hκ : 0 ≤ κ := by positivity
  have hsT (i : AngularIndex N) : Summable fun l : Harm => ω[l.1] * ‖T i l‖ := by
    refine ((hb i).mul_left κ).of_nonneg_of_le (fun _ => by positivity) fun l => ?_
    exact (mul_le_mul_of_nonneg_left (hTn i l) (by positivity)).trans_eq (by ring)
  have hsT' (i : AngularIndex N) : Summable fun l : Harm => ‖T i l‖ :=
    (hsT i).of_nonneg_of_le (fun _ => norm_nonneg _) fun l =>
      le_mul_of_one_le_left (norm_nonneg _) (hω l)
  obtain ⟨A, D, hA, hD, hAn, hAD, hAs⟩ := exists_wavePacketFamily T hsT
    (fun i l => inner_wavePacketHarmonicOp hc hcr (hadj i l) (hT i l) (hT i _))
  have hG₄ (j : ℕ) (hj : j ≤ 4) (y : Space) : ‖iteratedFDeriv ℝ j c y‖ ≤ G := by
    rcases Nat.lt_or_ge j 4 with h | h
    · exact hc₀ j (by omega) y
    · rw [show j = 3 + 1 by omega]
      exact (hc₁ 3 le_rfl y).trans (mul_le_of_le_one_right hG hη₁)
  refine ⟨A, D, fun θ => (hAn θ).trans ?_, hAD, hAs, fun θ w hw => ?_,
    isWavePacketRegular_of_harmonics hM hb hc hG₄ hT hTn hA, fun θ f u hcut => ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← tsum_mul_left]
    exact (hsT' i).tsum_le_tsum (fun l => hTn i l) ((hsb i).mul_left κ)
  · have h₀ (i : AngularIndex N) (l : Harm) : T i l w = 0 :=
      wavePacketHarmonicOp_eq_zero_of_ae hc hcr (hadj i l) (hT i l) (hT i _) hw
    have hsum (i : AngularIndex N) : Summable fun l : Harm =>
        ballTimeCharacter (l.1 • angularLabel N i) θ • T i l :=
      (hsT' i).of_norm_bounded fun l => by
        rw [norm_smul, norm_joinedWave_character, one_mul]
    rw [hA, sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine ((ContinuousLinearMap.apply ℂ L² w).map_tsum (hsum i)).trans ?_
    refine (tsum_congr fun l => ?_).trans tsum_zero
    change ballTimeCharacter (l.1 • angularLabel N i) θ • T i l w = 0
    rw [h₀, smul_zero]
  · let χ (i : AngularIndex N) (l : Harm) : ℂ := ballTimeCharacter (l.1 • angularLabel N i) θ
    have hχ (i : AngularIndex N) (l : Harm) : ‖χ i l‖ = 1 := norm_joinedWave_character _ θ
    let g : S := -(1 / 4 : ℂ) • 𝒦[R, d] f
    let Φ (x y : L²) : Op →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ L² y)
    have hΦ (x y : L²) (Q : Op) : Φ x y Q = ⟪x, Q y⟫_ℂ := rfl
    let t (i : AngularIndex N) (l : Harm) : ℂ := wavePacketTime N i l.1
    let H (i : AngularIndex N) (l : Harm) : ℂ := ⟪e u, e (wavePacketCommutator
      ((CM c).toLinearMap * M i l * (CM c).toLinearMap) 𝒦[R, d] (t i l) u)⟫_ℂ
    let F (i : AngularIndex N) (l : Harm) : ℂ := ⟪e (CM c u), e (wavePacketCommutator (M i l)
      wavePacketK (t i l) (CM c u))⟫_ℂ
    -- the three series
    have hs₁ (i : AngularIndex N) : Summable fun l : Harm => χ i l • T i l :=
      (hsT' i).of_norm_bounded fun l => by rw [norm_smul, hχ, one_mul]
    have hs₂ (i : AngularIndex N) : Summable fun l : Harm => χ i l • (t i l • T i l) := by
      refine ((hsT i).mul_left (1 + |angularTemporal N i|)).of_norm_bounded fun l => ?_
      rw [norm_smul, hχ, one_mul, norm_smul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left zero_le_one).trans (norm_wavePacketTime N i l.1)) (norm_nonneg _)
    have hform (i : AngularIndex N) (l : Harm) :
        Φ (e g) (e u) (χ i l • T i l) + Φ (e u) (e g) (χ i l • T i l) -
          Φ (e u) (e u) (χ i l • (t i l • T i l)) = χ i l * H i l := by
      rw [(Φ (e g) (e u)).map_smul, (Φ (e u) (e g)).map_smul, (Φ (e u) (e u)).map_smul,
        ← smul_add, ← smul_sub, smul_eq_mul]
      exact congrArg _ (wavePacket_harmonic_form hc hcr (hadj i l) hd hR hs (hT i l) (t i l) hcut)
    have hsH (i : AngularIndex N) : Summable fun l : Harm => χ i l * H i l := by
      simp only [← hform]
      exact ((((Φ (e g) (e u)).summable (hs₁ i)).add ((Φ (e u) (e g)).summable (hs₁ i))).sub
        ((Φ (e u) (e u)).summable (hs₂ i)))
    -- the localization error of one harmonic
    let δ : ℝ := η + (R ^ 2)⁻¹ * (1 + d) ^ 2
    have hδ : 0 ≤ δ := by positivity
    let ν (i : AngularIndex N) : ℝ := 1 + |angularTemporal N i|
    have hν (i : AngularIndex N) : 0 ≤ ν i := add_nonneg zero_le_one (abs_nonneg _)
    let E (i : AngularIndex N) (l : Harm) : ℝ :=
      B * G ^ 2 * δ * ‖e u‖ ^ 2 * ν i * (ω[l.1] * b i l)
    have herr (i : AngularIndex N) (l : Harm) : ‖χ i l * H i l - χ i l * F i l‖ ≤ E i l := by
      have hl := hloc (hM i l) hc hη hη₁ hc₀ hc₁ norm_wavePacketAngular_le
        wavePacketAngular_radial hd hR (t i l) u
      rw [add_zero, wavePacket_seminorm_zero, wavePacket_seminorm_zero] at hl
      have hF : F i l = ⟪e u, e (((CM c).toLinearMap * wavePacketCommutator (M i l) wavePacketK
          (t i l) * (CM c).toLinearMap) u)⟫_ℂ := inner_wavePacket_mul hc hcr _ _
      rw [← mul_sub, norm_mul, hχ, one_mul, hF, ← inner_sub_right, ← map_sub]
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hl
        (norm_nonneg _)).trans ?_)
      have ht : B * (1 + ‖t i l‖) * b i l * G ^ 2 * δ ≤
          B * (ν i * ω[l.1]) * b i l * G ^ 2 * δ := by
        have := norm_wavePacketTime N i l.1
        have hbl := hb₀ i l
        gcongr
      calc
        _ ≤ ‖e u‖ * (B * (ν i * ω[l.1]) * b i l * G ^ 2 * δ * ‖e u‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) (norm_nonneg _)
        _ = E i l := by dsimp only [E]; ring
    have hsE (i : AngularIndex N) : Summable (E i) := (hb i).mul_left _
    have hsd (i : AngularIndex N) : Summable fun l : Harm => χ i l * H i l - χ i l * F i l :=
      (hsE i).of_norm_bounded (herr i)
    have hsF (i : AngularIndex N) : Summable fun l : Harm => χ i l * F i l :=
      ((hsH i).sub (hsd i)).congr fun l => sub_sub_cancel _ _
    refine ⟨hsF, ?_⟩
    -- the sum of the pairings
    have hAe (x y : L²) : ⟪x, A θ y⟫_ℂ = ∑ i, ∑' l : Harm, Φ x y (χ i l • T i l) := by
      rw [← hΦ, hA, map_sum]
      exact Finset.sum_congr rfl fun i _ => (Φ x y).map_tsum (hs₁ i)
    have hDe : ⟪e u, D θ (e u)⟫_ℂ = ∑ i, ∑' l : Harm, Φ (e u) (e u) (χ i l • (t i l • T i l)) := by
      rw [← hΦ, hD, map_sum]
      exact Finset.sum_congr rfl fun i _ => (Φ (e u) (e u)).map_tsum (hs₂ i)
    have htotal : ⟪e g, A θ (e u)⟫_ℂ + ⟪e u, A θ (e g)⟫_ℂ - ⟪e u, D θ (e u)⟫_ℂ =
        ∑ i, ∑' l : Harm, χ i l * H i l := by
      rw [hAe, hAe, hDe, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h₁ := (Φ (e g) (e u)).summable (hs₁ i)
      have h₂ := (Φ (e u) (e g)).summable (hs₁ i)
      rw [← h₁.tsum_add h₂, ← (h₁.add h₂).tsum_sub ((Φ (e u) (e u)).summable (hs₂ i))]
      exact tsum_congr fun l => hform i l
    have hre : 2 * (⟪e g, A θ (e u)⟫_ℂ).re - (⟪e u, D θ (e u)⟫_ℂ).re =
        (∑ i, ∑' l : Harm, χ i l * H i l).re := by
      rw [← htotal, Complex.sub_re, Complex.add_re, ← hAs θ (e u) (e g)]
      have : (⟪A θ (e u), e g⟫_ℂ).re = (⟪e g, A θ (e u)⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
      rw [this]
      ring
    change |2 * (⟪e g, A θ (e u)⟫_ℂ).re - (⟪e u, D θ (e u)⟫_ℂ).re -
      (∑ i, ∑' l : Harm, χ i l * F i l).re| ≤ _
    rw [hre, ← Complex.sub_re, ← Finset.sum_sub_distrib]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    calc
      _ ≤ ∑ i, ∑' l : Harm, E i l := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← (hsH i).tsum_sub (hsF i)]
        exact tsum_of_norm_bounded (hsE i).hasSum (herr i)
      _ = _ := by
        simp only [E, tsum_mul_left, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [ν, δ]
        ring

end NLW
