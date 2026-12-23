module

public import NLW.Radial.WavePacketActualPlanar

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The wave test of one chart

Lemma 5.5, steps 1 to 3 of the proof, on one density chart of the sphere times the radial line. For
the slow incident amplitudes of the chart, under the hypotheses of `exists_wavePacketChartTest`, a
bounded symmetric phase family is constructed, localized by a cutoff which is one on the amplitudes.
Twice the real part of its pairing with the wave load is the derivative along the torus flow minus
`2σ` times the form of the waves, up to a defect of at most `(10 |σ| cW / √N + R ε^(7/8)) ‖u‖²`,
where `cW / N` bounds each wave.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "e" => shellWaveEmbedding
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Harm" => {l : ℤ // l ≠ 0}
local notation "ω[" l "]" => (1 + |(l : ℝ)|)

/-- The chart form of the negative angular Laplacian: flat square plus metric terms, with
the metric coefficients multiplied by a cutoff which is one on the disk of radius `5d` and
vanishes from radius `6d` on (for `0 < d`). -/
@[expose] noncomputable def wavePacketLaplacian (R d : ℝ) : Module.End ℂ 𝓢(Space, ℂ) :=
  wavePacketK + wavePacketMetric wavePacketAngular R d

/-- A spatial cutoff of one chart: smooth, of modulus at most one, with derivatives of
the slow scale `η`, supported over the angular disk of radius `5d`. -/
structure IsWavePacketCutoff (G η d : ℝ) (c : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ c
  compact : HasCompactSupport c
  bound : ∀ y, |c y| ≤ 1
  jets : ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ (j + 1) (fun y => (c y : ℂ)) y‖ ≤ G * η
  angular : ∀ y ∈ tsupport c, ‖wavePacketAngular y‖ ≤ 5 * d

section Cutoff

variable {G η d : ℝ} {c : Space → ℝ}

theorem IsWavePacketCutoff.temperate (h : IsWavePacketCutoff G η d c) :
    (fun y => (c y : ℂ)).HasTemperateGrowth :=
  ((h.compact.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp h.smooth)).hasTemperateGrowth

theorem IsWavePacketCutoff.tsupport_eq (c : Space → ℝ) :
    tsupport (fun y => (c y : ℂ)) = tsupport c :=
  congrArg closure (Function.support_comp_eq_of_range_subset (g := Complex.ofReal) (f := c)
    fun _ => Complex.ofReal_eq_zero)

theorem IsWavePacketCutoff.low_jets (h : IsWavePacketCutoff G η d c) (hG : 1 ≤ G) (hη : η ≤ 1)
    (j : ℕ) (hj : j ≤ 3) (y : Space) : ‖iteratedFDeriv ℝ j (fun y => (c y : ℂ)) y‖ ≤ G := by
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · rw [norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_eq_abs]
    exact (h.bound y).trans hG
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
    exact (h.jets n (by omega) y).trans (mul_le_of_le_one_right (zero_le_one.trans hG) hη)

/-- The cutoff is a contraction on `L²`. -/
theorem IsWavePacketCutoff.norm_le (h : IsWavePacketCutoff G η d c) (u : S) :
    ‖e (CM (fun y => (c y : ℂ)) u)‖ ≤ ‖e u‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(CM (fun y => (c y : ℂ)) u).coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0) volume,
    u.coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0) volume] with y h₁ h₂
  change ‖(e (CM (fun y => (c y : ℂ)) u) : L²) y‖ ≤ ‖(e u : L²) y‖
  rw [show (e (CM (fun y => (c y : ℂ)) u) : L²) y = _ from h₁, show (e u : L²) y = _ from h₂,
    SchwartzMap.smulLeftCLM_apply_apply h.temperate, smul_eq_mul, norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.bound y)

end Cutoff

/-- The wave vanishes where all amplitudes vanish. -/
theorem wavePacketWave_eq_zero {N : ℕ} {Λ : ℝ} {a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ}
    (θ : OuterTorus) {y : Space} (h : ∀ i l, a i l y = 0) : wavePacketWave N Λ a θ y = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  refine (tsum_congr fun l => ?_).trans tsum_zero
  rw [wavePacketTwist, h i l, mul_zero, mul_zero, zero_mul]

/-- Lemma 5.5 on one chart. The constants `CA` and `R` depend on the angular construction (`N`,
`Λ`), `σ`, the amplitude constants `D` and `cW` and the cutoff constant `G`, and not on `ε`, the
amplitudes, the cutoff or the chart. For `0 ≤ ε ≤ 1`, `1 ≤ d`, `12 d ≤ R₀` and the slow scale
`ε^(7/8)`, which must also bound the metric size `(1 + d)² / R₀²`, there are phase families `A` and
`D'`: `A` is bounded by `CA`, symmetric, reads its input only on the support of `c`, has derivative
`D'` along the torus flow, and has commutators bounded by `CA`. For Schwartz `f, u` with `∂ₓ f = u`
on the support of `c`, in the form of the primitive relation, the pairing of the load `-¼
wavePacketLaplacian R₀ d f` satisfies the wave test with the defect `(10 |σ| cW / √N + R ε^(7/8))
‖u‖²`. -/
theorem exists_wavePacketChartTest {N : ℕ} {Λ : ℝ} (hN : 1 ≤ N) (hΛ : 0 < Λ) (σ : ℝ)
    {D cW G : ℝ} (hD : 0 ≤ D) (hcW : 0 ≤ cW) (hG : 1 ≤ G) :
    ∃ CA ≥ (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ ε ∈ Icc (0 : ℝ) 1,
      ∀ a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ,
        IsWavePacketAmplitude N Λ D cW (ε ^ (7 / 8 : ℝ)) a →
      ∀ {d R₀ : ℝ}, 1 ≤ d → 12 * d ≤ R₀ → (R₀ ^ 2)⁻¹ * (1 + d) ^ 2 ≤ ε ^ (7 / 8 : ℝ) →
      ∀ {c : Space → ℝ}, IsWavePacketCutoff G (ε ^ (7 / 8 : ℝ)) d c →
        (∀ i l y, a i l y ≠ 0 → c y = 1) →
      ∃ A D' : C(OuterTorus, Op),
        (∀ θ, ‖A θ‖ ≤ CA) ∧
        (∀ θ, HasDerivAt (fun t => A (θ + outerPhaseShift ((2 * Real.pi)⁻¹ • angularTime N) t))
          (D' θ) 0) ∧
        (∀ θ u v, ⟪A θ u, v⟫_ℂ = ⟪u, A θ v⟫_ℂ) ∧
        (∀ θ (w : L²), (∀ᵐ y, y ∈ tsupport c → w y = 0) → A θ w = 0) ∧
        IsWavePacketRegular CA A ∧
        ∀ θ (f u : S), CM (fun y => (c y : ℂ)) (wavePacketLaplacian R₀ d
            (wavePacketX f + Complex.I • u)) = 0 →
          |2 * (⟪e (-(1 / 4 : ℂ) • wavePacketLaplacian R₀ d f), A θ (e u)⟫_ℂ).re -
              (⟪e u, D' θ (e u)⟫_ℂ).re +
              2 * σ * ∫ y, (wavePacketWave N Λ a θ y).re * ‖u y‖ ^ 2| ≤
            (10 * |σ| * cW / Real.sqrt N + R * ε ^ (7 / 8 : ℝ)) * ‖e u‖ ^ 2 := by
  obtain ⟨J, CL, CJ, hJ, hplanar⟩ := exists_wavePacketCone_form hN hΛ
  obtain ⟨R₁, hR₁, hform⟩ := hplanar σ D hD cW hcW
  obtain ⟨B₁, hB₁, hgain⟩ := exists_wavePacketMiddle_gains
  obtain ⟨B₂, hB₂, htest⟩ := exists_wavePacketChartTest_form
  let q (i : AngularIndex N) : ℝ := D * (1 + ‖waveShiftVector (angularRadial N Λ i)
    (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2‖) ^ 5
  have hq (i : AngularIndex N) : 0 ≤ q i := by positivity
  let b₀ (i : AngularIndex N) : ℝ := B₁ * |σ| * (CL i * (1 + CJ i)) * q i
  have hb₀ (i : AngularIndex N) : 0 ≤ b₀ i := by
    have h₁ := hJ.nonneg_L i
    have h₂ := hJ.nonneg_J i
    have h₃ := hq i
    positivity
  let b (i : AngularIndex N) (l : Harm) : ℝ := b₀ i / ω[l.1] ^ 4
  have hbω (i : AngularIndex N) (l : Harm) : ω[l.1] * b i l = b₀ i / ω[l.1] ^ 3 := by
    dsimp only [b]
    field_simp
  have hbs (i : AngularIndex N) : Summable fun l : Harm => ω[l.1] * b i l := by
    simp only [hbω]
    exact summable_wavePacket_harmonic (by norm_num) (b₀ i)
  have hb (i : AngularIndex N) (l : Harm) : 0 ≤ b i l := div_nonneg (hb₀ i) (by positivity)
  let CA : ℝ := (2 * Real.pi) ^ 2 * 27 ^ 2 * G ^ 2 * ∑ i, ∑' l : Harm, b i l
  have hCA : 0 ≤ CA := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => tsum_nonneg fun l => hb i l)
  let CB : ℝ := 3 * 27 ^ 3 * (2 * Real.pi) ^ 3 * G ^ 2 *
    ∑ i, (1 + |((angularLabel N i).1 : ℝ)| + |((angularLabel N i).2 : ℝ)|) *
      ∑' l : Harm, ω[l.1] * b i l
  let R₂ : ℝ := B₂ * (∑ i, (1 + |angularTemporal N i|) * ∑' l : Harm, ω[l.1] * b i l) * G ^ 2
  have hR₂ : 0 ≤ R₂ := mul_nonneg (mul_nonneg hB₂ (Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (tsum_nonneg fun l => mul_nonneg (by positivity) (hb i l))))
    (sq_nonneg _)
  refine ⟨max CA CB, hCA.trans (le_max_left _ _), R₁ + 2 * R₂, by positivity, ?_⟩
  intro ε hε a ha d R₀ hd hR₀ hmetric c hc hone
  let η : ℝ := ε ^ (7 / 8 : ℝ)
  have hη : 0 ≤ η := Real.rpow_nonneg hε.1 _
  have hη₁ : η ≤ 1 := Real.rpow_le_one hε.1 hε.2 (by norm_num)
  let M (i : AngularIndex N) (l : Harm) : End := wavePacketMiddleAt N Λ σ J a i l
  have hM (i : AngularIndex N) (l : Harm) : WavePacketMiddleGains (M i l) (b i l) := by
    have h := hgain l.1 (angularRadial N Λ i) (angularWaveVector N Λ i).1
      (angularWaveVector N Λ i).2 σ (hJ.range i) (hJ.temperate i) (hJ.quotient i)
      (hJ.nonneg_L i) (hJ.nonneg_J i) (hJ.jets_L i) (hJ.jets_J i) (ha.temperate i l _)
      (q := q i / ω[l.1] ^ 4) (fun j hj y => ha.modulated_jets hη₁ i l j hj y)
    rwa [← mul_div_assoc] at h
  have hadj (i : AngularIndex N) (l : Harm) (u v : S) :
      ⟪e (M i l u), e v⟫_ℂ = ⟪e u, e (M i (wavePacketOpposite l) v)⟫_ℂ :=
    inner_wavePacketMiddle l.1 _ _ _ σ (hJ.temperate i) (hJ.quotient i) (ha.temperate i l _)
      (ha.temperate i (wavePacketOpposite l) _) (ha.opposite i l) u v
  have hct := hc.temperate
  have hcs : tsupport (fun y => (c y : ℂ)) = tsupport c := IsWavePacketCutoff.tsupport_eq c
  obtain ⟨A, D', hAn, hAD, hAs, hAl, hAr, hAf⟩ := htest M b hM hbs hadj hct
    (fun y => Complex.conj_ofReal _) hη hη₁ (hc.low_jets hG hη₁) hc.jets hd hR₀
    (fun y hy => hc.angular y (hcs ▸ hy))
  refine ⟨A, D', fun θ => (hAn θ).trans (le_max_left _ _), hAD, hAs,
    fun θ w hw => hAl θ w (by rwa [hcs]), hAr.mono (le_max_right _ _), fun θ f u hcut => ?_⟩
  obtain ⟨-, h₁⟩ := hAf θ f u hcut
  have h₂ := hform ε hε a ha θ (CM (fun y => (c y : ℂ)) u)
  have hint : ∫ y, (wavePacketWave N Λ a θ y).re * ‖CM (fun y => (c y : ℂ)) u y‖ ^ 2 =
      ∫ y, (wavePacketWave N Λ a θ y).re * ‖u y‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : ∀ i l, a i l y = 0
    · rw [wavePacketWave_eq_zero θ hy, Complex.zero_re, zero_mul, zero_mul]
    · push Not at hy
      obtain ⟨i, l, hil⟩ := hy
      rw [SchwartzMap.smulLeftCLM_apply_apply hct, hone i l y hil, Complex.ofReal_one, one_smul]
  rw [hint] at h₂
  have hu := hc.norm_le u
  have h₃ : (10 * |σ| * cW / Real.sqrt N + R₁ * η) * ‖e (CM (fun y => (c y : ℂ)) u)‖ ^ 2 ≤
      (10 * |σ| * cW / Real.sqrt N + R₁ * η) * ‖e u‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity)
  have h₄ : R₂ * (η + (R₀ ^ 2)⁻¹ * (1 + d) ^ 2) * ‖e u‖ ^ 2 ≤ R₂ * (2 * η) * ‖e u‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hR₂) (sq_nonneg _)
    linarith only [hmetric]
  have key (x y z F : ℝ) : |x - y + z| ≤ |x - y - F| + |F + z| := by
    refine (le_of_eq (congrArg _ ?_)).trans (abs_add_le _ _)
    ring
  refine (key _ _ _ _).trans ((add_le_add h₁ h₂).trans ((add_le_add h₄ h₃).trans_eq ?_))
  change _ = (10 * |σ| * cW / Real.sqrt N + (R₁ + 2 * R₂) * η) * ‖e u‖ ^ 2
  ring

end NLW
