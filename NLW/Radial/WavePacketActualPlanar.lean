module

public import NLW.Radial.WavePacketActualWave
public import NLW.Radial.WavePacketActualForm
public import NLW.Radial.JoinedConeRemainder

import all NLW.Radial.JoinedWavePremise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The planar wave test for general incident amplitudes

Lemma 5.5, step 2 of the proof, (5.33) and (5.34). For the slow amplitudes of one chart, the sum of
the flat commutators of the middle multipliers is `-2σ` times the quadratic form of the waves `W`,
up to the leading defect `10 |σ| cW / √N` and an error of the slow scale, under the hypotheses of
`exists_wavePacketCone_form`.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace NNReal SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "e" => shellWaveEmbedding
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Harm" => {l : ℤ // l ≠ 0}
local notation "ω[" l "]" => (1 + |(l : ℝ)|)

/-- The middle multiplier of the harmonic `l` of the direction `i`. -/
@[expose] noncomputable def wavePacketMiddleAt (N : ℕ) (Λ σ : ℝ) (J : AngularIndex N → Space → ℝ)
    (a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ) (i : AngularIndex N)
    (l : {l : ℤ // l ≠ 0}) : Module.End ℂ 𝓢(Space, ℂ) :=
  wavePacketMiddle l.1 (angularRadial N Λ i) (angularWaveVector N Λ i).1
    (angularWaveVector N Λ i).2 σ (J i) (a i l)

private theorem wavePacketCommutator_smul (c : ℂ) (M K : End) (t : ℂ) :
    wavePacketCommutator (c • M) K t = c • wavePacketCommutator M K t := by
  simp only [wavePacketCommutator, waveSpatialDifference, mul_smul_comm, smul_mul_assoc,
    smul_sub, smul_comm c]

private theorem wavePacketTime_eq (N : ℕ) (i : AngularIndex N) (l : ℤ) :
    wavePacketTime N i l = Complex.I * ((l * angularTemporal N i : ℝ) : ℂ) := by
  rw [wavePacketTime, mul_comm (angularTemporal N i), mul_comm Complex.I]

/-- The symbols of the separated cones of one angular construction: cutoffs `J` and
quotients of `1 - J` by `waveShiftDenominator`, of orders zero and minus two. They are fixed before the
amplitudes. -/
structure IsWavePacketCone (N : ℕ) (Λ : ℝ) (J : AngularIndex N → Space → ℝ)
    (CL CJ : AngularIndex N → ℝ) : Prop where
  range : ∀ i ξ, J i ξ ∈ Icc (0 : ℝ) 1
  temperate : ∀ i, (Complex.ofReal ∘ J i).HasTemperateGrowth
  quotient : ∀ i, (waveCancellationQuotient (angularRadial N Λ i) (angularWaveVector N Λ i).1
    (angularWaveVector N Λ i).2 (J i)).HasTemperateGrowth
  nonneg_L : ∀ i, 0 ≤ CL i
  nonneg_J : ∀ i, 0 ≤ CJ i
  jets_L : ∀ i, ∀ j ≤ 3, ∀ ξ : Space, ‖iteratedFDeriv ℝ j (waveCancellationQuotient
    (angularRadial N Λ i) (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2 (J i)) ξ‖ ≤
      CL i * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (-2 - (j : ℝ))
  jets_J : ∀ i, ∀ j ≤ 3, ∀ ξ : Space, ‖iteratedFDeriv ℝ j (fun ξ => 1 + (J i ξ : ℂ)) ξ‖ ≤
      CJ i * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (0 - (j : ℝ))

private theorem exists_wavePacket_cutoff_jets {J : Space → ℝ} (hJ : ContDiff ℝ ∞ J)
    (hb : ∀ ξ, J ξ ∈ Icc (0 : ℝ) 1)
    (h : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ξ, ‖iteratedFDeriv ℝ j J ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(j : ℝ))) :
    ∃ C ≥ (0 : ℝ), ∀ j ≤ 3, ∀ ξ : Space, ‖iteratedFDeriv ℝ j (fun ξ => 1 + (J ξ : ℂ)) ξ‖ ≤
      C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (0 - (j : ℝ)) := by
  choose C hC hj using h
  refine ⟨2 + ∑ j ∈ Finset.range 4, C j,
    add_nonneg zero_le_two (Finset.sum_nonneg fun j _ => (hC j).le), fun j hj₃ ξ => ?_⟩
  have hw : 0 < Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsum : C j ≤ ∑ j ∈ Finset.range 4, C j :=
    Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_range.mpr (by omega))
  have hCs : 0 ≤ ∑ j ∈ Finset.range 4, C j := (hC j).le.trans hsum
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_real, Real.norm_of_nonneg (hb ξ).1]
    linarith only [(hb ξ).2, hCs]
  · have h₁ : iteratedFDeriv ℝ j (fun ξ => 1 + (J ξ : ℂ)) ξ =
        iteratedFDeriv ℝ j (Complex.ofRealLI ∘ J) ξ := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
      have hd : fderiv ℝ (fun ξ => 1 + (J ξ : ℂ)) = fderiv ℝ (Complex.ofRealLI ∘ J) := by
        funext x
        exact fderiv_const_add _
      ext v
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, hd]
    rw [h₁, Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hJ.contDiffAt.of_le (by simp)) le_rfl]
    refine (hj j ξ).trans ?_
    rw [zero_sub]
    refine mul_le_mul (hsum.trans (le_add_of_nonneg_left zero_le_two)) ?_ (by positivity)
      (add_nonneg zero_le_two hCs)
    refine Real.rpow_le_rpow_of_nonpos hw ?_ (neg_nonpos.mpr (Nat.cast_nonneg j))
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith only [norm_nonneg ξ, show (1 + ‖ξ‖) ^ 2 = 1 + ‖ξ‖ ^ 2 + 2 * ‖ξ‖ by ring]

/-- Lemma 5.5, steps 2 and 3 of the proof, (5.34) and (5.35): the cone symbols are chosen from the
angular construction `N`, `Λ` alone, before `σ`, and the sum of the flat commutators at the torus
phase `θ` is `-2σ` times the form of the waves, up to `10 |σ| cW / √N` and an error of the slow
scale. The constant `R` may depend on the angular construction, on `σ` and on the amplitude
constants `D` and `cW`; it is uniform in `ε`, the amplitudes, `θ` and the input. -/
theorem exists_wavePacketCone_form {N : ℕ} {Λ : ℝ} (hN : 1 ≤ N) (hΛ : 0 < Λ) :
    ∃ (J : AngularIndex N → Space → ℝ) (CL CJ : AngularIndex N → ℝ),
      IsWavePacketCone N Λ J CL CJ ∧ ∀ σ : ℝ, ∀ D ≥ (0 : ℝ), ∀ cW ≥ (0 : ℝ), ∃ R ≥ (0 : ℝ),
      ∀ ε ∈ Icc (0 : ℝ) 1, ∀ a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ,
        IsWavePacketAmplitude N Λ D cW (ε ^ (7 / 8 : ℝ)) a → ∀ (θ : OuterTorus) (v : S),
        |(∑ i, ∑' l : Harm, ballTimeCharacter (l.1 • angularLabel N i) θ *
            ⟪e v, e (wavePacketCommutator (wavePacketMiddleAt N Λ σ J a i l) wavePacketK
              (wavePacketTime N i l.1) v)⟫_ℂ).re +
          2 * σ * ∫ y, (wavePacketWave N Λ a θ y).re * ‖v y‖ ^ 2| ≤
        (10 * |σ| * cW / Real.sqrt N + R * ε ^ (7 / 8 : ℝ)) * ‖e v‖ ^ 2 := by
  let s := angularRadial N Λ
  let k := angularWaveVector N Λ
  obtain ⟨card, hs, hd, hk, hsep⟩ := joinedActualWave_incident_cone_data hN hΛ
  -- the geometry of the cones does not involve `σ`
  obtain ⟨rad, hrad, hgap⟩ :=
    exists_wave_shift_ball_radius (fun i => (k i).1) (fun i => (k i).2) hk
  obtain ⟨_, J, _, hgeom, -, hsupport, -, hsymbol⟩ :=
    exists_wave_shift_cutoffs s (fun i => (k i).1) (fun i => (k i).2) hsep hrad
  choose hJ _ hmeas hJb habs _ _ _ hline _ using hgeom
  choose hLreal hJs hLs hJt hLt using hsymbol
  have hL (i : AngularIndex N) :
      ContDiff ℝ ∞ (waveCancellationQuotient (s i) (k i).1 (k i).2 (J i)) :=
    Complex.ofRealCLM.contDiff.comp (hLreal i)
  choose CL hCL hLo using fun i => exists_complex_symbol_bound_of_real (hLreal i)
    (by norm_num : (-2 : ℝ) ≤ 0) (hLs i)
  have hdisj : (↑(Finset.univ : Finset (AngularIndex N)) : Set (AngularIndex N)).PairwiseDisjoint
      (fun i => Function.support (J i) ∩ (Metric.closedBall (0 : Space) rad)ᶜ) := by
    intro i _ j _ hij
    have hsub (m : AngularIndex N) : Function.support (J m) ∩ (Metric.closedBall (0 : Space) rad)ᶜ ⊆
        tsupport (J m) ∩ {ξ | rad ≤ ‖ξ‖} := fun ξ hξ =>
      ⟨subset_closure hξ.1, (lt_of_not_ge fun hle =>
        hξ.2 (mem_closedBall_zero_iff.2 hle)).le⟩
    exact (hsupport hij).mono (hsub i) (hsub j)
  choose CJ hCJ hJj using fun i => exists_wavePacket_cutoff_jets (hJ i) (hJb i) (hJs i)
  refine ⟨J, CL, CJ, ⟨hJb, hJt, hLt, hCL, hCJ, hLo, hJj⟩, fun σ D hD cW hcW => ?_⟩
  obtain ⟨K, hK, hcancel⟩ := exists_norm_sum_wave_cancellation_le
    (Finset.univ : Finset (AngularIndex N)) (angularTemporal N) s (fun i => (k i).1)
    (fun i => (k i).2) σ J hJ hJb hJt hJs hL hLt hs hd hline CL hCL hLo
  obtain ⟨Kball, hKb, hform⟩ := exists_norm_sum_inner_wave_cone_le
    (Finset.univ : Finset (AngularIndex N)) N (by omega)
    (by simpa only [Finset.card_univ] using card) s (fun i => (k i).1) (fun i => (k i).2) hrad
    (fun i _ => hgap i) J hmeas habs hdisj
  let Z : ℝ := ∑' l : Harm, 1 / ω[l.1] ^ 2
  let R₁ : ℝ := (∑ i, K i * D) * Z
  let Q₁ : ℝ := Kball * ∑ i, |s i| * D
  have hZ : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  have hR₁ : 0 ≤ R₁ := mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hK i) hD) hZ
  have hQ₁ : 0 ≤ Q₁ := mul_nonneg hKb (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) hD)
  refine ⟨R₁ + 2 * |σ| * Q₁, by positivity, fun ε hε a ha θ v => ?_⟩
  let η : ℝ := ε ^ (7 / 8 : ℝ)
  have hη : 0 ≤ η := Real.rpow_nonneg hε.1 _
  let aθ := wavePacketTwist a θ
  have hω (l : Harm) : 1 ≤ ω[l.1] := le_add_of_nonneg_right (abs_nonneg _)
  let b (_ : AngularIndex N) (l : Harm) : ℝ := D / ω[l.1] ^ 9
  have hb (i : AngularIndex N) (l : Harm) (y : Space) : ‖aθ i l y‖ ≤ b i l :=
    (norm_wavePacketTwist a θ i l y).trans_le (ha.size i l y)
  let b' (i : AngularIndex N) (l : Harm) : ℝ≥0 := ⟨|s i| * D / ω[l.1] ^ 8, by positivity⟩
  have hb' (i : AngularIndex N) (l : Harm) (y : Space) :
      ‖waveShiftRadialFactor l.1 (s i) * aθ i l y‖ ≤ b' i l := by
    rw [norm_mul]
    refine (mul_le_mul (norm_waveShiftRadialFactor_le (s i) l.1) (hb i l y) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    change |s i| * ω[l.1] * (D / ω[l.1] ^ 9) = |s i| * D / ω[l.1] ^ 8
    field_simp
  have hsb' (i : AngularIndex N) : Summable fun l => (b' i l : ℝ) :=
    summable_wavePacket_harmonic (by norm_num) (|s i| * D)
  have hjet (i : AngularIndex N) (l : Harm) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 12) (y : Space) :
      ‖iteratedFDeriv ℝ j (aθ i l) y‖ ≤ (η * D) / ω[l.1] ^ 5 :=
    (ha.twist_jets θ i l j hj hj' y).trans (div_le_div_of_nonneg_left (mul_nonneg hη hD)
      (by positivity) (pow_le_pow_right₀ (hω l) (by norm_num)))
  obtain ⟨C, hsum, hcore, hnorm⟩ := hcancel hε.1 aθ (ha.twist_smooth θ) (ha.twist_compact θ)
    (fun _ => D) (fun _ => hD) hjet b hb b' hb' (fun i _ => hsb' i)
  let Q (i : AngularIndex N) : Op := l2FourierCutoffCLM (J i) (hJ i).continuous.measurable
    (abs_wave_cutoff_le (hJb i))
  let W (i : AngularIndex N) : Op := ∑' l : Harm,
    modulatedCoefficientL2 (waveShiftFrequency l.1 (s i) (k i).1 (k i).2)
      (fun y => waveShiftRadialFactor l.1 (s i) * aθ i l y)
      (measurable_const.mul (ha.twist_smooth θ i l).continuous.measurable) (hb' i l)
  have hproj' : ‖∑ i, ⟪Q i (W i (Q i (e v))), e v⟫_ℂ‖ ≤
      (5 * cW / Real.sqrt N + η * Q₁) * ‖e v‖ ^ 2 :=
    hform hε.1 aθ (ha.twist_smooth θ) (fun _ => D) (fun _ => hD)
      (fun i _ l y => by
        simpa only [norm_iteratedFDeriv_one] using hjet i l 1 le_rfl (by decide) y)
      b' hb' (fun i _ => hsb' i) cW hcW (fun i _ y => ha.wave i θ y) (e v)
  -- the harmonics act by the flat commutator
  have hC (i : AngularIndex N) (l : Harm) : ballTimeCharacter (l.1 • angularLabel N i) θ *
      ⟪e v, e (wavePacketCommutator (wavePacketMiddleAt N Λ σ J a i l) wavePacketK
        (wavePacketTime N i l.1) v)⟫_ℂ = ⟪e v, C i l (e v)⟫_ℂ := by
    have h₁ := wavePacketMiddle_commutator_toLp (ha.twist_smooth θ i l) (ha.twist_compact θ i l)
      (hb i l) l.1 (angularTemporal N i) (s i) (k i).1 (k i).2 σ (hJt i) (hLt i)
      (hL i).continuous.measurable (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) (hCL i)
        (hLo i)) (measurable_of_temperate_symbol
          ((Function.HasTemperateGrowth.const (1 : ℂ)).add (hJt i)))
      (norm_wave_add_cutoff_le (hJb i)) v
    have h₂ : wavePacketMiddle l.1 (s i) (k i).1 (k i).2 σ (J i) (aθ i l) =
        ballTimeCharacter (l.1 • angularLabel N i) θ • wavePacketMiddleAt N Λ σ J a i l :=
      wavePacketMiddle_smul l.1 (s i) (k i).1 (k i).2 σ (J i) _ (ha.temperate i l _)
    have h₃ : C i l (e v) = ballTimeCharacter (l.1 • angularLabel N i) θ •
        e (wavePacketCommutator (wavePacketMiddleAt N Λ σ J a i l) wavePacketK
          (wavePacketTime N i l.1) v) := by
      refine (hcore i l v).trans (h₁.symm.trans ?_)
      rw [← map_smul]
      refine congrArg e ?_
      rw [h₂, ← wavePacketTime_eq]
      exact congrArg (fun T : End => T v) (wavePacketCommutator_smul _ _ _ _)
    rw [h₃, inner_smul_right]
  let T : Op := ∑ i, ∑' l : Harm, C i l
  let G : Op := T - ((-2 * σ : ℝ) : ℂ) • ∑ i, (W i - Q i * W i * Q i)
  have hG : ‖G‖ ≤ R₁ * η := by
    refine hnorm.trans_eq ?_
    dsimp only [R₁, Z, η]
    ring
  have hT : (∑ i, ∑' l : Harm, ballTimeCharacter (l.1 • angularLabel N i) θ *
      ⟪e v, e (wavePacketCommutator (wavePacketMiddleAt N Λ σ J a i l) wavePacketK
        (wavePacketTime N i l.1) v)⟫_ℂ) = ⟪e v, T (e v)⟫_ℂ := by
    simp only [T, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (tsum_congr (hC i)).trans ?_
    exact (((innerSL ℂ (e v)).comp (ContinuousLinearMap.apply ℂ L² (e v))).map_tsum
      (hsum i (Finset.mem_univ i))).symm
  have hW (i : AngularIndex N) :
      Integrable (fun y => (wavePacketDirectionWave N Λ a θ i y).re * ‖v y‖ ^ 2) ∧
      (⟪W i (e v), e v⟫_ℂ).re = ∫ y, (wavePacketDirectionWave N Λ a θ i y).re * ‖v y‖ ^ 2 := by
    obtain ⟨hi, hr⟩ := re_inner_tsum_modulatedCoefficientL2
      (fun l : Harm => waveShiftFrequency l.1 (s i) (k i).1 (k i).2)
      (fun l y => waveShiftRadialFactor l.1 (s i) * aθ i l y)
      (fun l => continuous_const.mul (ha.twist_smooth θ i l).continuous) (b' i) (hb' i) (hsb' i)
      (e v)
    have hae : ∀ᵐ y, (∑' l : Harm, waveShiftRadialFactor l.1 (s i) * aθ i l y *
        l2ModulationPhase (waveShiftFrequency l.1 (s i) (k i).1 (k i).2) y).re *
          ‖(e v : L²) y‖ ^ 2 = (wavePacketDirectionWave N Λ a θ i y).re * ‖v y‖ ^ 2 := by
      filter_upwards [v.coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0) volume] with y hy
      rw [show (e v : L²) y = v y from hy]
      rfl
    exact ⟨hi.congr hae, hr.trans (integral_congr_ae hae)⟩
  have hWs : ∫ y, (wavePacketWave N Λ a θ y).re * ‖v y‖ ^ 2 = ∑ i, (⟪e v, W i (e v)⟫_ℂ).re := by
    have h₁ (i : AngularIndex N) : (⟪e v, W i (e v)⟫_ℂ).re =
        ∫ y, (wavePacketDirectionWave N Λ a θ i y).re * ‖v y‖ ^ 2 :=
      (inner_re_symm (𝕜 := ℂ) _ _).trans (hW i).2
    simp only [h₁]
    rw [← integral_finsetSum _ fun i _ => (hW i).1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change (∑ i, wavePacketDirectionWave N Λ a θ i y).re * ‖v y‖ ^ 2 = _
    rw [Complex.re_sum, Finset.sum_mul]
  have hTG : (⟪e v, T (e v)⟫_ℂ).re + 2 * σ * (∑ i, (⟪e v, W i (e v)⟫_ℂ).re) =
      (⟪e v, G (e v)⟫_ℂ).re + 2 * σ * (∑ i, ⟪Q i (W i (Q i (e v))), e v⟫_ℂ).re := by
    have h₁ : T = G + ((-2 * σ : ℝ) : ℂ) • ∑ i, (W i - Q i * W i * Q i) :=
      (sub_add_cancel _ _).symm
    have h₂ : (⟪e v, T (e v)⟫_ℂ).re = (⟪e v, G (e v)⟫_ℂ).re + (-2 * σ) *
        ∑ i, ((⟪e v, W i (e v)⟫_ℂ).re - (⟪Q i (W i (Q i (e v))), e v⟫_ℂ).re) := by
      rw [h₁, add_apply, inner_add_right, Complex.add_re, smul_apply, inner_smul_right,
        Complex.re_ofReal_mul, sum_apply, inner_sum, Complex.re_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_apply, inner_sub_right, Complex.sub_re]
      exact congrArg _ (inner_re_symm (𝕜 := ℂ) _ _)
    rw [h₂, Complex.re_sum, Finset.sum_sub_distrib]
    ring
  rw [hT, hWs, hTG]
  have hGv : |(⟪e v, G (e v)⟫_ℂ).re| ≤ R₁ * η * ‖e v‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc
      _ ≤ ‖e v‖ * (R₁ * η * ‖e v‖) := mul_le_mul_of_nonneg_left
        ((G.le_opNorm _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have hQv : |2 * σ * (∑ i, ⟪Q i (W i (Q i (e v))), e v⟫_ℂ).re| ≤
      2 * |σ| * ((5 * cW / Real.sqrt N + η * Q₁) * ‖e v‖ ^ 2) := by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hproj') (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add hGv hQv).trans_eq ?_)
  change _ = (10 * |σ| * cW / Real.sqrt N + (R₁ + 2 * |σ| * Q₁) * η) * ‖e v‖ ^ 2
  ring

end NLW
