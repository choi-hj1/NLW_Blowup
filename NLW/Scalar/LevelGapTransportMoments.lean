module

public import NLW.Scalar.LevelGapTransportErrorBounds
public import NLW.Scalar.LevelGapDriftPairing
public import NLW.Scalar.LevelGapPhysicalFactors

import all NLW.Scalar.LevelGapSymbolCurves

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Drift moments for the level-gap transport commutator

Proof of Lemma 9.4 (scalar level gap). The transport-commutator cost
`exists_level_gap_transport_commutator_cost` asks for order-five moments of the drift product
uniformly in time and for high moments with the exponent `H⁻¹ ^ (j + 5)`. Neither is supplied as
stated: the uniform drift jets of order three give only order-one Fourier moments, and the amplitude
envelope `exists_level_gap_shift_envelope_low_high` has its order-`2 m + 5` moment at the exponent
`H⁻¹ ^ (m + 5)`, which loses `H⁻¹ ^ (5 / 2)` against the drift product of order `2 m + 10`.

This module restates the cost with hypotheses those modules supply:
* seven uniform drift jets (instead of three) give the uniform order-five drift
  moment, via `GraphAdjointGlobalJets.exists_level_shift_moments_sub_const`;
* the full high jets give drift moments of order `k` at `H ^ (-(k + 2) / 2)`;
* the drift product moment is split, one factor at a time
  (`level_pair_shift_moment_le`), so that only the envelope's own low and high
  moments enter;
* the separated order is taken as `2 m` with `m = 4 n + 45`, which converts the
  envelope exponent `H⁻¹ ^ (m + 5)` into the required square `(H ^ (2 n + 20)) ^ 2`;
* the covector Lipschitz bound `hlip` is proved from the linearity of the
  shift amplitude in the covector (`norm_levelGapShiftAmplitude_sub_le`), given
  jet bounds of the covector increments of the physical profile.

Not proved here: the seven uniform drift jets (the realized costs use three),
and the spatial jet bounds of the physical profile and of its covector
increments; these remain hypotheses of
`exists_level_gap_transport_commutator_cost_of_profile_jets`. -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- Global jets of a given order give global jets of every lower order. -/
theorem GraphAdjointGlobalJets.of_le {t₀ : ℝ} {ρ : ℝ → ℝ} {M N : WithTop ℕ} {f : ST → ℝ}
    (hf : GraphAdjointGlobalJets t₀ ρ N f) (hMN : M ≤ N) :
    GraphAdjointGlobalJets t₀ ρ M f := by
  obtain ⟨C, hC, hb⟩ := hf.bounds
  exact ⟨hf.smooth, C, hC, fun n hn ↦ hb n (hn.trans hMN)⟩

/-- The Japanese bracket is at most `1 + ‖z‖`. -/
theorem japaneseBracket_le_one_add_norm' (z : Space) : japaneseBracket z ≤ 1 + ‖z‖ := by
  unfold japaneseBracket
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg z]

/-- The drift density moment against `(1 + ‖z‖) ^ n` is bounded by the
Fourier moments of the three coefficient slices. -/
theorem levelGapDriftDensity_one_add_pow_integral_le {B : Fin 3 → ST → ℝ} {t : ℝ} {n : ℕ}
    {b : Fin 3 → ℝ}
    (hi : ∀ i, Integrable (fun q ↦ japaneseBracket q ^ n *
      ‖𝓕 (fun x : Space ↦ ((B i (t, x) - 0 : ℝ) : ℂ)) q‖))
    (hb : ∀ i, (∫ q, japaneseBracket q ^ n *
      ‖𝓕 (fun x : Space ↦ ((B i (t, x) - 0 : ℝ) : ℂ)) q‖) ≤ b i)
    (hD : Integrable (fun z ↦ levelGapDriftDensity B t z * (1 + ‖z‖) ^ n)) :
    (∫ z, levelGapDriftDensity B t z * (1 + ‖z‖) ^ n) ≤ 2 ^ n * (2 * Real.pi * ∑ i, b i) := by
  set v : Fin 3 → Space → ℂ := fun i ↦ 𝓕 (fun x : Space ↦ ((B i (t, x) - 0 : ℝ) : ℂ)) with hv
  have hDv (z : Space) : levelGapDriftDensity B t z = 2 * Real.pi * ∑ i, ‖v i z‖ := by
    simp only [levelGapDriftDensity, hv, sub_zero]
  let G (z : Space) : ℝ := 2 ^ n * (2 * Real.pi * ∑ i, japaneseBracket z ^ n * ‖v i z‖)
  have hG : Integrable G :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hi i).const_mul _).const_mul _
  have hpt (z : Space) : levelGapDriftDensity B t z * (1 + ‖z‖) ^ n ≤ G z := by
    have h₁ : (1 + ‖z‖) ^ n ≤ 2 ^ n * japaneseBracket z ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by linarith [one_le_japaneseBracket z, norm_le_japaneseBracket z]) n
    have hs : 0 ≤ 2 * Real.pi * ∑ i, ‖v i z‖ := by positivity
    rw [hDv]
    calc
      _ ≤ (2 * Real.pi * ∑ i, ‖v i z‖) * (2 ^ n * japaneseBracket z ^ n) :=
        mul_le_mul_of_nonneg_left h₁ hs
      _ = G z := by
        simp only [G, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  calc
    _ ≤ ∫ z, G z := integral_mono hD hG hpt
    _ = 2 ^ n * (2 * Real.pi * ∑ i, ∫ z, japaneseBracket z ^ n * ‖v i z‖) := by
      simp only [G]
      rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ ↦ hi i]
    _ ≤ _ := by
      gcongr with i
      exact hb i

/-- Compare (9.3), for Lemma 9.4 (scalar level gap), drift moments. Seven uniform drift jets and the
full high jets give, uniformly on the time tail, a bound for the order-five drift moment and bounds
of order `H ^ (-(k + 2) / 2)` for the order-`k` moments. -/
theorem exists_levelGapDriftDensity_moment_bounds
    {t₀ h δ : ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) (hExt : ∀ i t y, y ∉ S → B i (t, y) = 0)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 7 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀
      (fun t ↦ sourceScheduleScale h δ t ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hH : ∀ t > t₀, sourceScheduleScale h δ t ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) :
    ∃ c₀ : ℝ, ∃ c : ℕ → ℝ, 0 ≤ c₀ ∧ (∀ k, 0 ≤ c k) ∧ ∀ t > t₀,
      (∫ z, levelGapDriftDensity B t z * (1 + ‖z‖) ^ 5) ≤ c₀ ∧
      ∀ k : ℕ, (∫ z, levelGapDriftDensity B t z * (1 + ‖z‖) ^ k) ≤
        c k * sourceScheduleScale h δ t ^ (-(((k + 2 : ℕ) : ℝ) / 2)) := by
  have hm := fun i ↦ (hlow i).exists_level_shift_moments_sub_const hS (c := 0)
    (fun s x hx ↦ hExt i s x hx) (hhigh i) hH
  dsimp only at hm
  choose C₀ C hC₀ hC hlo hfull _ using hm
  obtain ⟨bs, hbs, -⟩ := exists_levelGapDriftDensity_slices hB
    (fun j t ↦ HasCompactSupport.intro hS (fun y hy ↦ hExt j t y hy))
  refine ⟨2 ^ 5 * (2 * Real.pi * ∑ i, C₀ i 5),
    fun k ↦ 2 ^ k * (2 * Real.pi * ∑ i, C i k),
    mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ hC₀ i 5)),
    fun k ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ hC i k)), fun t ht ↦ ⟨?_, fun k ↦ ?_⟩⟩
  · exact levelGapDriftDensity_one_add_pow_integral_le (fun i ↦ (hfull i t ht 5).1)
      (fun i ↦ hlo i 5 (by norm_num) t ht)
      (integrable_levelGapDriftDensity_one_add_pow (bs t) (hbs t) 5)
  · have hp : 0 ≤ sourceScheduleScale h δ t ^ (-(((k + 2 : ℕ) : ℝ) / 2)) :=
      Real.rpow_nonneg (hH t ht).1.le _
    refine (levelGapDriftDensity_one_add_pow_integral_le (fun i ↦ (hfull i t ht k).1)
      (fun i ↦ (hfull i t ht k).2)
      (integrable_levelGapDriftDensity_one_add_pow (bs t) (hbs t) k)).trans_eq ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Proof of Lemma 9.4 (scalar level gap), split drift-product moment. The order-`k` moment of the
drift product `A p.1 * D p.2 * (1 + ‖p.1‖ + ‖p.2‖) ^ 5` puts the whole order on one factor at a
time, so it costs the order-`k + 5` moment of each factor against the order-five moment of the
other. -/
theorem level_gap_drift_pair_moment_le {A D : Space → ℝ}
    (hAm : Measurable A) (hDm : Measurable D) (hA : ∀ z, 0 ≤ A z) (hD : ∀ z, 0 ≤ D z)
    (k : ℕ)
    (hA5 : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ)
    (hAk : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (k + 5)) Σ)
    (hD5 : Integrable (fun z ↦ D z * (1 + ‖z‖) ^ 5))
    (hDk : Integrable (fun z ↦ D z * (1 + ‖z‖) ^ (k + 5))) :
    Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ k *
      (A p.1 * D p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)) (Σ.prod volume) ∧
    (∫ p, (‖p.1‖ + ‖p.2‖) ^ k * (A p.1 * D p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)
        ∂(Σ.prod volume)) ≤
      2 ^ k * ((∫ z, A z * (1 + ‖z‖) ^ (k + 5) ∂Σ) * (∫ z, D z * (1 + ‖z‖) ^ 5) +
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) * ∫ z, D z * (1 + ‖z‖) ^ (k + 5)) := by
  let f (z : Space) := A z * (1 + ‖z‖) ^ 5
  let g (z : Space) := D z * (1 + ‖z‖) ^ 5
  have hw : Measurable (fun z : Space ↦ (1 + ‖z‖) ^ 5) :=
    (measurable_const.add measurable_norm).pow_const 5
  have hf : Measurable f := hAm.mul hw
  have hg : Measurable g := hDm.mul hw
  have hf₀ (z : Space) : 0 ≤ f z := mul_nonneg (hA z) (by positivity)
  have hg₀ (z : Space) : 0 ≤ g z := mul_nonneg (hD z) (by positivity)
  have hbr {X : Space → ℝ} (hX : ∀ z, 0 ≤ X z) (z : Space) :
      japaneseBracket z ^ k * (X z * (1 + ‖z‖) ^ 5) ≤ X z * (1 + ‖z‖) ^ (k + 5) := by
    have h₁ : japaneseBracket z ^ k ≤ (1 + ‖z‖) ^ k :=
      pow_le_pow_left₀ (japaneseBracket_pos z).le (japaneseBracket_le_one_add_norm' z) k
    calc
      _ ≤ (1 + ‖z‖) ^ k * (X z * (1 + ‖z‖) ^ 5) :=
        mul_le_mul_of_nonneg_right h₁ (mul_nonneg (hX z) (by positivity))
      _ = _ := by rw [pow_add]; ring
  have hmk {X : Space → ℝ} (hXm : Measurable X) (hX : ∀ z, 0 ≤ X z) {μ : Measure Space}
      (hXi : Integrable (fun z ↦ X z * (1 + ‖z‖) ^ (k + 5)) μ) :
      Integrable (fun z ↦ japaneseBracket z ^ k * (X z * (1 + ‖z‖) ^ 5)) μ ∧
        (∫ z, japaneseBracket z ^ k * (X z * (1 + ‖z‖) ^ 5) ∂μ) ≤
          ∫ z, X z * (1 + ‖z‖) ^ (k + 5) ∂μ := by
    have hm : Measurable (fun z ↦ japaneseBracket z ^ k * (X z * (1 + ‖z‖) ^ 5)) :=
      ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.pow_const k).mul
        (hXm.mul hw)
    have hi := hXi.mono' hm.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le k)
        (mul_nonneg (hX z) (by positivity)))]
      exact hbr hX z)
    exact ⟨hi, integral_mono hi hXi (hbr hX)⟩
  obtain ⟨hfk, hfk'⟩ := hmk hAm hA hAk
  obtain ⟨hgk, hgk'⟩ := hmk hDm hD hDk
  obtain ⟨hFi, hF⟩ := level_pair_shift_moment_le (μ := Σ) (ν := volume) hf hg hf₀ hg₀ k
    hA5 hD5 hfk hgk
  have hle (p : Space × Space) : (‖p.1‖ + ‖p.2‖) ^ k *
      (A p.1 * D p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) ≤
      (‖p.1‖ + ‖p.2‖) ^ k * f p.1 * g p.2 := by
    have ha := norm_nonneg p.1
    have hb := norm_nonneg p.2
    have h₃ : 1 + (‖p.1‖ + ‖p.2‖) ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
      nlinarith [mul_nonneg ha hb]
    have h₅ : (1 + (‖p.1‖ + ‖p.2‖)) ^ 5 ≤ (1 + ‖p.1‖) ^ 5 * (1 + ‖p.2‖) ^ 5 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h₃ 5
    have hAD : 0 ≤ (‖p.1‖ + ‖p.2‖) ^ k * (A p.1 * D p.2) :=
      mul_nonneg (by positivity) (mul_nonneg (hA _) (hD _))
    calc
      _ = (‖p.1‖ + ‖p.2‖) ^ k * (A p.1 * D p.2) * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5 := by ring
      _ ≤ (‖p.1‖ + ‖p.2‖) ^ k * (A p.1 * D p.2) * ((1 + ‖p.1‖) ^ 5 * (1 + ‖p.2‖) ^ 5) :=
        mul_le_mul_of_nonneg_left h₅ hAD
      _ = _ := by simp only [f, g]; ring
  have hm : Measurable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ k *
      (A p.1 * D p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)) := by
    fun_prop
  have hi := hFi.mono' hm.aestronglyMeasurable (.of_forall fun p ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (hA _) (hD _)) (by positivity)))]
    exact hle p)
  refine ⟨hi, (integral_mono hi hFi hle).trans (hF.trans ?_)⟩
  have hI₁ : 0 ≤ ∫ z, f z ∂Σ := integral_nonneg hf₀
  have hI₂ : 0 ≤ ∫ z, g z := integral_nonneg hg₀
  have hI₃ : 0 ≤ ∫ z, japaneseBracket z ^ k * f z ∂Σ :=
    integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos z).le k) (hf₀ z)
  have hI₄ : 0 ≤ ∫ z, japaneseBracket z ^ k * g z :=
    integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos z).le k) (hg₀ z)
  gcongr

/-- The shift amplitude is linear in the covector increment: the difference
of two covector values is the shift amplitude of the difference profile, whose
exterior value is the difference of the exterior values. -/
theorem levelGapShiftAmplitude_sub_eq {f : Space → Space → ℂ} {e : Space → ℂ} {x y : Space}
    (hx : Integrable (fun w ↦ f w x - e x)) (hy : Integrable (fun w ↦ f w y - e y))
    (z ξ : Space) :
    levelGapShiftAmplitude f e z x - levelGapShiftAmplitude f e z y =
      levelGapShiftAmplitude (fun w _ ↦ (f w x - e x) - (f w y - e y) + (e x - e y))
        (fun _ ↦ e x - e y) z ξ := by
  by_cases hz : z = 0
  · simp only [levelGapShiftAmplitude, compactWeylShiftAmplitude, hz, ite_true]
  · simp only [levelGapShiftAmplitude, compactWeylShiftAmplitude, hz, ite_false,
      add_sub_cancel_right]
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub
      ((Real.fourierIntegral_convergent_iff z).2 hx) ((Real.fourierIntegral_convergent_iff z).2 hy)]
    simp only [smul_sub]

/-- Covector increments of a shift amplitude are bounded by the shift envelope
of the spatial jets of the increment profile and of the exterior increment. -/
theorem norm_levelGapShiftAmplitude_sub_le {n : ℕ} {K : Set Space} (hK : IsCompact K)
    {f : Space → Space → ℂ} {e : Space → ℂ} {L E : ℝ} {x y : Space}
    (hcx : Continuous (fun w ↦ f w x - e x)) (hcy : Continuous (fun w ↦ f w y - e y))
    (hsx : tsupport (fun w ↦ f w x - e x) ⊆ K) (hsy : tsupport (fun w ↦ f w y - e y) ⊆ K)
    (hd : ContDiff ℝ (2 * n : ℕ) (fun w ↦ (f w x - e x) - (f w y - e y)))
    (hj : ∀ j ≤ 2 * n, ∀ w,
      ‖iteratedFDeriv ℝ j (fun w ↦ (f w x - e x) - (f w y - e y)) w‖ ≤ L)
    (he : ‖e x - e y‖ ≤ E) (z : Space) :
    ‖levelGapShiftAmplitude f e z x - levelGapShiftAmplitude f e z y‖ ≤
      levelGapShiftEnvelope n K L E z := by
  have hix : Integrable (fun w ↦ f w x - e x) :=
    hcx.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) hsx)
  have hiy : Integrable (fun w ↦ f w y - e y) :=
    hcy.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) hsy)
  rw [levelGapShiftAmplitude_sub_eq hix hiy z 0]
  have hds : tsupport (fun w ↦ (f w x - e x) - (f w y - e y)) ⊆ K := by
    refine closure_minimal (fun w hw ↦ ?_) hK.isClosed
    by_contra hwK
    apply hw
    simp only [image_eq_zero_of_notMem_tsupport (fun h ↦ hwK (hsx h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hwK (hsy h)), sub_zero]
  refine norm_levelGapShiftAmplitude_le hK (fun _ ↦ ?_) (fun _ ↦ ?_) (fun j hj' w _ ↦ ?_)
    (fun _ ↦ he) z 0
  · simpa only [add_sub_cancel_right] using hd
  · simpa only [add_sub_cancel_right] using hds
  · simpa only [add_sub_cancel_right] using hj j hj' w

/-- Proof of Lemma 9.4 (scalar level gap), covector Lipschitz envelope. If the covector increments
of the spatial jets of a family of profiles, and of their exterior values, are bounded by `H * L *
‖x - y‖` up to order ten and by `H * (D * H⁻¹ ^ (m + 5)) * ‖x - y‖` up to order `2 (m + 5)`, then
one envelope `A` gives the Lipschitz bound `H * A z * ‖x - y‖` of all the shift amplitudes, with the
same uniform fifth moment and order-`2 m + 5` moment as in
`exists_level_gap_shift_envelope_low_high`. -/
theorem exists_level_gap_shift_lipschitz_envelope_low_high
    {ι : Type*} {K : Set Space} (hK : IsCompact K)
    {H L D : ℝ} (hH : 0 < H) (hL : 0 ≤ L) (hD : 0 ≤ D) (m : ℕ)
    {f : ι → Space → Space → ℂ} {e : ι → Space → ℂ}
    (hf : ∀ i ξ, ContDiff ℝ ∞ (fun y ↦ f i y ξ - e i ξ))
    (hs : ∀ i ξ, tsupport (fun y ↦ f i y ξ - e i ξ) ⊆ K)
    (hlow : ∀ i j, j ≤ 10 → ∀ w x y, ‖iteratedFDeriv ℝ j
      (fun w ↦ (f i w x - e i x) - (f i w y - e i y)) w‖ ≤ H * L * ‖x - y‖)
    (hhigh : ∀ i j, j ≤ 2 * (m + 5) → ∀ w x y, ‖iteratedFDeriv ℝ j
      (fun w ↦ (f i w x - e i x) - (f i w y - e i y)) w‖ ≤
        H * (D * H⁻¹ ^ (m + 5)) * ‖x - y‖)
    (helow : ∀ i x y, ‖e i x - e i y‖ ≤ H * L * ‖x - y‖)
    (hehigh : ∀ i x y, ‖e i x - e i y‖ ≤ H * (D * H⁻¹ ^ (m + 5)) * ‖x - y‖) :
    let I := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
    let C₀ := 2 ^ (5 : ℕ) * compactFourierDecayConstant 5 K * L * I + L
    let C₁ := (2 ^ (2 * m + 5) * compactFourierDecayConstant (m + 5) K * D) * I + D
    ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
      (∀ i z x y, ‖levelGapShiftAmplitude (f i) (e i) z x -
        levelGapShiftAmplitude (f i) (e i) z y‖ ≤ H * A z * ‖x - y‖) ∧
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
      (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ C₀ ∧
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
      (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ C₁ * H⁻¹ ^ (m + 5) := by
  intro I C₀ C₁
  let E₀ := levelGapShiftEnvelope 5 K L L
  let E₁ := levelGapShiftEnvelope (m + 5) K (D * H⁻¹ ^ (m + 5)) (D * H⁻¹ ^ (m + 5))
  let A (z : Space) := min (E₀ z) (E₁ z)
  have hD₁ : 0 ≤ D * H⁻¹ ^ (m + 5) := mul_nonneg hD (pow_nonneg (inv_nonneg.mpr hH.le) _)
  have hAm : Measurable A :=
    (measurable_levelGapShiftEnvelope _ _ _ _).min (measurable_levelGapShiftEnvelope _ _ _ _)
  have hA (z : Space) : 0 ≤ A z :=
    le_min (levelGapShiftEnvelope_nonneg _ _ hL hL z) (levelGapShiftEnvelope_nonneg _ _ hD₁ hD₁ z)
  have hlin (n : ℕ) (L' s : ℝ) (z : Space) :
      levelGapShiftEnvelope n K (s * L') (s * L') z = s * levelGapShiftEnvelope n K L' L' z := by
    unfold levelGapShiftEnvelope
    split_ifs <;> ring
  have hbound (i z x y) : ‖levelGapShiftAmplitude (f i) (e i) z x -
      levelGapShiftAmplitude (f i) (e i) z y‖ ≤ H * A z * ‖x - y‖ := by
    set s := H * ‖x - y‖ with hsdef
    have hs0 : 0 ≤ s := mul_nonneg hH.le (norm_nonneg _)
    have hcont (ξ : Space) : Continuous (fun w ↦ f i w ξ - e i ξ) :=
      (hf i ξ).continuous
    have h₀ := norm_levelGapShiftAmplitude_sub_le (n := 5) hK (hcont x) (hcont y)
      (hs i x) (hs i y) (((hf i x).sub (hf i y)).of_le (by simp))
      (fun j hj w ↦ (hlow i j hj w x y).trans_eq
        (show H * L * ‖x - y‖ = s * L by rw [hsdef]; ring))
      ((helow i x y).trans_eq (show H * L * ‖x - y‖ = s * L by rw [hsdef]; ring)) z
    have h₁ := norm_levelGapShiftAmplitude_sub_le (n := m + 5) hK (hcont x) (hcont y)
      (hs i x) (hs i y) (((hf i x).sub (hf i y)).of_le
        (show ((2 * (m + 5) : ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.2 le_top))
      (fun j hj w ↦ (hhigh i j hj w x y).trans_eq
        (show H * (D * H⁻¹ ^ (m + 5)) * ‖x - y‖ = s * (D * H⁻¹ ^ (m + 5)) by rw [hsdef]; ring))
      ((hehigh i x y).trans_eq
        (show H * (D * H⁻¹ ^ (m + 5)) * ‖x - y‖ = s * (D * H⁻¹ ^ (m + 5)) by rw [hsdef]; ring)) z
    rw [hlin] at h₀ h₁
    calc
      _ ≤ min (s * E₀ z) (s * E₁ z) := le_min h₀ h₁
      _ = s * A z := (mul_min_of_nonneg _ _ hs0).symm
      _ = _ := by rw [hsdef]; ring
  have h₀ := levelGapShiftEnvelope_moment (n := 5) (d := 5) (K := K) (by decide) hL hL
  have h₁ := levelGapShiftEnvelope_moment (n := m + 5) (d := 2 * m + 5) (K := K)
    (by omega) hD₁ hD₁
  have hmono {E : Space → ℝ} (d : ℕ) (hE : ∀ z, A z ≤ E z)
      (hEi : Integrable (fun z ↦ E z * (1 + ‖z‖) ^ d) Σ) :
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ d) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ d ∂Σ) ≤ ∫ z, E z * (1 + ‖z‖) ^ d ∂Σ := by
    have hle (z : Space) := mul_le_mul_of_nonneg_right (hE z) (by positivity : 0 ≤ (1 + ‖z‖) ^ d)
    have hm : Measurable (fun z ↦ A z * (1 + ‖z‖) ^ d) :=
      hAm.mul ((measurable_const.add continuous_norm.measurable).pow_const d)
    have hi := hEi.mono' hm.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hA z) (by positivity))]
      exact hle z)
    exact ⟨hi, integral_mono hi hEi hle⟩
  obtain ⟨hAi₀, hA₀⟩ := hmono 5 (fun z ↦ min_le_left (E₀ z) (E₁ z)) h₀.1
  obtain ⟨hAi₁, hA₁⟩ := hmono (2 * m + 5) (fun z ↦ min_le_right (E₀ z) (E₁ z)) h₁.1
  refine ⟨A, hAm, hA, hbound, hAi₀, hA₀.trans h₀.2, hAi₁, hA₁.trans (h₁.2.trans_eq ?_)⟩
  dsimp only [C₁, I]
  ring

/-- Proof of Lemma 9.4 (scalar level gap), amplitude and covector Lipschitz envelope of the physical
Weyl block. Under the spatial jet hypotheses of `exists_level_gap_physical_amplitude_envelope`,
together with the same bounds, multiplied by `H t * ‖x - y‖`, for the covector increments of the
jets and of the exterior value, one envelope `E` bounds all four amplitude entries, gives their
covector Lipschitz bound `H t * E z * ‖x - y‖` (the hypothesis `hlip` of the transport cost), and
has the uniform fifth moment and the order-`2 m + 5` moment at `H⁻¹ ^ (m + 5)`. -/
theorem exists_level_gap_physical_amplitude_lipschitz_envelope
    {V : ℝ → ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} {j : Fin 3}
    {g : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ} {y₀ : Space} {t : ℝ}
    {Kc : Set Space} (hK : IsCompact Kc) {L D : ℝ} (hHt : 0 < H t)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (m : ℕ)
    (hf : ∀ k l ξ, ContDiff ℝ ∞ (fun y ↦ (levelGapPhysicalProfile V P χ j g H θ t y ξ k l : ℂ) -
      (levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)))
    (hs : ∀ k l ξ, tsupport (fun y ↦ (levelGapPhysicalProfile V P χ j g H θ t y ξ k l : ℂ) -
      (levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)) ⊆ Kc)
    (hlow : ∀ k l, ∀ n ≤ 10, ∀ y ξ, ‖iteratedFDeriv ℝ n
      (fun x ↦ (levelGapPhysicalProfile V P χ j g H θ t x ξ k l : ℂ) -
        (levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)) y‖ ≤ L)
    (hhigh : ∀ k l, ∀ n ≤ 2 * (m + 5), ∀ y ξ, ‖iteratedFDeriv ℝ n
      (fun x ↦ (levelGapPhysicalProfile V P χ j g H θ t x ξ k l : ℂ) -
        (levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)) y‖ ≤ D * (H t)⁻¹ ^ (m + 5))
    (helow : ∀ k l ξ, ‖(levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)‖ ≤ L)
    (hehigh : ∀ k l ξ,
      ‖(levelGapPhysicalProfile V P χ j g H θ t y₀ ξ k l : ℂ)‖ ≤ D * (H t)⁻¹ ^ (m + 5))
    (hllow : ∀ k l, ∀ n ≤ 10, ∀ w x y, ‖iteratedFDeriv ℝ n
      (fun w ↦ ((levelGapPhysicalProfile V P χ j g H θ t w x k l : ℂ) -
        (levelGapPhysicalProfile V P χ j g H θ t y₀ x k l : ℂ)) -
        ((levelGapPhysicalProfile V P χ j g H θ t w y k l : ℂ) -
        (levelGapPhysicalProfile V P χ j g H θ t y₀ y k l : ℂ))) w‖ ≤ H t * L * ‖x - y‖)
    (hlhigh : ∀ k l, ∀ n ≤ 2 * (m + 5), ∀ w x y, ‖iteratedFDeriv ℝ n
      (fun w ↦ ((levelGapPhysicalProfile V P χ j g H θ t w x k l : ℂ) -
        (levelGapPhysicalProfile V P χ j g H θ t y₀ x k l : ℂ)) -
        ((levelGapPhysicalProfile V P χ j g H θ t w y k l : ℂ) -
        (levelGapPhysicalProfile V P χ j g H θ t y₀ y k l : ℂ))) w‖ ≤
          H t * (D * (H t)⁻¹ ^ (m + 5)) * ‖x - y‖)
    (hlelow : ∀ k l x y, ‖(levelGapPhysicalProfile V P χ j g H θ t y₀ x k l : ℂ) -
      (levelGapPhysicalProfile V P χ j g H θ t y₀ y k l : ℂ)‖ ≤ H t * L * ‖x - y‖)
    (hlehigh : ∀ k l x y, ‖(levelGapPhysicalProfile V P χ j g H θ t y₀ x k l : ℂ) -
      (levelGapPhysicalProfile V P χ j g H θ t y₀ y k l : ℂ)‖ ≤
        H t * (D * (H t)⁻¹ ^ (m + 5)) * ‖x - y‖) :
    let I := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
    let C₀ := 2 ^ (5 : ℕ) * compactFourierDecayConstant 5 Kc * L * I + L
    let C₁ := (2 ^ (2 * m + 5) * compactFourierDecayConstant (m + 5) Kc * D) * I + D
    ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
      (∀ k l z ξ, ‖levelGapPhysicalAmplitude V P χ j g H θ y₀ k l t z ξ‖ ≤ E z) ∧
      (∀ k l z x y, ‖levelGapPhysicalAmplitude V P χ j g H θ y₀ k l t z x -
        levelGapPhysicalAmplitude V P χ j g H θ y₀ k l t z y‖ ≤ H t * E z * ‖x - y‖) ∧
      Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
      (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ 2 * C₀ ∧
      Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
      (∫ z, E z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ 2 * C₁ * (H t)⁻¹ ^ (m + 5) := by
  intro I C₀ C₁
  obtain ⟨A₁, hA₁m, hA₁, hA₁b, hA₁i₀, hA₁₀, hA₁i₁, hA₁₁⟩ := exists_level_gap_shift_envelope_low_high
    (ι := Fin 2 × Fin 2)
    (f := fun kl y ν ↦ (levelGapPhysicalProfile V P χ j g H θ t y ν kl.1 kl.2 : ℂ))
    (e := fun kl ν ↦ (levelGapPhysicalProfile V P χ j g H θ t y₀ ν kl.1 kl.2 : ℂ))
    hK hHt hL hD m (fun kl ξ ↦ hf kl.1 kl.2 ξ) (fun kl ξ ↦ hs kl.1 kl.2 ξ)
    (fun kl n hn y ξ ↦ hlow kl.1 kl.2 n hn y ξ) (fun kl n hn y ξ ↦ hhigh kl.1 kl.2 n hn y ξ)
    (fun kl ξ ↦ helow kl.1 kl.2 ξ) (fun kl ξ ↦ hehigh kl.1 kl.2 ξ)
  obtain ⟨A₂, hA₂m, hA₂, hA₂b, hA₂i₀, hA₂₀, hA₂i₁, hA₂₁⟩ :=
    exists_level_gap_shift_lipschitz_envelope_low_high
    (ι := Fin 2 × Fin 2)
    (f := fun kl y ν ↦ (levelGapPhysicalProfile V P χ j g H θ t y ν kl.1 kl.2 : ℂ))
    (e := fun kl ν ↦ (levelGapPhysicalProfile V P χ j g H θ t y₀ ν kl.1 kl.2 : ℂ))
    hK hHt hL hD m (fun kl ξ ↦ hf kl.1 kl.2 ξ) (fun kl ξ ↦ hs kl.1 kl.2 ξ)
    (fun kl n hn w x y ↦ hllow kl.1 kl.2 n hn w x y)
    (fun kl n hn w x y ↦ hlhigh kl.1 kl.2 n hn w x y)
    (fun kl x y ↦ hlelow kl.1 kl.2 x y) (fun kl x y ↦ hlehigh kl.1 kl.2 x y)
  have hsplit (d : ℕ) : (fun z ↦ (A₁ z + A₂ z) * (1 + ‖z‖) ^ d) =
      fun z ↦ A₁ z * (1 + ‖z‖) ^ d + A₂ z * (1 + ‖z‖) ^ d := by
    funext z
    ring
  refine ⟨fun z ↦ A₁ z + A₂ z, hA₁m.add hA₂m, fun z ↦ add_nonneg (hA₁ z) (hA₂ z),
    fun k l z ξ ↦ (hA₁b (k, l) z ξ).trans (le_add_of_nonneg_right (hA₂ z)),
    fun k l z x y ↦ (hA₂b (k, l) z x y).trans ?_, ?_, ?_, ?_, ?_⟩
  · have := hA₁ z
    gcongr
    exact le_add_of_nonneg_left (hA₁ z)
  · rw [hsplit]
    exact hA₁i₀.add hA₂i₀
  · rw [hsplit, integral_add hA₁i₀ hA₂i₀]
    linarith
  · rw [hsplit]
    exact hA₁i₁.add hA₂i₁
  · rw [hsplit, integral_add hA₁i₁ hA₂i₁]
    linarith

/-- Proof of Lemma 9.4 (scalar level gap), transport commutator row with supplied moments. This is
`exists_level_gap_transport_commutator_cost` with its two moment hypotheses on the drift product
replaced by hypotheses that the project supplies: seven uniform drift jets (instead of three), and
for each order `j` an amplitude envelope `E t j` with a uniform order-five moment and an order-`2 j
+ 5` moment at `H⁻¹ ^ (j + 5)` (the output format of `exists_level_gap_shift_envelope_low_high`).
The drift-product moments are derived here. The covector Lipschitz bound of the envelope is still a
hypothesis of this statement; see `exists_level_gap_physical_amplitude_lipschitz_envelope` for its
source. -/
theorem exists_level_gap_transport_commutator_cost_of_envelopes
    {t₀ C h δ : ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) (hExt : ∀ i t y, y ∉ S → B i (t, y) = 0)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 7 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀
      (fun t ↦ sourceScheduleScale h δ t ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hH : ∀ t > t₀, sourceScheduleScale h δ t ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    {K : ℕ → ℝ} (hC : 2 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    {A widths : ℕ → ℝ} (hwid : ∀ j, 0 < widths j) (hA : ∀ j, 0 ≤ A j)
    (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop) (γ : ℝ)
    {L₀ : ℝ} {Dh : ℕ → ℝ} (hL₀ : 0 ≤ L₀) (hDh : ∀ m, 0 ≤ Dh m) :
    ∃ D : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ D i n) ∧
      ∀ (i : ℕ) (kernels : ℕ → ST × Space → ℝ) (bphys : ℝ)
        {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ},
      (∀ k l, ContDiff ℝ ∞ (g k l)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)),
        (∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ)) →
        (∀ t y, p₂ (t, y) = (scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
          (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) →
      ∀ (V₀ : ℝ → ℝ) (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (χ : ℝ → ℝ)
        (m : ST → LevelMetric) (y₀ : Space) (E : ℝ → ℕ → Space → ℝ) (t : ℝ),
        t₀ < t → 0 ≤ t → 1 ≤ Real.log (sourceScheduleScale h δ t)⁻¹ →
        let H := sourceScheduleScale h δ
        let qa := fun k l ↦ levelGapPhysicalAmplitude V₀ P χ 0 m H (levelGapFastPhase h δ)
          y₀ k l t
        (∀ k l, Measurable (Function.uncurry (qa k l))) →
        (∀ k l z x, qa k l z x ≠ 0 → x ∈ annularBand (H t) (K i) (C / 2)) →
        (∀ j, Measurable (E t j)) → (∀ j z, 0 ≤ E t j z) →
        (∀ j k l z x, ‖qa k l z x‖ ≤ E t j z) →
        (∀ j k l z x y, ‖qa k l z x - qa k l z y‖ ≤ H t * E t j z * ‖x - y‖) →
        (∀ j, Integrable (fun z ↦ E t j z * (1 + ‖z‖) ^ 5) Σ ∧
          (∫ z, E t j z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₀) →
        (∀ j, Integrable (fun z ↦ E t j z * (1 + ‖z‖) ^ (2 * j + 5)) Σ ∧
          (∫ z, E t j z * (1 + ‖z‖) ^ (2 * j + 5) ∂Σ) ≤ Dh j * (H t)⁻¹ ^ (j + 5)) →
        let r := levelRamp (A i) (Real.sqrt (A i))
        let F := smoothLevel γ (δ / 32) A widths i
        let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
          spacetimeSchwartzSliceL2 p₂ t)
        let W := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
        let pairs := physicalLevelTestPairs H A kernels w
        let X := lpNorm (levelWeightedOutput (levelDelayLog h δ t)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs widths K γ h δ C⁻¹ (t, ξ)))
          (pairs 0 t)) 2 volume
        let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs widths K γ h δ C (t, ξ))⁻¹ •
          weightedLevelTestFourier (physicalLevelOperator B g V bphys w) (t, ξ)) 2 volume
        let d := levelScaledGraphDriftAmplitude B t (H t)
        ∃ L : Fin 2 → Fin 2 → L² →L[ℂ] L²,
          (∀ k l (v : 𝓢(Space, ℂ)), L k l (T (v.toLp 2)) =ᵐ[volume] fun x ↦
            ((H t : ℝ) : ℂ)⁻¹ *
              (weylFourierOp Σ (qa k l) (weylFourierOp volume d (𝓕 v : 𝓢(Space, ℂ))) x -
                weylFourierOp volume d (weylFourierOp Σ (qa k l) (𝓕 v : 𝓢(Space, ℂ))) x)) ∧
          ∀ e : ℝ, |e| = |inner ℝ z (levelGapWeylBlock L z)| →
            |W * e| ≤ D i (delayedLevelCount A hs t) * (H t ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  have hC₁ : 1 ≤ C := one_le_two.trans hC
  have hC₂ : 1 ≤ C / 2 := by linarith
  have hCp : 0 < C := zero_lt_one.trans_le hC₁
  have hKp (j : ℕ) : 0 < K j := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK j))
  have hlow₃ : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i) := fun i ↦
    (hlow i).of_le (WithTop.coe_le_coe.2 (by norm_num : (3 : ℕ) ≤ 7))
  obtain ⟨Dc, Dext, hDc, hDext, hcost⟩ :=
    exists_realized_level_gap_insertion_remainder_costs hS hExt hlow₃ hhigh hH hB hh hh₁ hδ
      hC₁ hK hsep
  obtain ⟨cD, cK, hcD, hcK, hdrift⟩ :=
    exists_levelGapDriftDensity_moment_bounds hS hExt hlow hhigh hH hB
  obtain ⟨bs, hbs, -⟩ := exists_levelGapDriftDensity_slices hB
    (fun j t ↦ HasCompactSupport.intro hS (fun y hy ↦ hExt j t y hy))
  let P4 (j : ℕ) : ℝ := (2 + 2 * (C / 2) * K j) ^ 4
  let κ (j n : ℕ) : ℝ := (K j / (2 * (C / 2)))⁻¹ ^ (2 * (4 * n + 45))
  let cHi (q : ℕ) : ℝ := 2 ^ (2 * q) * (Dh q * cD + L₀ * cK (2 * q + 5))
  have hκ (j n : ℕ) : 0 ≤ κ j n := by
    have : 0 < K j / (2 * (C / 2)) := div_pos (hKp j) (by linarith)
    positivity
  have hP4 (j : ℕ) : 0 ≤ P4 j := by
    have := hKp j
    positivity
  have hcHi (q : ℕ) : 0 ≤ cHi q := by
    have := hDh q
    have := hcK (2 * q + 5)
    positivity
  refine ⟨fun j n ↦ 4 * (P4 j * (L₀ * cD)) * Dc j n +
    8 * (κ j n * P4 j * cHi (4 * n + 45)) * Dext, fun j n ↦ ?_, ?_⟩
  · have := hκ j n
    have := hP4 j
    have := hcHi (4 * n + 45)
    have := hDc j n
    positivity
  intro i kernels bphys g V w hg hV hw hwc p₁ p₂ hp₁ hp₂ V₀ P χ m y₀ E t ht₀ ht hlog
    H qa hqm hband hEm hE0 hEb hlip hElo hEhi r F z W pairs X Y d
  obtain ⟨hloc, hsepc⟩ := hcost hwid hA hs t ht₀ ht hlog γ bphys i i le_rfl kernels hg hV hw
    hwc p₁ p₂ (fun y ↦ hp₁ t y) (fun y ↦ hp₂ t y)
  set n := delayedLevelCount A hs t with hn
  have hHt := hH t ht₀
  have hHp : 0 < H t := hHt.1
  have hsepz := level_gap_rows_separated_sq_le (z := z) (N := 2 * n + 20) hHp hsepc
  obtain ⟨mm, hmm⟩ : ∃ mm, mm = 4 * n + 45 := ⟨_, rfl⟩
  let M := fun (p : Space × Space) ↦
    E t mm p.1 * levelGapDriftDensity B t p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5
  obtain ⟨hDlo, hDhi⟩ := hdrift t ht₀
  have hD0 (y : Space) : 0 ≤ levelGapDriftDensity B t y := by
    unfold levelGapDriftDensity
    positivity
  -- the low moment of the drift product
  obtain ⟨hMi₀, hM₀⟩ := level_gap_physical_drift_product_moment_le (bs t) (hbs t) (hEm mm)
    (hE0 mm) (k := 0) (n := 5) (by norm_num) (hElo mm).1
  simp only [pow_zero, one_mul] at hMi₀ hM₀
  have hMlo : (∫ p, M p ∂(Σ.prod volume)) ≤ L₀ * cD := by
    refine hM₀.trans (mul_le_mul (hElo mm).2 hDlo
      (integral_nonneg fun z ↦ mul_nonneg (hD0 z) (by positivity)) hL₀)
  -- the high moment of the drift product
  obtain ⟨hMi₁, hM₁⟩ := level_gap_drift_pair_moment_le (hEm mm)
    (measurable_level_gap_physical_drift (H := 1) (bs t) (hbs t)).2 (hE0 mm) hD0 (2 * mm)
    (hElo mm).1 (hEhi mm).1 (integrable_levelGapDriftDensity_one_add_pow (bs t) (hbs t) 5)
    (integrable_levelGapDriftDensity_one_add_pow (bs t) (hbs t) (2 * mm + 5))
  have hXp : 0 ≤ (H t)⁻¹ ^ (mm + 5) := pow_nonneg (inv_nonneg.mpr hHp.le) _
  have hrp : sourceScheduleScale h δ t ^ (-(((2 * mm + 5 + 2 : ℕ) : ℝ) / 2)) ≤
      (H t)⁻¹ ^ (mm + 5) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hHp.le]
    refine Real.rpow_le_rpow_of_exponent_ge hHp hHt.2 ?_
    push_cast
    linarith
  have hMhi : (∫ p, (‖p.1‖ + ‖p.2‖) ^ (2 * mm) * M p ∂(Σ.prod volume)) ≤
      cHi mm * (H t)⁻¹ ^ (mm + 5) := by
    refine hM₁.trans ?_
    have h₁ := (hEhi mm).2
    have h₂ := (hDhi (2 * mm + 5)).trans (mul_le_mul_of_nonneg_left hrp (hcK _))
    have hI₁ : 0 ≤ ∫ z, levelGapDriftDensity B t z * (1 + ‖z‖) ^ 5 :=
      integral_nonneg fun z ↦ mul_nonneg (hD0 z) (by positivity)
    have hI₂ : 0 ≤ ∫ z, E t mm z * (1 + ‖z‖) ^ 5 ∂Σ :=
      integral_nonneg fun z ↦ mul_nonneg (hE0 mm z) (by positivity)
    have hDhm := hDh mm
    calc
      _ ≤ 2 ^ (2 * mm) * ((Dh mm * (H t)⁻¹ ^ (mm + 5)) * cD +
          L₀ * (cK (2 * mm + 5) * (H t)⁻¹ ^ (mm + 5))) := by
        have hI₃ : 0 ≤ ∫ z, levelGapDriftDensity B t z * (1 + ‖z‖) ^ (2 * mm + 5) :=
          integral_nonneg fun z ↦ mul_nonneg (hD0 z) (by positivity)
        have hE₂ := (hElo mm).2
        gcongr
      _ = _ := by simp only [cHi]; ring
  obtain ⟨L, hL, hbound⟩ := exists_level_gap_actual_drift_block_quadratic_bound
    (V := V₀) (S₀ := P) (χ := χ) (g := m) (H := H) (θ := levelGapFastPhase h δ) (a := t)
    (K := K i) (C := C / 2) hHp hHt.2 (hKp i) hC₂ (bs t) (hbs t) y₀ (hEm mm) (hE0 mm)
    (2 * mm) hqm (hEb mm) (hlip mm) hband hMi₀ hMi₁
  refine ⟨L, hL, fun e he ↦ ?_⟩
  beta_reduce
  have hM0 (p : Space × Space) : 0 ≤ M p := by
    have := hE0 mm p.1
    have := hD0 p.2
    positivity
  have hI₀ : 0 ≤ ∫ p, M p ∂(Σ.prod volume) := integral_nonneg hM0
  have hI₁ : 0 ≤ ∫ p, (‖p.1‖ + ‖p.2‖) ^ (2 * mm) * M p ∂(Σ.prod volume) :=
    integral_nonneg fun p ↦ mul_nonneg (by positivity) (hM0 p)
  have hx := hbound z
  rw [← he] at hx
  have hpow : H t ^ (2 * mm) * (H t)⁻¹ ^ (mm + 5) = (H t ^ (2 * n + 20)) ^ 2 := by
    rw [show 2 * mm = (2 * n + 20) * 2 + (mm + 5) by omega, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hHp.ne', one_pow, mul_one, pow_mul]
  have hB₁ : κ i n * P4 i * (∫ p, (‖p.1‖ + ‖p.2‖) ^ (2 * mm) * M p ∂(Σ.prod volume)) *
      H t ^ (2 * mm) ≤ (κ i n * P4 i * cHi mm) * (H t ^ (2 * n + 20)) ^ 2 := by
    rw [← hpow]
    calc
      _ ≤ κ i n * P4 i * (cHi mm * (H t)⁻¹ ^ (mm + 5)) * H t ^ (2 * mm) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMhi
          (mul_nonneg (hκ i n) (hP4 i))) (pow_nonneg hHp.le _)
      _ = _ := by ring
  have hq0 : 0 ≤ H t ^ (1 / 2 : ℝ) := Real.rpow_nonneg hHp.le _
  have hq1 : H t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hHp.le hHt.2 (by norm_num)
  have hκe : κ i n = (K i / (2 * (C / 2)))⁻¹ ^ (2 * mm) := by
    simp only [κ, hmm]
  have hfin := level_gap_projected_separated_cost_le (E := Real.exp (-F t) ^ 2)
    (B₀ := P4 i * ∫ p, M p ∂(Σ.prod volume))
    (B₁ := κ i n * P4 i * (∫ p, (‖p.1‖ + ‖p.2‖) ^ (2 * mm) * M p ∂(Σ.prod volume)) *
      H t ^ (2 * mm))
    (by positivity) hq0 hq1 (norm_nonneg _) (norm_nonneg _)
    (mul_nonneg (hP4 i) hI₀) (mul_le_mul_of_nonneg_left hMlo (hP4 i))
    (by have := hκ i n; have := hP4 i; positivity)
    (by have := hκ i n; have := hP4 i; have := hcHi mm; positivity) hB₁
    (hx.trans_eq (by rw [hκe]; ring)) hloc hsepz
  have hexp : Real.exp (-2 * F t) = Real.exp (-F t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  obtain ⟨hr0, hr1⟩ := levelRamp_sq_le_one (A i) (Real.sqrt (A i)) t
  have hW : |W| ≤ Real.exp (-F t) ^ 2 * H t ^ (1 / 2 : ℝ) := by
    change |r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)| ≤ _
    rw [hexp, abs_of_nonneg (by positivity)]
    calc
      _ = r t ^ 2 * (Real.exp (-F t) ^ 2 * H t ^ (1 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hr1
  calc
    |W * e| = |W| * |e| := abs_mul _ _
    _ ≤ Real.exp (-F t) ^ 2 * H t ^ (1 / 2 : ℝ) * |e| :=
      mul_le_mul_of_nonneg_right hW (abs_nonneg _)
    _ ≤ _ := by rw [← hmm]; exact hfin

/-- Proof of Lemma 9.4 (scalar level gap), transport commutator row for the actual physical rows.
The cost of `exists_level_gap_transport_commutator_cost_of_envelopes` with the amplitude envelopes
and their covector Lipschitz bound produced by
`exists_level_gap_physical_amplitude_lipschitz_envelope` from spatial jet bounds of the actual
physical Hill profile (order zero) at each time: uniform bounds `L` up to order ten, bounds `Dp q *
H⁻¹ ^ (q + 5)` up to order `2 (q + 5)`, and the same bounds times `H * ‖x - y‖` for covector
increments. The budget is chosen after `L`, `Dp` and the support `Kc`. -/
theorem exists_level_gap_transport_commutator_cost_of_profile_jets
    {t₀ C h δ : ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) (hExt : ∀ i t y, y ∉ S → B i (t, y) = 0)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 7 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀
      (fun t ↦ sourceScheduleScale h δ t ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hH : ∀ t > t₀, sourceScheduleScale h δ t ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    {K : ℕ → ℝ} (hC : 2 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    {A widths : ℕ → ℝ} (hwid : ∀ j, 0 < widths j) (hA : ∀ j, 0 ≤ A j)
    (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop) (γ : ℝ)
    {Kc : Set Space} (hKc : IsCompact Kc) {L : ℝ} {Dp : ℕ → ℝ} (hL : 0 ≤ L)
    (hDp : ∀ q, 0 ≤ Dp q) :
    ∃ D : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ D i n) ∧
      ∀ (i : ℕ) (kernels : ℕ → ST × Space → ℝ) (bphys : ℝ)
        {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ},
      (∀ k l, ContDiff ℝ ∞ (g k l)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)),
        (∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ)) →
        (∀ t y, p₂ (t, y) = (scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
          (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) →
      ∀ (V₀ : ℝ → ℝ) (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (χ : ℝ → ℝ)
        (m : ST → LevelMetric) (y₀ : Space) (t : ℝ),
        t₀ < t → 0 ≤ t → 1 ≤ Real.log (sourceScheduleScale h δ t)⁻¹ →
        let H := sourceScheduleScale h δ
        let qa := fun k l ↦ levelGapPhysicalAmplitude V₀ P χ 0 m H (levelGapFastPhase h δ)
          y₀ k l t
        let pf := fun (y ξ : Space) (k l : Fin 2) ↦
          (levelGapPhysicalProfile V₀ P χ 0 m H (levelGapFastPhase h δ) t y ξ k l : ℂ)
        (∀ k l, Measurable (Function.uncurry (qa k l))) →
        (∀ k l z x, qa k l z x ≠ 0 → x ∈ annularBand (H t) (K i) (C / 2)) →
        (∀ k l ξ, ContDiff ℝ ∞ (fun y ↦ pf y ξ k l - pf y₀ ξ k l)) →
        (∀ k l ξ, tsupport (fun y ↦ pf y ξ k l - pf y₀ ξ k l) ⊆ Kc) →
        (∀ k l, ∀ n ≤ 10, ∀ y ξ,
          ‖iteratedFDeriv ℝ n (fun x ↦ pf x ξ k l - pf y₀ ξ k l) y‖ ≤ L) →
        (∀ k l ξ, ‖pf y₀ ξ k l‖ ≤ L) →
        (∀ k l, ∀ n ≤ 10, ∀ w x y, ‖iteratedFDeriv ℝ n
          (fun w ↦ (pf w x k l - pf y₀ x k l) - (pf w y k l - pf y₀ y k l)) w‖ ≤
            H t * L * ‖x - y‖) →
        (∀ k l x y, ‖pf y₀ x k l - pf y₀ y k l‖ ≤ H t * L * ‖x - y‖) →
        (∀ q k l, ∀ n ≤ 2 * (q + 5), ∀ y ξ,
          ‖iteratedFDeriv ℝ n (fun x ↦ pf x ξ k l - pf y₀ ξ k l) y‖ ≤
            Dp q * (H t)⁻¹ ^ (q + 5)) →
        (∀ q k l ξ, ‖pf y₀ ξ k l‖ ≤ Dp q * (H t)⁻¹ ^ (q + 5)) →
        (∀ q k l, ∀ n ≤ 2 * (q + 5), ∀ w x y, ‖iteratedFDeriv ℝ n
          (fun w ↦ (pf w x k l - pf y₀ x k l) - (pf w y k l - pf y₀ y k l)) w‖ ≤
            H t * (Dp q * (H t)⁻¹ ^ (q + 5)) * ‖x - y‖) →
        (∀ q k l x y, ‖pf y₀ x k l - pf y₀ y k l‖ ≤
          H t * (Dp q * (H t)⁻¹ ^ (q + 5)) * ‖x - y‖) →
        let r := levelRamp (A i) (Real.sqrt (A i))
        let F := smoothLevel γ (δ / 32) A widths i
        let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
          spacetimeSchwartzSliceL2 p₂ t)
        let W := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
        let pairs := physicalLevelTestPairs H A kernels w
        let X := lpNorm (levelWeightedOutput (levelDelayLog h δ t)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs widths K γ h δ C⁻¹ (t, ξ)))
          (pairs 0 t)) 2 volume
        let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs widths K γ h δ C (t, ξ))⁻¹ •
          weightedLevelTestFourier (physicalLevelOperator B g V bphys w) (t, ξ)) 2 volume
        let d := levelScaledGraphDriftAmplitude B t (H t)
        ∃ L : Fin 2 → Fin 2 → L² →L[ℂ] L²,
          (∀ k l (v : 𝓢(Space, ℂ)), L k l (T (v.toLp 2)) =ᵐ[volume] fun x ↦
            ((H t : ℝ) : ℂ)⁻¹ *
              (weylFourierOp Σ (qa k l) (weylFourierOp volume d (𝓕 v : 𝓢(Space, ℂ))) x -
                weylFourierOp volume d (weylFourierOp Σ (qa k l) (𝓕 v : 𝓢(Space, ℂ))) x)) ∧
          ∀ e : ℝ, |e| = |inner ℝ z (levelGapWeylBlock L z)| →
            |W * e| ≤ D i (delayedLevelCount A hs t) * (H t ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  have hI : 0 ≤ ∫ z : Space, japaneseBracket z ^ (-4 : ℤ) :=
    integral_nonneg fun z ↦ zpow_nonneg (japaneseBracket_pos z).le _
  have hcf (n : ℕ) : 0 ≤ compactFourierDecayConstant n Kc := by
    unfold compactFourierDecayConstant
    positivity
  have hL₀ : 0 ≤ 2 * (2 ^ (5 : ℕ) * compactFourierDecayConstant 5 Kc * L *
      (∫ z : Space, japaneseBracket z ^ (-4 : ℤ)) + L) := by
    have := hcf 5
    positivity
  have hDh (q : ℕ) : 0 ≤ 2 * ((2 ^ (2 * q + 5) * compactFourierDecayConstant (q + 5) Kc * Dp q) *
      (∫ z : Space, japaneseBracket z ^ (-4 : ℤ)) + Dp q) := by
    have := hcf (q + 5)
    have := hDp q
    positivity
  obtain ⟨D, hD0, hD⟩ := exists_level_gap_transport_commutator_cost_of_envelopes hS hExt hlow
    hhigh hH hB hh hh₁ hδ hC hK hsep hwid hA hs γ hL₀ hDh
  refine ⟨D, hD0, ?_⟩
  intro i kernels bphys g V w hg hV hw hwc p₁ p₂ hp₁ hp₂ V₀ P χ m y₀ t ht₀ ht hlog H qa pf
    hqm hband hf hsupp hjl hel hljl hlel hjh heh hljh hleh
  have henv := fun q ↦ exists_level_gap_physical_amplitude_lipschitz_envelope (j := 0)
    (V := V₀) (P := P) (χ := χ) (g := m) (H := H) (θ := levelGapFastPhase h δ) (y₀ := y₀)
    (t := t) hKc (hH t ht₀).1 hL (hDp q) q hf hsupp hjl (hjh q) hel (heh q) hljl (hljh q)
    hlel (hleh q)
  dsimp only at henv
  choose E hEm hE0 hEb hlip hi₀ hb₀ hi₁ hb₁ using henv
  exact hD i kernels bphys hg hV hw hwc p₁ p₂ hp₁ hp₂ V₀ P χ m y₀ (fun _ ↦ E) t ht₀ ht hlog
    hqm hband hEm hE0 hEb hlip (fun q ↦ ⟨hi₀ q, hb₀ q⟩)
    (fun q ↦ ⟨hi₁ q, (hb₁ q).trans_eq (by ring)⟩)

end NLW
