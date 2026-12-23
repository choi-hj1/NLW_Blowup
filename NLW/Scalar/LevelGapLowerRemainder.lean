module

public import NLW.Scalar.LevelGapRealizedRows

import all NLW.Scalar.LevelGapFreeInsertion
import all NLW.Scalar.AdjointPhysicalDouble
import all NLW.Scalar.LevelGapCommonPlateau
import all NLW.Scalar.LevelGapCommutatorDecomposition
import all NLW.Scalar.LevelGapDriftSlowBound
import all NLW.Scalar.LevelGapPhysicalFactors
import all NLW.Scalar.LevelGapPrincipalMoments
import all NLW.Scalar.LevelGapHillMoments
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelGapProjectedTransport
import all NLW.Scalar.LevelGapIntegratedSquares
import all NLW.Scalar.LevelGapActualAnnulus
import all NLW.Scalar.LevelGapPhysicalEnergyAssembly
import all NLW.Scalar.LevelGapPhysicalLowerBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ordered composition errors in the physical gap -/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Sc" => 𝓢(Space, ℂ)
local notation "norm₂" => fun u : Space → ℂ ↦ lpNorm u 2 volume
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ
local notation "Σ" => (volume + Measure.dirac (0 : Space))

/-- The uncut test is at level zero. Kernel index `i` therefore
describes cutoff level `i+1`, and the zero-index left term of the
neighboring gap is the identity commutator. -/
theorem physical_neighbor_gap_eq_successor_kernel_commutators
    (A : ℕ → ℝ) (k : ℕ → ST × Space → ℝ) (H : ℝ → ℝ)
    (P : (ST → ℝ) → ST → ℝ) (w : ST → ℝ) (j : ℕ) :
    let Q : ℕ → (ST → ℝ) → ST → ℝ
      | 0 => id
      | i + 1 => fun u ↦ u - physicalLevelKernelTest (k i) u
    let θ : ℕ → ℝ → ℝ
      | 0 => fun _ ↦ 1
      | i + 1 => levelRamp (A i) (Real.sqrt (A i))
    let J := fun i z ↦ θ i z.1 * (P (Q i w) z - Q i (P w) z)
    let gap := fun i z ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
      (P (w - physicalLevelKernelTest (k i) w) z -
        (P w - physicalLevelKernelTest (k i) (P w)) z)
    ((if j = 0 then 0 else gap (j - 1)) - gap j = J j - J (j + 1)) ∧
    (∀ a ξ, physicalLevelTestPairs H A k w j a ξ =
      physicalLevelCutoffPair H (fun z ↦ θ j z.1 * Q j w z) (a, ξ)) := by
  intro Q θ J gap
  cases j with
  | zero =>
      constructor
      · funext z
        simp only [Q, θ, J, gap, ite_true, id_eq, sub_self, mul_zero, Pi.sub_apply, Pi.zero_apply]
      · intro a ξ
        change physicalLevelCutoffPair H w (a, ξ) =
          physicalLevelCutoffPair H (fun z ↦ (1 : ℝ) * w z) (a, ξ)
        simp only [one_mul]
  | succ j =>
      constructor
      · simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
        rfl
      · intro a ξ
        rfl

/-- The slow time-jet factors and the exact scaled Poisson factors
share the ordinary endpoint annulus with a fixed stage buffer. -/
theorem exists_realized_gap_time_jet_poisson_buffer
    {H : ℝ → ℝ} (hH : ∀ t, 0 < H t) (hcont : Continuous H)
    {g : Fin 3 → Fin 3 → ST → ℝ} {K width : ℕ → ℝ}
    (i : ℕ) {c M C : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC : 100 * M ≤ C) (hK : 1 ≤ K i) (hw : 0 < width i)
    (hEll : ∀ (a : ℝ) (y ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
      (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ M ^ 2 * ‖ξ‖ ^ 2) :
    ∃ ρ > (0 : ℝ), ∀ a, H a ≤ 1 →
      let lo := levelTransitionLo K width i
      let hi := levelTransitionHi K width i
      let G := enlargedAnnularBand (H a) (K i) (C / 2)
      let q := levelMetricComplementWeylAmplitude H g lo hi a
      ∀ x ∉ G, ∀ ξ, ‖ξ - x‖ ≤ ρ / H a → ∀ y₀ : Space,
        (∀ z, levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 1 z ξ = 0 ∧
          levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 2 z ξ = 0) ∧
        (∀ f p, levelScaledWeylPoissonAmplitude (H a) (q y₀) f p ξ = 0) := by
  obtain ⟨hout, hlow, hhigh⟩ := realized_gap_principal_annular_margins i hc hM hcM hC hK hw
  have hKp := zero_lt_one.trans_le hK
  have hMp := zero_lt_one.trans_le hM
  have hCp : 0 < C := (mul_pos (by norm_num) hMp).trans_le hC
  obtain ⟨hlo₀, hl, hu, _, _⟩ := levelTransition_bounds hKp hw
  have hlo : 0 ≤ levelTransitionLo K width i := (half_pos hKp).le.trans hlo₀.le
  have hhi := hl.trans hu
  obtain ⟨l, r, ρ, hr, hρ, hlow', hhigh', hplateau⟩ :=
    exists_level_gap_uniform_principal_plateau hc (sq_pos_of_pos hMp) hlo hhi hKp
      (half_pos hCp) hout hlow hhigh
  refine ⟨ρ, hρ, ?_⟩
  intro a ha lo hi G q x hx ξ hξ y₀
  exact levelGap_principal_factors_eq_zero_of_buffer hH hcont hlo hhi hc.le (sq_nonneg M)
    hr hEll hlow' hhigh' hρ (hplateau (H a) (hH a) ha x hx) y₀ ξ hξ

/-- The exact free gap separates into the synthesized displacement and
velocity rows and five composition errors. Both divided commutators
use the actual metric complement, and the first time jet retains the
left velocity factor. -/
theorem physical_free_gap_eq_principal_and_ordered_remainders
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} (lo hi a : ℝ) (y₀ : Space)
    (b : ℝ) {ν : Measure Space} [SFinite ν] (f d : Space → Space → ℂ)
    (u₁ u₂ : Space → ℂ) :
    let q (j : ℕ) := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
    let Q (j : ℕ) := weylFourierOp Σ (q j)
    let D := weylFourierOp volume d
    let F := weylFourierOp ν f
    let pD := levelScaledWeylPoissonAmplitude (H a) (q 0) d
    let pF := levelScaledWeylPoissonAmplitude (H a) (q 0) f
    let cD (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ *
      (Q 0 (D v) ξ - D (Q 0 v) ξ)
    let cF (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ *
      (Q 0 (F v) ξ - F (Q 0 v) ξ)
    let W (v : Space → ℂ) := fun ξ ↦ 2 * (Q 1 v ξ - cD v ξ)
    let W₀ (v : Space → ℂ) := fun ξ ↦ 2 * (Q 1 v ξ - weylPairIntegral Σ volume pD v ξ)
    let jetDrift := weylPairIntegral Σ volume (fun p ξ ↦ q 1 p.1 ξ * d p.2 ξ) u₁
    let driftJet := weylPairIntegral volume Σ (fun p ξ ↦ d p.1 ξ * q 1 p.2 ξ) u₁
    let poissonDrift := levelMidpointShiftIntegral ((Σ.prod volume).prod volume)
      (fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2)
      (fun p ξ ↦ pD p.1 ξ * d p.2 ξ) u₁
    let P₁ := fun ξ ↦ 2 * (jetDrift ξ - poissonDrift ξ) -
      (H a : ℂ) * Q 2 u₁ ξ - 2 * driftJet ξ -
      ((H a : ℂ) * (2 * (b : ℂ))) * Q 1 u₁ ξ + weylPairIntegral Σ ν pF u₁ ξ
    let P₂ := W₀ u₂
    let e₀ := fun ξ ↦ W₀ (D u₁) ξ - 2 * (jetDrift ξ - poissonDrift ξ)
    let e₁ := fun ξ ↦ cD (D u₁) ξ - weylPairIntegral Σ volume pD (D u₁) ξ
    let e₂ := fun ξ ↦ D (Q 1 u₁) ξ - driftJet ξ
    let e₃ := fun ξ ↦ cF u₁ ξ - weylPairIntegral Σ ν pF u₁ ξ
    let e₄ := fun ξ ↦ cD u₂ ξ - weylPairIntegral Σ volume pD u₂ ξ
    ∀ ξ, W (D u₁) ξ - (H a : ℂ) * Q 2 u₁ ξ - 2 * D (Q 1 u₁) ξ -
        ((H a : ℂ) * (2 * (b : ℂ))) * Q 1 u₁ ξ + cF u₁ ξ - W u₂ ξ =
      P₁ ξ - P₂ ξ + (e₀ ξ - 2 * e₁ ξ - 2 * e₂ ξ + e₃ ξ + 2 * e₄ ξ) := by
  intro q Q D F pD pF cD cF W W₀ jetDrift driftJet poissonDrift P₁ P₂ e₀ e₁ e₂ e₃ e₄ ξ
  dsimp only [W, W₀, P₁, P₂, e₀, e₁, e₂, e₃, e₄]
  ring


private theorem norm_ordered_cutoff_drift_error_le
    {H K A D : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (q d : Space → ℂ) (hq : ∀ ξ, ‖q ξ‖ ≤ A)
    (hqS : ∀ ξ, q ξ ≠ 0 → H * ‖ξ‖ ≤ K)
    (hqL : ∀ ξ η, ‖q ξ - q η‖ ≤ H * A * ‖ξ - η‖)
    (hd : ∀ ξ, ‖d ξ‖ ≤ D * (H * ‖ξ‖))
    (hdL : ∀ ξ η, ‖d ξ - d η‖ ≤ H * D * ‖ξ - η‖)
    (p z ξ : Space) {ε : ℝ} (hε : |ε| ≤ 1) :
    ‖q (ξ + (ε / 2) • z) * d (ξ - (ε / 2) • p) - q ξ * d ξ‖ ≤
      H * ((1 + K) * A * D * (1 + (‖p‖ + ‖z‖)) ^ 5) := by
  let e := (ε / 2) • z
  let t := (ε / 2) • p
  have hn (x : Space) : ‖(ε / 2) • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_of_le_one_left (norm_nonneg x) (by linarith only [hε])
  have hq' : ‖q (ξ + e) - q ξ‖ ≤ H * A * ‖z‖ := by
    have h := hqL (ξ + e) ξ
    rw [add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hn z) (mul_nonneg hH hA))
  have hd' : ‖d (ξ - t) - d ξ‖ ≤ H * D * ‖p‖ := by
    have h := hdL (ξ - t) ξ
    rw [sub_sub_cancel_left, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hn p) (mul_nonneg hH hD))
  have hprod : ‖q (ξ + e) - q ξ‖ * ‖d ξ‖ ≤
      (H * A * ‖z‖) * (D * (K + ‖z‖)) := by
    by_cases he : q (ξ + e) - q ξ = 0
    · rw [he, norm_zero, zero_mul]
      positivity
    · have hξ : H * ‖ξ‖ ≤ K + ‖z‖ := by
        by_cases hq₀ : q ξ = 0
        · have hq₁ : q (ξ + e) ≠ 0 := fun h ↦ he (by rw [h, hq₀, sub_self])
          have htri := mul_le_mul_of_nonneg_left (norm_sub_le (ξ + e) e) hH
          rw [add_sub_cancel_right, mul_add] at htri
          exact htri.trans (add_le_add (hqS _ hq₁)
            ((mul_le_of_le_one_left (norm_nonneg e) hH₁).trans (hn z)))
        · exact (hqS _ hq₀).trans (le_add_of_nonneg_right (norm_nonneg _))
      exact mul_le_mul hq' ((hd ξ).trans (mul_le_mul_of_nonneg_left hξ hD))
        (norm_nonneg _) (by positivity)
  change ‖q (ξ + e) * d (ξ - t) - q ξ * d ξ‖ ≤ _
  rw [show q (ξ + e) * d (ξ - t) - q ξ * d ξ =
    q (ξ + e) * (d (ξ - t) - d ξ) + (q (ξ + e) - q ξ) * d ξ by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul (hq _) hd' (norm_nonneg _) hA) hprod).trans ?_
  let s := ‖p‖ + ‖z‖
  have hs : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs₁ : (1 + s) ^ (2 : ℕ) ≤ (1 + s) ^ (5 : ℕ) :=
    pow_le_pow_right₀ (le_add_of_nonneg_right hs) (by decide)
  have hcost : ‖p‖ + ‖z‖ * (K + ‖z‖) ≤ (1 + K) * (1 + s) ^ 2 := by
    have hp := norm_nonneg p
    have hz := norm_nonneg z
    have h₁ := mul_nonneg hK hp
    have h₂ := mul_nonneg hK hz
    have h₃ := mul_nonneg hK (sq_nonneg (‖p‖ + ‖z‖))
    dsimp only [s]
    nlinarith only [hp, hz, hK, h₁, h₂, h₃, sq_nonneg ‖p‖, mul_nonneg hp hz]
  calc
    _ = (H * A * D) * (‖p‖ + ‖z‖ * (K + ‖z‖)) := by ring
    _ ≤ (H * A * D) * ((1 + K) * (1 + s) ^ 2) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ ≤ (H * A * D) * ((1 + K) * (1 + s) ^ 5) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs₁ (by positivity)) (by positivity)
    _ = _ := by dsimp only [s]; ring

/-- The first physical time jet vanishes above the strictly closed
frequency range of the transition. Its exterior atom is differentiated
at the same fixed covector. -/
theorem realized_gap_first_time_jet_eq_zero_of_upper_margin
    {H : ℝ → ℝ} (hH : ∀ t, 0 < H t) (hcont : Continuous H)
    {g : Fin 3 → Fin 3 → ST → ℝ} {a lo hi c M : ℝ}
    (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hEll : ∀ (a : ℝ) (y ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
      (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ M ^ 2 * ‖ξ‖ ^ 2)
    (y₀ z ξ : Space) (hξ : hi / Real.sqrt c < H a * ‖ξ‖) :
    levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 1 z ξ = 0 := by
  have hr : 0 ≤ hi / Real.sqrt c := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hu : hi ^ 2 ≤ c * (hi / Real.sqrt c) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hc.le]
    field_simp
    exact le_rfl
  exact levelMetricComplementTimeJetAmplitude_eq_zero_of_plateau (l := 0)
    hH hcont hlo hhi hc.le (sq_nonneg M) hr hEll (by simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sq_nonneg])
    hu (Or.inr hξ) y₀ z (Or.inl rfl)


private theorem measurable_ordered_cutoff_drift_error {q d : Space → Space → ℂ}
    (hqm : Measurable (Function.uncurry q)) (hdm : Measurable (Function.uncurry d)) (ε : ℝ) :
    Measurable (fun x : (Space × Space) × Space ↦
      q x.1.1 (x.2 + (ε / 2) • x.1.2) * d x.1.2 (x.2 - (ε / 2) • x.1.1) -
        q x.1.1 x.2 * d x.1.2 x.2) := by
  have hp : Measurable (fun x : (Space × Space) × Space ↦ x.1.1) := measurable_fst.fst
  have hz : Measurable (fun x : (Space × Space) × Space ↦ x.1.2) := measurable_fst.snd
  exact ((hqm.comp (hp.prodMk (measurable_snd.add (hz.const_smul (ε / 2))))).mul
    (hdm.comp (hz.prodMk (measurable_snd.sub (hp.const_smul (ε / 2)))))).sub
      ((hqm.comp (hp.prodMk measurable_snd)).mul (hdm.comp (hz.prodMk measurable_snd)))

private theorem ordered_cutoff_drift_error_eq_zero_of_buffer
    {q d : Space → Space → ℂ} {G : Set Space} {R ε : ℝ}
    (hq : ∀ x ∉ G, ∀ ξ, ‖ξ - x‖ ≤ R → ∀ z, q z ξ = 0) (hε : |ε| ≤ 1)
    (p : Space × Space) (ξ : Space) (hp : ‖p.1‖ + ‖p.2‖ ≤ R)
    (hx : ξ - (1 / 2 : ℝ) • (p.1 + p.2) ∉ G ∨ ξ + (1 / 2 : ℝ) • (p.1 + p.2) ∉ G) :
    q p.1 (ξ + (ε / 2) • p.2) * d p.2 (ξ - (ε / 2) • p.1) - q p.1 ξ * d p.2 ξ = 0 := by
  obtain ⟨x, hxG, hx⟩ : ∃ x, x ∉ G ∧
      (x = ξ - (1 / 2 : ℝ) • (p.1 + p.2) ∨ x = ξ + (1 / 2 : ℝ) • (p.1 + p.2)) := by
    rcases hx with hx | hx
    · exact ⟨_, hx, Or.inl rfl⟩
    · exact ⟨_, hx, Or.inr rfl⟩
  have h₁ := (level_pair_comp_left_midpoints_near_endpoint p 0 ξ x
    (by simpa only [add_zero] using hx)).1
  rw [norm_zero, add_zero] at h₁
  have hξ : ‖ξ - x‖ ≤ R := by
    linarith only [h₁, hp, norm_nonneg p.1, norm_nonneg p.2]
  have hεz : ‖(ε / 2) • p.2‖ ≤ ‖p.2‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hε) (by norm_num)
  have hξ' : ‖ξ + (ε / 2) • p.2 - x‖ ≤ R := by
    rw [show ξ + (ε / 2) • p.2 - x = (ξ - x) + (ε / 2) • p.2 by abel]
    have ht := norm_add_le (ξ - x) ((ε / 2) • p.2)
    linarith only [ht, h₁, hεz, hp, norm_nonneg p.1]
  have hq₀ := hq x hxG ξ hξ p.1
  have hq₁ := hq x hxG (ξ + (ε / 2) • p.2) hξ' p.1
  simp only [hq₀, hq₁, zero_mul, sub_zero]

/-- The ordered products of the scaled graph drift and first cutoff time
jet have a common operator budget at each active count. The sign switches
the order of the two factors and preserves both annular endpoints. -/
theorem exists_realized_gap_time_jet_drift_remainder_rows
    {H : ℝ → ℝ} (hH : ∀ t, 0 < H t) (hHc : Continuous H)
    {g : Fin 3 → Fin 3 → ST → ℝ} {K width : ℕ → ℝ} (i : ℕ) {c M C : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC : 100 * M ≤ C) (hK : 1 ≤ K i) (hw : 0 < width i)
    (hEll : ∀ (a : ℝ) (y ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
      (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ M ^ 2 * ‖ξ‖ ^ 2) :
    ∃ ρ > (0 : ℝ), ∀ a, H a ≤ 1 → ∀ x₀,
      let lo := levelTransitionLo K width i
      let hi := levelTransitionHi K width i
      let K₀ := hi / Real.sqrt c
      let G := enlargedAnnularBand (H a) (K i) (C / 2)
      let q := levelMetricComplementTimeJetAmplitude H g lo hi a x₀ 1
      Measurable (Function.uncurry q) →
      ∀ {B : Fin 3 → ST → ℝ} (b : Fin 3 → Sc) (_hb : ∀ j y, b j y = (B j (a, y) : ℂ)),
        let d := levelScaledGraphDriftAmplitude B a (H a)
        let D := levelGapDriftDensity B a
        ∀ (A : Space → ℝ), Measurable A → (∀ z, 0 ≤ A z) →
        (∀ z ξ, ‖q z ξ‖ ≤ A z) →
        (∀ z ξ η, ‖q z ξ - q z η‖ ≤ H a * A z * ‖ξ - η‖) →
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ →
        Integrable (fun z ↦ D z * (1 + ‖z‖) ^ 5) volume →
        ∀ (n : ℕ),
        let m := 2 * (2 * n + 25)
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (m + 5)) Σ →
        Integrable (fun z ↦ D z * (1 + ‖z‖) ^ (m + 5)) volume →
        ∀ {L₀ L₁ D₀ D₁ : ℝ},
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₀ →
        (∫ z, D z * (1 + ‖z‖) ^ 5) ≤ L₁ →
        (∫ z, A z * (1 + ‖z‖) ^ (m + 5) ∂Σ) ≤ D₀ * (H a)⁻¹ ^ (2 * n + 25 + 6) →
        (∫ z, D z * (1 + ‖z‖) ^ (m + 5)) ≤ D₁ * (H a)⁻¹ ^ (2 * n + 25 + 6) →
        ∀ {ε : ℝ}, |ε| ≤ 1 →
        let e (p : Space × Space) (ξ : Space) :=
          q p.1 (ξ + (ε / 2) • p.2) * d p.2 (ξ - (ε / 2) • p.1) - q p.1 ξ * d p.2 ξ
        ∃ R E : L² →L[ℂ] L²,
          ‖R‖ ≤ H a * (2 * (1 + K₀) * L₀ * L₁) ∧
          ‖E‖ ≤ (2 : ℝ) ^ m * ((1 + K₀) * (D₀ * L₁ + L₀ * D₁)) *
            ρ⁻¹ ^ m * H a ^ (2 * n + 20) ∧
          (∀ u : L², (R u + E u : L²) =ᵐ[volume] weylPairIntegral Σ volume e u) ∧
          (∀ u v : L², v =ᵐ[volume] G.indicator (⇑u) → R u = R v) := by
  obtain ⟨ρ, hρ, hplateau⟩ := exists_realized_gap_time_jet_poisson_buffer
    hH hHc i hc hM hcM hC hK hw hEll
  refine ⟨ρ, hρ, ?_⟩
  intro a hHa x₀ lo hi K₀ G q hqm B b hb d D A hAm hA hq hqL hAi hDi n m hAmi hDmi
    L₀ L₁ D₀ D₁ hL₀ hL₁ hD₀ hD₁ ε hε e
  have hHp := hH a
  obtain ⟨hdm, hDm⟩ := measurable_level_gap_physical_drift (H := H a) b hb
  have hD (z : Space) : 0 ≤ D z := by dsimp only [D, levelGapDriftDensity]; positivity
  have hdz (z : Space) : d z 0 = 0 := by
    simp [d, levelScaledGraphDriftAmplitude, adjointGraphDriftAmplitude, adjointAngularFrequency_apply]
  have hdL (z ξ η : Space) : ‖d z ξ - d z η‖ ≤ H a * D z * ‖ξ - η‖ :=
    norm_levelScaledGraphDriftAmplitude_sub_le B a hHp.le z ξ η
  have hd (z ξ : Space) : ‖d z ξ‖ ≤ D z * (H a * ‖ξ‖) := by
    simpa only [hdz, sub_zero, mul_left_comm (H a), mul_assoc] using hdL z ξ 0
  obtain ⟨hlo₀, hlo₁, hhi₀, _, _⟩ := levelTransition_bounds (zero_lt_one.trans_le hK) hw
  have hlo : 0 ≤ lo := (half_pos (zero_lt_one.trans_le hK)).le.trans hlo₀.le
  have hhi : lo < hi := hlo₁.trans hhi₀
  have hK₀ : 0 ≤ K₀ := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hqS (z ξ : Space) (hqξ : q z ξ ≠ 0) : H a * ‖ξ‖ ≤ K₀ :=
    le_of_not_gt fun h ↦ hqξ
      (realized_gap_first_time_jet_eq_zero_of_upper_margin hH hHc hc hlo hhi hEll x₀ z ξ h)
  let size (p : Space × Space) := ‖p.1‖ + ‖p.2‖
  let W (p : Space × Space) := A p.1 * D p.2 * (1 + size p) ^ 5
  have hsize : Measurable size := measurable_fst.norm.add measurable_snd.norm
  have hWm : Measurable W :=
    ((hAm.comp measurable_fst).mul (hDm.comp measurable_snd)).mul
      ((measurable_const.add hsize).pow_const 5)
  obtain ⟨hWi, hW₀⟩ := level_gap_composed_fifth_moment hAm hDm hA hD 0 hAi hDi
    (by simpa only [Nat.zero_add] using hAi) (by simpa only [Nat.zero_add] using hDi)
  obtain ⟨hWmi, hWmbound⟩ := level_gap_composed_fifth_moment hAm hDm hA hD m hAi hDi hAmi hDmi
  have hdm' : Measurable (Function.uncurry d) := hdm
  have hem : Measurable (Function.uncurry e) :=
    measurable_ordered_cutoff_drift_error hqm hdm' ε
  have heB (p ξ) : ‖e p ξ‖ ≤ (H a * (1 + K₀)) * W p :=
    (norm_ordered_cutoff_drift_error_le hHp.le hHa hK₀ (hA p.1) (hD p.2) (q p.1) (d p.2)
      (hq p.1) (hqS p.1) (hqL p.1) (hd p.2) (hdL p.2) p.1 p.2 ξ hε).trans_eq (by dsimp only [W, size]; ring)
  have hbuffer (x : Space) (hx : x ∉ G) (ξ : Space) (hξ : ‖ξ - x‖ ≤ ρ / H a) (z : Space) :
      q z ξ = 0 :=
    ((hplateau a hHa x hx ξ hξ x₀).1 z).1
  have hflat (p ξ) (hp : size p ≤ ρ / H a)
      (hx : ξ - (1 / 2 : ℝ) • (p.1 + p.2) ∉ G ∨ ξ + (1 / 2 : ℝ) • (p.1 + p.2) ∉ G) :
      e p ξ = 0 :=
    ordered_cutoff_drift_error_eq_zero_of_buffer hbuffer hε p ξ hp hx
  have hWi' : Integrable W (Σ.prod volume) := by
    simpa only [pow_zero, one_mul] using hWi
  obtain ⟨R, E, hR, hE, ha, hIn, _⟩ := exists_level_midpoint_annular_split hHp hρ
    (measurableSet_enlargedAnnularBand (H a) (K i) (C / 2))
    (measurable_fst.add measurable_snd) hsize (fun p ↦ add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))
    hem (measurable_const.mul hWm) (hWi'.const_mul (H a * (1 + K₀))) heB hflat
  have hL₀p : 0 ≤ L₀ := (integral_nonneg fun z ↦ mul_nonneg (hA z) (by positivity)).trans hL₀
  have hL₁p : 0 ≤ L₁ := (integral_nonneg fun z ↦ mul_nonneg (hD z) (by positivity)).trans hL₁
  have hA₁ (j : ℕ) : 0 ≤ ∫ z, A z * (1 + ‖z‖) ^ j ∂Σ :=
    integral_nonneg fun z ↦ mul_nonneg (hA z) (pow_nonneg (add_nonneg zero_le_one (norm_nonneg z)) j)
  have hD₁' (j : ℕ) : 0 ≤ ∫ z, D z * (1 + ‖z‖) ^ j :=
    integral_nonneg fun z ↦ mul_nonneg (hD z) (pow_nonneg (add_nonneg zero_le_one (norm_nonneg z)) j)
  refine ⟨R, E, ?_, ?_, ha, hIn⟩
  · simp only [Pi.mul_apply, integral_const_mul] at hR
    have hW₀' : (∫ p, W p ∂(Σ.prod volume)) ≤ 2 * (L₀ * L₁) := by
      have h := add_le_add (mul_le_mul hL₀ hL₁ (hD₁' 5) hL₀p)
        (mul_le_mul hL₀ hL₁ (hD₁' 5) hL₀p)
      simp only [pow_zero, one_mul, Nat.zero_add] at hW₀
      exact hW₀.trans (h.trans_eq (by ring))
    exact (hR.trans (mul_le_mul_of_nonneg_left hW₀' (by positivity))).trans_eq (by ring)
  · have hI : Integrable (fun p ↦ W p * size p ^ m) (Σ.prod volume) := by
      exact hWmi.congr (.of_forall fun p ↦ mul_comm (size p ^ m) (W p))
    have hEi : Integrable (fun p ↦ ((H a * (1 + K₀)) * W p) * size p ^ m) (Σ.prod volume) := by
      simpa only [mul_assoc] using hI.const_mul (H a * (1 + K₀))
    have hbE := hE m hEi
    simp only [Pi.mul_apply, mul_assoc, integral_const_mul] at hbE
    let I := ∫ p, W p * size p ^ m ∂(Σ.prod volume)
    have hhigh :
        (1 + K₀) * I ≤
          (2 : ℝ) ^ m * ((1 + K₀) * (D₀ * L₁ + L₀ * D₁)) * (H a)⁻¹ ^ (2 * n + 25 + 6) := by
      have h := add_le_add (mul_le_mul hD₀ hL₁ (hD₁' 5) ((hA₁ _).trans hD₀))
        (mul_le_mul hL₀ hD₁ (hD₁' _) hL₀p)
      have heq :
          (1 + K₀) * ((2 : ℝ) ^ m *
            (D₀ * (H a)⁻¹ ^ (2 * n + 25 + 6) * L₁ + L₀ * (D₁ * (H a)⁻¹ ^ (2 * n + 25 + 6)))) =
          (2 : ℝ) ^ m * ((1 + K₀) * (D₀ * L₁ + L₀ * D₁)) * (H a)⁻¹ ^ (2 * n + 25 + 6) := by ring
      have hIeq : I = ∫ p : Space × Space, size p ^ m * W p ∂(Σ.prod volume) :=
        integral_congr_ae (.of_forall fun p ↦ mul_comm (W p) (size p ^ m))
      rw [hIeq]
      exact (mul_le_mul_of_nonneg_left (hWmbound.trans
        (mul_le_mul_of_nonneg_left h (pow_nonneg two_pos.le m))) (by positivity)).trans_eq heq
    have heq : (H a / ρ) ^ m * (H a * ((1 + K₀) * I)) =
        H a * ((H a / ρ) ^ m * ((1 + K₀) * I)) := by rw [mul_left_comm]
    exact (hbE.trans_eq heq).trans (level_gap_principal_hill_active_exterior_power hHp hρ n hhigh)


/-- The two time-jet/drift errors occur with opposite midpoint shifts.
This identifies the left velocity/time-jet term and the right
time-jet/drift term with the operators estimated above. -/
theorem realized_gap_ordered_time_jet_drift_eq_midpoint_add_remainder
    {H : ℝ} (_hH : 0 ≤ H) (hH₁ : H ≤ 1)
    {q d : Space → Space → ℂ} (hqm : Measurable (Function.uncurry q))
    (hdm : Measurable (Function.uncurry d))
    {A D : Space → ℝ} (hA : ∀ z, 0 ≤ A z) (hD : ∀ z, 0 ≤ D z)
    (hq : ∀ z ξ, ‖q z ξ‖ ≤ A z) (hd : ∀ z ξ, ‖d z ξ‖ ≤ D z * (H * ‖ξ‖))
    (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖)) Σ)
    (hDi : Integrable (fun z ↦ D z * (1 + ‖z‖)) volume)
    (v : Sc) (ξ : Space) :
    let E (ε : ℝ) (p : Space × Space) (x : Space) :=
      q p.1 (x + (ε / 2) • p.2) * d p.2 (x - (ε / 2) • p.1) - q p.1 x * d p.2 x
    let M := weylPairIntegral Σ volume (fun p x ↦ q p.1 x * d p.2 x) v
    (weylFourierOp Σ q (weylFourierOp volume d v) ξ =
      M ξ + weylPairIntegral Σ volume (E 1) v ξ) ∧
    (weylFourierOp volume d (weylFourierOp Σ q v) ξ =
      M ξ + weylPairIntegral Σ volume (E (-1)) v ξ) := by
  intro E M
  let x (p : Space × Space) := ξ - (1 / 2 : ℝ) • (p.1 + p.2)
  let y (p : Space × Space) := ξ - (p.1 + p.2)
  let Dε (ε : ℝ) (p : Space × Space) := d p.2 (x p - (ε / 2) • p.1)
  let F (ε : ℝ) (p : Space × Space) := q p.1 (x p + (ε / 2) • p.2) * Dε ε p * v (y p)
  have hs : Measurable (fun p : Space × Space ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hx : Measurable x := measurable_const.sub (hs.fun_const_smul (1 / 2 : ℝ))
  have hy : Measurable y := measurable_const.sub hs
  let U := SchwartzMap.seminorm ℝ 0 0 v
  have hU (z : Space) : ‖v z‖ ≤ U := SchwartzMap.norm_le_seminorm ℝ v z
  have hU₀ : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  have hFi (ε : ℝ) (hε : |ε| ≤ 1) : Integrable (F ε) (Σ.prod volume) := by
    have h₁ : Measurable (fun p : Space × Space ↦ q p.1 (x p + (ε / 2) • p.2)) :=
      hqm.comp (measurable_fst.prodMk (hx.add (measurable_snd.const_smul (ε / 2))))
    have h₂ : Measurable (Dε ε) :=
      hdm.comp (measurable_snd.prodMk (hx.sub (measurable_fst.const_smul (ε / 2))))
    have hfm : Measurable (F ε) := (h₁.mul h₂).mul (v.continuous.measurable.comp hy)
    refine ((hAi.mul_prod hDi).const_mul ((2 + ‖ξ‖) * U)).mono' hfm.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hn (z : Space) : ‖(ε / 2) • z‖ ≤ ‖z‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hε) (by norm_num)
    have hh : ‖(1 / 2 : ℝ) • (p.1 + p.2)‖ ≤ (‖p.1‖ + ‖p.2‖) / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
        (by ring)
    have htri : ‖x p - (ε / 2) • p.1‖ ≤ ‖ξ‖ + (‖p.1‖ + ‖p.2‖) / 2 + ‖p.1‖ / 2 :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl hh)) (hn p.1))
    have hp (z : Space) : 0 ≤ ‖ξ‖ * ‖z‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hnn := mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)
    have hlin : H * ‖x p - (ε / 2) • p.1‖ ≤ (2 + ‖ξ‖) * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) := by
      refine (mul_le_of_le_one_left (norm_nonneg _) hH₁).trans (htri.trans ?_)
      nlinarith only [hp p.1, hp p.2, hnn, mul_nonneg (norm_nonneg ξ) hnn,
        norm_nonneg p.1, norm_nonneg p.2]
    dsimp only [F, Dε, Function.uncurry]
    rw [norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul (hq _ _) ((hd _ _).trans
      (mul_le_mul_of_nonneg_left hlin (hD _))) (norm_nonneg _) (hA _)) (hU _)
      (norm_nonneg _) (mul_nonneg (hA _) (mul_nonneg (hD _) (by positivity)))).trans_eq (by ring)
  have hF₀ : Integrable (F 0) (Σ.prod volume) := hFi 0 (by norm_num)
  have hright : ∀ ε, |ε| ≤ 1 →
      (∫ p, F ε p ∂(Σ.prod volume)) = M ξ + weylPairIntegral Σ volume (E ε) v ξ := by
    intro ε hε
    have hEi : Integrable (fun p ↦ E ε p (x p) * v (y p)) (Σ.prod volume) := by
      refine ((hFi ε hε).sub hF₀).congr (.of_forall fun p ↦ ?_)
      simp only [F, Dε, E, Pi.sub_apply, zero_div, zero_smul, add_zero, sub_zero, sub_mul]
    have hM : M ξ = ∫ p, F 0 p ∂(Σ.prod volume) := by
      simp only [M, F, Dε, weylPairIntegral, x, y, zero_div, zero_smul, add_zero, sub_zero]
    rw [hM]
    change _ = (∫ p, F 0 p ∂(Σ.prod volume)) + ∫ p, E ε p (x p) * v (y p) ∂(Σ.prod volume)
    rw [← integral_add hF₀ hEi]
    apply integral_congr_ae
    exact .of_forall fun p ↦ by
      simp only [F, Dε, E, zero_div, zero_smul, add_zero, sub_zero, sub_mul]
      ring
  constructor
  · have hcompose : Integrable (fun p ↦
        weylComposeAmplitude q d p.1 p.2 (x p) * v (y p)) (Σ.prod volume) := by
      simpa only [F, Dε, weylComposeAmplitude] using hFi 1 (by norm_num)
    rw [weyl_fourier_op_comp_of_integrable q d v ξ hcompose]
    exact hright 1 (by norm_num)
  · let L (p : Space × Space) := weylComposeAmplitude d q p.1 p.2 (x p) * v (y p)
    have hswap (p : Space × Space) : L p.swap = F (-1) p := by
      simp only [L, F, Dε, x, y, weylComposeAmplitude, Prod.fst_swap, Prod.snd_swap,
        neg_div, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg, add_comm p.2 p.1, mul_comm (d _ _)]
    have hi : Integrable L (volume.prod Σ) := by
      have h := (hFi (-1) (by norm_num)).swap
      refine h.congr (.of_forall fun p ↦ ?_)
      change F (-1) p.swap = L p
      rw [← hswap, Prod.swap_swap]
    rw [weyl_fourier_op_comp_of_integrable d q v ξ hi]
    change (∫ p, L p ∂(volume.prod Σ)) = _
    rw [← integral_prod_swap L]
    exact (integral_congr_ae (.of_forall hswap)).trans (hright (-1) (by norm_num))


/-- In the ordered drift term the scaled operator acts on the
inverse-scale displacement. The two scales cancel on the Fourier
slice of the actual test. -/
theorem fourier_realized_scaled_drift_on_displacement
    (B : Fin 3 → ST → ℝ) (a H : ℝ) (hH : H ≠ 0)
    (b : Fin 3 → Sc) (hb : ∀ i y, b i y = (B i (a, y) : ℂ)) (s : Sc) (ξ : Space) :
    weylFourierOp volume (levelScaledGraphDriftAmplitude B a H)
      (𝓕 ((((H : ℂ)⁻¹) • s) : Sc) : Sc) ξ =
        (𝓕 (adjointSpatialDriftSlice b s) : Sc) ξ := by
  rw [FourierTransform.fourier_smul]
  let c := (H : ℂ)⁻¹
  let q := levelScaledGraphDriftAmplitude B a H
  have he (u : Space → ℂ) :
      weylFourierOp volume q (c • u) ξ = c * weylFourierOp volume q u ξ := by
    simp only [weylFourierOp, Pi.smul_apply, smul_eq_mul, mul_left_comm (q _ _), integral_const_mul]
  change weylFourierOp volume q (c • ((𝓕 s : Sc) : Space → ℂ)) ξ = _
  rw [he, ← fourier_levelScaledGraphDriftAmplitude B a H b hb s ξ]
  dsimp only [c]
  rw [← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hH), one_mul]

/-- The Fourier annular projection also controls the ordered drift input
on its own. The coefficient is at most four times the one for the
displacement, transport and source projections. -/
theorem scheduled_gap_projected_spatial_drift_sq_le
    {A widths K : ℕ → ℝ} (ht : ∀ i, 0 < widths i) (hA : ∀ i, 0 ≤ A i)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {C h δ a : ℝ} (hC : 1 ≤ C) (hK : ∀ i, 2 < K i / C)
    (hsep : ∀ i j, i < j → 2 * C ^ 2 * K i < K j)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) {B : Fin 3 → ST → ℝ} {v : ScalarCoordinates 3 → ℂ}
    (b : Fin 3 → Sc) (s st U : Sc) (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hv : ContDiff ℝ ∞ v)
    (hb : ∀ k y, b k y = (B k (a, y) : ℂ))
    (hsv : ∀ y, s y = v (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y)) :
    let H := sourceScheduleScale h δ a
    let J := sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs a
    let Δ := fun k ↦ smoothStageIncrement A widths δ k a
    let F := smoothLevel γ (δ / 32) A widths i a
    let G := enlargedThresholdProjection (C / 2) H (K i)
    let X := annularTailX J K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
    let Y := annularTailY J K Δ (γ * a) C H (T (U.toLp 2 volume))
    let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
    let m := J.card + 5 + (J.card + 8)
    let N := (K i / (2 * C) / 2)⁻¹ ^ m *
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) *
      H ^ (J.card + 8)
    Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * ‖G ((adjointSpatialDriftSlice b s).toLp 2 volume)‖ ^ 2 ≤
      4 * (48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 24 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) := by
  intro H J Δ F G X Y M m N
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hsmall : H ≤ Real.exp (-1) := by
    rw [← Real.log_le_log_iff hH (Real.exp_pos _), Real.log_exp]
    change 1 ≤ Real.log H⁻¹ at hL
    rw [Real.log_inv] at hL
    exact le_neg.mp hL
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hKp : 0 < K i := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK i))
  let P := enlargedThresholdProjection C H (K i)
  let d := adjointSpatialDriftSlice b s
  let w := s.toLp 2 volume
  let wt := st.toLp 2 volume
  let Y₀ := U.toLp 2 volume
  let W := fun x ↦ japaneseBracket x • T w x
  have hΛ := memLp_bracket_fourier_toLp s
  let bracketW := (T).symm (hΛ.toLp W)
  let mass := annularTailMass (T w) (T wt) (T Y₀)
  let tail := N * (H ^ (J.card + 5) * mass)
  have hM : 0 ≤ M :=
    mul_nonneg two_pos.le (integral_nonneg fun z ↦ mul_nonneg
      (projectedTransportDensity_nonneg b z) (japaneseBracket_pos z).le)
  have hN : 0 ≤ N := by
    have h₀ := integral_nonneg (μ := (volume : Measure Space)) fun z ↦
      mul_nonneg (projectedTransportDensity_nonneg b z) (pow_nonneg (japaneseBracket_pos z).le (m + 1))
    dsimp only [N]
    positivity
  have hproj := (norm_projected_scalarTransport_slice_le b s st hB hv hb hsv hst
    hH hKp hC m).2
  simp only [← enlarged_threshold_projection_half_eq_annular C H (K i)] at hproj
  have hPl : norm₂ ((enlargedAnnularBand H (K i) C).indicator W) = ‖P bracketW‖ :=
    (norm_projected_bracket w hΛ).symm
  have hGadd : G ((st + d).toLp 2 volume) = G wt + G (d.toLp 2 volume) := by
    let L := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)
    change G (L (st + d)) = G (L st) + G (L d)
    rw [map_add]
    apply (T).injective
    rw [map_add]
    dsimp only [G]
    simp only [← levelGapFrequencyProjection_fourierTransform, map_add]
    let S := enlargedAnnularBand H (K i) (C / 2)
    let hS := measurableSet_enlargedAnnularBand H (K i) (C / 2)
    let u₁ := T (L st)
    let u₂ := T (L d)
    let P₀ := levelGapFrequencyProjection hS
    change P₀ (u₁ + u₂) = P₀ u₁ + P₀ u₂
    apply Lp.ext
    filter_upwards [levelGapFrequencyProjection_ae hS (u₁ + u₂),
      levelGapFrequencyProjection_ae hS u₁, levelGapFrequencyProjection_ae hS u₂,
      Lp.coeFn_add u₁ u₂, Lp.coeFn_add (P₀ u₁) (P₀ u₂)] with ξ ha h₁ h₂ hs hr
    rw [ha, hr, Pi.add_apply, h₁, h₂]
    change S.indicator (⇑(u₁ + u₂ : L²)) ξ = S.indicator (⇑u₁) ξ + S.indicator (⇑u₂) ξ
    by_cases hx : ξ ∈ S
    · simpa only [indicator_of_mem hx, Pi.add_apply] using hs
    · simp only [indicator_of_notMem hx, zero_add]
  have hnormD : ‖G (d.toLp 2 volume)‖ ≤ ‖G ((st + d).toLp 2 volume)‖ + ‖G wt‖ := by
    rw [hGadd]
    simpa only [add_sub_cancel_left] using norm_sub_le
      (G wt + G (d.toLp 2 volume)) (G wt)
  have hGP : ‖G wt‖ ≤ ‖P wt‖ := by
    dsimp only [G, P]
    rw [enlarged_threshold_projection_half_eq_annular]
    exact norm_annular_projection_le_enlarged hKp hC wt
  have htail : (H / (K i / (2 * C) / 2)) ^ m *
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) * norm₂ W ≤ tail := by
    have hW : norm₂ W ≤ mass := by
      dsimp only [mass, annularTailMass, W]
      exact (le_add_of_nonneg_right lpNorm_nonneg).trans (le_add_of_nonneg_right lpNorm_nonneg)
    rw [div_eq_mul_inv, mul_pow, show H ^ m = H ^ (J.card + 5) * H ^ (J.card + 8) from pow_add _ _ _]
    calc
      _ = N * (H ^ (J.card + 5) * norm₂ W) := by dsimp only [N]; ring
      _ ≤ tail := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (pow_nonneg hH.le _)) hN
  change ‖G ((st + d).toLp 2 volume)‖ ≤ ‖G wt‖ + M *
    norm₂ ((enlargedAnnularBand H (K i) C).indicator W) +
      (H / (K i / (2 * C) / 2)) ^ m *
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) * norm₂ W at hproj
  rw [hPl] at hproj
  let Q := ‖P bracketW‖ + ‖P wt‖ + ‖P Y₀‖
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hnd : ‖G (d.toLp 2 volume)‖ ≤ 2 * Q + M * Q + tail := by
    have hw : ‖P bracketW‖ ≤ Q :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
    have ht : ‖P wt‖ ≤ Q :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hw hM
    change ‖G ((st + d).toLp 2 volume)‖ ≤ ‖G wt‖ + M * ‖P bracketW‖ + _ at hproj
    linarith only [hnormD, hproj, hGP, htail, ht, hmul]
  have hbracket := scheduled_gap_bracket_sum_sq ht hA hs hC hK hsep hh hh₁ hδ ha hL γ i w wt Y₀ hΛ
  change Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * Q ^ 2 ≤
    16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) at hbracket
  have hΔ (k : ℕ) := smoothStageIncrement_bounds (ht k) (hA k) hh hh₁ hδ ha
  have hF : γ * a ≤ F := by
    have hf := monotone_smoothLevel (γ := γ) (A := A) (show 0 ≤ δ / 32 by positivity) ht a (Nat.zero_le i)
    simpa only [F, smoothLevel_zero] using hf
  have ht₂ := projected_transport_reweighted_tail (levels := J) (K := K) (C := C)
    hH hsmall hL hF (fun k ↦ (hΔ k).1) (fun k _ ↦ (hΔ k).2.2) hN
    hΛ (Lp.memLp (T wt)) (Lp.memLp (T Y₀))
  change Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * tail ^ 2 ≤ 8 * N ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2) at ht₂
  let W₀ := Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ)
  have hW₀ : 0 ≤ W₀ := by dsimp only [W₀]; positivity
  change W₀ * ‖G (d.toLp 2 volume)‖ ^ 2 ≤ _
  calc
    _ ≤ W₀ * (2 * Q + M * Q + tail) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnd 2) hW₀
    _ ≤ W₀ * (3 * ((2 * Q) ^ 2 + (M * Q) ^ 2 + tail ^ 2)) :=
      mul_le_mul_of_nonneg_left (by
        nlinarith only [sq_nonneg (2 * Q - M * Q), sq_nonneg (2 * Q - tail), sq_nonneg (M * Q - tail)]) hW₀
    _ = 3 * ((4 + M ^ 2) * (W₀ * Q ^ 2) + W₀ * tail ^ 2) := by ring
    _ ≤ 3 * ((4 + M ^ 2) * (16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2))) +
        8 * N ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hbracket (by positivity)) ht₂)
        (by norm_num)
    _ ≤ _ := by
      have hq : 0 ≤ H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2) := by positivity
      have hi : 0 ≤ H ^ (2 : ℕ) * (X ^ 2 + Y ^ 2) := by positivity
      nlinarith only [mul_nonneg (sq_nonneg M) hq, mul_nonneg (sq_nonneg N) hi]


/-- The five ordered errors on the displacement, drift-displacement and
velocity inputs give a single lower-order Fourier row. The stage costs
carry through the ramp and the same neighboring exponential weight. -/
theorem scheduled_gap_five_ordered_errors_sq_le
    {H K C F r L D Dlocal Dfar ρ : ℝ} {n : ℕ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hL : 0 ≤ L) (hD : 0 ≤ D)
    (displacement drift velocity : L²)
    (R E : Fin 5 → L² →L[ℂ] L²) (hR : ∀ i, ‖R i‖ ≤ H * L)
    (hE : ∀ i, ‖E i‖ ≤ D * H ^ (2 * n + 20))
    (e : Fin 5 → Space → ℂ) :
    let V : Fin 5 → L² := ![displacement, drift, displacement, displacement, velocity]
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    let U := ‖P displacement‖ + ‖P drift‖ + ‖P velocity‖
    let W := ‖displacement‖ + ‖drift‖ + ‖velocity‖
    let f := fun ξ ↦ e 0 ξ - 2 * e 1 ξ - 2 * e 2 ξ + e 3 ξ + 2 * e 4 ξ
    Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * U ^ 2 ≤ Dlocal * ρ →
    (Real.exp (-F) * H ^ (2 * n + 20) * W) ^ 2 ≤ Dfar * ρ →
    (∀ i, e i =ᵐ[volume] (R i (P (V i)) + E i (V i) : L²)) →
    ∃ v : L², f =ᵐ[volume] v ∧ MemLp f 2 volume ∧
      ‖(r * Real.exp (-F)) • v‖ ^ 2 ≤ (128 * (L ^ 2 * Dlocal + D ^ 2 * Dfar)) * ρ := by
  intro V P U W f hU hW he
  let Q (i : Fin 5) : L² := R i (P (V i)) + E i (V i)
  let v : L² := Q 0 - (2 : ℂ) • Q 1 - (2 : ℂ) • Q 2 + Q 3 + (2 : ℂ) • Q 4
  have hv : f =ᵐ[volume] v := by
    filter_upwards [he 0, he 1, he 2, he 3, he 4, Lp.coeFn_smul (2 : ℂ) (Q 1),
      Lp.coeFn_smul (2 : ℂ) (Q 2), Lp.coeFn_smul (2 : ℂ) (Q 4),
      Lp.coeFn_sub (Q 0) ((2 : ℂ) • Q 1),
      Lp.coeFn_sub (Q 0 - (2 : ℂ) • Q 1) ((2 : ℂ) • Q 2),
      Lp.coeFn_add (Q 0 - (2 : ℂ) • Q 1 - (2 : ℂ) • Q 2) (Q 3),
      Lp.coeFn_add (Q 0 - (2 : ℂ) • Q 1 - (2 : ℂ) • Q 2 + Q 3) ((2 : ℂ) • Q 4)]
      with ξ h₀ h₁ h₂ h₃ h₄ hs₁ hs₂ hs₄ hd₁ hd₂ ha₃ ha₄
    change e 0 ξ - 2 * e 1 ξ - 2 * e 2 ξ + e 3 ξ + 2 * e 4 ξ = _
    rw [h₀, h₁, h₂, h₃, h₄]
    change Q 0 ξ - 2 * Q 1 ξ - 2 * Q 2 ξ + Q 3 ξ + 2 * Q 4 ξ = _
    simp only [v, ha₄, Pi.add_apply, ha₃, hd₂, Pi.sub_apply, hd₁, hs₁, hs₂, hs₄, Pi.smul_apply, smul_eq_mul]
  have hsize (i : Fin 5) : ‖P (V i)‖ ≤ U ∧ ‖V i‖ ≤ W := by
    have hnorm (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
        u ≤ u + v + w ∧ v ≤ u + v + w ∧ w ≤ u + v + w := by
      exact ⟨by linarith only [hv, hw], by linarith only [hu, hw], by linarith only [hu, hv]⟩
    have hP := hnorm ‖P displacement‖ ‖P drift‖ ‖P velocity‖
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    have hV := hnorm ‖displacement‖ ‖drift‖ ‖velocity‖
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    fin_cases i
    · exact ⟨hP.1, hV.1⟩
    · exact ⟨hP.2.1, hV.2.1⟩
    · exact ⟨hP.1, hV.1⟩
    · exact ⟨hP.1, hV.1⟩
    · exact ⟨hP.2.2, hV.2.2⟩
  let L₀ := H * L * U + D * H ^ (2 * n + 20) * W
  have hQ (i : Fin 5) : ‖Q i‖ ≤ L₀ := by
    exact (norm_add_le _ _).trans (add_le_add (((R i).le_opNorm _).trans
      (mul_le_mul (hR i) (hsize i).1 (norm_nonneg _) (mul_nonneg hH.le hL)))
      (((E i).le_opNorm _).trans
        (mul_le_mul (hE i) (hsize i).2 (norm_nonneg _) (mul_nonneg hD (pow_nonneg hH.le _)))))
  have htwo (i : Fin 5) : ‖(2 : ℂ) • Q i‖ ≤ 2 * L₀ := by
    rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (hQ i) (by norm_num)
  have hn : ‖v‖ ≤ 8 * L₀ := by
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add (hQ 0) (htwo 1))) (htwo 2))) (hQ 3)))
        (htwo 4))).trans_eq (by ring)
  let w := Real.exp (-F)
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hsmall : H ^ (2 : ℕ) ≤ H ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  have hProj : (w * (H * L * U)) ^ 2 ≤ L ^ 2 * (Dlocal * ρ) := by
    calc
      _ = (L ^ 2 * (w ^ 2 * U ^ 2)) * H ^ 2 := by ring
      _ ≤ (L ^ 2 * (w ^ 2 * U ^ 2)) * H ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = L ^ 2 * (w ^ 2 * H ^ (1 / 2 : ℝ) * U ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU (sq_nonneg _)
  have hFar : (w * (D * H ^ (2 * n + 20) * W)) ^ 2 ≤ D ^ 2 * (Dfar * ρ) := by
    calc
      _ = D ^ 2 * (w * H ^ (2 * n + 20) * W) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (sq_nonneg _)
  refine ⟨v, hv, (Lp.memLp v).ae_eq hv.symm, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr.1 hw)]
  have hl : r * Real.exp (-F) * ‖v‖ ≤ w * (8 * L₀) :=
    mul_le_mul (mul_le_of_le_one_left hw hr.2) hn (norm_nonneg _) hw
  calc
    _ ≤ (w * (8 * L₀)) ^ 2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hr.1 hw) (norm_nonneg _)) hl 2
    _ = 64 * (w * (H * L * U) + w * (D * H ^ (2 * n + 20) * W)) ^ 2 := by dsimp only [L₀]; ring
    _ ≤ 128 * ((w * (H * L * U)) ^ 2 + (w * (D * H ^ (2 * n + 20) * W)) ^ 2) := by
      nlinarith only [sq_nonneg (w * (H * L * U) - w * (D * H ^ (2 * n + 20) * W))]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hProj hFar) (by norm_num : (0 : ℝ) ≤ 128)).trans_eq (by ring)


/-- The separated reserve controls all three actual input rows used by
the free lower-order errors. The ordinary drift adds no inverse scale
beyond the inverse scale already on the displacement. -/
theorem realized_gap_lower_input_exterior_mass_sq_le
    {H F₀ F C : ℝ} {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    (hH : 0 < H) (hsmall : H ≤ Real.exp (-1)) (hL : 1 ≤ Real.log H⁻¹)
    (hF : F₀ ≤ F) (hΔ₀ : ∀ k, 0 ≤ Δ k)
    (hΔ : ∀ k ∈ levels, Δ k ≤ Real.log H⁻¹ / 32)
    {B : Fin 3 → ST → ℝ} {a : ℝ}
    (b : Fin 3 → Sc) (hb : ∀ j y, b j y = (B j (a, y) : ℂ)) (s st U : Sc) :
    let w := s.toLp 2 volume
    let wt := st.toLp 2 volume
    let Y₀ := U.toLp 2 volume
    let d := adjointSpatialDriftSlice b s
    let z₁ := T ((((H : ℂ)⁻¹) • s : Sc).toLp 2 volume)
    let zd := T (d.toLp 2 volume)
    let z₂ := T ((st + d).toLp 2 volume)
    let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
    let X := annularTailX levels K Δ F₀ C H (T w) (T wt)
    let Y := annularTailY levels K Δ F₀ C H (T Y₀)
    (Real.exp (-F) * H ^ (2 * levels.card + 20) * (‖z₁‖ + ‖zd‖ + ‖z₂‖)) ^ 2 ≤
      (32 * (1 + M) ^ 2) * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro w wt Y₀ d z₁ zd z₂ M X Y
  let mass := annularTailMass (T w) (T wt) (T Y₀)
  let N := 2 * (1 + M)
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hM : 0 ≤ M := mul_nonneg two_pos.le
    (integral_nonneg fun z ↦ mul_nonneg (projectedTransportDensity_nonneg b z) (japaneseBracket_pos z).le)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hinv : 1 ≤ H⁻¹ := (one_le_inv₀ hH).mpr hH₁
  have hZ₁ : ‖z₁‖ = H⁻¹ * ‖w‖ := by
    dsimp only [z₁, w]
    rw [LinearIsometryEquiv.norm_map]
    change ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume (((H : ℂ)⁻¹) • s)‖ = _
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le,
      SchwartzMap.toLpCLM_apply]
  have hd : ‖zd‖ ≤ M * lpNorm (fun ξ ↦ japaneseBracket ξ • T w ξ) 2 volume := by
    rw [show ‖zd‖ = ‖d.toLp 2 volume‖ from LinearIsometryEquiv.norm_map _ _]
    have he := norm_level_gap_full_transport_le b hb s (0 : Sc)
    rw [zero_add] at he
    have hz : ((0 : Sc).toLp 2 volume : L²) = 0 :=
      map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 volume)
    rw [hz, norm_zero, zero_add] at he
    exact he
  have hd' : ‖zd‖ ≤ (1 + M) * H⁻¹ * mass := by
    have hm₀ : 0 ≤ mass := add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg
    have hm₁ : lpNorm (fun ξ ↦ japaneseBracket ξ • T w ξ) 2 volume ≤ mass := by
      dsimp only [mass, annularTailMass]
      exact (le_add_of_nonneg_right lpNorm_nonneg).trans (le_add_of_nonneg_right lpNorm_nonneg)
    refine (hd.trans (mul_le_mul_of_nonneg_left hm₁ hM)).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left zero_le_one : M ≤ 1 + M).trans
        (le_mul_of_one_le_right (by positivity) hinv)) hm₀
  have hbase : ‖z₁‖ + ‖z₂‖ ≤ (1 + M) * H⁻¹ * mass := by
    rw [hZ₁, show ‖z₂‖ = ‖(st + d).toLp 2 volume‖ from LinearIsometryEquiv.norm_map _ _]
    have he := level_gap_lower_source_mass_le hH hH₁ b hb s st U
    exact (le_add_of_nonneg_right (norm_nonneg Y₀)).trans he
  have hfull : ‖z₁‖ + ‖zd‖ + ‖z₂‖ ≤ N * H⁻¹ * mass := by
    dsimp only [N]
    linarith only [hd', hbase]
  have hpow : H ^ (2 * levels.card + 19) ≤ H ^ (levels.card + 6) :=
    pow_le_pow_of_le_one hH.le hH₁ (by omega)
  have hbound : Real.exp (-F) * H ^ (2 * levels.card + 20) * (‖z₁‖ + ‖zd‖ + ‖z₂‖) ≤
      H * (Real.exp (-F) * (N * (H ^ (levels.card + 5) * mass))) := by
    refine (mul_le_mul_of_nonneg_left hfull (by positivity)).trans ?_
    have hm₀ : 0 ≤ N * mass := mul_nonneg hN (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg)
    calc
      _ = (Real.exp (-F) * (N * mass)) * H ^ (2 * levels.card + 19) := by
        rw [show 2 * levels.card + 20 = (2 * levels.card + 19) + 1 by omega, pow_succ]
        field_simp
      _ ≤ (Real.exp (-F) * (N * mass)) * H ^ (levels.card + 6) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.exp_pos _).le hm₀)
      _ = _ := by rw [show levels.card + 6 = (levels.card + 5) + 1 by omega, pow_succ]; ring
  have htail := projected_transport_reweighted_tail (levels := levels) (K := K) (C := C)
    hH hsmall hL hF hΔ₀ hΔ hN (memLp_bracket_fourier_toLp s) (Lp.memLp (T wt)) (Lp.memLp (T Y₀))
  have hpow₂ : H ^ (2 : ℕ) ≤ H ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  have hpow₄ : H ^ (2 : ℕ) ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  calc
    _ ≤ (H * (Real.exp (-F) * (N * (H ^ (levels.card + 5) * mass)))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbound 2
    _ ≤ H ^ (1 / 2 : ℝ) * (Real.exp (-F) * (N * (H ^ (levels.card + 5) * mass))) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hpow₂ (sq_nonneg _)
    _ = Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * (N * (H ^ (levels.card + 5) * mass)) ^ 2 := by ring
    _ ≤ 8 * N ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2) := htail
    _ ≤ 8 * N ^ 2 * H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow₄ (by positivity)) (by positivity)
    _ = _ := by dsimp only [N]; ring


/-- Applied lower-order operators on the actual three Schwartz inputs
give one square with the same two source norms as the cutoff estimate.
There is no separate density for the ordered spatial drift. -/
theorem scheduled_gap_lower_schwartz_rows_sq_le
    {A widths K : ℕ → ℝ} (ht : ∀ i, 0 < widths i) (hA : ∀ i, 0 ≤ A i)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {C h δ a : ℝ} (hC : 1 ≤ C) (hK : ∀ i, 2 < K i / C)
    (hsep : ∀ i j, i < j → 2 * C ^ 2 * K i < K j)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i j : ℕ) (hij : i ≤ j) {B : Fin 3 → ST → ℝ} {v : ScalarCoordinates 3 → ℂ}
    (b : Fin 3 → Sc) (s st U : Sc) (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hv : ContDiff ℝ ∞ v)
    (hb : ∀ k y, b k y = (B k (a, y) : ℂ))
    (hsv : ∀ y, s y = v (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y))
    {r L D : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hL₀ : 0 ≤ L) (hD : 0 ≤ D)
    (R E : Fin 5 → L² →L[ℂ] L²) (e : Fin 5 → Space → ℂ) :
    let H := sourceScheduleScale h δ a
    let J := sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs a
    let F := smoothLevel γ (δ / 32) A widths j a
    let Δ := fun k ↦ smoothStageIncrement A widths δ k a
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H (K i) (C / 2))
    let d := adjointSpatialDriftSlice b s
    let z₁ := T ((((H : ℂ)⁻¹) • s : Sc).toLp 2 volume)
    let zd := T (d.toLp 2 volume)
    let z₂ := T ((st + d).toLp 2 volume)
    let Z : Fin 5 → L² := ![z₁, zd, z₁, z₁, z₂]
    let X := annularTailX J K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
    let Y := annularTailY J K Δ (γ * a) C H (T (U.toLp 2 volume))
    let ρ := H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
    let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
    let m := J.card + 5 + (J.card + 8)
    let N := (K i / (2 * C) / 2)⁻¹ ^ m *
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) * H ^ (J.card + 8)
    let Dproj := 48 * (1 + M ^ 2) + 24 * N ^ 2
    let Dfar := 32 * (1 + M) ^ 2
    let f := fun ξ ↦ e 0 ξ - 2 * e 1 ξ - 2 * e 2 ξ + e 3 ξ + 2 * e 4 ξ
    (∀ k, ‖R k‖ ≤ H * L) →
    (∀ k, ‖E k‖ ≤ D * H ^ (2 * J.card + 20)) →
    (∀ k, e k =ᵐ[volume] (R k (P (Z k)) + E k (Z k) : L²)) →
    ∃ u : L², f =ᵐ[volume] u ∧ MemLp f 2 volume ∧
      ‖(r * Real.exp (-F)) • u‖ ^ 2 ≤
        (128 * (L ^ 2 * (10 * Dproj) + D ^ 2 * Dfar)) * ρ := by
  intro H J F Δ P d z₁ zd z₂ Z X Y ρ M m N Dproj Dfar f hR hE he
  let F₁ := smoothLevel γ (δ / 32) A widths i a
  let G := enlargedThresholdProjection (C / 2) H (K i)
  let w := s.toLp 2 volume
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hsmall : H ≤ Real.exp (-1) := by
    rw [← Real.log_le_log_iff hH (Real.exp_pos _), Real.log_exp]
    change 1 ≤ Real.log H⁻¹ at hL
    rw [Real.log_inv] at hL
    exact le_neg.mp hL
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hBase : γ * a ≤ F := by
    have hf := monotone_smoothLevel (γ := γ) (A := A) (show 0 ≤ δ / 32 by positivity) ht a (Nat.zero_le j)
    simpa only [F, smoothLevel_zero] using hf
  have hΔ (k : ℕ) := smoothStageIncrement_bounds (ht k) (hA k) hh hh₁ hδ ha
  have hFar := realized_gap_lower_input_exterior_mass_sq_le
    (levels := J) (K := K) (Δ := Δ) (C := C) hH hsmall hL hBase
    (fun k ↦ (hΔ k).1) (fun k _ ↦ (hΔ k).2.2) b hb s st U
  have hG (u : L²) : ‖P (T u)‖ = ‖G u‖ := by
    dsimp only [P, G]
    rw [levelGapFrequencyProjection_fourierTransform, LinearIsometryEquiv.norm_map]
  have hnorm₁ : ‖P z₁‖ = H⁻¹ * ‖G w‖ := by
    rw [hG]
    let L := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)
    change ‖G (L (((H : ℂ)⁻¹) • s))‖ = _
    rw [map_smul]
    dsimp only [G]
    rw [level_gap_projection_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hH.le]
    rfl
  have h₂ := (scheduled_gap_projected_transport_squared_cost ht hA hs hC hK hsep
    hh hh₁ hδ ha hL γ i (J.card + 8) b s st (U.toLp 2 volume) hB hv hb hsv hst).2
  have hsquared : H ^ (2 : ℕ) ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  have hcost : (48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 24 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2)
      ≤ Dproj * ρ := by
    have hp := mul_le_mul_of_nonneg_left hsquared (show 0 ≤ 24 * N ^ 2 by positivity)
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hp) (by positivity)).trans_eq (by
      dsimp only [Dproj, ρ]
      ring)
  have hdrift := scheduled_gap_projected_spatial_drift_sq_le ht hA hs hC hK hsep
    hh hh₁ hδ ha hL γ i b s st U hB hv hb hsv hst
  have hed : Real.exp (-F₁) ^ 2 * H ^ (1 / 2 : ℝ) * ‖P zd‖ ^ 2 ≤ 4 * (Dproj * ρ) := by
    rw [hG]
    calc
      _ ≤ 4 * (48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 24 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) := hdrift
      _ = 4 * ((48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 24 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost (by norm_num)
  have hpair : Real.exp (-F₁) ^ 2 * H ^ (1 / 2 : ℝ) * (‖P z₁‖ + ‖P z₂‖) ^ 2 ≤ Dproj * ρ := by
    rw [hnorm₁, hG]
    have hp : H⁻¹ * ‖G w‖ + ‖G ((st + d).toLp 2 volume)‖ ≤
        H⁻¹ * ‖G w‖ + ‖G ((st + d).toLp 2 volume)‖ + ‖G (U.toLp 2 volume)‖ :=
      le_add_of_nonneg_right (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2) (by positivity)).trans ?_
    dsimp only [G]
    simp only [enlarged_threshold_projection_half_eq_annular]
    exact h₂.trans hcost
  have hF : F₁ ≤ F := monotone_smoothLevel (show 0 ≤ δ / 32 by positivity) ht a hij
  have hweight : Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) ≤ Real.exp (-F₁) ^ 2 * H ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hF)) 2)
      (Real.rpow_nonneg hH.le _)
  have hlocal : Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * (‖P z₁‖ + ‖P zd‖ + ‖P z₂‖) ^ 2 ≤
      (10 * Dproj) * ρ := by
    let w₀ := Real.exp (-F₁) ^ 2 * H ^ (1 / 2 : ℝ)
    calc
      _ ≤ w₀ * (‖P z₁‖ + ‖P zd‖ + ‖P z₂‖) ^ 2 :=
        mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
      _ ≤ w₀ * (2 * ((‖P z₁‖ + ‖P z₂‖) ^ 2 + ‖P zd‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖P z₁‖ + ‖P z₂‖ - ‖P zd‖)])
          (by dsimp only [w₀]; positivity)
      _ = 2 * (w₀ * (‖P z₁‖ + ‖P z₂‖) ^ 2 + w₀ * ‖P zd‖ ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hpair hed)
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  exact scheduled_gap_five_ordered_errors_sq_le hH hH₁ hr hL₀ hD z₁ zd z₂ R E hR hE e hlocal hFar he

end NLW
