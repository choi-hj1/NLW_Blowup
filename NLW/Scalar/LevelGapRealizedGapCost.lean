module

public import NLW.Scalar.LevelGapRealizedMetricBudgets

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Realized physical Hill profile budgets for the level-gap rows

Proof of Lemma 9.4 (scalar level gap). The Hill cost theorems of `LevelGapUniformCosts` are stated
for a scalar profile `P (s, θ)` in the squared metric radius `s`, which must be smooth, `π`-periodic
in the phase and vanish for large `s`. The physical Hill kernels use instead the entries of the
three matrix profiles `levelGapProfiles V M χ j` evaluated at the angular radius `2π √s`.

Here we prove that every such entry (for a profile with radial support in
`[l, u]`, `0 < l`) is a smooth, `π`-periodic scalar profile vanishing above
`(u / 2π) ^ 2`, identify it with `levelGapPhysicalProfile` on the realized
metric slices, and instantiate the realized Hill amplitude budgets for the
actual metric `d h` of the data of
`exists_forward_blowup_of_periodic_graph_base_punctured`. One exterior point
`x₀` and one family of constants (fixed before `h`, the time, the phase and
the entry) serve all three profiles and all four entries. Finally the budgets
are recast in the exact form of the profile hypothesis of
`exists_uniform_level_gap_ordered_hill_cost` with `loss = 10`.

Not supplied here: the normalized moments of the realized potential `W h`, the
slow-entry jets, the Weyl operator identifications and the assembly of
`GapCost`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff SchwartzMap Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Σ" => (volume + Measure.dirac (0 : Space))

/-- One entry of a localized Hill profile as a function of the squared metric
radius and the phase. -/
@[expose] def levelGapHillEntry (V : ℝ → ℝ) (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (χ : ℝ → ℝ)
    (j : Fin 3) (k l : Fin 2) (p : ℝ × ℝ) : ℝ :=
  levelGapProfiles V M χ j ((2 * Real.pi) * Real.sqrt p.1, p.2) k l

/-- The entries of a radially localized Hill profile are smooth in the squared
radius, since the profile vanishes near the zero radius. -/
theorem contDiff_levelGapHillEntry {V : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {χ : ℝ → ℝ} {j : Fin 3} {l u : ℝ} (hl : 0 < l)
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V M χ j))
    (hs : ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V M χ j (v, θ) = 0) (k k' : Fin 2) :
    ContDiff ℝ ∞ (levelGapHillEntry V M χ j k k') := by
  have hsm := contDiff_levelGapProfiles_sqrt hl hprof
    (fun v hv ϑ ↦ hs v (fun h ↦ (not_le_of_gt hv) h.1) ϑ)
  exact (contDiff_pi.mp (contDiff_pi.mp hsm k)) k'

/-- The entries of a periodic Hill profile are `π`-periodic in the phase. -/
theorem periodic_levelGapHillEntry {V : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {χ : ℝ → ℝ} {j : Fin 3}
    (hper : ∀ v, Function.Periodic (fun θ ↦ levelGapProfiles V M χ j (v, θ)) Real.pi)
    (k k' : Fin 2) (s : ℝ) :
    Function.Periodic (fun θ ↦ levelGapHillEntry V M χ j k k' (s, θ)) Real.pi :=
  fun ϑ ↦ congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A k k')
    (hper ((2 * Real.pi) * Real.sqrt s) ϑ)

/-- The entries vanish above the squared converted outer radius. -/
theorem levelGapHillEntry_eq_zero {V : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {χ : ℝ → ℝ} {j : Fin 3} {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hs : ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V M χ j (v, θ) = 0) (k k' : Fin 2) :
    ∀ s > (u / (2 * Real.pi)) ^ 2, ∀ θ, levelGapHillEntry V M χ j k k' (s, θ) = 0 := by
  intro s hv ϑ
  have hκ : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hsqrt := (Real.lt_sqrt (div_nonneg (hl.le.trans hlu) hκ.le)).2 hv
  have huv : u < (2 * Real.pi) * Real.sqrt s :=
    (div_lt_iff₀ hκ).1 hsqrt |>.trans_eq (mul_comm _ _)
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A k k')
    (hs ((2 * Real.pi) * Real.sqrt s) (fun h ↦ (not_le_of_gt huv) h.2) ϑ)

/-- On a metric slice, the scalar entry at the squared scaled metric radius is
the corresponding entry of the physical profile. -/
theorem levelGapHillEntry_levelMetricSq (V : ℝ → ℝ) (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (χ : ℝ → ℝ) (j : Fin 3) (B : ℝ × Space → LevelMetric) (H θ : ℝ → ℝ) (t : ℝ)
    (k k' : Fin 2) (x ξ : Space) :
    levelGapHillEntry V M χ j k k' (levelMetricSq (B (t, x)) (H t • ξ), θ t) =
      levelGapPhysicalProfile V M χ j B H θ t x ξ k k' := rfl

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Proof of Lemma 9.4 (scalar level gap), realized physical Hill budgets. For three smooth,
`π`-periodic localized Hill profiles with radial support in `[l, u]`, `0 < l`, the physical Weyl
amplitudes of all their entries on the actual metric slices `levelScheduleMetric (d h)` have a
common exterior point `x₀` and envelopes with low moment at most `Lh m` and high moment at most `Dh
m * H⁻¹ ^ (m + 5)`, all fixed before `h`, the time and the phase. -/
theorem exists_graph_join_realized_physical_hill_budgets
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {V : ℝ → ℝ} {Mh : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u)
    (hprof : ∀ j, ContDiff ℝ ∞ (levelGapProfiles V Mh χ j))
    (hper : ∀ j v, Function.Periodic (fun θ ↦ levelGapProfiles V Mh χ j (v, θ)) Real.pi)
    (hs : ∀ j, ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V Mh χ j (v, θ) = 0) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
    ∃ (x₀ : Space) (Lh Dh : ℕ → ℝ), (∀ m, 0 ≤ Lh m) ∧ (∀ m, 0 ≤ Dh m) ∧
      ∀ m, ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ a, 0 ≤ a → sourceScheduleScale h δ a ≤ 1 →
      ∀ (θ : ℝ → ℝ) (j : Fin 3) (k k' : Fin 2),
        let H := sourceScheduleScale h δ a
        let q := levelGapPhysicalAmplitude V Mh χ j
          (fun z : ST ↦ levelScheduleMetric (d h) z.1 z.2) (sourceScheduleScale h δ) θ x₀ k k' a
        ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
          (∀ z ξ, ‖q z ξ‖ ≤ E z) ∧ (∀ z ξ ζ, ‖q z ξ - q z ζ‖ ≤ H * E z * ‖ξ - ζ‖) ∧
          Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
          (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ Lh m ∧
          Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
          (∫ z, E z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ Dh m * H⁻¹ ^ (m + 5) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR d
  obtain ⟨S, x₀, c, T₀, T₁, hS, hx₀, hc, hT₀, hT₁, hyp⟩ :=
    exists_graph_join_realized_metric_hill_hypotheses rate eG eW base hData hδ hη hr hw hε
  have hb (e : Fin 3 × Fin 2 × Fin 2) (m : ℕ) :=
    exists_uniform_level_gap_hill_amplitude_bounds
      (contDiff_levelGapHillEntry hl (hprof e.1) (hs e.1) e.2.1 e.2.2)
      (periodic_levelGapHillEntry (hper e.1) e.2.1 e.2.2)
      (levelGapHillEntry_eq_zero hl hlu (hs e.1) e.2.1 e.2.2) hc hT₀ (hT₁ m) hS hx₀ m
  choose Lf Df hLf hDf hbf using hb
  refine ⟨x₀, fun m ↦ ∑ e, Lf e m, fun m ↦ ∑ e, Df e m,
    fun m ↦ Finset.sum_nonneg fun e _ ↦ hLf e m, fun m ↦ Finset.sum_nonneg fun e _ ↦ hDf e m, ?_⟩
  intro m h hh a ha hH θ j k k' H q
  obtain ⟨hsm, hext, hell, hlo, hhi⟩ := hyp h hh a ha
  have hHp : 0 < H := mul_pos hh.1 (Real.exp_pos _)
  obtain ⟨E, hEm, hE0, hq, hlip, hi0, hb0, hi1, hb1⟩ := hbf (j, k, k') m hHp hH _ (θ a) hsm
    hext hell (fun i hi x ↦ hlo i (hi.trans (by norm_num)) x) (hhi m)
  have hL : Lf (j, k, k') m ≤ ∑ e, Lf e m :=
    Finset.single_le_sum (fun e _ ↦ hLf e m) (Finset.mem_univ _)
  have hD : Df (j, k, k') m ≤ ∑ e, Df e m :=
    Finset.single_le_sum (fun e _ ↦ hDf e m) (Finset.mem_univ _)
  exact ⟨E, hEm, hE0, hq, hlip, hi0, hb0.trans hL, hi1,
    hb1.trans (mul_le_mul_of_nonneg_right hD (pow_nonneg (inv_nonneg.mpr hHp.le) _))⟩

/-- The half-scale power of the ordered Hill row with loss ten. -/
theorem inv_pow_eq_rpow_ordered_hill_loss {H : ℝ} (hH : 0 < H) (n : ℕ) :
    H⁻¹ ^ (2 * (n + 3) + 5 + 5) = H ^ (-(((4 * (n + 3) + 10 : ℕ) : ℝ) + 10) / 2) := by
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hH.le]
  congr 1
  push_cast
  ring

/-- Proof of Lemma 9.4 (scalar level gap): the realized physical Hill profile budgets in the exact
form of the profile-moment hypothesis of `exists_uniform_level_gap_ordered_hill_cost` with `loss =
10`, for the physical matrix kernels `levelGapPhysicalMatrixKernel` of the three profiles on the
actual metric slices. The exterior point and the constants `Lo n`, `Do n` are fixed before `h`, the
time and the phase. -/
theorem exists_graph_join_realized_ordered_hill_profile_budgets
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {V : ℝ → ℝ} {Mh : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u)
    (hprof : ∀ j, ContDiff ℝ ∞ (levelGapProfiles V Mh χ j))
    (hper : ∀ j v, Function.Periodic (fun θ ↦ levelGapProfiles V Mh χ j (v, θ)) Real.pi)
    (hs : ∀ j, ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V Mh χ j (v, θ) = 0) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
    ∃ (x₀ : Space) (Lo Do : ℕ → ℝ), (∀ n, 0 ≤ Lo n) ∧ (∀ n, 0 ≤ Do n) ∧
      ∀ n, ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ t, 0 ≤ t → sourceScheduleScale h δ t ≤ 1 →
      ∀ θ : ℝ → ℝ,
        let H := sourceScheduleScale h δ
        let g := fun z : ST ↦ levelScheduleMetric (d h) z.1 z.2
        let W := fun j ↦ levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V Mh χ j g H θ t) x₀
        let m : ℕ := 4 * (n + 3) + 10
        ∀ v k j, ∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
          (∀ x ξ, ‖(W v).amplitude x ξ k j‖ ≤ E x) ∧
          (∀ x ξ ζ, ‖(W v).amplitude x ξ k j - (W v).amplitude x ζ k j‖ ≤
            H t * E x * ‖ξ - ζ‖) ∧
          Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
          (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ Lo n ∧
          Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (m + 5)) Σ ∧
          (∫ x, E x * (1 + ‖x‖) ^ (m + 5) ∂Σ) ≤ Do n * H t ^ (-((m : ℝ) + 10) / 2) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR d
  obtain ⟨x₀, Lh, Dh, hLh, hDh, hb⟩ := exists_graph_join_realized_physical_hill_budgets
    rate eG eW base hData hδ hη hr hw hε hl hlu hprof hper hs
  refine ⟨x₀, fun n ↦ Lh (2 * (n + 3) + 5), fun n ↦ Dh (2 * (n + 3) + 5),
    fun n ↦ hLh _, fun n ↦ hDh _, ?_⟩
  intro n h hh t ht hH θ H g W m vv k j
  obtain ⟨E, hEm, hE0, hq, hlip, hi0, hb0, hi1, hb1⟩ := hb (2 * (n + 3) + 5) h hh t ht hH θ vv k j
  have hm : m + 5 = 2 * (2 * (n + 3) + 5) + 5 := by dsimp only [m]; omega
  have hHp : 0 < H t := mul_pos hh.1 (Real.exp_pos _)
  refine ⟨E, hEm, hE0, hq, hlip, hi0, hb0, ?_, ?_⟩
  · rw [hm]; exact hi1
  · rw [hm]
    refine hb1.trans_eq ?_
    rw [inv_pow_eq_rpow_ordered_hill_loss hHp n]

end NLW
