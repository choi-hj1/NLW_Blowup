module

public import NLW.Scalar.LevelGapFrozenPositivity
public import NLW.Acoustic.GraphJoinFirstCutoff

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Graph-join cycle schedules for frozen oscillator forms -/

public section

open Filter Set WithLp MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "ST" => ℝ × Space
local notation "κ" => (2 * Real.pi)

private theorem angular_factor_pos : 0 < κ := mul_pos zero_lt_two Real.pi_pos

private theorem one_le_angular_factor : 1 ≤ κ := by
  linarith only [Real.one_le_pi_div_two]

private theorem frozen_energy_eq {V : ℝ → ℝ} {S : ℝ → Mat}
    (hS : DifferentiableAt ℝ S θ) (k : ℝ) :
    annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ) =
      deriv S θ + (annularHillGenerator k (V θ))ᵀ * S θ +
        S θ * annularHillGenerator k (V θ) - 1 := by
  have hd := hS.hasFDerivAt.comp (k, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt (S ∘ Prod.snd) _ (k, θ) at hd
  rw [annularEnergyMatrix, hd.fderiv]
  rfl

private theorem doubled_frozen_covariant_lower_bound {V : ℝ → ℝ} {S : ℝ → Mat}
    {k θ : ℝ} (hS : DifferentiableAt ℝ S θ)
    (hpos : (annularEnergyMatrix (S ∘ Prod.snd)
      (levelGapGenerator V) (0, 1) (k, θ)).PosDef) (x : Fin 2 → ℝ) :
    let F := fun t ↦ (2 : ℝ) • S t
    let A := annularHillGenerator k (V θ)
    2 * ‖toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ ((deriv F θ + Aᵀ * F θ + F θ * A) *ᵥ x) := by
  intro F A
  rw [frozen_energy_eq hS k] at hpos
  have hq := hpos.posSemidef.dotProduct_mulVec_nonneg x
  have hsq : x ⬝ᵥ x = ‖toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hsq] at hq
  have hd : deriv F θ = (2 : ℝ) • deriv S θ := deriv_const_smul (2 : ℝ) hS
  rw [hd]
  change _ ≤ x ⬝ᵥ (((2 : ℝ) • deriv S θ + Aᵀ * ((2 : ℝ) • S θ) +
    ((2 : ℝ) • S θ) * A) *ᵥ x)
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_add,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith only [hq]

/-- Each derivative of a smooth profile with radially bounded support and
periodic angle is bounded on the entire frequency-angle plane. -/
theorem exists_frozen_profile_jet_bound {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × ℝ → Y} {l u : ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ k, Function.Periodic (fun θ ↦ f (k, θ)) Real.pi)
    (hz : ∀ k ∉ Icc l u, ∀ θ, f (k, θ) = 0) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
  let df := iteratedFDeriv ℝ m f
  have hdf : Continuous df := hf.continuous_iteratedFDeriv (by simp)
  have hperiod (k : ℝ) : Function.Periodic (fun θ ↦ df (k, θ)) Real.pi := by
    intro θ
    have hshift : (fun x : ℝ × ℝ ↦ f (x + (0, Real.pi))) = f := by
      funext ⟨k, t⟩
      simpa only [Prod.mk_add_mk, add_zero] using hp k t
    have hd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) m (0, Real.pi) (k, θ) (f := f)
    rw [hshift] at hd
    exact (by simpa only [df, Prod.mk_add_mk, add_zero] using hd.symm)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc l u ×ˢ Icc 0 Real.pi)).exists_bound_of_continuousOn hdf.continuousOn
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  rintro ⟨k, θ⟩
  by_cases hk : k ∈ Icc l u
  · obtain ⟨t, ht, heq⟩ := (hperiod k).exists_mem_Ico₀ Real.pi_pos θ
    change ‖df (k, θ)‖ ≤ _
    rw [heq]
    exact (hC (k, t) ⟨hk, Ico_subset_Icc_self ht⟩).trans (le_max_left _ _)
  · have he : f =ᶠ[𝓝 (k, θ)] (0 : ℝ × ℝ → Y) := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (isClosed_Icc.isOpen_compl.mem_nhds hk)] with x hx
      exact hz x.1 hx x.2
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact zero_le_one.trans (le_max_right _ _)

/-- Positive frozen forms give smooth test and factor symbols, with global
supremum bounds at each derivative order and positivity on the closed cutoff
support. -/
theorem levelGapFrozenProfiles_supported_jet_bounds
    {V : ℝ → ℝ} {S : ℝ → Mat} {n r : ℝ}
    (hr : 0 < r) (hV : ContDiff ℝ ∞ V) (hS : ContDiff ℝ ∞ S)
    (hVp : Function.Periodic V Real.pi) (hSp : Function.Periodic S Real.pi)
    (hpos : ∀ k, |k - n| ≤ 2 * r → ∀ θ,
      (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ)).PosDef) :
    let χ := levelGapRadialCutoff n r
    tsupport χ ⊆ Icc (n - r) (n + r) ∧
    (∀ k ∈ tsupport χ, ∀ θ,
      (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ)).PosDef) ∧
    ∀ j, ContDiff ℝ ∞ (levelGapProfiles V S χ j) ∧
      ∀ m : ℕ, ∃ C > (0 : ℝ), ∀ x, ‖iteratedFDeriv ℝ m (levelGapProfiles V S χ j) x‖ ≤ C := by
  intro χ
  have hs := tsupport_levelGapRadialCutoff_subset (k := n) hr
  have hsub : Icc (n - r) (n + r) ⊆ Ioo (n - 2 * r) (n + 2 * r) := by
    intro k hk
    exact ⟨by linarith only [hr, hk.1], by linarith only [hr, hk.2]⟩
  have hU (k : ℝ) (hk : k ∈ Ioo (n - 2 * r) (n + 2 * r)) :=
    hpos k (abs_le.mpr ⟨by linarith only [hk.1], by linarith only [hk.2]⟩)
  refine ⟨hs, fun k hk ↦ hU k (hsub (hs hk)), fun j ↦ ?_⟩
  obtain ⟨hd, hp, hz⟩ := levelGapProfiles_spec isOpen_Ioo hV hS hVp hSp
    (contDiff_levelGapRadialCutoff n r) (hs.trans hsub) hU j
  exact ⟨hd, exists_frozen_profile_jet_bound hd hp (fun k hk ↦ hz k (fun h ↦ hk (hs h)))⟩

/-- The threshold bracket bounds place the same transition in the Fourier
annulus used by the graph-join weights. -/
theorem mem_annularBand_of_cycle_threshold_bracket {C K H : ℝ} {ξ : Space}
    (hC : 10 ≤ C) (hK : 1 ≤ K)
    (hbr : H * japaneseBracket ξ ∈ Ioo (10 * K / C) (C * K / 10)) :
    ξ ∈ annularBand H K C := by
  have hCpos : 0 < C := by linarith only [hC]
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hKC := div_nonneg hKpos.le hCpos.le
  have hCK := mul_nonneg hCpos.le hKpos.le
  change K / C ≤ H * japaneseBracket ξ ∧ H * japaneseBracket ξ ≤ C * K
  have hlo : 10 * (K / C) < H * japaneseBracket ξ := by
    rw [← mul_div_assoc]
    exact hbr.1
  exact ⟨by linarith only [hKC, hlo], by linarith only [hCK, hbr.2]⟩

/-- Select cycle cutoffs using the reduced frozen widths and retain their
angular delay cap. The threshold factor, minimum center, and width exponent
are specified before the trial scale. The factor two on the frozen form
recovers the twice-identity margin directly from its certified positivity. -/
theorem exists_oscillator_graphJoin_frozen_cycle_threshold_schedule :
    ∃ M₀ ≥ (4 : ℝ), ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ θ, HasDerivAt P (v θ) θ) → (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) →
        0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
        let η := Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        let a := stripWidth (pulseExponent p) / η
        ((p : ℝ) + 1) / Real.pi ≤ η ∧ η ≤ ((p : ℝ) + 3) / Real.pi ∧
        ContDiff ℝ ∞ V ∧ Function.Periodic V Real.pi ∧ 0 < a ∧
        (∃ Vℂ : ℂ → ℂ, DifferentiableOn ℂ Vℂ (horizontalStrip a) ∧
          (∀ θ : ℝ, Vℂ (θ : ℂ) = (V θ : ℂ)) ∧
          EqOn (fun z : ℂ ↦ Vℂ (z + (Real.pi : ℂ))) Vℂ (horizontalStrip a) ∧
          ∀ ⦃R₀ : ℝ⦄ ⦃W : ℂ → ℂ⦄, DifferentiableOn ℂ W (horizontalStrip R₀) →
            (∀ᶠ θ : ℝ in 𝓝 0, W (θ : ℂ) = (V θ : ℂ)) → R₀ ≤ a) ∧
        ∃ (n w r : ℕ → ℝ) (S : ℕ → ℝ → Mat) (c₀ C₀ α : ℝ),
          0 < c₀ ∧ 0 < C₀ ∧ 0 < α ∧ α ≤ 1 ∧
          StrictMono n ∧ Tendsto n atTop atTop ∧
          (∀ j, 2 / 3 ≤ n (j + 1) - n j ∧ n (j + 1) / n j ≤ M₀) ∧
          (∀ j, 0 < w j ∧ 4 * w j < n j ∧ r j = α * w j ∧
            c₀ * Real.exp (-2 * a * n j) ≤ r j ∧ r j ≤ C₀ / n j ∧
            ContDiff ℝ ∞ (S j) ∧ Function.Periodic (S j) Real.pi ∧
            (∀ θ, (S j θ).IsSymm) ∧
            ∀ k, |k - n j| ≤ 2 * r j → ∀ θ,
              (annularEnergyMatrix (S j ∘ Prod.snd)
                (levelGapGenerator V) (0, 1) (k, θ)).PosDef) ∧
          ∀ (C K₁ ε : ℝ), 10 ≤ C → 0 < ε →
            ∃ σ : ℕ → ℕ, StrictMono σ ∧
              let Nω := n ∘ σ
              let rω := r ∘ σ
              let K := fun i ↦ Nω i / κ
              let width := fun i ↦ rω i / κ
              let Sσ := fun i θ ↦ (2 : ℝ) • S (σ i) θ
              let χ := fun i ↦ levelGapRadialCutoff (Nω i) (rω i)
              StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C < K 0 ∧
              (∀ i, 1 ≤ K i ∧ K₁ ≤ K i ∧ 2 * a * Nω i ≤ ε * Nω i ^ 16 ∧
                0 < width i) ∧
              (∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)) ∧
              (∀ i j, i < j → C ^ 2 * K i ≤ K j ∧
                4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j) ∧
              (∀ i k, k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
                κ * k ∈ Icc (Nω i - rω i / 2) (Nω i + rω i / 2) ∧
                κ * k ∈ Ioo (Nω i - 4 * rω i) (Nω i + 4 * rω i) ∧
                χ i (κ * k) = 1 ∧
                ContDiff ℝ ∞ (Sσ i) ∧ Function.Periodic (Sσ i) Real.pi ∧
                (∀ θ, (Sσ i θ).IsSymm) ∧
                (∀ (θ : ℝ) (x : Fin 2 → ℝ),
                  let A₂ := annularHillGenerator (κ * k) (V θ)
                  2 * ‖toLp 2 x‖ ^ 2 ≤
                    x ⬝ᵥ ((deriv (Sσ i) θ + A₂ᵀ * Sσ i θ + Sσ i θ * A₂) *ᵥ x)) ∧
                let T := fun θ ↦
                  let A₂ := annularHillGenerator (κ * k) (V θ)
                  deriv (Sσ i) θ + A₂ᵀ * Sσ i θ + Sσ i θ * A₂ - 1
                ContDiff ℝ ∞ T ∧ ∀ θ, (T θ).PosDef) ∧
              (∀ i, 0 < Nω i - rω i ∧ tsupport (χ i) ⊆ Icc (Nω i - rω i) (Nω i + rω i) ∧
                (∀ k ∈ tsupport (χ i), ∀ θ,
                  (annularEnergyMatrix (Sσ i ∘ Prod.snd)
                    (levelGapGenerator V) (0, 1) (k, θ)).PosDef) ∧
                ∀ j, ContDiff ℝ ∞ (levelGapProfiles V (Sσ i) (χ i) j) ∧
                  ∀ m : ℕ, ∃ L > (0 : ℝ), ∀ x,
                    ‖iteratedFDeriv ℝ m (levelGapProfiles V (Sσ i) (χ i) j) x‖ ≤ L) ∧
              (∀ i (B : LevelMetric) (H : ℝ) (ξ : Space),
                let k := Real.sqrt (levelMetricSq B (H • ξ))
                k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
                (∀ θ, (annularEnergyMatrix (Sσ i ∘ Prod.snd)
                  (levelGapGenerator V) (0, 1) (levelGapAngularRadius B H ξ, θ)).PosDef) ∧
                (H * japaneseBracket ξ ∈ Ioo (10 * K i / C) (C * K i / 10) →
                  ξ ∈ annularBand H (K i) C)) ∧
              ∀ (D B hShift b₁ b₂ τ M ε₁ ε₂ : ℕ → ℝ)
                (γ c a₀ t₀ ρ : ℝ) {h δ : ℝ}, 0 < h → 0 < δ →
                (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 →
                (∀ i, 1 ≤ B i) → 1 ≤ D 0 → (∀ i, 0 < hShift i) →
                (∀ i, 0 < τ i) → (∀ i, 0 < ε₁ i) → (∀ i, 0 < ε₂ i) →
                ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
                  (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
                  max a₀ (max 0 (t₀ + 2 * ρ)) ≤ aₛ ∧
                  (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
                  (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
                  (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
                  (∀ i, b₁ i < A i / 2 ∧ b₂ i < A i / 2) ∧
                  (∀ i, max (max (Nω i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
                    (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * B i))) <
                      levelDelayLog h δ (A i / 2)) ∧
                  (∀ i, B i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
                  (∀ i, (Nω i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
                  (∀ i s, A i - Real.sqrt (A i) ≤ s →
                    K i ≤ levelDelayLog h δ s ^ (1 / 16 : ℝ) ∧
                    Nω i ≤ levelDelayLog h δ s ^ (1 / 16 : ℝ) ∧
                    (rω i)⁻¹ ≤ c₀⁻¹ * sourceScheduleScale h δ s ^ (-ε) ∧
                    (width i)⁻¹ ≤ (κ * c₀⁻¹) * sourceScheduleScale h δ s ^ (-ε) ∧
                    sourceScheduleScale h δ s < hShift i ∧
                    sourceScheduleScale h δ s < ε₁ (i + 1) ∧
                    sourceScheduleScale h δ s < ε₂ (i + 1) ∧
                    B i * sourceScheduleScale h δ s ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
                    B i * sourceScheduleScale h δ s ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
                    |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) s| < τ i ∧
                    (s ≤ A i → B i * Real.sqrt (levelDelayLog h δ s) / (Real.sqrt (A i)) ^ 2 <
                      (10 ^ 6 : ℝ)⁻¹)) ∧
                  let N := delayedLevelCount A hB
                  (∀ s, 0 ≤ s → levelDelayLog h δ s ^ (-(1 / 2) : ℝ) *
                    levelReconstructionSum D (N s) ≤ 1) ∧
                  (∀ s, aₛ ≤ s →
                    let j := N s
                    let m := 365 + j
                    let H := sourceScheduleScale h δ s
                    (c ^ (-(m : ℝ)) + c ^ (4 - (m : ℝ))) * M j *
                      H ^ ((m : ℝ) / 2 - 2 - (j : ℝ) / 32 - 180) ≤ 1) ∧
                  (∀ s, aₛ ≤ s → sourceScheduleScale h δ s < ε₁ (N s) ∧
                    sourceScheduleScale h δ s < ε₂ (N s)) ∧
                  ∀ s, 0 < N s →
                    K (N s - 1) ≤ levelDelayLog h δ s ^ (1 / 16 : ℝ) ∧
                    Nω (N s - 1) ≤ levelDelayLog h δ s ^ (1 / 16 : ℝ) ∧
                    (rω (N s - 1))⁻¹ ≤ c₀⁻¹ * sourceScheduleScale h δ s ^ (-ε) ∧
                    (width (N s - 1))⁻¹ ≤ (κ * c₀⁻¹) * sourceScheduleScale h δ s ^ (-ε) ∧
                    sourceScheduleScale h δ s < ε₁ (N s) ∧ sourceScheduleScale h δ s < ε₂ (N s) := by
  obtain ⟨M₀, hM₀, p₀, hp₀, hfrozen⟩ := exists_oscillator_levelGapFrozenForms
  obtain ⟨_, _, p₁, _, hanalytic⟩ := exists_oscillator_annular_gap_forms_with_sequence
  refine ⟨M₀, hM₀, max p₀ p₁, hp₀.trans (le_max_left _ _), ?_⟩
  intro p P v hp hpmin hP hv hP₀ hv₀ hleast V η a
  obtain ⟨hV, hVp, ha, n, w, r, S, c₀, C₀, α, hc₀, hC₀, hα, hα₁, hn, htop, hspacing, hgap⟩ :=
    hfrozen hp ((le_max_left _ _).trans hpmin) hP hv hP₀ hv₀ hleast
  obtain ⟨hηlo, hηhi, _, _, _, hstrip, _⟩ :=
    hanalytic hp ((le_max_right _ _).trans hpmin) hP hv hP₀ hv₀ hleast
  refine ⟨hηlo, hηhi, hV, hVp, ha, hstrip, n, w, r, S, c₀, C₀, α,
    hc₀, hC₀, hα, hα₁, hn, htop, hspacing, ?_, ?_⟩
  · intro j
    obtain ⟨hw, hnw, hr, hlo, hhi, hs, hper, hsym, hpos⟩ := hgap j
    exact ⟨hw, hnw, hr, hlo, hhi, hs, hper, hsym, hpos⟩
  intro C K₁ ε hC hε
  have hp₁ : 1 ≤ p := (by decide : 1 ≤ 3).trans (hp₀.trans ((le_max_left _ _).trans hpmin))
  let lower := max (κ * (100 * C + 1)) (max (κ * K₁) (2 * a / ε))
  obtain ⟨σ, hσ, hNω, hNωtop, _, hmin, hsucc, hsep, hschedule⟩ :=
    exists_graphJoin_threshold_schedule (K₁ := lower) htop hp₁
      ((by norm_num : (1 : ℝ) ≤ 10).trans hC)
  let Nω := n ∘ σ
  let rω := r ∘ σ
  let K (i : ℕ) := Nω i / κ
  let width (i : ℕ) := rω i / κ
  have hK : StrictMono K := fun i j hij ↦
    (div_lt_div_iff_of_pos_right angular_factor_pos).mpr (hNω hij)
  have hKtop : Tendsto K atTop atTop := tendsto_cycle_centers_atTop hNωtop
  have hmargin (i : ℕ) : 100 * C + 1 ≤ K i := by
    apply (le_div_iff₀ angular_factor_pos).mpr
    exact (mul_comm _ κ).le.trans ((le_max_left _ _).trans (hmin i).2)
  have hK₁ (i : ℕ) : 1 ≤ K i := by linarith only [hC, hmargin i]
  have hlower (i : ℕ) : K₁ ≤ K i := by
    apply (le_div_iff₀ angular_factor_pos).mpr
    exact (mul_comm _ κ).le.trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (hmin i).2))
  have hle (i : ℕ) : K i ≤ Nω i :=
    div_le_self (zero_le_one.trans (hmin i).1) one_le_angular_factor
  have hrω (i : ℕ) : 0 < rω i := by
    change 0 < r (σ i)
    rw [(hgap (σ i)).2.2.1]
    exact mul_pos hα (hgap (σ i)).1
  have hw (i : ℕ) : 0 < width i := div_pos (hrω i) angular_factor_pos
  have hcenter (i : ℕ) : 2 * a * Nω i ≤ ε * Nω i ^ 16 := by
    have hb : 2 * a ≤ ε * Nω i :=
      ((div_le_iff₀ hε).mp
        ((le_max_right _ _).trans ((le_max_right _ _).trans (hmin i).2))).trans_eq
        (mul_comm (Nω i) ε)
    calc
      _ ≤ (ε * Nω i) * Nω i := mul_le_mul_of_nonneg_right hb (zero_le_one.trans (hmin i).1)
      _ = ε * Nω i ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hmin i).1 (by decide)) hε.le
  have hsuccCycles (i : ℕ) : 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1) := by
    dsimp only [K]
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right angular_factor_pos).mpr (hsucc i)
  have hsepCycles (i j : ℕ) (hij : i < j) :
      C ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j := by
    dsimp only [K]
    rw [← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff_of_pos_right angular_factor_pos, div_le_div_iff_of_pos_right angular_factor_pos]
    exact hsep i j hij
  let Sσ := fun i θ ↦ (2 : ℝ) • S (σ i) θ
  have hS (i : ℕ) : ContDiff ℝ ∞ (Sσ i) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ (2 : ℝ))).smul (hgap (σ i)).2.2.2.2.2.1
  have hSp (i : ℕ) : Function.Periodic (Sσ i) Real.pi := by
    intro θ
    exact congrArg ((2 : ℝ) • ·) ((hgap (σ i)).2.2.2.2.2.2.1 θ)
  have hSym (i : ℕ) (θ : ℝ) : (Sσ i θ).IsSymm := by
    exact ((hgap (σ i)).2.2.2.2.2.2.2.1 θ).smul _
  have hcov (i : ℕ) (k : ℝ) (hk : |k - Nω i| ≤ 2 * rω i) (θ : ℝ) (x : Fin 2 → ℝ) :
      let A₂ := annularHillGenerator k (V θ)
      2 * ‖toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ ((deriv (Sσ i) θ + A₂ᵀ * Sσ i θ + Sσ i θ * A₂) *ᵥ x) :=
    doubled_frozen_covariant_lower_bound
      ((hgap (σ i)).2.2.2.2.2.1.differentiable (by simp) θ)
      ((hgap (σ i)).2.2.2.2.2.2.2.2 k hk θ) x
  have hpos (i : ℕ) (k : ℝ) (hk : |k - Nω i| ≤ 2 * rω i) (θ : ℝ) :=
    posDef_annularEnergyMatrix_of_frozen_covariant_bound
      ((hS i).differentiable (by simp) θ) (hSym i) (hcov i k hk θ)
  refine ⟨σ, hσ, hK, hKtop, by linarith only [hmargin 0],
    fun i ↦ ⟨hK₁ i, hlower i, hcenter i, hw i⟩, hsuccCycles, hsepCycles, ?_, ?_, ?_, ?_⟩
  · intro i k hk
    have hkω := (mem_levelTransition_cycles_iff Nω rω i k).mp hk
    have hi := (levelTransition_bounds (zero_lt_one.trans_le (hmin i).1) (hrω i)).2.2.2.2 hkω
    have hd := (abs_angular_frequency_sub_le_of_levelTransition hk).trans
      (show rω i / 2 ≤ 2 * rω i by linarith only [hrω i])
    refine ⟨levelTransition_cycles_mem_angular_plateau Nω rω i hk, hi,
      levelGapRadialCutoff_eq_one_on_levelTransition (hrω i) hk, hS i, hSp i,
      hSym i, hcov i _ hd, contDiff_annular_covariant_deriv_sub_one _ (hS i) hV, ?_⟩
    intro θ
    have he := hpos i (κ * k) hd θ
    rw [frozen_energy_eq ((hS i).differentiable (by simp) θ) (κ * k)] at he
    exact he
  · intro i
    obtain ⟨hw, hfour, heq, _⟩ := hgap (σ i)
    have hsmall : rω i ≤ w (σ i) := by
      change r (σ i) ≤ w (σ i)
      rw [heq]
      exact mul_le_of_le_one_left hw.le hα₁
    exact ⟨by
      change 0 < n (σ i) - rω i
      linarith only [hw, hfour, hsmall],
      levelGapFrozenProfiles_supported_jet_bounds (hrω i) hV (hS i) hVp (hSp i) (hpos i)⟩
  · intro i B H ξ k hk
    exact ⟨fun θ ↦ posDef_annularEnergyMatrix_on_levelTransition (hrω i) (hpos i) hk,
      mem_annularBand_of_cycle_threshold_bracket hC (hK₁ i)⟩
  · intro D B hShift b₁ b₂ τ M ε₁ ε₂ γ c a₀ t₀ ρ h δ hh hδ hzero hB₁ hD hShift_pos hτ hε₁ hε₂
    obtain ⟨aₛ, t, A, hB, haₛ, ht, hA, hAmono, hAtop, hspace, hhalf, hb, hlog, hcost,
      hdelay, hstage, hrecon, hcoeff, hsmall, hlast⟩ :=
      hschedule D B hShift b₁ b₂ τ M ε₁ ε₂ γ c (max a₀ (max 0 (t₀ + 2 * ρ)))
        hh hδ hB₁ hD hShift_pos hτ hε₁ hε₂ hzero
    have hwidth (i : ℕ) (s : ℝ) (hs : A i - Real.sqrt (A i) ≤ s) :
        (rω i)⁻¹ ≤ c₀⁻¹ * sourceScheduleScale h δ s ^ (-ε) := by
      apply inv_width_le_rpow_of_threshold_log (mul_pos hh (Real.exp_pos _))
        hc₀ hε.le (hgap (σ i)).2.2.2.1 (hcenter i)
      change Nω i ^ 16 ≤ levelDelayLog h δ s
      rw [levelDelayLog_eq hh]
      have hb := (div_le_iff₀ hδ).mp ((hdelay i).trans hs)
      linarith only [hb]
    have hcycleWidth (i : ℕ) (s : ℝ) (hs : A i - Real.sqrt (A i) ≤ s) :
        (width i)⁻¹ ≤ (κ * c₀⁻¹) * sourceScheduleScale h δ s ^ (-ε) := by
      calc
        (width i)⁻¹ = κ * (rω i)⁻¹ := by rw [show width i = rω i / κ from rfl, inv_div, div_eq_mul_inv]
        _ ≤ κ * (c₀⁻¹ * sourceScheduleScale h δ s ^ (-ε)) :=
          mul_le_mul_of_nonneg_left (hwidth i s hs) angular_factor_pos.le
        _ = _ := by ring
    refine ⟨aₛ, t, A, hB, (le_max_left _ _).trans haₛ, ht, hA, hAmono, hAtop,
      hspace, hhalf, hb, hlog, hcost, hdelay, ?_, hrecon, hcoeff, hsmall, ?_⟩
    · intro i s hs
      exact ⟨(hle i).trans (hstage i s hs).1, (hstage i s hs).1,
        hwidth i s hs, hcycleWidth i s hs, (hstage i s hs).2⟩
    · intro s hs
      have hi : delayedLevelCount A hB s - 1 ∈
          sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB s := by
        rw [sourceActiveLevels_eq_range hB (monotone_smoothStageStart ht hspace), Finset.mem_range]
        exact Nat.sub_lt hs Nat.one_pos
      exact ⟨(hle _).trans (hlast s hs).1, (hlast s hs).1,
        hwidth _ s (mem_sourceActiveLevels.mp hi),
        hcycleWidth _ s (mem_sourceActiveLevels.mp hi), (hlast s hs).2⟩

/-- The physical metric bounds supply both the strict transition bracket
and the Fourier annulus for the reduced-width schedule. -/
theorem levelTransition_mem_cycle_annularBand
    {K width : ℕ → ℝ} {i : ℕ} {C H ell M k : ℝ} {ξ : Space}
    (hK : 1 ≤ K i) (hw : 0 < width i) (hH : H ∈ Icc (0 : ℝ) 1)
    (hell : 0 < ell) (hC : 10 ≤ C)
    (hCl : 10 * (1 + 2 / Real.sqrt ell) ≤ C)
    (hCu : 20 * Real.sqrt (9 * M) ≤ C)
    (hl : Real.sqrt ell * (H * ‖ξ‖) ≤ k)
    (hu : k ≤ Real.sqrt (9 * M) * (H * ‖ξ‖))
    (hk : k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i)) :
    H * japaneseBracket ξ ∈ Ioo (10 * K i / C) (C * K i / 10) ∧
      ξ ∈ annularBand H (K i) C := by
  have hbr := (levelTransition_mem_annulus_of_metric_bounds hK hw hH.1 hH.2
    hell hC hCl hCu hl hu hk).2
  exact ⟨hbr, mem_annularBand_of_cycle_threshold_bracket hC hK hbr⟩

/-- After fixing the cutoff indices one can choose the initial scale below
the requested cap, with the reconstruction logarithm and the tail scale bound. -/
theorem exists_frozen_cycle_initial_scale (D : ℕ → ℝ) {δ t₀ h₀ bScale : ℝ}
    (hδ : 0 < δ) (hh₀ : 0 < h₀) (hbScale : 0 < bScale) :
    ∃ h, 0 < h ∧ h < h₀ ∧ h < 1 ∧
      sourceScheduleScale h δ t₀ ≤ min 1 bScale ∧
      (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 ∧
      ∀ s > t₀, sourceScheduleScale h δ s ≤ 1 := by
  obtain ⟨h, hh, hhmin, hh₁, hzero⟩ :=
    exists_level_delay_initial_scale D δ
      (lt_min hh₀ (mul_pos (lt_min zero_lt_one hbScale) (Real.exp_pos (δ * t₀))))
  have hscale₀ : sourceScheduleScale h δ t₀ ≤ min 1 bScale := by
    rw [sourceScheduleScale, show -δ * t₀ = -(δ * t₀) by ring, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (hhmin.le.trans (min_le_right _ _))
  refine ⟨h, hh, hhmin.trans_le (min_le_left _ _), hh₁, hscale₀, hzero, ?_⟩
  intro s hs
  apply le_trans _ (hscale₀.trans (min_le_left _ _))
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.le (neg_nonpos.mpr hδ.le))) hh.le

/-- For a smooth elliptic physical metric constant outside a compact spatial
set, all joint derivatives of each frozen Weyl symbol are bounded uniformly
in position and covector on a neighborhood of a fixed time. Order zero gives
the bound for the symbol itself. -/
theorem exists_levelGapPhysicalProfile_local_jet_bound
    {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ} {j : Fin 3} {l u c : ℝ}
    (hl : 0 < l) (hc : 0 < c) (hP : ContDiff ℝ ∞ (levelGapProfiles V S χ j))
    (hs : ∀ k ∉ Icc l u, χ k = 0)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {B : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H) (hθ : ContDiff ℝ ∞ θ)
    (hHp : ∀ t, 0 < H t)
    (hell : ∀ t y ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → B (t, y) = B (t, y₀)) (a : ℝ) (m : ℕ) :
    let f := fun x : (ℝ × Space) × Space ↦ levelGapPhysicalProfile V S χ j B H θ x.1.1 x.1.2 x.2
    ∃ r > (0 : ℝ), ∃ L > (0 : ℝ), ∀ t ∈ Metric.ball a r, ∀ y ξ,
      ‖iteratedFDeriv ℝ m f ((t, y), ξ)‖ ≤ L := by
  intro f
  have hf : ContDiff ℝ ∞ f :=
    contDiff_levelGapPhysicalProfile hl hP
      (fun k hk θ ↦ levelGapProfiles_eq_zero_of_cutoff_zero
        (hs k (fun h ↦ (not_le_of_gt hk) h.1)) j θ) hB hH hθ
  let g : (ℝ × Space) × Space → Mat := fun x ↦ f ((x.1.1, y₀), x.2)
  have hg : ContDiff ℝ ∞ g :=
    hf.comp ((contDiff_fst.fst.prodMk contDiff_const).prodMk contDiff_snd)
  obtain ⟨r, hr, F, hF, hrad⟩ := exists_levelGapAngularRadius_outer_support
    (u := u) hc hH.continuous hHp hell a
  have hJ := ((isCompact_closedBall a r).prod hK).prod hF
  have hJ₀ := ((isCompact_closedBall a r).prod (isCompact_singleton (x := y₀))).prod hF
  have hdf := hf.continuous_iteratedFDeriv (m := m) (by simp)
  have hdg := hg.continuous_iteratedFDeriv (m := m) (by simp)
  obtain ⟨L₁, hL₁⟩ := hJ.exists_bound_of_continuousOn hdf.continuousOn
  obtain ⟨L₂, hL₂⟩ := hJ₀.exists_bound_of_continuousOn hdg.continuousOn
  refine ⟨r, hr, max 1 (max L₁ L₂), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro t ht y ξ
  by_cases hξ : ξ ∈ F
  · by_cases hy : y ∈ K
    · exact (hL₁ ((t, y), ξ) ⟨⟨Metric.ball_subset_closedBall ht, hy⟩, hξ⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have he : f =ᶠ[𝓝 ((t, y), ξ)] g := by
        have hnear : ∀ᶠ z : (ℝ × Space) × Space in 𝓝 ((t, y), ξ), z.1.2 ∉ K :=
          continuous_fst.snd.continuousAt.preimage_mem_nhds
            (hK.isClosed.isOpen_compl.mem_nhds hy)
        filter_upwards [hnear] with z hz
        simp only [g, f, levelGapPhysicalProfile, hExt _ _ hz]
      have hshift : (fun z : (ℝ × Space) × Space ↦ g (z + ((0, y₀ - y), 0))) = g := by
        funext ⟨⟨s, x⟩, ν⟩
        simp only [g, Prod.mk_add_mk, add_zero]
      have hd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) m ((0, y₀ - y), 0) ((t, y), ξ) (f := g)
      have hpoint : ((t, y), ξ) + ((0, y₀ - y), 0) = ((t, y₀), ξ) := by
        simp only [Prod.mk_add_mk, add_zero, add_comm y (y₀ - y), sub_add_cancel]
      rw [hshift, hpoint] at hd
      rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, hd]
      exact (hL₂ ((t, y₀), ξ) ⟨⟨Metric.ball_subset_closedBall ht, mem_singleton y₀⟩, hξ⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · have he : f =ᶠ[𝓝 ((t, y), ξ)] (0 : (ℝ × Space) × Space → Mat) := by
      have htNear : ∀ᶠ z : (ℝ × Space) × Space in 𝓝 ((t, y), ξ), z.1.1 ∈ Metric.ball a r :=
        continuous_fst.fst.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ht)
      have hξNear : ∀ᶠ z : (ℝ × Space) × Space in 𝓝 ((t, y), ξ), z.2 ∉ F :=
        continuous_snd.continuousAt.preimage_mem_nhds (hF.isClosed.isOpen_compl.mem_nhds hξ)
      filter_upwards [htNear, hξNear] with z hz hzξ
      have hk := hrad z.1.1 hz z.2 hzξ z.1.2
      exact levelGapProfiles_eq_zero_of_cutoff_zero
        (hs _ (fun h ↦ (not_le_of_gt hk) h.2)) j _
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- The physical first-cutoff interface runs with the reduced angular width
and its certified lower-bound constant. Its restricted forcing constants and
the frozen symbol certificates use the same indices, selected before the
trial scale. The subsequent reconstruction and coefficient outputs retain
the interface's delay and inverse-width bounds. -/
theorem exists_graphJoin_firstCutoff_frozen_schedule
    {p : ℕ} (hp : 1 ≤ p) {n rω : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {strip cGap ε : ℝ} (hcGap : 0 < cGap) (hε : 0 < ε)
    (hw : ∀ i, cGap * Real.exp (-2 * strip * n i) ≤ rω i)
    {V₀ : ℝ → ℝ} {F : ℕ → ℝ → Mat}
    (hV₀ : ContDiff ℝ ∞ V₀) (hV₀p : Function.Periodic V₀ Real.pi)
    (hF : ∀ i, rω i < n i ∧ ContDiff ℝ ∞ (F i) ∧ Function.Periodic (F i) Real.pi ∧
      ∀ k, |k - n i| ≤ 2 * rω i → ∀ θ,
        (annularEnergyMatrix (F i ∘ Prod.snd) (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef)
    {S : Set Space} (hS : IsCompact S)
    {r c D M δ t₀ bScale hTrial hBasic Cbasic : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hδ : 0 < δ) (hδD : |δ| ≤ D) (hbScale : 0 < bScale)
    (hTrial₀ : 0 < hTrial) (hBasic₀ : 0 < hBasic) (hCbasic : 0 < Cbasic)
    {B : ℝ → Fin 3 → ST → ℝ} {g : ℝ → Fin 3 → Fin 3 → ST → ℝ}
    {V : ℝ → ST → ℝ} {Ω : Set ST}
    (hbasic : ∀ h, 0 < h → h < hBasic → ∀ u : weightedLevelCompactTests Ω,
      adjointBracketNorm (levelCoordinateTest u) +
        adjointTruncatedTimeNorm (sourceScheduleScale h δ) (levelCoordinateTest u) ≤
        Cbasic * scalarL2Norm (fun q ↦
          (physicalLevelOperator (B h) (g h) (V h) (graphTrialDensityRate p δ + 100 * δ)
            u (levelPhysicalCoordinates q) : ℂ)))
    (hmetric : ∀ h, 0 < h → h < hTrial →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g h i j z * ξ i * ξ j) ∧
      (∀ z (ξ : Space), ∑ i, ∑ j, g h i j z * ξ i * ξ j ≤ M ^ 2 * ‖ξ‖ ^ 2) ∧
      (∀ a i j x, |g h i j (a, x)| ≤ D) ∧
      (∀ a i j x, |deriv (fun s ↦ g h i j (s, x)) a| ≤ D)) :
    ∃ (Cb : ℝ) (σ : ℕ → ℕ) (restricted : ℕ → ℝ),
      let K := fun i ↦ n (σ i) / κ
      let width := fun i ↦ rω (σ i) / κ
      let D₀ := max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1))
      10 ≤ Cb ∧ StrictMono σ ∧ StrictMono K ∧ Tendsto K atTop atTop ∧
      100 * Cb < K 0 ∧ (∀ i, 1 ≤ K i ∧ 0 < width i) ∧
      (∀ i, 10 ^ 5 * (p : ℝ) * Cb ^ 4 * K i < K (i + 1)) ∧
      (∀ i j, i < j → Cb ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) ∧
      (∀ i k, k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
        κ * k ∈ Icc (n (σ i) - rω (σ i) / 2) (n (σ i) + rω (σ i) / 2)) ∧
      (∀ j, 0 ≤ restricted j) ∧
      (∀ i,
        let χ := levelGapRadialCutoff (n (σ i)) (rω (σ i))
        0 < n (σ i) - rω (σ i) ∧
        tsupport χ ⊆ Icc (n (σ i) - rω (σ i)) (n (σ i) + rω (σ i)) ∧
        (∀ k ∈ tsupport χ, ∀ θ,
          (annularEnergyMatrix (F (σ i) ∘ Prod.snd)
            (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef) ∧
        ∀ j, ContDiff ℝ ∞ (levelGapProfiles V₀ (F (σ i)) χ j) ∧
          ∀ m : ℕ, ∃ L > (0 : ℝ), ∀ x,
            ‖iteratedFDeriv ℝ m (levelGapProfiles V₀ (F (σ i)) χ j) x‖ ≤ L) ∧
      (∀ i (B₀ : LevelMetric) (H : ℝ) (ξ : Space),
        Real.sqrt (levelMetricSq B₀ (H • ξ)) ∈
          Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
        levelGapRadialCutoff (n (σ i)) (rω (σ i)) (levelGapAngularRadius B₀ H ξ) = 1 ∧
        ∀ θ, (annularEnergyMatrix (F (σ i) ∘ Prod.snd)
          (levelGapGenerator V₀) (0, 1) (levelGapAngularRadius B₀ H ξ, θ)).PosDef) ∧
      ∃ h, 0 < h ∧ h < hTrial ∧ h < hBasic ∧ h ≤ Real.exp (-1) ∧
        sourceScheduleScale h δ t₀ ≤ min 1 bScale ∧
        (∀ s > t₀, sourceScheduleScale h δ s ≤ 1) ∧ (4 * D₀) ^ 4 ≤ Real.log (1 / h) ∧
        (∀ u : weightedLevelCompactTests Ω,
          adjointBracketNorm (levelCoordinateTest u) +
            adjointTruncatedTimeNorm (sourceScheduleScale h δ) (levelCoordinateTest u) ≤
            Cbasic * scalarL2Norm (fun q ↦
              (physicalLevelOperator (B h) (g h) (V h) (graphTrialDensityRate p δ + 100 * δ)
                u (levelPhysicalCoordinates q) : ℂ))) ∧
        (∀ a > t₀, ∀ x ξ : Space, ∀ i,
          let H := sourceScheduleScale h δ a
          let k := Real.sqrt (levelMetricSq (levelScheduleMetric (g h) a x) (H • ξ))
          k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
          H * japaneseBracket ξ ∈ Ioo (10 * K i / Cb) (Cb * K i / 10) ∧
          ξ ∈ annularBand H (K i) Cb) ∧
        ∀ (Djet Clarge cost hShift delay₁ delay₂ τ Mcoef εcoef : ℕ → ℝ)
          (aRequested : ℝ),
          (∀ i, 1 ≤ Djet i) → (∀ i, 1 ≤ cost i) → (∀ i, 0 < hShift i) →
          (∀ i, 0 < τ i) → (∀ i, 0 < εcoef i) →
          let H := sourceScheduleScale h δ
          let γ := 100 * δ
          let Drec := fun j ↦ levelTestReconstructionConstant
            (levelTestCoercivityConstant Cbasic Clarge γ δ j) (restricted j + 1)
          Drec 0 ≤ D₀ ∧
          ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
            (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
            (max aRequested (max t₀ 0) ≤ aₛ ∧ (∀ i, 0 < t i) ∧
              (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
              (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
              (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
              (∀ i, delay₁ i < A i / 2 ∧ delay₂ i < A i / 2) ∧
              (∀ i, max (max (n (σ i) ^ 16) ((levelReconstructionSum Drec (i + 1)) ^ 2))
                (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * cost i))) <
                  levelDelayLog h δ (A i / 2)) ∧
              (∀ i, cost i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹)) ∧
            (∀ i a, A i - Real.sqrt (A i) ≤ a →
              K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
              n (σ i) ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
              (rω (σ i))⁻¹ ≤ cGap⁻¹ * H a ^ (-ε) ∧
              (width i)⁻¹ ≤ (κ * cGap⁻¹) * H a ^ (-ε) ∧
              H a < hShift i ∧ H a < εcoef (i + 1) ∧
              cost i * H a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
              cost i * H a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
              |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i ∧
              (a ≤ A i → cost i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
                (10 ^ 6 : ℝ)⁻¹)) ∧
            let N := delayedLevelCount A hs
            (∀ a, 0 ≤ a → levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
              levelReconstructionSum Drec (N a) ≤ 1) ∧
            (∀ a, aₛ ≤ a →
              let m := 365 + N a
              (c ^ (-(m : ℝ)) + c ^ (4 - (m : ℝ))) * Mcoef (N a) *
                H a ^ ((m : ℝ) / 2 - 2 - (N a : ℝ) / 32 - 180) ≤ 1) ∧
            (∀ a, aₛ ≤ a → H a < εcoef (N a)) ∧
            (∀ a, 0 < N a → H a < εcoef (N a)) ∧
            ∀ {a₀ R : ℝ} {x₀ xExterior : Space}, aₛ ≤ a₀ →
              (∀ i, ContDiff ℝ ∞ (B h i)) → (∀ i k, ContDiff ℝ ∞ (g h i k)) →
              ContDiff ℝ ∞ (V h) →
              (∀ a x, x ∉ S → ∀ i k, g h i k (a, x) = g h i k (a, xExterior)) →
              (∀ x, ContDiff ℝ 2 (fun a ↦ levelScheduleMetric (g h) a x)) →
              (∀ a ≥ a₀, let jet := fun x (k : Fin 3) ↦
                iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric (g h) s x) a
                ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N a + 11), ∀ x,
                  ‖iteratedFDeriv ℝ k jet x‖ ≤
                    Djet (N a) ^ k * Djet (N a) / Real.sqrt (H a) ^ k) →
              ∀ (v : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) (j : ℕ),
                let u := physicalLevelOperator (B h) (g h) (V h) (graphTrialDensityRate p δ) v
                let Y := fun z ↦ (weightedLevelFrequencyWeight hs t K γ h δ Cb z)⁻¹ •
                  weightedLevelTestFourier u z
                let f := weightedLevelTestFourier (physicalLevelWeightedTest
                  (smoothLevel γ (δ / 32) A t j)
                  (physicalLevelCutoffDifference r H (g h) (levelTransitionLo K width)
                    (levelTransitionHi K width) A j u))
                let q := physicalLevelTestPairs H A
                  (levelPhysicalCutoffKernels r H (g h) (levelTransitionLo K width)
                    (levelTransitionHi K width)) u
                (∀ z : ST, (Real.exp (-(smoothLevel γ (δ / 32) A t j z.1)) •
                  (q j z.1 z.2 - q (j + 1) z.1 z.2)).fst = japaneseBracket z.2 • f z) ∧
                MemLp Y 2 (sourceTailMeasure a₀) ∧ MemLp f 2 (sourceTailMeasure a₀) ∧
                  lpNorm f 2 (sourceTailMeasure a₀) ≤
                    (restricted j + 1) * lpNorm Y 2 (sourceTailMeasure a₀) := by
  obtain ⟨Cb, σ, restricted, hCb, hσ, hK, hTop, hFirst, hWidth, hGap, hSep, hPlateau,
    hRestricted, hLater⟩ :=
    exists_graphJoin_firstCutoff_schedule (n := n) (w := rω) hp hn hcGap hε hw
      hS hr hc hM hcM hδ hδD hbScale hTrial₀ hBasic₀ hCbasic hbasic hmetric
  have hrω (i : ℕ) : 0 < rω (σ i) := (mul_pos hcGap (Real.exp_pos _)).trans_le (hw (σ i))
  refine ⟨Cb, σ, restricted, hCb, hσ, hK, hTop, hFirst, hWidth, hGap, hSep, hPlateau,
    hRestricted, ?_, ?_, ?_⟩
  · intro i χ
    obtain ⟨hnr, hFs, hFp, hpos⟩ := hF (σ i)
    exact ⟨sub_pos.mpr hnr,
      levelGapFrozenProfiles_supported_jet_bounds (hrω i) hV₀ hFs hV₀p hFp hpos⟩
  · intro i B₀ H ξ hξ
    exact ⟨levelGapRadialCutoff_eq_one_on_cycleSchedule n rω σ i (hrω i) B₀ H ξ hξ,
      fun θ ↦ posDef_annularEnergyMatrix_on_levelTransition (hrω i) (hF (σ i)).2.2.2 hξ⟩
  · obtain ⟨h, hh, hhTrial, hhBasic, hhExp, hScale₀, hScale, hLog, hBasic, hGeometry,
      hSchedule⟩ := hLater
    refine ⟨h, hh, hhTrial, hhBasic, hhExp, hScale₀, hScale, hLog, hBasic, ?_, ?_⟩
    · intro a ha x ξ i H k hk
      have hbr := hGeometry a ha x ξ i hk
      exact ⟨hbr, mem_annularBand_of_cycle_threshold_bracket hCb (hWidth i).1 hbr⟩
    · intro Djet Clarge cost hShift delay₁ delay₂ τ Mcoef εcoef aRequested
        hDjet hcost hShift₀ hτ hεcoef
      obtain ⟨hDrec, aₛ, t, A, hs, hTimes, hStage, hRecon, hCoeff, hSmall, hActive, hTest⟩ :=
        hSchedule Djet Clarge cost hShift delay₁ delay₂ τ Mcoef εcoef aRequested
          hDjet hcost hShift₀ hτ hεcoef
      refine ⟨hDrec, aₛ, t, A, hs, hTimes, ?_, hRecon, hCoeff, hSmall, hActive, hTest⟩
      intro i a hia
      obtain ⟨hi, hAngularCap, hCycleWidth, hStageRest⟩ := hStage i a hia
      refine ⟨hi, hAngularCap, ?_, hCycleWidth, hStageRest⟩
      apply le_of_mul_le_mul_left _ angular_factor_pos
      calc
        κ * (rω (σ i))⁻¹ = (rω (σ i) / κ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ (κ * cGap⁻¹) * sourceScheduleScale h δ a ^ (-ε) := hCycleWidth
        _ = κ * (cGap⁻¹ * sourceScheduleScale h δ a ^ (-ε)) := mul_assoc _ _ _

end NLW
