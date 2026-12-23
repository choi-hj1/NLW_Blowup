module

public import NLW.Acoustic.OuterExactMain
public import NLW.Acoustic.OuterDampingRow
import all NLW.Acoustic.OuterExactMain
import all NLW.Acoustic.OuterExactSeed
import all NLW.Acoustic.OuterExactPullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The exact undamped phase with its bounds

Section 6.3, the whole argument for `δ = 0`. The hypotheses are those of
`eventually_exists_outerExact_phase`: the two comparisons with their bounds, and the interior phase.
The conclusion records in addition what is used for the damping family. On the graphs after the
initial one the time matrix and the fluxes along the phase have polynomial bounds in the outgoing
normalization, and the pointwise bounds of the comparisons with a gap pass to the phase. The phase
equals the interior phase up to the last graph where the latter is exact.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "P" => AcousticPhysicalSectionPoint

/-- Section 6.3: the exact phase `U` is close to its two comparison functions. There are normalized
solutions `G₁`, `G₂` relative to `ref₁` for `a ≤ r ≤ R₂`, where `R₂ > R₀`, and relative to `ref₂`
for `ε² R₀ ≤ s ≤ 3 / 2`, which read `U`, and whose tangential words of length at most seven are at
most `ε ^ B₀`. This is a definition, not an assertion. -/
@[expose] def DampingExactClose (ε α L J : ℝ) (Ω : Angles) (height ref₁ ref₂ : P → ℝ) (a R₀ : ℝ)
    (B₀ : ℕ) (U : P → ℝ) : Prop :=
  ∃ (G₁ G₂ : List Letter → ℝ → C(X, Vec)) (V₁ V₂ : ℝ → C(X, Vec)) (R₂ c₁ c₂ : ℝ) (k₁ k₂ : ℕ),
    R₀ < R₂ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 7 ≤ k₁ ∧ 7 ≤ k₂ ∧
    OuterExactSolution .transition ε α L 0 J Ω (outerExactTransitionHeight ε height) ref₁ a R₂ c₁ k₁
      G₁ V₁ ∧
    OuterExactSolution .outgoing ε α L 0 J Ω height ref₂ (ε ^ 2 * R₀) (3 / 2) c₂ k₂ G₂ V₂ ∧
    OuterExactProfile .transition ε (outerExactTransitionHeight ε height) ref₁ a R₂ G₁ U ∧
    OuterExactProfile .outgoing ε height ref₂ (ε ^ 2 * R₀) (3 / 2) G₂ U ∧
    (∀ t ∈ Icc a R₂, ∀ v : List Letter, v.length ≤ 7 → ‖G₁ v t‖ ≤ ε ^ B₀) ∧
    ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ v : List Letter, v.length ≤ 7 → ‖G₂ v t‖ ≤ ε ^ B₀

/-- Section 6.3: an exact undamped phase `U` on the graphs with parameters from `t₀` to `3 / 2`,
which equals the interior phase `U₀` for `s ≤ ε² a₂`. For `ε² a < s < 3 / 2` the coefficients at the
phase are nondegenerate, the time matrix is at least `c` and the angular fluxes at most `F`, in
every cap. The bounds of the comparisons `ref₁` for `ε² a < s ≤ ε² R₀`, and `ref₂` for `ε² R₀ < s <
3 / 2`, with the gap `ς` pass to the phase with the gap `ς / 2`. -/
structure DampingExactPhase (ε α L J : ℝ) (Ω : Angles) (height U₀ ref₁ ref₂ : P → ℝ) (n : ℕ)
    (t₀ a a₂ R₀ c F ς : ℝ) (B₀ : ℕ) (U : P → ℝ) : Prop where
  phase : OuterExactPhaseOn ε α L Ω height n (Ico t₀ (3 / 2)) U
  seed : ∀ t ≤ ε ^ 2 * a₂, ∀ (θ : Angles) (y : UnitSphere),
    U (height (t, θ, (y : Space)), θ, (y : Space)) =
      U₀ (height (t, θ, (y : Space)), θ, (y : Space))
  zero : ∀ t ∈ Ioo (ε ^ 2 * a) (3 / 2), ∀ (θ : Angles) (pole y : UnitSphere),
    (y : Space) ∈ acousticSphericalCap pole (1 / 2) →
      DampingZeroBounds ε α L J c F Ω height U pole y t θ
  budget_transition : ∀ t ∈ Ioc (ε ^ 2 * a) (ε ^ 2 * R₀), ∀ (θ : Angles) (y : UnitSphere),
    ∀ {c₀ C₀ A : ℝ}, DampingBudget ε α L c₀ C₀ A ς Ω ref₁ θ (height (t, θ, (y : Space))) y →
      DampingBudget ε α L c₀ C₀ A (ς / 2) Ω U θ (height (t, θ, (y : Space))) y
  budget_outgoing : ∀ t ∈ Ioo (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
    ∀ {c₀ C₀ A : ℝ}, DampingBudget ε α L c₀ C₀ A ς Ω ref₂ θ (height (t, θ, (y : Space))) y →
      DampingBudget ε α L c₀ C₀ A (ς / 2) Ω U θ (height (t, θ, (y : Space))) y
  close : DampingExactClose ε α L J Ω height ref₁ ref₂ a R₀ B₀ U

private theorem eventually_damping_gap (p : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      32 * (ε ^ 3)⁻¹ * (1 + (ε ^ p)⁻¹) ^ 2 * ε ^ (3 * p + 4) ≤ ε ^ p / 2 := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 / 256 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hs hε
  have hε : 0 < ε := hε
  have hε₁ : ε ≤ 1 := hs.trans (by norm_num)
  have hp : 0 < ε ^ p := pow_pos hε p
  have hp₁ : ε ^ p ≤ 1 := pow_le_one₀ hε.le hε₁
  have h₁ : (1 + (ε ^ p)⁻¹) * ε ^ p ≤ 2 := by
    rw [add_mul, one_mul, inv_mul_cancel₀ hp.ne']
    linarith only [hp₁]
  have h₂ : 0 ≤ (1 + (ε ^ p)⁻¹) * ε ^ p := by positivity
  have h₃ : ((1 + (ε ^ p)⁻¹) * ε ^ p) ^ 2 ≤ 4 := by nlinarith only [h₁, h₂]
  have he : 32 * (ε ^ 3)⁻¹ * (1 + (ε ^ p)⁻¹) ^ 2 * ε ^ (3 * p + 4) =
      32 * (((1 + (ε ^ p)⁻¹) * ε ^ p) ^ 2) * (ε * ε ^ p) := by
    have h₄ : ε ^ (3 * p + 4) = (ε ^ p) ^ 2 * ε ^ p * ε * ε ^ 3 := by ring
    rw [h₄]
    field_simp
  rw [he]
  calc
    _ ≤ 32 * 4 * (ε * ε ^ p) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith only [h₃]
    _ ≤ 32 * 4 * (1 / 256 * ε ^ p) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hp.le) (by norm_num)
    _ = _ := by ring

/-- Section 6.3, the continuation of the exact undamped phase, with the bounds along the phase. The
hypotheses are those of `eventually_exists_outerExact_phase` for `n = 2 (m - 1)` derivatives, with
`a₂ ≤ R₀`, `α ≤ 1` and a gap `ς ≥ ε ^ p`. The time matrix along the phase is at least `ε ^ (p + 2)`
and the fluxes are at most `ε ^ (-(p + 2))`. -/
theorem eventually_exists_dampingExactPhase {N₀ : ℕ} {pole : Fin N₀ → UnitSphere}
    {ρ : Fin N₀ → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {m : ℕ} (hm : 12 ≤ m)
    {C₁ C₂ μ₁ μ₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (M₁ : ℝ) {R₀ R₁ : ℝ} (hR₀ : 1 ≤ R₀) (hR : R₀ < R₁) {p : ℕ} (hp : 1 ≤ p) :
    ∃ N₁ N₂ : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (_ : 0 < ε) {α L J : ℝ} {Ω : Angles}
      {height ref₁ ref₂ U₀ : P → ℝ}
      {a a₂ t₀ c₁ c₂ lam tau w s₁ s₂ Ctr₁ Ctr₂ K₁ K₂ ς : ℝ} {d : C(X, Vec)}
      {d₀ : List Letter → C(X, Vec)},
    4 ≤ J → nullSphereRadius (α * L) = ε * J → 0 ≤ α → α ≤ 1 →
    -(M₁ * Real.log (1 / ε)) ≤ a → a < R₀ → ε ^ p ≤ c₁ → ε ^ p ≤ c₂ →
    ε ^ p ≤ lam → lam ≤ 1 → ε ^ p ≤ tau → tau ≤ 1 → ε ^ p ≤ w → w ≤ 1 → ε ^ p ≤ ς →
    (∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) →
    OuterExactComparison .transition (2 * (2 * m + 8 - 1)) C₁ (fun _ ↦ μ₁) 1 ε 1 p (ε ^ N₁) ε α L J Ω
      (outerExactTransitionHeight ε height) ref₁ a R₁ c₁ s₁ Ctr₁ pole ρ →
    OuterExactComparison .outgoing (2 * (m - 1)) C₂ (fun s ↦ μ₂ * s) lam tau w p (ε ^ N₂) ε α L J Ω
      height ref₂ (ε ^ 2 * R₀) (3 / 2) c₂ s₂ Ctr₂ pole ρ →
    0 < s₁ → 0 < s₂ → 0 ≤ Ctr₁ → 0 ≤ Ctr₂ →
    16 ≤ ε * K₁ → 3 * Ctr₁ ≤ ε * K₁ → 16 ≤ ε * K₂ → 3 * Ctr₂ ≤ ε * K₂ →
    outgoingReachSpeed K₁ ε s₁ * (R₁ - a) < J / 16 →
    outgoingReachSpeed K₂ ε s₂ * (3 / 2 - ε ^ 2 * R₀) < J / 16 →
    OuterExactPhaseOn ε α L Ω height (2 * (m - 1)) (Icc t₀ (ε ^ 2 * a₂)) U₀ → t₀ ≤ ε ^ 2 * a →
    a < a₂ → a₂ ≤ R₀ →
    OuterExactCauchyData .transition ε J Ω a
      (outerExactPotential .transition ε (outerExactTransitionHeight ε height) U₀ ref₁)
      (outerExactVelocity .transition ε (outerExactTransitionHeight ε height) U₀ ref₁)
      (ε ^ N₁) (2 * (2 * m + 8) + 3) ρ →
    (∀ (θ : Angles) (y : UnitSphere), d (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      outerExactArray .outgoing ε J Ω height ref₁ ref₂ (ε ^ 2 * R₀) (θ, (y : Space))) →
    OuterExactData J (ε ^ (N₂ + 1)) (2 * m + 3) d d₀ →
    ∃ U : P → ℝ, DampingExactPhase ε α L J Ω height U₀ ref₁ ref₂ (2 * (m - 1)) t₀ a a₂ R₀
      (ε ^ (p + 2)) ((ε ^ (p + 2))⁻¹) ς (4 * p + 40) U := by
  obtain ⟨N₁, N₂, h⟩ := eventually_exists_outerExactCrossing hnet hm hC₁ hC₂ hμ₁ hμ₂ M₁ hR₀ hR.le hp
    (4 * p + 40)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 * R₀ < 3 / 2 := by
    have h : Tendsto (fun ε : ℝ ↦ ε ^ 2 * R₀) (𝓝 0) (𝓝 (0 ^ 2 * R₀)) :=
      ((continuous_pow 2).mul continuous_const).tendsto 0
    rw [zero_pow two_ne_zero, zero_mul] at h
    exact nhdsWithin_le_nhds (h.eventually (gt_mem_nhds (by norm_num)))
  refine ⟨N₁, N₂, ?_⟩
  filter_upwards [h, hsmall, nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ)),
    eventually_damping_gap p] with ε hc hRD hε₁ hgap
  intro hε α L J Ω height ref₁ ref₂ U₀ a a₂ t₀ c₁ c₂ lam tau w s₁ s₂ Ctr₁ Ctr₂ K₁ K₂ ς d d₀ hJ hRJ hα
    hα₁ ha haR hc₁ hc₂ hlε hl₁ hτε hτ₁ hwε hw₁ hς hrate hcmp₁ hcmp₂ hs₁ hs₂ hCtr₁ hCtr₂ hK₁ hKC₁
    hK₂ hKC₂ hreach₁ hreach₂ hU₀ ht₀ haa haR₂ hdata hd hdd
  have hJ₀ : 0 < J := by linarith only [hJ]
  have hεp : 0 < ε ^ p := pow_pos hε p
  have hc₁' : 0 < c₁ := hεp.trans_le hc₁
  have hc₂' : 0 < c₂ := hεp.trans_le hc₂
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hpow : ε ^ (3 * p + 4) < ε ^ p := pow_lt_pow_right_of_lt_one₀ hε hε₁ (by omega)
  have hh := hcmp₂.height_smooth
  have hhp := hcmp₂.height_periodic
  obtain ⟨G₁, G₂, V₁, V₂, h₁, h₂, htr, hcross, hG₁', hG₂', hreg₁, hreg₂⟩ := hc hε hJ ha haR hc₁ hc₂ hlε hl₁
    hτε hτ₁ hwε hw₁ hh hcmp₁ hcmp₂ hs₁ hs₂ hCtr₁ hCtr₂ hK₁ hKC₁ hK₂ hKC₂ hreach₁ hreach₂ hdata hd hdd
  have hle {n : ℕ} (hn : n ≤ 4 * p + 40) : ε ^ (4 * p + 40) ≤ ε ^ n :=
    pow_le_pow_of_le_one hε.le hε₁.le hn
  have hG₁ : ∀ t ∈ Icc a R₁, ∀ v : List Letter, v.length ≤ m - 5 → ‖G₁ v t‖ ≤ ε ^ (3 * p + 4) :=
    fun t ht v hv ↦ (hG₁' t ht v hv).trans (hle (by omega))
  have hG₂ : ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ v : List Letter, v.length ≤ m - 5 →
      ‖G₂ v t‖ ≤ ε ^ (3 * p + 4) := fun t ht v hv ↦ (hG₂' t ht v hv).trans (hle (by omega))
  have hk₁ : 1 ≤ 2 * (2 * m + 8 - 1) := by omega
  have hk₂ : 1 ≤ 2 * (m - 1) := by omega
  have hn : 2 ≤ 2 * (m - 1) := by omega
  obtain ⟨U, hU, ⟨R₂, hR₂, hR₂D, hread₁⟩, hread₂⟩ := exists_outerExact_phase_of_solutions h₁
    (hreg₁.mono (by omega)) h₂ hreg₂ hn hε hJ₀.ne' hRJ hk₁ hk₂ hc₁' hc₂' hh hhp hrate
    hcmp₁.reference_smooth hcmp₁.reference_periodic hcmp₂.reference_smooth hcmp₂.reference_periodic
    ⟨haR, hR⟩ hRD hc₂' (hcmp₂.phaseTube hnet)
    (fun t ht ↦ (hG₂ t ht [] (Nat.zero_le _)).trans_lt hpow) hcross
  have hsm₁ : ∀ t ∈ Icc a R₁, ‖G₁ [] t‖ < ε ^ p :=
    fun t ht ↦ (hG₁ t ht [] (Nat.zero_le _)).trans_lt hpow
  obtain ⟨U', hU', hseed, hread₁', hread₂'⟩ := hU.exists_seed_continuation hread₁ hread₂ h₁ h₂ hU₀ ht₀
    haa haR hR₂.1 hR₂.2.le hR₂D hn hε hJ₀.ne' hRJ hk₁ hk₂ hc₁' hc₂' hh hhp hrate
    hcmp₁.reference_smooth hcmp₁.reference_periodic hcmp₂.reference_smooth hc₁' (hcmp₁.phaseTube hnet)
    hsm₁ (fun θ y ↦ (htr θ y).symm)
  have hh' := contDiff_outerExactTransitionHeight ε hh
  have hrate' := outerExact_transitionHeight_rate hε hh hrate
  have hreg {t : ℝ} (ht : t ∈ Ico t₀ (3 / 2)) (θ : Angles) (y : UnitSphere) :
      ContDiffAt ℝ 2 U' (height (t, θ, (y : Space)), θ, (y : Space)) :=
    (hU'.smooth t ht θ y).of_le (by exact_mod_cast hn)
  -- The states of the phase in the two rows.
  have hrdiv (t : ℝ) : ε ^ 2 * (t / ε ^ 2) = t := by field_simp
  have hstate₁ {t : ℝ} (ht : t ∈ Ioc (ε ^ 2 * a) (ε ^ 2 * R₀)) (θ : Angles) (y : UnitSphere) :
      t / ε ^ 2 ∈ Ioo a R₁ ∧ outerExactState .transition ε J Ω (outerExactTransitionHeight ε height)
        U' ref₁ (t / ε ^ 2, θ, (y : Space)) =
          G₁ [] (t / ε ^ 2) (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
    have hr : t / ε ^ 2 ∈ Ioo a R₂ :=
      ⟨(lt_div_iff₀' hε₂).mpr ht.1, ((div_le_iff₀' hε₂).mpr ht.2).trans_lt hR₂.1⟩
    refine ⟨⟨hr.1, hr.2.trans hR₂.2⟩, ?_⟩
    have htI : t ∈ Ico t₀ (3 / 2) := ⟨ht₀.trans ht.1.le, ht.2.trans_lt hRD⟩
    have hdiff : DifferentiableAt ℝ U' (outerExactTransitionHeight ε height
        (t / ε ^ 2, θ, (y : Space)), θ, (y : Space)) := by
      have := (hreg htI θ y).differentiableAt (by simp)
      change DifferentiableAt ℝ U' (height (ε ^ 2 * (t / ε ^ 2), θ, (y : Space)), θ, (y : Space))
      rwa [hrdiv]
    exact ((h₁.mono le_rfl hR₂.2.le).state_eq_array hε.ne' hJ₀.ne' hk₁ hc₁' hh'
      hcmp₁.reference_smooth hread₁' hr θ y (hrate' _).ne hdiff).symm
  have hstate₂ {t : ℝ} (ht : t ∈ Ioo (ε ^ 2 * R₀) (3 / 2)) (θ : Angles) (y : UnitSphere) :
      outerExactState .outgoing ε J Ω height U' ref₂ (t, θ, (y : Space)) =
        G₂ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
    have htI : t ∈ Ico t₀ (3 / 2) :=
      ⟨(ht₀.trans (mul_le_mul_of_nonneg_left haR.le hε₂.le)).trans ht.1.le, ht.2⟩
    exact (h₂.state_eq_array hε.ne' hJ₀.ne' hk₂ hc₂' hh hcmp₂.reference_smooth hread₂' ht θ y
      (hrate _).ne ((hreg htI θ y).differentiableAt (by simp))).symm
  -- The two rows give the bounds at the phase.
  have hmassle {c : ℝ} (hc : ε ^ p ≤ c) {pole₀ y : UnitSphere} {t : ℝ} {θ : Angles}
      (h : DampingZeroBounds ε α L J (ε ^ 2 * c) ((ε ^ 2)⁻¹ * (ε ^ p)⁻¹) Ω height U' pole₀ y t θ) :
      DampingZeroBounds ε α L J (ε ^ (p + 2)) ((ε ^ (p + 2))⁻¹) Ω height U' pole₀ y t θ := by
    obtain ⟨e₁, e₂, e₃⟩ := h
    refine ⟨e₁, fun z ↦ le_trans ?_ (e₂ z), fun i l l' ↦ (e₃ i l l').trans (le_of_eq ?_)⟩
    · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      rw [pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_left hc hε₂.le
    · rw [pow_add, mul_inv, mul_comm]
  have hrow₁ {t : ℝ} (ht : t ∈ Ioc (ε ^ 2 * a) (ε ^ 2 * R₀)) (θ : Angles) (y : UnitSphere) :
      (∀ pole₀ : UnitSphere, (y : Space) ∈ acousticSphericalCap pole₀ (1 / 2) →
        DampingZeroBounds ε α L J (ε ^ (p + 2)) ((ε ^ (p + 2))⁻¹) Ω height U' pole₀ y t θ) ∧
      ∀ {c₀ C₀ A : ℝ}, DampingBudget ε α L c₀ C₀ A ς Ω ref₁ θ (height (t, θ, (y : Space))) y →
        DampingBudget ε α L c₀ C₀ A (ς / 2) Ω U' θ (height (t, θ, (y : Space))) y := by
    obtain ⟨hr, hst⟩ := hstate₁ ht θ y
    have htI : t ∈ Ico t₀ (3 / 2) := ⟨ht₀.trans ht.1.le, ht.2.trans_lt hRD⟩
    have hUt : ContDiffAt ℝ 2 U' (height (ε ^ 2 * (t / ε ^ 2), θ, (y : Space)), θ, (y : Space)) := by
      rw [hrdiv]
      exact hreg htI θ y
    have hsz : ‖outerExactState .transition ε J Ω (outerExactTransitionHeight ε height) U' ref₁
        (t / ε ^ 2, θ, (y : Space))‖ ≤ ε ^ (3 * p + 4) := by
      rw [hst]
      exact ((G₁ [] (t / ε ^ 2)).norm_coe_le_norm _).trans
        (hG₁ _ (Ioo_subset_Icc_self hr) [] (Nat.zero_le _))
    obtain ⟨i, hcap, ⟨q₁, q₂, q₃⟩, hbud⟩ := hcmp₁.phase_point hnet hε hε₁.le hRJ hα hα₁ hr θ y hUt
      (hsz.trans hpow.le)
    have hz := DampingZeroBounds.of_transition (t := t / ε ^ 2) hε hε₁.le hc₁'.le
      (inv_nonneg.mpr hεp.le) hRJ hh hrate hcap hUt
      ((hcmp₁.reference_smooth.of_le (by simp)).contDiffAt) q₁ q₂ q₃
    rw [hrdiv] at hz
    refine ⟨fun pole₀ hpole ↦ hmassle hc₁ (hz.change_cap hcap hpole (hreg htI θ y)), fun {c₀ C₀ A} hb ↦ ?_⟩
    have hb' : DampingBudget ε α L c₀ C₀ A (ς / 2) Ω U' θ
        (height (ε ^ 2 * (t / ε ^ 2), θ, (y : Space))) y := by
      refine hbud (ς := ς) ?_ ?_
      · have h₃ := mul_le_mul_of_nonneg_left hsz
          (show 0 ≤ 32 * (ε ^ 3)⁻¹ * (1 + (ε ^ p)⁻¹) ^ 2 by positivity)
        linarith only [h₃, hgap, hς]
      · change DampingBudget ε α L c₀ C₀ A ς Ω ref₁ θ (height (ε ^ 2 * (t / ε ^ 2), θ, (y : Space))) y
        rw [hrdiv]
        exact hb
    rwa [hrdiv] at hb'
  have hrow₂ {t : ℝ} (ht : t ∈ Ioo (ε ^ 2 * R₀) (3 / 2)) (θ : Angles) (y : UnitSphere) :
      (∀ pole₀ : UnitSphere, (y : Space) ∈ acousticSphericalCap pole₀ (1 / 2) →
        DampingZeroBounds ε α L J (ε ^ (p + 2)) ((ε ^ (p + 2))⁻¹) Ω height U' pole₀ y t θ) ∧
      ∀ {c₀ C₀ A : ℝ}, DampingBudget ε α L c₀ C₀ A ς Ω ref₂ θ (height (t, θ, (y : Space))) y →
        DampingBudget ε α L c₀ C₀ A (ς / 2) Ω U' θ (height (t, θ, (y : Space))) y := by
    have hst := hstate₂ ht θ y
    have htI : t ∈ Ico t₀ (3 / 2) :=
      ⟨(ht₀.trans (mul_le_mul_of_nonneg_left haR.le hε₂.le)).trans ht.1.le, ht.2⟩
    have hUt := hreg htI θ y
    have hsz : ‖outerExactState .outgoing ε J Ω height U' ref₂ (t, θ, (y : Space))‖ ≤
        ε ^ (3 * p + 4) := by
      rw [hst]
      exact ((G₂ [] t).norm_coe_le_norm _).trans
        (hG₂ _ (Ioo_subset_Icc_self ht) [] (Nat.zero_le _))
    obtain ⟨i, hcap, ⟨q₁, q₂, q₃⟩, hbud⟩ := hcmp₂.phase_point hnet hε hε₁.le hRJ hα hα₁ ht θ y hUt
      (hsz.trans hpow.le)
    have hz := DampingZeroBounds.of_outgoing hε hε₁.le hc₂'.le (inv_nonneg.mpr hεp.le) hRJ hh
      (fun x ↦ (hrate x).ne) hcap hUt ((hcmp₂.reference_smooth.of_le (by simp)).contDiffAt) q₁ q₂ q₃
    refine ⟨fun pole₀ hpole ↦ hmassle hc₂ (hz.change_cap hcap hpole hUt), fun {c₀ C₀ A} hb ↦ ?_⟩
    refine hbud (ς := ς) ?_ hb
    have h₃ := mul_le_mul_of_nonneg_left hsz
      (show 0 ≤ 32 * (ε ^ 3)⁻¹ * (1 + (ε ^ p)⁻¹) ^ 2 by positivity)
    linarith only [h₃, hgap, hς]
  refine ⟨U', hU', fun t ht θ y ↦ ?_, fun t ht θ pole₀ y hy ↦ ?_, fun t ht θ y {c₀ C₀ A} hb ↦
    (hrow₁ ht θ y).2 hb, fun t ht θ y {c₀ C₀ A} hb ↦ (hrow₂ ht θ y).2 hb,
    G₁, G₂, V₁, V₂, R₂, c₁, c₂, _, _, hR₂.1, hc₁', hc₂', ?_, ?_, h₁.mono le_rfl hR₂.2.le, h₂, hread₁',
      hread₂', fun t ht v hv ↦ (hG₁' t ⟨ht.1, ht.2.trans hR₂.2.le⟩ v (hv.trans (by omega))).trans
        (hle (by omega)), fun t ht v hv ↦ (hG₂' t ht v (hv.trans (by omega))).trans (hle (by omega))⟩
  · rcases le_total t (ε ^ 2 * a) with hta | hta
    · exact hseed (t, θ, (y : Space)) hta
    · have hsub : Icc a a₂ ⊆ Icc a R₁ := Icc_subset_Icc_right (haR₂.trans hR.le)
      have hin {r : ℝ} (hr : r ∈ Icc a a₂) : ε ^ 2 * r ∈ Icc t₀ (ε ^ 2 * a₂) :=
        ⟨ht₀.trans (mul_le_mul_of_nonneg_left hr.1 hε₂.le),
          mul_le_mul_of_nonneg_left hr.2 hε₂.le⟩
      have hst := (h₁.mono le_rfl (haR₂.trans hR.le)).eq_state_of_phase (U := U₀)
        hε.ne' hJ₀.ne' hRJ haa.le hk₁ hh' (periodic_outerExactTransitionHeight hhp)
        hcmp₁.reference_smooth hcmp₁.reference_periodic (fun x ↦ (hrate' x).ne) hc₁'
        (fun r hr ↦ hcmp₁.phaseTube hnet r (hsub hr)) (fun r hr ↦ hsm₁ r (hsub hr)) hU₀.periodic
        (fun r hr θ y ↦ (hU₀.smooth _ (hin hr) θ y).of_le (by exact_mod_cast hn))
        (fun r hr θ y ↦ hU₀.equation _ (hin hr) θ y) (fun θ y ↦ (htr θ y).symm)
      have hprof₀ := outerExactProfile_of_state_eq hε.ne' hst
      have hr : t / ε ^ 2 ∈ Icc a a₂ := ⟨(le_div_iff₀' hε₂).mpr hta, (div_le_iff₀' hε₂).mpr ht⟩
      have hh₂ := (hread₁' _ ⟨hr.1, hr.2.trans (haR₂.trans hR₂.1.le)⟩ θ y).trans
        (hprof₀ _ hr θ y).symm
      change U' (height (ε ^ 2 * (t / ε ^ 2), θ, (y : Space)), θ, (y : Space)) =
        U₀ (height (ε ^ 2 * (t / ε ^ 2), θ, (y : Space)), θ, (y : Space)) at hh₂
      rwa [hrdiv] at hh₂
  · rcases le_or_gt t (ε ^ 2 * R₀) with htR | htR
    · exact (hrow₁ ⟨ht.1, htR⟩ θ y).1 pole₀ hy
    · exact (hrow₂ ⟨htR, ht.2⟩ θ y).1 pole₀ hy
  · omega
  · omega

end NLW
