module

public import NLW.Acoustic.OuterExactSeed
public import NLW.Acoustic.OuterExactCrossing
import all NLW.Acoustic.OuterExactSlab
import all NLW.Acoustic.OuterExactPullback
import NLW.Acoustic.OuterDampingReadback

/-! # The exact phase from the interior to `s = 3 / 2`

Section 6.3, the whole argument for `δ = 0`: comparison in the layer, comparison up to and across
the light cone, and uniqueness. The inputs are the two comparisons, with their bounds, the interior
phase, which is exact up to a graph beyond the start of the transition, and the smallness of the
differences of the traces on the two initial graphs. The output is one exact phase on all graphs,
which continues the interior phase, and the lower bound of its time coefficient.

The results summarized here hold under the hypotheses of `eventually_exists_outerExact_phase`.
-/

public section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => (ℝ × ℝ) × ℝ × Space

theorem OuterExactRegular.mono {a b : ℝ} {k n : ℕ} {G : List Letter → ℝ → C(X, Vec)}
    (h : OuterExactRegular a b k G) (hn : n ≤ k) : OuterExactRegular a b n G :=
  ContDiffOn.of_le h (by exact_mod_cast hn)

/-- The tube of a comparison, in the form used for uniqueness. -/
theorem OuterExactComparison.phaseTube {mode : FiniteGraphNormalization} {M p : ℕ} {C : ℝ}
    {m₀ : ℝ → ℝ} {lam tau w σ ε α L J : ℝ} {Ω : Angles} {height reference : Phys → ℝ}
    {a b c s₀ Ctr : ℝ} {n : ℕ} {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere}
    (h : OuterExactComparison mode M C m₀ lam tau w p σ ε α L J Ω height reference a b c s₀ Ctr
      pole ρ) (hnet : OuterExactNet pole ρ) :
    OuterExactPhaseTube mode ε α L J Ω height reference a b c (ε ^ p) := by
  intro t ht θ y
  obtain ⟨i, hi⟩ := hnet.net y
  have hcap : (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4) :=
    outerExact_ball_subset_cap (pole i) (ρ := 1 / 16) (by norm_num) hi
  exact ⟨pole i, hcap, h.tube i t ht θ y (acousticSphericalCap_mono (by norm_num) hcap)⟩

/-- Section 6.3, the continuation of the exact undamped phase. The constants of the two comparisons,
`M₁`, `R₀ < R₁` and the exponent `p` are fixed first; then there are exponents `N₁`, `N₂` such that
for all small `ε` the following holds for every `J ≥ 4`. The comparisons `ref₁` (transition, `a ≤ r
≤ R₁`) and `ref₂` (outgoing, `ε² R₀ ≤ s ≤ 3 / 2`) have residuals `ε ^ N₁` and `ε ^ N₂`, and differ
by at most `ε ^ (N₂ + 1)` on the one graph `s = ε² R₀`. The interior phase `U₀` is exact on the
graphs `t₀ ≤ s ≤ ε² a₂`, where `t₀ ≤ ε² a` and `a < a₂`, and differs from `ref₁` by at most `ε ^ N₁`
on the graph `r = a`.

Then there is one phase `U` with `2 (m - 1)` derivatives, exact on all graphs
`t₀ ≤ s < 3 / 2`, equal to `U₀` up to the graph `r = a`. It is read by two solutions which stay
within `ε ^ B₀` of the comparisons, and it satisfies `SeedTiltedTime` from every `s₁ > ε² a` on,
with every `μ ≤ min (ε² c₁) c₂`. The comparisons and the interior phase are not
constructed here. -/
theorem eventually_exists_outerExact_phase {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {m : ℕ} (hm : 12 ≤ m)
    {C₁ C₂ μ₁ μ₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (M₁ : ℝ) {R₀ R₁ : ℝ} (hR₀ : 1 ≤ R₀) (hR : R₀ < R₁) {p : ℕ} (hp : 1 ≤ p) {B₀ : ℕ} (hB₀ : p < B₀) :
    ∃ N₁ N₂ : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (_ : 0 < ε) {α L J : ℝ} {Ω : Angles}
      {height ref₁ ref₂ U₀ : Phys → ℝ}
      {a a₂ t₀ c₁ c₂ lam tau w s₁ s₂ Ctr₁ Ctr₂ K₁ K₂ : ℝ} {d : C(X, Vec)}
      {d₀ : List Letter → C(X, Vec)},
    4 ≤ J → nullSphereRadius (α * L) = ε * J →
    -(M₁ * Real.log (1 / ε)) ≤ a → a < R₀ → ε ^ p ≤ c₁ → ε ^ p ≤ c₂ →
    ε ^ p ≤ lam → lam ≤ 1 → ε ^ p ≤ tau → tau ≤ 1 → ε ^ p ≤ w → w ≤ 1 →
    (∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) →
    (∀ (θ : Angles) (y : UnitSphere), height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ)) →
    OuterExactComparison .transition (2 * (2 * m + 8 - 1)) C₁ (fun _ ↦ μ₁) 1 ε 1 p (ε ^ N₁) ε α L J Ω
      (outerExactTransitionHeight ε height) ref₁ a R₁ c₁ s₁ Ctr₁ pole ρ →
    OuterExactComparison .outgoing (2 * (m - 1)) C₂ (fun s ↦ μ₂ * s) lam tau w p (ε ^ N₂) ε α L J Ω
      height ref₂ (ε ^ 2 * R₀) (3 / 2) c₂ s₂ Ctr₂ pole ρ →
    0 < s₁ → 0 < s₂ → 0 ≤ Ctr₁ → 0 ≤ Ctr₂ →
    16 ≤ ε * K₁ → 3 * Ctr₁ ≤ ε * K₁ → 16 ≤ ε * K₂ → 3 * Ctr₂ ≤ ε * K₂ →
    outgoingReachSpeed K₁ ε s₁ * (R₁ - a) < J / 16 →
    outgoingReachSpeed K₂ ε s₂ * (3 / 2 - ε ^ 2 * R₀) < J / 16 →
    OuterExactPhaseOn ε α L Ω height (2 * (m - 1)) (Icc t₀ (ε ^ 2 * a₂)) U₀ → t₀ ≤ ε ^ 2 * a →
    a < a₂ →
    OuterExactCauchyData .transition ε J Ω a
      (outerExactPotential .transition ε (outerExactTransitionHeight ε height) U₀ ref₁)
      (outerExactVelocity .transition ε (outerExactTransitionHeight ε height) U₀ ref₁)
      (ε ^ N₁) (2 * (2 * m + 8) + 3) ρ →
    (∀ (θ : Angles) (y : UnitSphere), d (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      outerExactArray .outgoing ε J Ω height ref₁ ref₂ (ε ^ 2 * R₀) (θ, (y : Space))) →
    OuterExactData J (ε ^ (N₂ + 1)) (2 * m + 3) d d₀ →
    ∃ (U : Phys → ℝ) (G₁ G₂ : List Letter → ℝ → C(X, Vec)),
      OuterExactPhaseOn ε α L Ω height (2 * (m - 1)) (Ico t₀ (3 / 2)) U ∧
      (∀ x : Phys, x.1 ≤ ε ^ 2 * a → U (height x, x.2) = U₀ (height x, x.2)) ∧
      (∃ R₂ ∈ Ioo R₀ R₁, OuterExactProfile .transition ε (outerExactTransitionHeight ε height) ref₁
        a R₂ G₁ U) ∧
      OuterExactProfile .outgoing ε height ref₂ (ε ^ 2 * R₀) (3 / 2) G₂ U ∧
      (∀ t ∈ Icc a R₁, ∀ v : List Letter, v.length ≤ m - 5 → ‖G₁ v t‖ ≤ ε ^ B₀) ∧
      (∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ v : List Letter, v.length ≤ m - 5 →
        ‖G₂ v t‖ ≤ ε ^ B₀) ∧
      ∀ s μ : ℝ, ε ^ 2 * a < s → t₀ ≤ s → μ ≤ ε ^ 2 * c₁ → μ ≤ c₂ →
        SeedTiltedTime ε α L J s μ Ω height (fun z : Cover ↦ U (z.2.1, z.1, z.2.2)) := by
  obtain ⟨N₁, N₂, h⟩ := eventually_exists_outerExactCrossing hnet hm hC₁ hC₂ hμ₁ hμ₂ M₁ hR₀ hR.le hp B₀
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 * R₀ < 3 / 2 := by
    have h : Tendsto (fun ε : ℝ ↦ ε ^ 2 * R₀) (𝓝 0) (𝓝 (0 ^ 2 * R₀)) :=
      ((continuous_pow 2).mul continuous_const).tendsto 0
    rw [zero_pow two_ne_zero, zero_mul] at h
    exact nhdsWithin_le_nhds (h.eventually (gt_mem_nhds (by norm_num)))
  refine ⟨N₁, N₂, ?_⟩
  filter_upwards [h, hsmall, nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ))]
    with ε hc hRD hε₁
  intro hε α L J Ω height ref₁ ref₂ U₀ a a₂ t₀ c₁ c₂ lam tau w s₁ s₂ Ctr₁ Ctr₂ K₁ K₂ d d₀ hJ hRJ ha haR hc₁
    hc₂ hlε hl₁ hτε hτ₁ hwε hw₁ hrate hstop hcmp₁ hcmp₂ hs₁ hs₂ hCtr₁ hCtr₂ hK₁ hKC₁ hK₂ hKC₂ hreach₁
    hreach₂ hU₀ ht₀ haa hdata hd hdd
  have hJ₀ : 0 < J := by linarith only [hJ]
  have hεp : 0 < ε ^ p := pow_pos hε p
  have hc₁' : 0 < c₁ := hεp.trans_le hc₁
  have hc₂' : 0 < c₂ := hεp.trans_le hc₂
  have hpow : ε ^ B₀ < ε ^ p := pow_lt_pow_right_of_lt_one₀ hε hε₁ hB₀
  have hh := hcmp₂.height_smooth
  have hhp := hcmp₂.height_periodic
  obtain ⟨G₁, G₂, V₁, V₂, h₁, h₂, htr, hcross, hG₁, hG₂, hreg₁, hreg₂⟩ := hc hε hJ ha haR hc₁ hc₂ hlε hl₁
    hτε hτ₁ hwε hw₁ hh hcmp₁ hcmp₂ hs₁ hs₂ hCtr₁ hCtr₂ hK₁ hKC₁ hK₂ hKC₂ hreach₁ hreach₂ hdata hd hdd
  have hk₁ : 1 ≤ 2 * (2 * m + 8 - 1) := by omega
  have hk₂ : 1 ≤ 2 * (m - 1) := by omega
  have hn : 2 ≤ 2 * (m - 1) := by omega
  obtain ⟨U, hU, ⟨R₂, hR₂, hR₂D, hread₁⟩, hread₂⟩ := exists_outerExact_phase_of_solutions h₁
    (hreg₁.mono (by omega)) h₂ hreg₂ hn hε hJ₀.ne' hRJ hk₁ hk₂ hc₁' hc₂' hh hhp hrate
    hcmp₁.reference_smooth hcmp₁.reference_periodic hcmp₂.reference_smooth hcmp₂.reference_periodic
    ⟨haR, hR⟩ hRD hc₂' (hcmp₂.phaseTube hnet)
    (fun t ht ↦ (hG₂ t ht [] (Nat.zero_le _)).trans_lt hpow) hcross
  obtain ⟨U', hU', hseed, hread₁', hread₂'⟩ := hU.exists_seed_continuation hread₁ hread₂ h₁ h₂ hU₀ ht₀
    haa haR hR₂.1 hR₂.2.le hR₂D hn hε hJ₀.ne' hRJ hk₁ hk₂ hc₁' hc₂' hh hhp hrate
    hcmp₁.reference_smooth hcmp₁.reference_periodic hcmp₂.reference_smooth hc₁' (hcmp₁.phaseTube hnet)
    (fun t ht ↦ (hG₁ t ht [] (Nat.zero_le _)).trans_lt hpow) (fun θ y ↦ (htr θ y).symm)
  refine ⟨U', G₁, G₂, hU', hseed, ⟨R₂, hR₂, hread₁'⟩, hread₂', hG₁, hG₂, fun s μ hs hts hμ₁ hμ₂ ↦ ?_⟩
  exact hU'.seedTiltedTime (Ico_subset_Ico_left hts) hread₁' hread₂' h₁ h₂ (by omega) hε hJ₀ hRJ hk₁
    hk₂ hc₁' hc₂' hh hhp hrate hstop hcmp₁.reference_smooth hcmp₂.reference_smooth hR₂.1 hR₂.2.le hs
    hμ₁ hμ₂

end NLW
