module

public import NLW.Acoustic.OuterDampingExact
public import NLW.Acoustic.OuterExactFinal
import all NLW.Acoustic.OuterExactFinal
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterExactHandover
import all NLW.Acoustic.OuterExactTime
import all NLW.Acoustic.OuterExactCross
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The exact phase and its bounds from the bound of the seed

Proposition 6.1 and Corollary 6.4. The initial differences are given in the form in which they are
proved: derivatives of the seed minus the transition comparison on the first graph, and of the
difference of the two comparisons on the graph `s = ε² R₀`. This is
`eventually_exists_outerExact_phase_of_seed` with the additional bounds of `DampingExactPhase`.
-/

public section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "P" => AcousticPhysicalSectionPoint

/-- Proposition 6.1 and Corollary 6.4: the exact undamped phase with its bounds, from the bounds of
the initial differences. The constants, the bound `H` of the tangential derivatives of the graphs `r
= a` and `r = R₀`, `r = s / ε²`, and the bound `ω₀` of the frequencies are fixed first. Then there
are exponents `N₁`, `N₂` of the residuals and `B` of the initial differences for all small `ε`. -/
theorem eventually_exists_dampingExactPhase_of_seed {N₀ : ℕ} {pole : Fin N₀ → UnitSphere}
    {ρ : Fin N₀ → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {m : ℕ} (hm : 12 ≤ m)
    {C₁ C₂ μ₁ μ₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (M₁ : ℝ) {R₀ R₁ : ℝ} (hR₀ : 1 ≤ R₀) (hR : R₀ < R₁) {p : ℕ} (hp : 1 ≤ p)
    {H ω₀ : ℝ} (hH : 0 ≤ H) (hω : 0 ≤ ω₀) :
    ∃ N₁ N₂ B : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (_ : 0 < ε) {α L J : ℝ} {Ω : Angles}
      {height ref₁ ref₂ U₀ : P → ℝ}
      {a a₂ t₀ c₁ c₂ lam tau w s₁ s₂ Ctr₁ Ctr₂ K₁ K₂ ς : ℝ},
    4 ≤ J → nullSphereRadius (α * L) = ε * J → 0 ≤ α → α ≤ 1 → |Ω.1| ≤ ω₀ → |Ω.2| ≤ ω₀ →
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
    (∀ r, r = a ∨ r = R₀ → ∀ (θ : Angles) (y : UnitSphere) (q : List MixedLetter),
      OuterExactTangential q → 0 < q.length → q.length ≤ 4 * m + 20 →
        ‖dampingAmbientWord J (outerExactTransitionHeight ε height) q (r, (θ, (y : Space)))‖ ≤ H) →
    OuterExactPhaseOn ε α L Ω height (4 * m + 20) (Icc t₀ (ε ^ 2 * a₂)) U₀ → t₀ ≤ ε ^ 2 * a →
    a < a₂ → a₂ ≤ R₀ →
    (∀ (θ : Angles) (y : UnitSphere) (q : List MixedLetter), q.length ≤ 4 * m + 20 →
      ‖dampingAmbientWord J (fun z ↦ U₀ z - ref₁ z) q
        (height (ε ^ 2 * a, θ, (y : Space)), (θ, (y : Space)))‖ ≤ ε ^ B) →
    (∀ (θ : Angles) (y : UnitSphere) (q : List MixedLetter), q.length ≤ 4 * m + 20 →
      ‖dampingAmbientWord J (fun z ↦ ref₁ z - ref₂ z) q
        (height (ε ^ 2 * R₀, θ, (y : Space)), (θ, (y : Space)))‖ ≤ ε ^ B) →
    ∃ U : P → ℝ, DampingExactPhase ε α L J Ω height U₀ ref₁ ref₂ (2 * (m - 1)) t₀ a a₂ R₀
      (ε ^ (p + 2)) ((ε ^ (p + 2))⁻¹) ς (4 * p + 40) U := by
  obtain ⟨N₁, N₂, h⟩ := eventually_exists_dampingExactPhase hnet hm hC₁ hC₂ hμ₁ hμ₂ M₁ hR₀ hR hp
  let k := 2 * (2 * m + 8) + 3
  obtain ⟨Cs, hCs, hseed⟩ := exists_outerExactCauchyData_of_seed hnet k hH hω
  obtain ⟨Cd, hCd, hdiff⟩ := exists_outerExactData_of_difference (2 * m + 3) hH hω
  let A := N₁ + N₂ + 6
  refine ⟨N₁, N₂, A, ?_⟩
  have hlim : Tendsto (fun ε : ℝ ↦ (Cs + Cd) * ε) (𝓝 0) (𝓝 0) := by
    have h := (continuous_const.mul continuous_id).tendsto (0 : ℝ) (f := fun ε : ℝ ↦ (Cs + Cd) * ε)
    simpa using h
  filter_upwards [h, nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds one_pos)),
    nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ))] with ε hmain hsm hε₁
  intro hε α L J Ω height ref₁ ref₂ U₀ a a₂ t₀ c₁ c₂ lam tau w s₁ s₂ Ctr₁ Ctr₂ K₁ K₂ ς hJ hRJ hα hα₁
    hΩ₁ hΩ₂ ha haR hc₁ hc₂ hlε hl₁ hτε hτ₁ hwε hw₁ hς hrate hcmp₁ hcmp₂ hs₁ hs₂ hCtr₁ hCtr₂ hK₁ hKC₁
    hK₂ hKC₂ hreach₁ hreach₂ hheight hU₀ ht₀ haa haR₂ hUr hrr
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hh := hcmp₂.height_smooth
  -- One power of `ε` absorbs the constants.
  have hsize {C : ℝ} (hC : 0 ≤ C) (hCε : C * ε ≤ 1) {N : ℕ} (hN : N + 5 ≤ A) :
      C * (ε ^ 4)⁻¹ * ε ^ A ≤ ε ^ N := by
    have h₁ : ε ^ A ≤ ε ^ (N + 5) := pow_le_pow_of_le_one hε.le hε₁.le hN
    have h₂ : 0 ≤ C * (ε ^ 4)⁻¹ := mul_nonneg hC (inv_pos.mpr (pow_pos hε 4)).le
    calc _ ≤ C * (ε ^ 4)⁻¹ * ε ^ (N + 5) := mul_le_mul_of_nonneg_left h₁ h₂
      _ = (C * ε) * ε ^ N := by
          field_simp
          ring
      _ ≤ 1 * ε ^ N := mul_le_mul_of_nonneg_right hCε (pow_nonneg hε.le N)
      _ = _ := one_mul _
  have hCsε : Cs * ε ≤ 1 := by
    have : 0 ≤ Cd * ε := mul_nonneg hCd hε.le
    linarith only [hsm, this]
  have hCdε : Cd * ε ≤ 1 := by
    have : 0 ≤ Cs * ε := mul_nonneg hCs hε.le
    linarith only [hsm, this]
  have hain : ε ^ 2 * a ∈ Icc t₀ (ε ^ 2 * a₂) := ⟨ht₀, mul_le_mul_of_nonneg_left haa.le hε₂.le⟩
  have hdata := hseed (B := ε ^ A) hε hε₁.le (by linarith only [hJ]) hΩ₁ hΩ₂ hcmp₁.height_smooth
    hcmp₁.height_periodic hcmp₁.reference_smooth hcmp₁.reference_periodic hU₀.periodic
    (fun θ y ↦ (hU₀.smooth _ hain θ y).of_le (by exact_mod_cast (by omega : k + 1 ≤ 4 * m + 20)))
    (fun θ y q hq h₀ h₁ ↦ hheight a (Or.inl rfl) θ y q hq h₀ (by omega))
    (fun θ y q hq ↦ hUr θ y q (by omega))
  obtain ⟨g, hg, hgr⟩ := hdiff (B := ε ^ A) hε hε₁.le hΩ₁ hΩ₂ hcmp₁.height_smooth hcmp₁.height_periodic
    hcmp₂.reference_smooth hcmp₂.reference_periodic hcmp₁.reference_periodic
    (fun θ y ↦ (contDiff_infty.mp hcmp₁.reference_smooth _).contDiffAt)
    (fun θ y q hq h₀ h₁ ↦ hheight R₀ (Or.inr rfl) θ y q hq h₀ (by omega))
    (fun θ y q hq ↦ hrr θ y q (by omega))
  have hcross := (hg.clm (outerExactRowMap ε) (norm_outerExactRowMap_le hε.le hε₁.le)).mono
    (hsize (N := N₂ + 1) hCd hCdε (by omega))
  refine hmain hε hJ hRJ hα hα₁ ha haR hc₁ hc₂ hlε hl₁ hτε hτ₁ hwε hw₁ hς hrate hcmp₁ hcmp₂ hs₁ hs₂
    hCtr₁ hCtr₂ hK₁ hKC₁ hK₂ hKC₂ hreach₁ hreach₂ ⟨hU₀.periodic, fun t ht θ y ↦
      (hU₀.smooth t ht θ y).of_le (by exact_mod_cast (by omega : 2 * (m - 1) ≤ 4 * m + 20)),
        hU₀.equation⟩ ht₀ haa haR₂ ⟨hdata.differentiable, fun i ↦ ?_⟩ (fun θ y ↦ ?_) hcross
  · obtain ⟨g', g₀', hg', hgd'⟩ := hdata.words i
    exact ⟨g', g₀', hg', hgd'.mono (hsize hCs hCsε (by omega))⟩
  · refine Eq.trans ?_ (crossing_array_eq hε.ne' hh hcmp₁.reference_smooth hcmp₂.reference_smooth θ y)
    exact congrArg (outerExactRowMap ε) (hgr θ y)

end NLW
