module

public import NLW.Acoustic.OuterExactMain
public import NLW.Acoustic.OuterExactSeedData
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterExactHandover
import all NLW.Acoustic.OuterExactTime
import all NLW.Acoustic.OuterExactCross
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The exact phase from the bound of the interior phase

Section 6.1, Proposition 6.1, and Section 6.3. The continuation theorem with the initial differences
in the form in which they are proved: on the graph `r = a` the interior phase differs from the
transition comparison by `ε ^ A`, and on the graph `r = R₀` the two comparisons differ by `ε ^ A`,
with the derivatives at fixed height in `κ`, in the two time angles and along the rotations of the
sphere of radius `J`.

The results summarized here hold under the hypotheses of
`eventually_exists_outerExact_phase_of_seed`.
-/

public section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => (ℝ × ℝ) × ℝ × Space

/-- The array of a comparison relative to itself vanishes. -/
private theorem outerExactArray_self (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : Angles)
    (height f : Phys → ℝ) (t : ℝ) (z : Angles × Space) :
    outerExactArray mode ε J Ω height f f t z = 0 := by
  have h₁ : outerExactPotential mode ε height f f = fun _ ↦ 0 := by
    funext x
    simp [outerExactPotential]
  have h₂ : outerExactVelocity mode ε height f f = fun _ ↦ 0 := by
    funext x
    simp [outerExactVelocity]
  funext i
  rw [outerExactArray, h₁, h₂]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · simp [acousticPhysicalInitialArray, acousticPhysicalSectionGradient]
  · simp [acousticPhysicalInitialArray, acousticPhysicalSectionGradient]
    rfl
  · simp [acousticPhysicalInitialArray, acousticPhysicalSectionGradient]

/-- The change of the comparison at the start of the outgoing interval, from its size at fixed
height. -/
private theorem crossing_array_eq {ε J R₀ : ℝ} {Ω : Angles} {height ref₁ ref₂ : Phys → ℝ}
    (hε : ε ≠ 0) (hh : ContDiff ℝ ∞ height) (h₁ : ContDiff ℝ ∞ ref₁) (h₂ : ContDiff ℝ ∞ ref₂)
    (θ : Angles) (y : UnitSphere) :
    outerExactRowMap ε (outerExactState .transition ε J Ω (outerExactTransitionHeight ε height)
      ref₁ ref₂ (R₀, θ, (y : Space))) =
      outerExactArray .outgoing ε J Ω height ref₁ ref₂ (ε ^ 2 * R₀) (θ, (y : Space)) := by
  funext i
  have h := outerExactArray_outgoing_eq (J := J) hε Ω (U := ref₁) (ref₁ := ref₂) (ref₂ := ref₂) hh R₀
    (θ, (y : Space)) (h₁.differentiable (by simp) _) (h₂.differentiable (by simp) _)
    (h₂.differentiable (by simp) _) i
  rw [outerExactArray_self, Pi.zero_apply, add_zero] at h
  exact h.symm

/-- Section 6.3, the continuation of the exact undamped phase, with the initial differences of
Proposition 6.1. The constants are fixed as in `eventually_exists_outerExact_phase`, together with
bounds `H` of the tangential derivatives of the two graphs `r = a` and `r = R₀` and `ω₀` of the two
frequencies. Then there are exponents `N₁`, `N₂` of the residuals and `A` of the initial differences
such that the following holds for all small `ε` and all `J ≥ 4`. The interior phase `U₀` is exact on
the graphs `t₀ ≤ s ≤ ε² a₂`, where `t₀ ≤ ε² a` and `a < a₂`. It continues to one phase `U`, which is
exact on the graphs `t₀ ≤ s < 3 / 2`, with `2 (m - 1)` derivatives, and which is equal to `U₀` on
the graphs `s ≤ ε² a`. For every `s` with `t₀ ≤ s` and `ε² a < s` the time coefficient of `U` is at
least `min (ε² c₁) c₂` on the graphs from `s` to `3 / 2`, where their height is above `-1/4`
(`SeedTiltedTime`). The comparisons `ref₁`, `ref₂` and the phase `U₀` are not constructed here. -/
theorem eventually_exists_outerExact_phase_of_seed {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {m : ℕ} (hm : 12 ≤ m)
    {C₁ C₂ μ₁ μ₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (M₁ : ℝ) {R₀ R₁ : ℝ} (hR₀ : 1 ≤ R₀) (hR : R₀ < R₁) {p : ℕ} (hp : 1 ≤ p) {B₀ : ℕ} (hB₀ : p < B₀)
    {H ω₀ : ℝ} (hH : 0 ≤ H) (hω : 0 ≤ ω₀) :
    ∃ N₁ N₂ A : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (_ : 0 < ε) {α L J : ℝ} {Ω : Angles}
      {height ref₁ ref₂ U₀ : Phys → ℝ}
      {a a₂ t₀ c₁ c₂ lam tau w s₁ s₂ Ctr₁ Ctr₂ K₁ K₂ : ℝ},
    4 ≤ J → nullSphereRadius (α * L) = ε * J → |Ω.1| ≤ ω₀ → |Ω.2| ≤ ω₀ →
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
    (∀ r, r = a ∨ r = R₀ → ∀ (θ : Angles) (y : UnitSphere) (q : List MixedLetter),
      OuterExactTangential q → 0 < q.length → q.length ≤ 4 * m + 20 →
        ‖dampingAmbientWord J (outerExactTransitionHeight ε height) q (r, (θ, (y : Space)))‖ ≤ H) →
    OuterExactPhaseOn ε α L Ω height (4 * m + 20) (Icc t₀ (ε ^ 2 * a₂)) U₀ → t₀ ≤ ε ^ 2 * a →
    a < a₂ →
    (∀ (θ : Angles) (y : UnitSphere) (q : List MixedLetter), q.length ≤ 4 * m + 20 →
      ‖dampingAmbientWord J (fun z ↦ U₀ z - ref₁ z) q
        (height (ε ^ 2 * a, θ, (y : Space)), (θ, (y : Space)))‖ ≤ ε ^ A) →
    (∀ (θ : Angles) (y : UnitSphere) (q : List MixedLetter), q.length ≤ 4 * m + 20 →
      ‖dampingAmbientWord J (fun z ↦ ref₁ z - ref₂ z) q
        (height (ε ^ 2 * R₀, θ, (y : Space)), (θ, (y : Space)))‖ ≤ ε ^ A) →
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
  obtain ⟨N₁, N₂, h⟩ := eventually_exists_outerExact_phase hnet hm hC₁ hC₂ hμ₁ hμ₂ M₁ hR₀ hR hp hB₀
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
  intro hε α L J Ω height ref₁ ref₂ U₀ a a₂ t₀ c₁ c₂ lam tau w s₁ s₂ Ctr₁ Ctr₂ K₁ K₂ hJ hRJ hΩ₁ hΩ₂ ha haR
    hc₁ hc₂ hlε hl₁ hτε hτ₁ hwε hw₁ hrate hstop hcmp₁ hcmp₂ hs₁ hs₂ hCtr₁ hCtr₂ hK₁ hKC₁ hK₂ hKC₂ hreach₁
    hreach₂ hheight hU₀ ht₀ haa hUr hrr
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
  refine hmain hε hJ hRJ ha haR hc₁ hc₂ hlε hl₁ hτε hτ₁ hwε hw₁ hrate hstop hcmp₁ hcmp₂ hs₁ hs₂ hCtr₁ hCtr₂
    hK₁ hKC₁ hK₂ hKC₂ hreach₁ hreach₂ ⟨hU₀.periodic, fun t ht θ y ↦ (hU₀.smooth t ht θ y).of_le
      (by exact_mod_cast (by omega : 2 * (m - 1) ≤ 4 * m + 20)), hU₀.equation⟩ ht₀ haa
    ⟨hdata.differentiable, fun i ↦ ?_⟩ (fun θ y ↦ ?_) hcross
  · obtain ⟨g', g₀', hg', hgd'⟩ := hdata.words i
    exact ⟨g', g₀', hg', hgd'.mono (hsize hCs hCsε (by omega))⟩
  · refine Eq.trans ?_ (crossing_array_eq hε.ne' hh hcmp₁.reference_smooth hcmp₂.reference_smooth θ y)
    exact congrArg (outerExactRowMap ε) (hgr θ y)

end NLW
