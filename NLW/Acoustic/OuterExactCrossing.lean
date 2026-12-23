module

public import NLW.Acoustic.OuterExactCross
import all NLW.Acoustic.OuterExactSmall

/-! # Two exact array evolutions with matched Cauchy data

Section 6.3. From a supplied trace on the tilted graph `r = a`, this module constructs an evolution
on the transition graphs `κ = B(ε² r)`, `a ≤ r ≤ R₁`, and a second one on the outgoing interval `ε²
R₀ ≤ s ≤ 3 / 2`, `R₀ ≤ R₁`, whose initial array is obtained from the state of the first one at `r =
R₀`. The theorem does not say that the trace comes from an interior solution, and it does not
reconstruct a common scalar profile for the two evolutions. The orders and accuracies are chosen
backwards, before `ε`, as in Table 1.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- Section 6.3, the two comparisons in succession, for one net of caps and `m ≥ 12`. The positive
constants `C₁`, `C₂` of the two comparisons, the lower bounds `μ₁` (transition) and `μ₂ s`
(outgoing) of the time matrix, the numbers `M₁`, `1 ≤ R₀ ≤ R₁`, the polynomial exponent `p ≥ 1` and
the accuracy `B₀` are fixed first. Then there are exponents `N₁`, `N₂` such that for all small `ε`
and every radius `J ≥ 4`, under the stated bounds on the margins, weights, speeds and travelled
distances: if the comparison functions `ref₁`, `ref₂` satisfy `OuterExactComparison` with residuals
`ε ^ N₁`, `ε ^ N₂`, the difference array of `ref₁` relative to `ref₂` on the graph `s = ε² R₀` is at
most `ε ^ (N₂ + 1)`, and the Cauchy data on the tilted graph `r = a` are at most `ε ^ N₁`, then both
evolutions exist on the whole sphere, the initial array of the second one is the state of the first
one at `R₀`, rewritten in the normalization `outgoing`, plus the difference array, each is within `ε
^ B₀` of its comparison through order `m - 5`, and each satisfies `OuterExactRegular`. The
comparison functions and the trace are hypotheses. -/
theorem eventually_exists_outerExactCrossing {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {m : ℕ} (hm : 12 ≤ m)
    {C₁ C₂ μ₁ μ₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (M₁ : ℝ) {R₀ R₁ : ℝ} (hR₀ : 1 ≤ R₀) (hR : R₀ ≤ R₁) {p : ℕ} (hp : 1 ≤ p) (B₀ : ℕ) :
    ∃ N₁ N₂ : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (_ : 0 < ε) {α L J : ℝ} {Ω : Angles}
      {height ref₁ ref₂ potential velocity : Phys → ℝ}
      {a c₁ c₂ lam tau w s₁ s₂ Ctr₁ Ctr₂ K₁ K₂ : ℝ} {d : C(X, Vec)} {d₀ : List Letter → C(X, Vec)},
    4 ≤ J → -(M₁ * Real.log (1 / ε)) ≤ a → a < R₀ → ε ^ p ≤ c₁ → ε ^ p ≤ c₂ →
    ε ^ p ≤ lam → lam ≤ 1 → ε ^ p ≤ tau → tau ≤ 1 → ε ^ p ≤ w → w ≤ 1 →
    ContDiff ℝ ∞ height →
    OuterExactComparison .transition (2 * (2 * m + 8 - 1)) C₁ (fun _ ↦ μ₁) 1 ε 1 p (ε ^ N₁) ε α L J Ω
      (outerExactTransitionHeight ε height) ref₁ a R₁ c₁ s₁ Ctr₁ pole ρ →
    OuterExactComparison .outgoing (2 * (m - 1)) C₂ (fun s ↦ μ₂ * s) lam tau w p (ε ^ N₂) ε α L J Ω
      height ref₂ (ε ^ 2 * R₀) (3 / 2) c₂ s₂ Ctr₂ pole ρ →
    0 < s₁ → 0 < s₂ → 0 ≤ Ctr₁ → 0 ≤ Ctr₂ →
    16 ≤ ε * K₁ → 3 * Ctr₁ ≤ ε * K₁ → 16 ≤ ε * K₂ → 3 * Ctr₂ ≤ ε * K₂ →
    outgoingReachSpeed K₁ ε s₁ * (R₁ - a) < J / 16 →
    outgoingReachSpeed K₂ ε s₂ * (3 / 2 - ε ^ 2 * R₀) < J / 16 →
    OuterExactCauchyData .transition ε J Ω a potential velocity (ε ^ N₁) (2 * (2 * m + 8) + 3) ρ →
    (∀ (θ : Angles) (y : UnitSphere), d (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      outerExactArray .outgoing ε J Ω height ref₁ ref₂ (ε ^ 2 * R₀) (θ, (y : Space))) →
    OuterExactData J (ε ^ (N₂ + 1)) (2 * m + 3) d d₀ →
    ∃ (G₁ G₂ : List Letter → ℝ → C(X, Vec)) (V₁ V₂ : ℝ → C(X, Vec)),
      OuterExactSolution .transition ε α L 0 J Ω (outerExactTransitionHeight ε height) ref₁ a R₁ c₁
        (2 * (2 * m + 8 - 1)) G₁ V₁ ∧
      OuterExactSolution .outgoing ε α L 0 J Ω height ref₂ (ε ^ 2 * R₀) (3 / 2) c₂
        (2 * (m - 1)) G₂ V₂ ∧
      (∀ (θ : Angles) (y : UnitSphere),
        G₁ [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticPhysicalInitialArray .transition ε J Ω a potential velocity (θ, y)) ∧
      (∀ (θ : Angles) (y : UnitSphere),
        G₂ [] (ε ^ 2 * R₀) (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          outerExactRowMap ε (G₁ [] R₀ (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) +
            outerExactArray .outgoing ε J Ω height ref₁ ref₂ (ε ^ 2 * R₀) (θ, (y : Space))) ∧
      (∀ t ∈ Icc a R₁, ∀ v : List Letter, v.length ≤ m - 5 → ‖G₁ v t‖ ≤ ε ^ B₀) ∧
      (∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ v : List Letter, v.length ≤ m - 5 →
        ‖G₂ v t‖ ≤ ε ^ B₀) ∧
      OuterExactRegular a R₁ (2 * (2 * m + 8 - 1)) G₁ ∧
      OuterExactRegular (ε ^ 2 * R₀) (3 / 2) (2 * (m - 1)) G₂ := by
  obtain ⟨N₂, hout⟩ := eventually_exists_outerExactOutgoingSolution hm hC₂ hμ₂ hp B₀
  obtain ⟨N₁, htr⟩ := eventually_exists_outerExactTransitionSolution (m := 2 * m + 8) (by omega) hC₁
    hμ₁ M₁ R₁ hp (N₂ + 1 + B₀)
  obtain ⟨C, hC, hcross⟩ := exists_outerExactCauchyData_outgoing hnet (2 * m + 3)
  have hR₀' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 * R₀ < 3 / 2 := by
    have h : Tendsto (fun ε : ℝ ↦ ε ^ 2 * R₀) (𝓝 0) (𝓝 (0 ^ 2 * R₀)) :=
      ((continuous_pow 2).mul continuous_const).tendsto 0
    rw [zero_pow two_ne_zero, zero_mul] at h
    exact nhdsWithin_le_nhds (h.eventually (gt_mem_nhds (by norm_num)))
  refine ⟨N₁, N₂, ?_⟩
  filter_upwards [hout, htr, hR₀', tendsto_inv_nhdsGT_zero.eventually_ge_atTop C,
    nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ))] with ε ho ht hsmall hCε hε₁
  intro hε α L J Ω height ref₁ ref₂ potential velocity a c₁ c₂ lam tau w s₁ s₂ Ctr₁ Ctr₂ K₁ K₂ d d₀ hJ
    ha haR hc₁ hc₂ hlε hl₁ hτε hτ₁ hwε hw₁ hh hcmp₁ hcmp₂ hs₁ hs₂ hCtr₁ hCtr₂ hK₁ hKC₁ hK₂ hKC₂
    hreach₁ hreach₂ hdata hd hdd
  obtain ⟨G₁, V₁, hsol₁, htrace₁, hG₁, hreg₁⟩ := ht hε hJ ha (haR.trans_le hR) hc₁ hnet hcmp₁ hs₁ hCtr₁ hK₁
    hKC₁ hreach₁ hdata
  have hpow {i j : ℕ} (hij : i ≤ j) : ε ^ j ≤ ε ^ i := pow_le_pow_of_le_one hε.le hε₁.le hij
  have hdata₂ := hcross hε hε₁.le (by linarith only [hJ]) (by omega) (by omega) hsol₁
    ⟨haR.le, hR⟩ hh hcmp₁.reference_smooth hcmp₂.reference_smooth
    (fun v hv ↦ (hG₁ R₀ ⟨haR.le, hR⟩ v (by omega)).trans (hpow (by omega : N₂ + 1 ≤ N₂ + 1 + B₀)))
    hd hdd
  have hCN : C * ε ^ (N₂ + 1) ≤ ε ^ N₂ := by
    calc
      _ ≤ ε⁻¹ * ε ^ (N₂ + 1) := mul_le_mul_of_nonneg_right hCε (pow_nonneg hε.le _)
      _ = _ := by rw [pow_succ']; field_simp
  have hdata₃ : OuterExactCauchyData .outgoing ε J Ω (ε ^ 2 * R₀)
      (outerExactCrossPotential ε height ref₁ ref₂ (G₁ [] R₀))
      (outerExactCrossVelocity ε height ref₁ ref₂ (G₁ [] R₀)) (ε ^ N₂) (2 * m + 3) ρ := by
    refine ⟨hdata₂.differentiable, fun i ↦ ?_⟩
    obtain ⟨g, g₀, hg, hgd⟩ := hdata₂.words i
    exact ⟨g, g₀, hg, hgd.mono hCN⟩
  obtain ⟨G₂, V₂, hsol₂, htrace₂, hG₂, hreg₂⟩ := ho hε hR₀ hsmall hJ hc₂ hlε hl₁ hτε hτ₁ hwε hw₁ hnet hcmp₂
    hs₂ hCtr₂ hK₂ hKC₂ hreach₂ hdata₃
  refine ⟨G₁, G₂, V₁, V₂, hsol₁, hsol₂, htrace₁, fun θ y ↦ ?_, fun t ht' v hv ↦ ?_, hG₂, hreg₁,
    hreg₂⟩
  · rw [htrace₂ θ y]
    exact hsol₁.crossArray_eq hε.ne' (by linarith only [hJ] : (0 : ℝ) < J).ne' (by omega)
      ⟨haR.le, hR⟩ hh hcmp₁.reference_smooth hcmp₂.reference_smooth θ y
  · exact (hG₁ t ht' v (by omega)).trans (hpow (Nat.le_add_left _ _))

end NLW
