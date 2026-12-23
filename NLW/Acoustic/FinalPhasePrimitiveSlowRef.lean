module

public import NLW.Acoustic.FinalPhasePrimitiveSlow
public import NLW.Acoustic.OuterFinalRefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow reference of the final composition as a slow reference of the phase

Section 6.4 (proof of Theorem 2) and Lemma 4.7. The slow reference `Gs` with `OuterFinalSlow`
satisfies `FinalPhaseSlowAt` over the directions far from the packets, at the heights of the graphs
with a parameter larger than `ε² R₀`, since the graphs are simple there.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

/-- A slow reference with `OuterFinalSlow` over the set `K` satisfies `FinalPhaseSlowAt` at the directions
of `K` and at the heights `κ ≥ -1/4` with a slow time larger than `ε² Rs`. It is assumed that `ε > 0`,
`ε² |c₀| ≤ 1/4`, `Γ₀ ≤ Γ` and `9 Γ ≤ 8 ρ Rs`. -/
theorem OuterFinalSlow.finalPhaseSlowAt {ε c₀ ℓ Q Rs C₀ Γ Γ₀ ρ : ℝ} {M : ℕ} {K : Set UnitSphere} {Gs : Phys → ℝ}
    (h : OuterFinalSlow ε c₀ ℓ Q Rs C₀ Γ M K Gs) (hε : 0 < ε) (hc : ε ^ 2 * |c₀| ≤ 1 / 4) (hΓ : Γ₀ ≤ Γ)
    (hΓR : 9 * Γ ≤ 8 * ρ * Rs) (θ : Angles) {κ : ℝ} (hκ : -(1 / 4 : ℝ) ≤ κ) {n : UnitSphere} (hn : n ∈ K)
    (ht : ε ^ 2 * Rs < roundSlowPacketTime ε c₀ κ) : FinalPhaseSlowAt ε Q C₀ Rs Γ₀ ρ Gs θ κ n := by
  obtain ⟨k, D, Ri, Gi, V, P, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := h.solution
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have ht₂ : roundSlowPacketTime ε c₀ κ ≤ 3 / 2 := by
    change 1 + ε ^ 2 * c₀ - κ ≤ 3 / 2
    have := mul_le_mul_of_nonneg_left (le_abs_self c₀) hε₂.le
    linarith only [this, hc, hκ]
  have hI : roundSlowPacketTime ε c₀ κ ∈ Ioo (ε ^ 2 * Rs) (3 / 2 + ε ^ 2) := ⟨ht, by linarith only [ht₂, hε₂]⟩
  refine ⟨c₀, ℓ, 3 / 2 + ε ^ 2, Γ, k, M + 2, D, Ri, Gi, V, P, h₁, h₂, by omega, by omega, h₄, h₅ hn, hΓ, hΓR, hI,
    ht₂, ?_⟩
  have hc' : ContinuousAt (fun z : Phys ↦ (z.1, z.2.2)) (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) := by fun_prop
  filter_upwards [hc'.eventually (h₆ κ hI n hn)] with z hz _
  exact (h.angles z.1 z.2.1 0 z.2.2).trans hz

namespace SeedTaperHistory

/-- **The slow reference of the final composition.** Let `Rs < R₀` and `c₀ + 2 ≤ R₀`, with `R₀ = n + 2`. For
all small `ε`, depending on these numbers only, for every history with `d ≥ 85`, traces with the shift `c₀`,
a layer, and references with `OuterFinalRefs`, for `Γ₀ ≤ Γ` and `9 Γ ≤ 8 ρ Rs`: at every direction of `𝒪`
and every height `κ ≥ -1/4` of a graph with a parameter in `(ε² R₀, 3/2)`, over any angles, one has
`κ < 1 - ε²`, and the slow reference `Gs` satisfies `FinalPhaseSlowAt` with the start `ε² Rs`. -/
theorem exists_finalPhaseSlowAt_of_refs {c₀ Rs : ℝ} {n : ℕ} (hR : Rs < outerChartStart n)
    (hshift : c₀ + 2 ≤ outerChartStart n) : ∃ ε₁ > (0 : ℝ),
    ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 85 ≤ d →
      ∀ {T : SeedTaperTraces H.family.atlas} {J₀ : ℕ} (D : OuterChartLayer T J₀ n), T.shift = c₀ →
      ∀ {I : H.OuterChartPackets → OuterChartInput} {ℓ K C₁ C₀ Γ J : ℝ} {m M q : ℕ} {u : H.Index} {height Gs : Phys → ℝ}
        {Gl : Fin (H.packet u).count → Phys → ℝ}, u.eps ≤ ε₁ →
        H.OuterFinalRefs D I ℓ K C₁ Rs C₀ Γ m M q u J height Gs Gl → ∀ {Γ₀ ρ : ℝ}, Γ₀ ≤ Γ → 9 * Γ ≤ 8 * ρ * Rs →
        ∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ θ' : Angles), ∀ y ∈ outerSlowCenters (H.packet u),
          let κ := height (t, (θ', (y : Space)))
          (-(1 / 4) : ℝ) ≤ κ → κ < 1 - u.eps ^ 2 ∧ FinalPhaseSlowAt u.eps u.radius C₀ Rs Γ₀ ρ Gs θ κ y := by
  refine ⟨min (1 / 2) (min ((outerChartStart n - Rs) / 2) (1 / (4 * (|c₀| + 1)))), ?_, ?_⟩
  · have := sub_pos.mpr hR
    positivity
  intro N Λ hN hΛ aStar d r H hd T J₀ D hc₀ I ℓ K C₁ C₀ Γ J m M q u height Gs Gl hu hrefs Γ₀ ρ hΓ hΓR t ht θ θ' y hy κ hκ
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hε₂ : u.eps ≤ 1 / 2 := hu.trans (min_le_left _ _)
  have hε₃ : u.eps ≤ (outerChartStart n - Rs) / 2 := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₄ : u.eps ≤ 1 / (4 * (|c₀| + 1)) := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsq : 0 < u.eps ^ 2 := pow_pos hε 2
  have hcube (x : ℝ) (hx : u.eps ≤ x) : u.eps ^ 7 ≤ u.eps ^ 2 * x := by
    calc u.eps ^ 7 = u.eps ^ 2 * (u.eps ^ 4 * u.eps) := by ring
      _ ≤ u.eps ^ 2 * (1 * u.eps) := by
        gcongr
        exact pow_le_one₀ hε.le hε₁
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hx hsq.le
  have hc : u.eps ^ 2 * |c₀| ≤ 1 / 4 := by
    have h₁ : u.eps * (4 * (|c₀| + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε₄
    have h₂ : u.eps ^ 2 ≤ u.eps := pow_le_of_le_one hε.le hε₁ two_ne_zero
    have h₃ := mul_le_mul_of_nonneg_right h₂ (abs_nonneg c₀)
    linarith only [h₁, h₃, hε]
  have hd₀ : 0 < d := by linarith only [hd]
  have hdJ : 2 * d ≤ u.radius := by
    linarith only [(H.packet u).chart_inside, (H.scales u).d_le, hd₀]
  have hwide : y ∈ (H.packet u).outerFinalWide := (H.packet u).outerFinal_far_subset_wide
    ((H.packet u).outerFinal_slowSet_subset hd ((H.packet u).outerFinal_centers_subset hd hdJ hy))
  have ht₀ : 0 < t :=
    (mul_nonneg hsq.le (zero_le_two.trans (two_le_outerChartStart n))).trans_lt ht.1
  obtain ⟨h₁, h₂⟩ := abs_le.mp (hrefs.height_simple t ht₀ ht.2.le θ' y hwide)
  have h₃ := mul_le_mul_of_nonneg_left hshift hsq.le
  have hslow := hrefs.slow
  rw [hc₀] at h₁ h₂ hslow
  refine ⟨?_, hslow.finalPhaseSlowAt hε hc hΓ hΓR θ hκ hwide ?_⟩
  · have h₄ := hcube (1 / 2) hε₂
    linarith only [h₂, h₃, h₄, ht.1, hsq]
  · change _ < 1 + u.eps ^ 2 * c₀ - κ
    have h₄ := hcube _ hε₃
    have h₅ : 0 < u.eps ^ 2 * (outerChartStart n - Rs) := mul_pos hsq (sub_pos.mpr hR)
    linarith only [h₂, h₄, h₅, ht.1]

end SeedTaperHistory

end NLW
