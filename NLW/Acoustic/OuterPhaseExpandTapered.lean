module

public import NLW.Acoustic.OuterPhaseExpandFastPart
public import NLW.Acoustic.OuterPhaseMain
import NLW.Acoustic.OuterPhaseExpandRadial
import NLW.Radial.CutScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading description of the tapered inward potential

Section 3.4, (3.31), (3.28), (3.30), Section 3.2, (3.10) and the proof of Theorem 2 (Section 6.4).
For `1 - ε^(1/8) < κ ≤ 2 K` the tapered inward potential of a history has the description
`OuterPhaseLeading` by its radial background and by the incident waves. All errors are at most
`ε^(1/4)` for small `ε`, where the smallness depends on the history.
-/

public section

noncomputable section

open Filter Set Metric
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The waves which are seen at the point `(κ, n)`: in every chart `k` whose ball of radius `4 D / J`
contains `n`, the waves with nonzero amplitude at the foot of the characteristic have the factor
`exp (-bᵢ (κ - 1)) ≤ 2 δ`. -/
@[expose] def OuterPhaseExpandSeen (u : H.Index) (κ δ : ℝ) (n : UnitSphere) : Prop :=
  ∀ k, dist (n : Space) ((H.packet u).centers k : Space) ≤ 4 * u.packetScale / u.radius →
    ∀ i : AngularIndex N, outerPhaseExpandAmplitude N Λ ((H.packet u).envelope k) i κ
      (frameProjection ((H.packet u).centers k) (u.radius • (n : Space))) ≠ 0 →
        Real.exp (-angularDamping N Λ i * (κ - 1)) ≤ 2 * δ

/-- The description before the choice of a small `ε`: the error is a constant of the history times
`ε^(1/2)`, and the radial part is that of the radial potential. -/
theorem exists_tapered_leading_const (hN' : 56033280 ≤ N) : ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) (θ : Angles)
    (κ : ℝ), u.start < κ → ContDiffAt ℝ 2 (H.radialPotential u) κ → ∀ n : UnitSphere,
      ∃ (s : Finset (AngularIndex N)) (w : AngularIndex N → OuterPhaseWave),
        OuterPhaseLeading u.radius u.eps (C * u.eps ^ (1 / 2 : ℝ)) (deriv (H.radialPotential u) κ)
          (deriv (deriv (H.radialPotential u)) κ) s w
            (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u)) κ n ∧
        ∀ δ ≥ (0 : ℝ), H.OuterPhaseExpandSeen u κ δ n → OuterPhaseWaveSize (655360 ^ 2) Λ N δ s w := by
  have hN₁ : 1 ≤ N := hN
  have hΛ₁ : 1 ≤ Λ := (by norm_num : 1 ≤ 4).trans hΛ
  obtain ⟨b, hb, hspace⟩ := exists_outerPhaseExpandCut_two
  obtain ⟨B, -, hB⟩ := H.envelope_bound
  obtain ⟨K₁, hK₁, htwo⟩ := exists_outerPhaseExpandPacket_two N Λ hN₁ hΛ B (zero_le_one.trans hb)
  obtain ⟨C₁, hC₁, hslow⟩ := H.exists_outerPhaseExpandSlowPart_leading (ι := AngularIndex N)
  obtain ⟨C₂, hC₂, hfast⟩ := H.exists_outerPhaseExpandFastPart_leading (ι := AngularIndex N)
  let K₂ := max K₁ (9 * (Λ : ℝ) ^ 2)
  have hK₂ : 0 ≤ K₂ := hK₁.trans (le_max_left _ _)
  let A : ℝ := (Finset.univ : Finset (AngularIndex N)).card * (4 * (K₂ + K₂ ^ 2))
  have hA : 0 ≤ A := by positivity
  refine ⟨A + (C₁ + C₂), by positivity, fun u θ κ hκ hg n ↦ ?_⟩
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hJ : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have hpow : 0 ≤ u.eps ^ (1 / 2 : ℝ) := Real.rpow_nonneg he.le _
  have hhalf : u.eps ≤ u.eps ^ (1 / 2 : ℝ) := by
    calc u.eps = u.eps ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hK : 1 ≤ radialCut u.eps := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he₁ (by norm_num)
  have ha : 0 ≤ u.start := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (H.start_mem u).1
  by_cases hk : ∃ k, dist (n : Space) ((H.packet u).centers k : Space) ≤ 4 * u.packetScale / u.radius
  · obtain ⟨k, hk⟩ := hk
    have hT (i : AngularIndex N) (Y : Space) (z : ℝ) := htwo ((H.packet u).envelope k) u.start
      (radialCut u.eps) (H.outerPhaseExpandCut u k) ((H.packet u).centers k)
        ((H.packet u).envelope_smooth k) ((H.packet u).envelope_range k) (hB u k) ha (H.quarter u k) hK
          (fun Y ↦ ⟨(hspace N Λ hN hΛ aStar d r H u k Y).1.trans hb,
            (hspace N Λ hN hΛ aStar d r H u k Y).2⟩) i κ hκ.le Y z
    let w₀ : AngularIndex N → OuterPhaseWave := fun _ ↦ ⟨0, 0, 0, 0, 0⟩
    have hrem : OuterPhaseLeading u.radius u.eps (C₁ * u.eps ^ (1 / 2 : ℝ) + C₂ * u.eps ^ (1 / 2 : ℝ))
        0 0 ∅ w₀ (fun q ↦ H.outerPhaseExpandSlowPart u q + H.outerPhaseExpandFastPart u k θ q) κ n := by
      have h₁ := (hslow u κ hκ n w₀).add (hfast u κ hκ n k θ w₀)
      rwa [add_zero] at h₁
    refine ⟨Finset.univ, _, ((outerPhaseLeading_of_expansion (K := K₂) hJ he he₁ hK₂ hg
      (fun i _ ↦ outerPhaseTermBound_of_two hJ (hT i _ _) fun t s v ↦
        abs_outerPhaseExpandLinear_scaled_le hN₁ hΛ₁ he.ne' (zero_lt_one.trans_le hJ).ne' t s v)
      hrem
      (H.tapered_slice_eventuallyEq hN' u θ hκ k hk))).mono he.le ?_, fun δ hδ hseen ↦ ?_⟩
    · have h₁ : A * u.eps ≤ A * u.eps ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hhalf hA
      have h₂ : ((Finset.univ : Finset (AngularIndex N)).card : ℝ) *
          (4 * u.eps * (K₂ + K₂ ^ 2)) = A * u.eps := by
        simp only [A]
        ring
      rw [h₂]
      linarith only [h₁]
    · exact outerPhaseExpandPacket_waveSize hN₁ hΛ₁ ((H.packet u).envelope_range k) (H.quarter u k)
        hκ.le (zero_lt_one.trans_le hJ).ne' he.ne' (hspace N Λ hN hΛ aStar d r H u k _).1
          (outerPhaseExpandConstant N Λ u.eps θ) (fun i ↦ (hT i _ _).regular) hδ (hseen k hk)
  · refine ⟨∅, fun _ ↦ ⟨0, 0, 0, 0, 0⟩, ?_, fun δ _ _ ↦ ?_⟩
    · have h₁ := ((outerPhaseLeading_radial u.radius u.eps
        (fun _ : AngularIndex N ↦ (⟨0, 0, 0, 0, 0⟩ : OuterPhaseWave)) n hg).add
          (hslow u κ hκ n fun _ ↦ ⟨0, 0, 0, 0, 0⟩)).congr
            (H.tapered_slice_eventuallyEq_slow u θ fun k ↦ not_le.mp fun h ↦ hk ⟨k, h⟩)
      rw [add_zero, add_zero, zero_add] at h₁
      refine h₁.mono he.le (mul_le_mul_of_nonneg_right ?_ hpow)
      linarith only [hA, hC₂]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_empty, Nat.cast_zero]
        positivity
      all_goals exact fun i hi ↦ absurd hi (Finset.notMem_empty i)

/-- For small `ε`, `1 - ε^(1/8) < κ ≤ 2 K` and all angles and points of the sphere: the tapered inward
potential has the description by a radial part `g₁`, `g₂` within `τ > 0` of `(log κ) / 2` in the scaled first
two derivatives and by waves with the numerical constant `655360²`, with an error `ε^(1/4)`. -/
theorem exists_tapered_leading (hN' : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar) {τ : ℝ}
    (hτ : 0 < τ) : ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ → ∀ (θ : Angles) (κ : ℝ), u.start < κ →
      κ ≤ 2 * radialCut u.eps → ∀ n : UnitSphere,
        ∃ (s : Finset (AngularIndex N)) (w : AngularIndex N → OuterPhaseWave) (g₁ g₂ : ℝ),
          OuterPhaseLeading u.radius u.eps (u.eps ^ (1 / 4 : ℝ)) g₁ g₂ s w
            (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u)) κ n ∧
          |2 * κ * g₁ - 1| ≤ τ ∧ |2 * κ ^ 2 * g₂ + 1| ≤ τ ∧
          ∀ δ ≥ (0 : ℝ), H.OuterPhaseExpandSeen u κ δ n → OuterPhaseWaveSize (655360 ^ 2) Λ N δ s w := by
  obtain ⟨C, hC, h⟩ := H.exists_tapered_leading_const hN'
  obtain ⟨δ₁, hδ₁, hrad⟩ := H.exists_outerPhaseExpand_radial hℓ hτ
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, C * e ^ (1 / 4 : ℝ) < 1 := by
    have h₁ : ContinuousAt (fun e : ℝ ↦ C * e ^ (1 / 4 : ℝ)) 0 :=
      (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).continuousAt
    have h₂ : (fun e : ℝ ↦ C * e ^ (1 / 4 : ℝ)) 0 < 1 := by
      beta_reduce
      rw [Real.zero_rpow (by norm_num), mul_zero]
      exact zero_lt_one
    exact nhdsWithin_le_nhds (h₁.eventually_lt continuousAt_const h₂)
  obtain ⟨δ₂, hδ₂, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu θ κ hκ hκ' n ↦ ?_⟩
  have he := u.eps_pos
  obtain ⟨hg, h₁, h₂⟩ := hrad u (hu.trans_le (min_le_left _ _)) κ
    ⟨(H.start_mem u).1.trans hκ.le, hκ'⟩
  obtain ⟨s, w, hlead, hw⟩ := h u θ κ hκ (hg.of_le (by simp)) n
  refine ⟨s, w, _, _, hlead.mono he.le ?_, h₁, h₂, hw⟩
  have h₃ : C * u.eps ^ (1 / 4 : ℝ) < 1 := hs ⟨he, hu.trans_le (min_le_right _ _)⟩
  have h₄ : u.eps ^ (1 / 2 : ℝ) = u.eps ^ (1 / 4 : ℝ) * u.eps ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add he]
    norm_num
  rw [h₄, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg he.le _) h₃.le

end SeedTaperHistory

end NLW
