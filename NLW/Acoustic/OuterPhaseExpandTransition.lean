module

public import NLW.Acoustic.OuterPhaseExpandRegion
public import NLW.Acoustic.OuterPhaseExpandLayer
import NLW.Acoustic.OuterPhaseExpandRadial
import NLW.Radial.CutScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition region of the phase geometry

Theorem 2 (Section 6.4) in the transition, `|κ - 1| < ε^(1/8)`. The profile is the tapered inward
potential of a history, plus a layer potential `ε⁴ h`, plus an error. The layer enters through the
bounds of `h` and through its second derivative in the layer variable, which are hypotheses at the
point. In the paper twice this second derivative is `∂_ŝ R̂₀ + o(1)` with `∂_ŝ R̂₀ = R̂₀ / (Γ +
R̂₀)`, see (6.13).
-/

public section

noncomputable section

open Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

private theorem exists_pow_lt {q τ : ℝ} (hq : 0 < q) (hτ : 0 < τ) :
    ∃ δ > (0 : ℝ), ∀ e : ℝ, 0 < e → e < δ → e ^ q < τ := by
  have h₁ : ContinuousAt (fun e : ℝ ↦ e ^ q) 0 := (Real.continuous_rpow_const hq.le).continuousAt
  have h₂ : (fun e : ℝ ↦ e ^ q) 0 < τ := by
    beta_reduce
    rwa [Real.zero_rpow hq.ne']
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (nhdsWithin_le_nhds (h₁.eventually_lt continuousAt_const h₂))
  exact ⟨δ, hδ, fun e he he' ↦ h ⟨he, he'⟩⟩

/-- The radial coefficient near `κ = 1`, from the scaled one. -/
private theorem two_mul_le {g κ τ σ : ℝ} (hκ₀ : 0 < κ) (hκ : κ ≤ 1 + σ) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1 / 2)
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hg : 2 * κ ^ 2 * g + 1 ≤ τ) : 2 * g ≤ -1 + (τ + 2 * σ) := by
  have h₁ : (1 - 2 * σ) * κ ^ 2 ≤ 1 := by
    have h₂ : κ ^ 2 ≤ (1 + σ) ^ 2 := pow_le_pow_left₀ hκ₀.le hκ 2
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by linarith only [hσ₁] : 0 ≤ 1 - 2 * σ)
    have h₄ : 0 ≤ σ ^ 2 * (3 + 2 * σ) := by positivity
    linarith only [h₃, h₄]
  have h₂ : 2 * g ≤ -((1 - τ) * (1 - 2 * σ)) := by
    by_contra! hcon
    have h₃ := mul_lt_mul_of_pos_left hcon (pow_pos hκ₀ 2)
    have h₄ := mul_le_mul_of_nonneg_left h₁ (by linarith only [hτ₁] : 0 ≤ 1 - τ)
    linarith only [h₃, h₄, hg]
  have h₃ : 0 ≤ τ * σ := mul_nonneg hτ hσ
  linarith only [h₂, h₃]

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- **The transition region of Theorem 2.** Let `N ≥ 56033280`, `d ≥ 60`, `ℓ > 0`, let `A` bound the
layer function and `c₁ ≥ 1` the change of its other variables, and let `Γ₀ > 0` and `U ≥ 0`. For all
small `ε`, depending on the history and on these four numbers, the following holds for `|κ - 1| <
ε^(1/8)`, all angles and all points `n` of the sphere, for the sum `F` of the tapered inward
potential, of a layer potential `ε⁴ h` and of an error `E`. Hypotheses at the point: the first two
derivatives of `h` are at most `A`; the linear map `M` of the other variables satisfies `‖M (t, r,
J⁻¹ v)‖ ≤ c₁ ε⁻¹ (|t| + |r| + ‖v‖)`; and `E` has a description without waves with the error `η`. If
the second derivative `b` of `h` in the layer variable is at most one in absolute value and `η ≤ 1 /
(8 c Λ^(7/2))`, then `F` satisfies `OuterPhaseNear` with `c = 491520³`. If `n` lies in `𝒪`, `2 b ≤
u₀ / (Γ + u₀) + m / 16` with `Γ₀ ≤ Γ`, `0 ≤ u₀ ≤ U` and `m = Γ₀ / (Γ₀ + U)`, and `η ≤ m / 32`, then
`R_κ ≤ -Γ / (2 (Γ + U))`. -/
theorem exists_outerPhaseExpand_transition (hN' : 56033280 ≤ N) (hd : 60 ≤ d)
    (hℓ : 0 < seedTaperEll N Λ aStar) {A c₁ Γ₀ U : ℝ} (hA : 0 ≤ A) (hc₁ : 1 ≤ c₁) (hΓ₀ : 0 < Γ₀)
    (hU : 0 ≤ U) :
    ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ → ∀ (θ : Angles) (κ : ℝ) (n : UnitSphere), u.start < κ →
      κ < 1 + u.eps ^ (1 / 8 : ℝ) → ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : ℝ × W → ℝ)
        (M : Profile →L[ℝ] W) (b₀ : ℝ) (e : W) (E : Profile → ℝ) (η : ℝ)
        (w' : AngularIndex N → OuterPhaseWave),
        let z : ℝ × W := ((u.eps ^ 2)⁻¹ * κ + b₀, M (0, κ, (n : Space)) + e)
        let b := fderiv ℝ (fderiv ℝ h) z (1, 0) (1, 0)
        let F := fun q ↦ rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q +
          (outerPhaseExpandLayer u.eps h M b₀ e q + E q)
        OuterPhaseExpandTwo A h z →
        (∀ (t s : ℝ) (v : Space), ‖M (t, s, u.radius⁻¹ • v)‖ ≤ c₁ * u.eps⁻¹ * (|t| + |s| + ‖v‖)) →
        0 ≤ η → OuterPhaseLeading u.radius u.eps η 0 0 ∅ w' E κ n →
        (|b| ≤ 1 → η ≤ 1 / (8 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) →
          OuterPhaseNear (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N F κ n) ∧
        ∀ {Γ u₀ : ℝ}, n ∈ outerSlowCenters (H.packet u) → Γ₀ ≤ Γ → 0 ≤ u₀ → u₀ ≤ U →
          2 * b ≤ u₀ / (Γ + u₀) + Γ₀ / (Γ₀ + U) / 16 → η ≤ Γ₀ / (Γ₀ + U) / 32 →
            fderiv ℝ (phaseGraphRadial F) (0, κ, (n : Space)) (0, 1, 0) ≤ -(1 / 2 * (Γ / (Γ + U))) := by
  have hc := one_le_outerPhaseExpandConst
  set c := outerPhaseExpandConst with hcdef
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have h16 : (16 : ℝ) ≤ c := by
    change (16 : ℝ) ≤ 491520 ^ 3
    norm_num
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast (by norm_num : 1 ≤ 4).trans hΛ
  have hΛpos : (0 : ℝ) < Λ := zero_lt_one.trans_le hΛR
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛpos _
  set m := Γ₀ / (Γ₀ + U) with hm
  have hm₀ : 0 < m := by positivity
  have hm₁ : m ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hU)
  set T := 1 / (16 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT
  have hT₀ : 0 < T := by positivity
  obtain ⟨δ₁, hδ₁, hlead⟩ := H.exists_tapered_leading hN' hℓ (by positivity : 0 < m / 32)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_pow_lt (by norm_num : (0 : ℝ) < 1 / 8)
    (lt_min (by positivity : (0 : ℝ) < 1 / (10 * (Λ : ℝ) ^ 2)) (by positivity : 0 < m / 32))
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_pow_lt (by norm_num : (0 : ℝ) < 1 / 4)
    (lt_min hT₀ (by positivity : 0 < m / 64))
  have hB : 0 < 6 * A * c₁ ^ 2 + 1 := by positivity
  refine ⟨min δ₁ (min δ₂ (min δ₃ (min T (m / 64) / (6 * A * c₁ ^ 2 + 1)))), by positivity,
    fun u hu θ κ n hκ hκ' W _ _ h M b₀ e E η w' ↦ ?_⟩
  intro z b F hh hM hη hE
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hu₁ := hu.trans_le (min_le_left _ _)
  have hu' := hu.trans_le (min_le_right _ _)
  have hu₂ := hu'.trans_le (min_le_left _ _)
  have hu'' := hu'.trans_le (min_le_right _ _)
  have hu₃ := hu''.trans_le (min_le_left _ _)
  have hu₄ := hu''.trans_le (min_le_right _ _)
  have hσ := h₂ u.eps he hu₂
  set σ := u.eps ^ (1 / 8 : ℝ) with hσdef
  have hσ₀ : 0 ≤ σ := Real.rpow_nonneg he.le _
  have hσ₁ : σ < 1 / (10 * (Λ : ℝ) ^ 2) := hσ.trans_le (min_le_left _ _)
  have hσ₂ : σ < m / 32 := hσ.trans_le (min_le_right _ _)
  have hκ₁ : 1 - σ < κ := hκ
  have hκ₀ : 0 < κ := by linarith only [hκ₁, hσ₂, hm₁]
  have hpow := h₃ u.eps he hu₃
  have hpow₀ : 0 ≤ u.eps ^ (1 / 4 : ℝ) := Real.rpow_nonneg he.le _
  have hlayer : 6 * A * c₁ ^ 2 * u.eps < min T (m / 64) := by
    have h₄ := (lt_div_iff₀ hB).mp hu₄
    linarith only [h₄, he]
  have hK : 1 ≤ radialCut u.eps := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he₁ (by norm_num)
  have hκ₂ : κ ≤ 2 := by linarith only [hκ', hσ₂, hm₁]
  obtain ⟨s, w, g₁, g₂, hG, hg₁, hg₂, hw⟩ := hlead u hu₁ θ κ hκ (by linarith only [hκ₂, hK]) n
  have hQ := outerPhaseLeading_layer (b := b₀) (e := e) w' (H.packet u).radius_ge_one he he₁ hc₁ hh hM
  have hsum := hG.add (hQ.add hE)
  rw [add_zero, add_zero, add_zero] at hsum
  have hη' : 0 ≤ u.eps ^ (1 / 4 : ℝ) + (6 * A * c₁ ^ 2 * u.eps + η) :=
    add_nonneg hpow₀ (add_nonneg (by positivity) hη)
  refine ⟨fun hb hη₁ ↦ ?_, fun {Γ u₀} hn hΓ hu₀ hu₀' hb hη₁ ↦ ?_⟩
  · have h8 : m / 32 ≤ 1 / 8 := by linarith only [hm₁]
    obtain ⟨b₁, b₂, b₃⟩ := outerPhaseExpand_radial_near ⟨(H.start_mem u).1.trans hκ.le, hκ₂⟩
      (hg₁.trans h8) (hg₂.trans h8)
    refine ⟨s, w, g₁, _, _, hsum, (hw 1 zero_le_one (H.outerPhaseExpandSeen_one u n
      (by linarith only [hκ₁, hσ₁]))).outerPhaseExpand_mono le_outerPhaseExpandConst hΛpos hNpos
        zero_le_one, (one_div_le_one_div_of_le (by norm_num)
        ((by norm_num : (8 : ℝ) ≤ 16).trans h16)).trans b₁, b₂.trans ((by norm_num : (8 : ℝ) ≤ 16).trans h16),
          ?_, hη', ?_⟩
    · exact (abs_add_le _ _).trans ((add_le_add b₃ hb).trans ((by norm_num : (8 : ℝ) + 1 ≤ 16).trans h16))
    · have h₄ : T + (T + 1 / (8 * c * (Λ : ℝ) ^ (7 / 2 : ℝ))) ≤ 1 / (2 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
        have h₅ : T + (T + 1 / (8 * c * (Λ : ℝ) ^ (7 / 2 : ℝ))) = 1 / (4 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
          rw [hT]
          field_simp
          norm_num
        rw [h₅]
        gcongr
        norm_num
      refine le_trans ?_ h₄
      have h₅ := hpow.le.trans (min_le_left _ _)
      have h₆ := hlayer.le.trans (min_le_left _ _)
      linarith only [h₅, h₆, hη₁]
  · have hΓpos : 0 < Γ := hΓ₀.trans_le hΓ
    have hσΛ : σ ≤ 4 / (5 * (Λ : ℝ)) := by
      refine hσ₁.le.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h₄ : (Λ : ℝ) ≤ (Λ : ℝ) ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_left hΛpos.le hΛR
      linarith only [h₄, hΛpos]
    have hseen := H.outerPhaseExpandSeen_zero hd u hn (κ := κ) (by linarith only [hκ₁, hσΛ])
      (by linarith only [hκ', hσΛ])
    have h₄ := two_mul_le hκ₀ hκ'.le hσ₀ (by linarith only [hσ₂, hm₁]) (by positivity : 0 ≤ m / 32)
      (by linarith only [hm₁]) (abs_le.mp hg₂).2
    have hmΓ : m ≤ Γ / (Γ + U) := by
      rw [hm, div_le_div_iff₀ (by positivity) (by positivity)]
      have h₅ := mul_le_mul_of_nonneg_right hΓ hU
      linarith only [h₅]
    have h₅ := hpow.le.trans (min_le_right _ _)
    have h₆ := hlayer.le.trans (min_le_right _ _)
    refine hsum.sign_transition (η₀ := m / 32 + 2 * σ + m / 16) ((hw 0 le_rfl hseen).outerPhaseExpand_mono
      le_outerPhaseExpandConst hΛpos hNpos le_rfl) hc₀.le hΛR hNpos le_rfl
      hη' hΓpos hu₀ hu₀' (by linarith only [h₄, hb]) ?_
    rw [mul_zero, mul_zero, add_zero]
    linarith only [hσ₂, h₅, h₆, hη₁, hmΓ, hm₀]

end SeedTaperHistory

end NLW
