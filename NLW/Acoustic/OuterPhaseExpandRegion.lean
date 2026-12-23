module

public import NLW.Acoustic.OuterPhaseBounds
public import NLW.Acoustic.OuterPhaseExpandConst
public import NLW.Acoustic.OuterPhaseExpandSign
import NLW.Acoustic.OuterPhaseExpandRadial
import NLW.Radial.CutScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward region of the phase geometry

Theorem 2 (Section 6.4) on the inward side. The profile is the tapered inward potential of a history
plus an error, which is any profile with small first two derivatives in the sense of
`OuterPhaseLeading` without waves. The descriptions `OuterPhaseNear` for `1 - ε^(1/8) < κ ≤ 2` and
`OuterPhaseFar` for `2 ≤ κ ≤ K` hold with the numerical constant `491520³` and `M = N`, and `R_κ ≤
-1/16` on `𝒪` for `1 ≤ κ ≤ 2`.
-/

public section

noncomputable section

open Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- A power of `ε` is eventually below any positive number. -/
private theorem exists_rpow_lt {q τ : ℝ} (hq : 0 < q) (hτ : 0 < τ) :
    ∃ δ > (0 : ℝ), ∀ e : ℝ, 0 < e → e < δ → e ^ q < τ := by
  have h₁ : ContinuousAt (fun e : ℝ ↦ e ^ q) 0 := (Real.continuous_rpow_const hq.le).continuousAt
  have h₂ : (fun e : ℝ ↦ e ^ q) 0 < τ := by
    beta_reduce
    rwa [Real.zero_rpow hq.ne']
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (nhdsWithin_le_nhds (h₁.eventually_lt continuousAt_const h₂))
  exact ⟨δ, hδ, fun e he he' ↦ h ⟨he, he'⟩⟩

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- Before the crossing and up to `κ = 2` all waves have a factor at most two, if
`κ ≥ 1 - 1 / (10 Λ²)`. -/
theorem outerPhaseExpandSeen_one (u : H.Index) (n : UnitSphere) {κ : ℝ}
    (hκ : 1 - 1 / (10 * (Λ : ℝ) ^ 2) ≤ κ) : H.OuterPhaseExpandSeen u κ 1 n := by
  intro k _ i _
  have hN₁ : 1 ≤ N := hN
  have hΛ₀ : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by norm_num : 0 < 4).trans_le hΛ)
  obtain ⟨hb₁, hb₂⟩ := angular_damping_bounds hN₁ (Λ : ℝ) i
  have hb : 0 ≤ angularDamping N Λ i := (by positivity : (0 : ℝ) ≤ (Λ : ℝ) ^ 2 / 256).trans hb₁
  have h₁ : -angularDamping N Λ i * (κ - 1) ≤ 1 / 2 := by
    calc _ = angularDamping N Λ i * (1 - κ) := by ring
      _ ≤ angularDamping N Λ i * (1 / (10 * (Λ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hκ]) hb
      _ ≤ 5 * (Λ : ℝ) ^ 2 * (1 / (10 * (Λ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hb₂ (by positivity)
      _ = _ := by
        field_simp
        norm_num
  have h₂ : Real.exp (1 / 2) ≤ 2 := by
    have h₃ := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h₃
    have h₄ : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by linarith only [h₃]
    have h₅ := inv_anti₀ (by norm_num) h₄
    rw [inv_inv] at h₅
    exact h₅.trans_eq (by norm_num)
  exact ((Real.exp_le_exp.mpr h₁).trans h₂).trans_eq (mul_one 2).symm

/-- For `κ ≥ 1` the waves have the factor `exp (-Λ² (κ - 1) / 256)` of (3.28). -/
theorem outerPhaseExpandSeen_damping (u : H.Index) (n : UnitSphere) {κ : ℝ} (hκ : 1 ≤ κ) :
    H.OuterPhaseExpandSeen u κ (Real.exp (-(1 / 256 * (Λ : ℝ) ^ 2 * (κ - 1)))) n := by
  intro k _ i _
  have hb := (angular_damping_bounds (hN : 1 ≤ N) (Λ : ℝ) i).1
  have h₁ := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hκ)
  have h₂ : Real.exp (-angularDamping N Λ i * (κ - 1)) ≤
      Real.exp (-(1 / 256 * (Λ : ℝ) ^ 2 * (κ - 1))) := Real.exp_le_exp.mpr (by linarith only [h₁])
  linarith only [h₂, Real.exp_pos (-(1 / 256 * (Λ : ℝ) ^ 2 * (κ - 1)))]

/-- **The inward region of Theorem 2.** There is a numerical `Λ₀` such that for every history with
`N ≥ 56033280`, `Λ ≥ Λ₀`, `ℓ > 0` and `d ≥ 60` and for all small `ε`, depending on the history, the
following holds for all angles `θ`, all points `n` of the sphere and all errors `E`. With the
numerical constant `c = 491520³`: the profile, on the orbit of the clock through `θ`, satisfies
`OuterPhaseNear` for `1 - ε^(1/8) < κ ≤ 2` if the error of `E` is at most `1 / (4 c Λ^(7/2))`; it
satisfies `OuterPhaseFar` for `2 ≤ κ ≤ K` if the error of `E` is at most `1 / (64 Λ^(7/2) κ²)`; and
`R_κ ≤ -1/16` for `1 ≤ κ ≤ 2` at the points of `𝒪` if the error of `E` is at most `1 / 128`. The
bounds of `E` are hypotheses. -/
theorem exists_outerPhaseExpand_inward : ∃ Λ₀ ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
    {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 56033280 ≤ N → Λ₀ ≤ Λ → 60 ≤ d →
      0 < seedTaperEll N Λ aStar → ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ →
        ∀ (θ : Angles) (κ : ℝ) (n : UnitSphere) (E : Profile → ℝ) (η : ℝ)
          (w' : AngularIndex N → OuterPhaseWave), 0 ≤ η →
          OuterPhaseLeading u.radius u.eps η 0 0 ∅ w' E κ n →
          let F := fun q ↦ rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q + E q
          (u.start < κ → κ ≤ 2 → η ≤ 1 / (4 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) →
            OuterPhaseNear (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N F κ n) ∧
          (2 ≤ κ → κ ≤ radialCut u.eps → η ≤ 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ) * κ ^ 2) →
            OuterPhaseFar (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N F κ n) ∧
          (1 ≤ κ → κ ≤ 2 → n ∈ outerSlowCenters (H.packet u) → η ≤ 1 / 128 →
            fderiv ℝ (phaseGraphRadial F) (0, κ, (n : Space)) (0, 1, 0) ≤ -(1 / 16)) := by
  have hc := one_le_outerPhaseExpandConst
  have hc₀ : 0 < outerPhaseExpandConst := zero_lt_one.trans_le hc
  obtain ⟨Λ₁, hΛ₁, hdamp⟩ := exists_outerPhase_damping_small hc (by norm_num : (0 : ℝ) < 1 / 256)
  let c := outerPhaseExpandConst
  refine ⟨max Λ₁ (320 * (128 * c ^ 2)), hΛ₁.trans (le_max_left _ _), ?_⟩
  intro N Λ hN hΛ aStar d r H hN' hΛ₀ hd hℓ
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast (by norm_num : 1 ≤ 4).trans hΛ
  have hΛpos : (0 : ℝ) < Λ := zero_lt_one.trans_le hΛR
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛpos _
  have hp₁ : 1 ≤ (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.one_le_rpow hΛR (by norm_num)
  obtain ⟨δ₁, hδ₁, hlead⟩ := H.exists_tapered_leading hN' hℓ (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_rpow_lt (by norm_num : (0 : ℝ) < 1 / 8)
    (by positivity : (0 : ℝ) < 1 / (10 * (Λ : ℝ) ^ 2))
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_rpow_lt (by norm_num : (0 : ℝ) < 3 / 16)
    (by positivity : (0 : ℝ) < 1 / (64 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun u hu θ κ n E η w' hη hE ↦ ?_⟩
  intro F
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hu₁ := hu.trans_le (min_le_left _ _)
  have hu₂ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu₃ := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hstart : 1 - 1 / (10 * (Λ : ℝ) ^ 2) ≤ u.start := by
    have h₄ := h₂ u.eps he hu₂
    change _ ≤ 1 - u.eps ^ (1 / 8 : ℝ)
    linarith only [h₄]
  have hK : 1 ≤ radialCut u.eps := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he₁ (by norm_num)
  have hstart₁ : u.start < 1 := (H.start_mem u).2
  have hpow₀ : 0 ≤ u.eps ^ (1 / 4 : ℝ) := Real.rpow_nonneg he.le _
  -- The error of the potential, with the square of the height up to `K`.
  have hsmall {κ : ℝ} (h0 : 0 ≤ κ) (hκ : κ ≤ radialCut u.eps) :
      u.eps ^ (1 / 4 : ℝ) * κ ^ 2 ≤ 1 / (64 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
    have h₄ : radialCut u.eps ^ 2 = u.eps ^ (-(1 / 16) : ℝ) := by
      rw [radialCut, ← Real.rpow_natCast, ← Real.rpow_mul he.le]
      norm_num
    calc _ ≤ u.eps ^ (1 / 4 : ℝ) * radialCut u.eps ^ 2 := by gcongr
      _ = u.eps ^ (3 / 16 : ℝ) := by
        rw [h₄, ← Real.rpow_add he]
        norm_num
      _ ≤ _ := (h₃ u.eps he hu₃).le
  have hsmall₁ : u.eps ^ (1 / 4 : ℝ) ≤ 1 / (64 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
    have h₄ := hsmall zero_le_one hK
    rwa [one_pow, mul_one] at h₄
  refine ⟨fun hκ hκ₂ hη₁ ↦ ?_, fun hκ hκ₂ hη₁ ↦ ?_, fun hκ hκ₂ hn hη₁ ↦ ?_⟩
  · obtain ⟨s, w, g₁, g₂, hG, hg₁, hg₂, hw⟩ := hlead u hu₁ θ κ hκ (by linarith only [hκ₂, hK]) n
    obtain ⟨b₁, b₂, b₃⟩ := outerPhaseExpand_radial_near ⟨(H.start_mem u).1.trans hκ.le, hκ₂⟩ hg₁ hg₂
    have h8 : (8 : ℝ) ≤ c := by
      change (8 : ℝ) ≤ 491520 ^ 3
      norm_num
    have hlead' := hG.add hE
    rw [add_zero, add_zero] at hlead'
    refine ⟨s, w, g₁, g₂, _, hlead', (hw 1 zero_le_one
      (H.outerPhaseExpandSeen_one u n (hstart.trans hκ.le))).outerPhaseExpand_mono
        le_outerPhaseExpandConst hΛpos hNpos zero_le_one,
      (one_div_le_one_div_of_le (by norm_num) h8).trans b₁, b₂.trans h8, b₃.trans h8,
        add_nonneg hpow₀ hη, ?_⟩
    have h₄ : 1 / (64 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) ≤ 1 / (4 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
      gcongr
      norm_num
    have h₅ : 1 / (4 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) + 1 / (4 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) =
        1 / (2 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
      field_simp
      norm_num
    exact (add_le_add (hsmall₁.trans h₄) hη₁).trans_eq h₅
  · have hκ₀ : 0 < κ := two_pos.trans_le hκ
    obtain ⟨s, w, g₁, g₂, hG, hg₁, hg₂, hw⟩ := hlead u hu₁ θ κ
      (hstart₁.trans (by linarith only [hκ])) (by linarith only [hκ₂, hK]) n
    have hlead' := hG.add hE
    rw [add_zero, add_zero] at hlead'
    refine ⟨s, w, g₁, g₂, _, _, hlead', (hw _ (Real.exp_pos _).le
      (H.outerPhaseExpandSeen_damping u n (by linarith only [hκ]))).outerPhaseExpand_mono
        le_outerPhaseExpandConst hΛpos hNpos (Real.exp_pos _).le, (Real.exp_pos _).le,
        hdamp Λ ((le_max_left _ _).trans hΛ₀) κ hκ, hg₁, hg₂, add_nonneg hpow₀ hη, ?_⟩
    have h₄ : u.eps ^ (1 / 4 : ℝ) ≤ 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ) * κ ^ 2) := by
      have h₅ := hsmall hκ₀.le hκ₂
      have h₆ : 1 / (64 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) ≤ 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : 64 * (Λ : ℝ) ^ (7 / 2 : ℝ) ≤ 64 * (Λ : ℝ) ^ (7 / 2 : ℝ) * c :=
          le_mul_of_one_le_right (by positivity) hc
        linarith only [this]
      rw [← div_div, le_div_iff₀ (pow_pos hκ₀ 2)]
      exact h₅.trans h₆
    have h₅ : 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ) * κ ^ 2) + 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ) * κ ^ 2) =
        1 / (32 * (Λ : ℝ) ^ (7 / 2 : ℝ) * κ ^ 2) := by
      field_simp
      norm_num
    exact (add_le_add h₄ hη₁).trans_eq h₅
  · obtain ⟨s, w, g₁, g₂, hG, hg₁, hg₂, hw⟩ := hlead u hu₁ θ κ (hstart₁.trans_le hκ)
      (by linarith only [hκ₂, hK]) n
    have hlead' := hG.add hE
    rw [add_zero, add_zero] at hlead'
    have hseen := H.outerPhaseExpandSeen_of_far hd u hn (κ := κ)
      (by linarith only [hκ, (by positivity : 0 ≤ 4 / (5 * (Λ : ℝ)))])
    -- The factor of the waves which reach `𝒪` is small for large `Λ`.
    have hexp : Real.exp (-((Λ : ℝ) / 320)) ≤ 1 / (128 * c ^ 2) := by
      have h₄ : 128 * c ^ 2 ≤ (Λ : ℝ) / 320 := by
        rw [le_div_iff₀ (by norm_num)]
        linarith only [(le_max_right Λ₁ (320 * (128 * c ^ 2))).trans hΛ₀]
      have h₅ : 128 * c ^ 2 ≤ Real.exp ((Λ : ℝ) / 320) :=
        h₄.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h₅
    refine hlead'.sign_inward ((hw _ (Real.exp_pos _).le hseen).outerPhaseExpand_mono
      le_outerPhaseExpandConst hΛpos hNpos (Real.exp_pos _).le) hc hΛR hNpos (Real.exp_pos _).le hexp
      (add_nonneg hpow₀ hη) ?_ hκ hκ₂ ?_
    · have h₄ : 1 / (64 * c * (Λ : ℝ) ^ (7 / 2 : ℝ)) ≤ 1 / 128 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have h₅ : (8 : ℝ) ≤ c := by
          change (8 : ℝ) ≤ 491520 ^ 3
          norm_num
        calc (128 : ℝ) ≤ 64 * 8 * 1 := by norm_num
          _ ≤ 64 * c * (Λ : ℝ) ^ (7 / 2 : ℝ) := by gcongr
      exact (add_le_add (hsmall₁.trans h₄) hη₁).trans (by norm_num)
    · linarith only [(abs_le.mp hg₂).2]

end SeedTaperHistory

end NLW
