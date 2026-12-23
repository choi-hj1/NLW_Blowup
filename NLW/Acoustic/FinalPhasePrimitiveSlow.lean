module

public import NLW.Acoustic.FinalPhasePrimitiveParts
public import NLW.Acoustic.OuterPhaseExpandClose
public import NLW.Acoustic.OuterPhaseSlow
import all NLW.Acoustic.OuterPhaseExpandJoinSlow
import NLW.Acoustic.OuterPhaseRegion
import NLW.Acoustic.OuterSlowModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact phase between the packets and the outgoing waves

Theorem 2, (2.11), and Lemma 4.7. At the directions which are far from all packets the outgoing
waves vanish, and the reference of the exact phase for `κ < 1` is a slow solution. Its potential is
`(κ - 1) / 2` up to small terms: the velocity is within `5 C ε` of one, and the radial derivative of
the velocity is at most `9 Γ / (4 R)`, which is small for a late start `ε² R`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

/-- The function `ref` is a slow reference at the point `(κ, θ, n)`, for angles `θ` of the period `2 π`. The
conditions are those of `OuterPhaseExpandSlowAt` for the solution on the sphere of radius `J` which starts
at `ε² R`, with the constants `C` and `Γ₀`, and with the stronger inequality `9 Γ ≤ 8 ρ R`. This is a
definition, not an assertion. -/
@[expose] def FinalPhaseSlowAt (ε J C R Γ₀ ρ : ℝ) (ref : Phys → ℝ) (θ : Angles) (κ : ℝ) (n : UnitSphere) : Prop :=
  ∃ (c₀ ℓ b Γ : ℝ) (k m : ℕ) (D : Set UnitSphere) (Ri Gi : Space → ℝ) (V P : ℝ × Space → ℝ),
    OuterSlowSolution ε c₀ ℓ J (ε ^ 2 * R) b k D Ri Gi V P ∧
    OuterSlowBounds ε Γ c₀ C R J (ε ^ 2 * R) b m D V P ∧ 1 ≤ k ∧ 2 ≤ m ∧ IsOpen D ∧ n ∈ D ∧ Γ₀ ≤ Γ ∧
    9 * Γ ≤ 8 * ρ * R ∧ roundSlowPacketTime ε c₀ κ ∈ Ioo (ε ^ 2 * R) b ∧ roundSlowPacketTime ε c₀ κ ≤ 3 / 2 ∧
    ∀ᶠ z in 𝓝 ((κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) : Phys), ‖z.2.2‖ = 1 →
      ref z = P (roundSlowPacketTime ε c₀ z.1, z.2.2)

/-- The slow potential minus `(κ - 1) / 2` is small. The constants `C ≥ 0`, `R ≥ 1` and `Γ₀ > 0` and the
number `τ > 0` are fixed; for all small `ε` and a slow reference with `FinalPhaseSlowAt` and `ρ ≤ τ` the
difference has the description without waves with the error `2 τ`, and its derivative in `κ` is at most
`(5 / 2) C ε`. -/
theorem exists_finalPhase_slow_leading {C R Γ₀ τ : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hΓ₀ : 0 < Γ₀) (hτ : 0 < τ) :
    ∃ δ > (0 : ℝ), ∀ {ε J : ℝ}, 0 < ε → ε < δ → ∀ {ρ : ℝ}, ρ ≤ τ → ∀ {ref : Phys → ℝ} {θ : Angles} {κ : ℝ}
      {n : UnitSphere}, FinalPhaseSlowAt ε J C R Γ₀ ρ ref θ κ n → ∀ (N : ℕ) (w : ℕ → OuterPhaseWave), ∃ G : Profile → ℝ,
        OuterPhaseLeading J ε (2 * τ) 0 0 ∅ w (fun q ↦ G q - (q.2.1 - 1) / 2) κ n ∧
        |fderiv ℝ (fun q ↦ G q - (q.2.1 - 1) / 2) (0, κ, (n : Space)) (0, 1, 0)| ≤ 5 / 2 * C * ε ∧
        ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
          rayGeomSlice (ε⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed ref) q = G q := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  set r := τ / (9 * (C + 1)) with hr
  have hr₀ : 0 < r := by positivity
  refine ⟨min 1 (r ^ 2), by positivity, ?_⟩
  intro ε J hε hεδ ρ hρ ref θ κ n h N w
  obtain ⟨c₀, ℓ, b, Γ, k, m, D, Ri, Gi, V, P, hsol, hbd, hk, hm, hD, hn, hΓ, hΓR, hκ, hκ', href⟩ := h
  have hε₁ : ε ≤ 1 := (hεδ.trans_le (min_le_left _ _)).le
  have hεr : ε ≤ r ^ 2 := (hεδ.trans_le (min_le_right _ _)).le
  have hΓpos : 0 < Γ := hΓ₀.trans_le hΓ
  have hs : 0 < roundSlowPacketTime ε c₀ κ := (by positivity : 0 < ε ^ 2 * R).trans hκ.1
  have hroot : ε ^ (1 / 2 : ℝ) ≤ r := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨hr₀.le, hεr⟩
  have hεroot : ε ≤ ε ^ (1 / 2 : ℝ) := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hCr : 9 * (C * r) ≤ τ := by
    have h : 9 * (C + 1) * r = τ := by
      rw [hr]
      field_simp
    linarith only [h, hr₀]
  have hCε : C * ε ≤ C * r := mul_le_mul_of_nonneg_left (hεroot.trans hroot) hC
  have hCε₀ : 0 ≤ C * ε := mul_nonneg hC hε.le
  have h₀ : C * ε ^ 2 * (1 + Real.log R + Real.log (roundSlowPacketTime ε c₀ κ / (ε ^ 2 * R))) ≤ 5 * C * ε := by
    calc _ = C * (ε ^ 2 * (1 + Real.log R + Real.log (roundSlowPacketTime ε c₀ κ / (ε ^ 2 * R)))) := by ring
      _ ≤ C * (5 * ε) := mul_le_mul_of_nonneg_left (slow_log_le hε hε₁ hR hs hκ') hC
      _ = _ := by ring
  have h₁ : C * ε ^ 2 * (1 + Real.log R + Real.log (roundSlowPacketTime ε c₀ κ / (ε ^ 2 * R))) ≤ 2 * τ := by
    linarith only [h₀, hCε, hCr, hCε₀, hτ]
  have h₂ : 9 * (C * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) ≤ min 1 ε * τ := by
    have h₃ : ε * (ε ^ (-1 / 128 : ℝ)) ^ 2 ≤ ε ^ (1 / 2 : ℝ) := by
      calc _ = ε ^ (1 : ℝ) * ε ^ ((-1 / 128 : ℝ) * 2) := by
            rw [Real.rpow_one, Real.rpow_mul hε.le, Real.rpow_two]
        _ = ε ^ (1 + (-1 / 128 : ℝ) * 2) := (Real.rpow_add hε _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
    rw [min_eq_right hε₁]
    calc _ = ε * (9 * (C * (ε * (ε ^ (-1 / 128 : ℝ)) ^ 2))) := by ring
      _ ≤ ε * (9 * (C * r)) := by
        have h₄ := h₃.trans hroot
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hCr hε.le
  have h₃ : 3 * (C * ε ^ (2 + (1 / 256 : ℝ) / 2)) ≤ 2 * τ := by
    have h₄ : ε ^ (2 + (1 / 256 : ℝ) / 2) ≤ ε := by
      calc _ ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
        _ = ε := Real.rpow_one ε
    have h₅ : C * ε ^ (2 + (1 / 256 : ℝ) / 2) ≤ C * ε := mul_le_mul_of_nonneg_left h₄ hC
    linarith only [h₅, hCε, hCr, hCε₀, hτ]
  obtain ⟨g₂, g₂l, g₂u, -, hl⟩ := exists_outerPhaseLeading_of_slow (w := w) hsol hbd hk hm hD hR₀ hΓpos hε rfl hκ hκ' hn
    h₁ h₂ h₃
  have hg₂ : |g₂| ≤ τ := by
    have h₄ : -(9 * Γ / 8) / R = -(9 * Γ / (8 * R)) := by field_simp
    have h₅ : 9 * Γ / (8 * R) ≤ τ := by
      rw [div_le_iff₀ (by positivity)]
      have h₆ := mul_le_mul_of_nonneg_right hρ hR₀.le
      linarith only [hΓR, h₆]
    have h₇ : 0 < Γ * ε ^ 2 := by positivity
    rw [abs_le]
    exact ⟨by linarith only [g₂l, h₄, h₅], by linarith only [g₂u, h₇, hτ]⟩
  have hg (k : ℝ) : HasDerivAt (fun k : ℝ ↦ -((k - 1) / 2)) (-(1 / 2)) k :=
    (((hasDerivAt_id' k).sub_const 1).div_const 2).neg
  have hg₁ : deriv (fun k : ℝ ↦ -((k - 1) / 2)) = fun _ ↦ -(1 / 2) := funext fun k ↦ (hg k).deriv
  have hrad := outerPhaseLeading_radial (g := fun k : ℝ ↦ -((k - 1) / 2)) (κ := κ) J ε w n
    (by fun_prop : ContDiff ℝ 2 fun k : ℝ ↦ -((k - 1) / 2)).contDiffAt
  rw [hg₁, deriv_const] at hrad
  have hsum := hl.add hrad
  rw [add_zero, add_neg_cancel, add_zero] at hsum
  have hsum' := (hsum.absorb_second hε.le hg₂).congr (E := fun q ↦ outerSlowGraph ε c₀ P q - (q.2.1 - 1) / 2)
    (Eventually.of_forall fun q ↦ sub_eq_add_neg _ _)
  refine ⟨outerSlowGraph ε c₀ P, by rwa [← two_mul] at hsum', ?_, ?_⟩
  · have hvel : 2 * fderiv ℝ (outerSlowGraph ε c₀ P) (0, κ, (n : Space)) (0, 1, 0) =
        V (roundSlowPacketTime ε c₀ κ, (n : Space)) := (hsol.modelGraphRhs_eq_zero hk hD hκ hn 0).1
    have hπ : HasFDerivAt (fun q : Profile ↦ (q.2.1 - 1) / 2) ((2 : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ Space).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) (0, κ, (n : Space)) := by
      have h₄ := ((((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).hasFDerivAt
        (x := ((0, κ, (n : Space)) : Profile))).sub_const 1).const_smul (2 : ℝ)⁻¹
      refine h₄.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
      exact div_eq_inv_mul _ _
    have h₅ : fderiv ℝ (fun q : Profile ↦ outerSlowGraph ε c₀ P q - (q.2.1 - 1) / 2) (0, κ, (n : Space)) (0, 1, 0) =
        (V (roundSlowPacketTime ε c₀ κ, (n : Space)) - 1) / 2 := by
      rw [fderiv_fun_sub (hl.regular.differentiableAt (by simp)) hπ.differentiableAt, hπ.fderiv, sub_apply]
      change _ - (2 : ℝ)⁻¹ * 1 = _
      linarith only [hvel]
    have h₆ := (hbd.velocity_sub_one_le _ (Ioo_subset_Icc_self hκ) n hn).trans h₀
    rw [h₅, abs_div, abs_two]
    linarith only [h₆]
  · rw [rayGeomSlice_outerPhaseExpandSeed]
    exact eventually_outerPhaseExpand_orbit (ε := ε) N href

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- **The outgoing side between the packets.** Let `N ≥ 2457600`, `d ≥ 60`, and fix `C ≥ 0`, `R ≥ 1`,
`Γ₀ > 0` and `τ > 0`. For all small `ε`, depending on these numbers and on the history, for `-1/2 ≤ κ ≤ 1` and a
direction of `𝒪`: a function `U` which is twice differentiable at the point and close to a slow reference with
`FinalPhaseSlowAt` and `ρ ≤ τ / 4` has the description `OuterPhaseOutgoingCloseAt` with `a = 3 C + 1`, with
angles of the period `2 π`. -/
theorem exists_outerPhaseOutgoingCloseAt_slow (hN' : 2457600 ≤ N) (hd : 60 ≤ d) {C R Γ₀ τ : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hΓ₀ : 0 < Γ₀) (hτ : 0 < τ) :
    ∃ δ > (0 : ℝ), ∀ u : H.Index, u.eps < δ → ∀ {ρ : ℝ}, ρ ≤ τ / 4 → ∀ {U ref : Phys → ℝ} {θ : Angles} {κ : ℝ}
      {n : UnitSphere}, κ ∈ Icc (-(1 / 2) : ℝ) 1 → n ∈ outerSlowCenters (H.packet u) →
      ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
      OuterPhaseExpandClose u.radius u.eps U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
      FinalPhaseSlowAt u.eps u.radius C R Γ₀ ρ ref θ κ n →
      H.OuterPhaseOutgoingCloseAt u (3 * C + 1) τ (outerPhaseExpandSeed U) θ κ n := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_finalPhase_slow_leading hC hR hΓ₀ (show 0 < τ / 4 by positivity)
  refine ⟨min δ₁ (min (1 / 48) (τ / 96)), by positivity, ?_⟩
  intro u hu ρ hρ U ref θ κ n hκ hn hU hclose hslow
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hε₂ : u.eps ≤ 1 / 48 := (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hε₃ : u.eps ≤ τ / 96 := (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  let w : ℕ → OuterPhaseWave := fun _ ↦ ⟨0, 0, 0, 0, 0⟩
  obtain ⟨G, hG, hG₁, href⟩ := h₁ hε (hu.trans_le (min_le_left _ _)) hρ hslow N w
  have hl := hclose.leading w hN hε hε₁ hU
  have hcube : 48 * u.eps ^ 3 ≤ u.eps := by
    have h₂ : u.eps ^ 2 ≤ 1 / 48 := by
      calc u.eps ^ 2 = u.eps * u.eps := sq _
        _ ≤ 1 * u.eps := mul_le_mul_of_nonneg_right hε₁ hε.le
        _ ≤ 1 / 48 := by rwa [one_mul]
    calc 48 * u.eps ^ 3 = 48 * u.eps ^ 2 * u.eps := by ring
      _ ≤ 1 * u.eps := mul_le_mul_of_nonneg_right (by linarith only [h₂]) hε.le
      _ = _ := one_mul _
  have hl₁ := hl.radial_first
  rw [sub_zero] at hl₁
  have hsum := hG.add hl
  rw [add_zero] at hsum
  have hCε : 0 ≤ C * u.eps := mul_nonneg hC hε.le
  refine H.outerPhaseOutgoingCloseAt_of_parts hN' (by positivity) hτ.le hκ (contDiffAt_slice_outerPhaseExpandSeed _ hU)
    (by positivity) ?_ hsum ?_ ?_
  · linarith only [hcube, hε₃, hτ]
  · rw [fderiv_fun_add (hG.regular.differentiableAt (by simp)) (hl.regular.differentiableAt (by simp)), add_apply]
    refine (abs_add_le _ _).trans ?_
    linarith only [hG₁, hl₁, hcube, hCε]
  · filter_upwards [href, H.eventually_finalPhaseWaves_eq_zero hd u θ hκ hn] with q h₂ h₃ hq
    rw [h₃ hq, ← h₂ hq]
    ring

end SeedTaperHistory

end NLW
