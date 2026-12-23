module

public import NLW.Acoustic.OuterPhaseExpandClose
public import NLW.Acoustic.OuterPhaseExpandConst
public import NLW.Acoustic.OuterPhaseSlow
import NLW.Acoustic.OuterPhaseExpandPacket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact phase in the slow region

Theorem 2 and Lemma 4.7. Between the packets the reference of the exact phase is the slow solution.
The description of its first two derivatives has the same constant `c = 491520³` as in the other
regions, and the radial derivative of the velocity is negative. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

/-- The logarithm in the bounds of the slow solution against one power of `ε`. -/
private theorem slow_log_le {ε R₀ s : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : 1 ≤ R₀) (hs : 0 < s) (hs₂ : s ≤ 3 / 2) :
    ε ^ 2 * (1 + Real.log R₀ + Real.log (s / (ε ^ 2 * R₀))) ≤ 5 * ε := by
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR
  have h₁ : Real.log R₀ + Real.log (s / (ε ^ 2 * R₀)) = Real.log (s / ε ^ 2) := by
    rw [← Real.log_mul hR₀.ne' (by positivity)]
    congr 1
    field_simp
  have h₂ : s / ε ^ 2 ≤ (2 / ε) ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by linarith only [hs₂]) (by positivity)
  have h₃ : Real.log (s / ε ^ 2) ≤ 2 * (2 / ε) := by
    refine (Real.log_le_log (by positivity) h₂).trans ?_
    rw [Real.log_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) zero_le_two
  rw [add_assoc, h₁]
  calc _ ≤ ε ^ 2 * (1 + 2 * (2 / ε)) := by gcongr
    _ = ε * ε + 4 * ε := by
      field_simp
      ring
    _ ≤ 1 * ε + 4 * ε := by gcongr
    _ = _ := by ring

/-- **The slow region of Theorem 2.** Fix `N ≥ 1`, `Λ ≥ 1`, the constants `C ≥ 0` and `R₀ ≥ 1` of
the slow solution and a lower bound `Γ₀ > 0`. For all small `ε` and every `J` let `V`, `P` be a slow
solution with `OuterSlowBounds` on an open set of directions which contains `n`, with `Γ ≥ Γ₀` and
`9 Γ / (8 R₀) ≤ c`, at a slow time inside of its interval and at most `3/2`. Let `U` be twice
differentiable at the point and close to `ref`, and let `ref` be the slow potential at the unit
directions near the point. Then on the orbit of the clock `U` satisfies `OuterPhaseNear` with `c =
491520³` and `M = N`, and `R_κ ≤ -(Γ₀ / 12) ε²`. -/
theorem exists_outerPhaseExpand_slowRegion {N Λ : ℕ} (hN : 0 < N) (hΛ : 1 ≤ Λ) {C R₀ Γ₀ : ℝ} (hC : 0 ≤ C)
    (hR₀ : 1 ≤ R₀) (hΓ₀ : 0 < Γ₀) : ∃ δ₀ > (0 : ℝ), ∀ {ε J κ : ℝ} {θ : Angles} {n : UnitSphere} {U ref : Phys → ℝ},
      0 < ε → ε < δ₀ → ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
      OuterPhaseExpandClose J ε U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
      ∀ {c₀ ℓ b Γ : ℝ} {k m : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ},
        OuterSlowSolution ε c₀ ℓ J (ε ^ 2 * R₀) b k D Ri Gi V P →
        OuterSlowBounds ε Γ c₀ C R₀ J (ε ^ 2 * R₀) b m D V P → 1 ≤ k → 2 ≤ m → IsOpen D → n ∈ D → Γ₀ ≤ Γ →
        9 * Γ / (8 * R₀) ≤ outerPhaseExpandConst → roundSlowPacketTime ε c₀ κ ∈ Ioo (ε ^ 2 * R₀) b →
        roundSlowPacketTime ε c₀ κ ≤ 3 / 2 →
        (∀ᶠ z in 𝓝 ((κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) : Phys), ‖z.2.2‖ = 1 →
          ref z = P (roundSlowPacketTime ε c₀ z.1, z.2.2)) →
        let F := rayGeomSlice (ε⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed U)
        OuterPhaseNear (AngularIndex N) J ε outerPhaseExpandConst Λ N F κ n ∧
          fderiv ℝ (phaseGraphRadial F) (0, κ, (n : Space)) (0, 1, 0) ≤ -(Γ₀ / 12 * ε ^ 2) := by
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hΛR) _
  have hc₁ := one_le_outerPhaseExpandConst
  have hc₂ : 2 ≤ outerPhaseExpandConst := by
    change (2 : ℝ) ≤ 491520 ^ 3
    norm_num
  have hc : 0 < outerPhaseExpandConst := zero_lt_one.trans_le hc₁
  set T := 1 / (4 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT
  have hT₀ : 0 < T := by positivity
  set r := T / (9 * (C + 1)) with hr
  have hr₀ : 0 < r := by positivity
  refine ⟨min 1 (min (r ^ 2) (min (T / 48) (Γ₀ / 1152))), by positivity, ?_⟩
  intro ε J κ θ n U ref hε hεδ hU hclose c₀ ℓ b Γ k m D Ri Gi V P hsol hbd hk hm hD hn hΓ hcΓ hκ hκ' href F
  have hε₁ : ε ≤ 1 := (hεδ.trans_le (min_le_left _ _)).le
  have hεr : ε ≤ r ^ 2 := (hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hεT : ε ≤ T / 48 :=
    (hεδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hεΓ : ε ≤ Γ₀ / 1152 :=
    (hεδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  have hΓpos : 0 < Γ := hΓ₀.trans_le hΓ
  have hs : 0 < roundSlowPacketTime ε c₀ κ := (by positivity : 0 < ε ^ 2 * R₀).trans hκ.1
  -- The square root of `ε` against the constants.
  have hroot : ε ^ (1 / 2 : ℝ) ≤ r := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨hr₀.le, hεr⟩
  have hεroot : ε ≤ ε ^ (1 / 2 : ℝ) := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hCr : 9 * (C * r) ≤ T := by
    have h : 9 * (C + 1) * r = T := by
      rw [hr]
      field_simp
    linarith only [h, hr₀]
  have hCε : C * ε ≤ C * r := mul_le_mul_of_nonneg_left (hεroot.trans hroot) hC
  have hCε₀ : 0 ≤ C * ε := mul_nonneg hC hε.le
  have h₁ : C * ε ^ 2 * (1 + Real.log R₀ + Real.log (roundSlowPacketTime ε c₀ κ / (ε ^ 2 * R₀))) ≤ 2 * T := by
    calc _ = C * (ε ^ 2 * (1 + Real.log R₀ + Real.log (roundSlowPacketTime ε c₀ κ / (ε ^ 2 * R₀)))) := by ring
      _ ≤ C * (5 * ε) := mul_le_mul_of_nonneg_left (slow_log_le hε hε₁ hR₀ hs hκ') hC
      _ ≤ _ := by linarith only [hCε, hCr, hCε₀, hT₀]
  have h₂ : 9 * (C * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) ≤ min 1 ε * T := by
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
  have h₃ : 3 * (C * ε ^ (2 + (1 / 256 : ℝ) / 2)) ≤ 2 * T := by
    have h₄ : ε ^ (2 + (1 / 256 : ℝ) / 2) ≤ ε := by
      calc _ ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
        _ = ε := Real.rpow_one ε
    have h₅ : C * ε ^ (2 + (1 / 256 : ℝ) / 2) ≤ C * ε := mul_le_mul_of_nonneg_left h₄ hC
    linarith only [h₅, hCε, hCr, hCε₀, hT₀]
  have hε₃ : ε ^ 3 ≤ ε := by
    calc ε ^ 3 = ε ^ 2 * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (pow_le_one₀ hε.le hε₁) hε.le
      _ = ε := one_mul ε
  have hη : 48 * ε ^ 3 ≤ T := by linarith only [hε₃, hεT]
  have hTT : T + 48 * ε ^ 3 ≤ 1 / (2 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
    have h : T + T = 1 / (2 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
      rw [hT]
      field_simp
      norm_num
    exact (add_le_add le_rfl hη).trans_eq h
  have hlead := hclose.leading (ι := AngularIndex N) (N := N) (fun _ ↦ ⟨0, 0, 0, 0, 0⟩) hN hε hε₁ hU
  obtain ⟨hnear, hsign⟩ := outerPhaseNear_of_slow (Λ := (Λ : ℝ)) (M := (N : ℝ)) (c := outerPhaseExpandConst)
    hsol hbd hk hm hD (zero_lt_one.trans_le hR₀) hΓpos hε rfl hκ hκ' hn h₁ h₂ h₃ hlead
    (Filter.Eventually.of_forall fun q ↦ rfl) hc₂ hcΓ (Nat.cast_nonneg N) (by positivity) hTT
  have horbit := eventually_outerPhaseExpand_orbit (ε := ε) N href
  obtain ⟨hnear', hrad⟩ := hnear.outerPhaseExpand_transfer hU (by
    rw [rayGeomSlice_outerPhaseExpandSeed]
    exact horbit)
  refine ⟨hnear', hrad.trans_le ((hsign ?_).trans ?_)⟩
  · calc 48 * ε ^ 3 = 48 * ε * ε ^ 2 := by ring
      _ ≤ Γ / 24 * ε ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
        linarith only [hεΓ, hΓ]
  · refine neg_le_neg (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε))
    linarith only [hΓ]

end NLW
