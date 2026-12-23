module

public import NLW.Acoustic.SeedResidualFinalBlend
import NLW.Acoustic.SeedTrialOpTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The data of the trial fields for all small `ε`

Section 6.1. For all small `ε` every smooth joined field whose localized norms of order `m` are at
most `r ≤ ε ^ c` has the data `SeedResidualFinalData`. The assumptions are those on the base: the
radial profile `g`, the conditions `SeedTrialOpCorrection` on the outer representation `A` of the
approximation, its relation to the approximation `P` above the height `low`, its zeros on the unit
sphere for `K / 2 < κ < K`, and the relation `SeedTrialOpWaveBase` of the large coefficient `P₁` to
`A`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Cover" => Angles × ℝ × Space

/-- Section 6.1: the data `SeedResidualFinalData` for the smooth fields with localized norms at most
`r ≤ ε ^ c`. The exponent `c` depends on the order `m` and on the exponent `a` in the conditions on
the base. The bound for `ε` depends on `m`, `a`, `ℓ` and the bound `Ω₀` of the velocity. -/
theorem exists_eventually_seedResidual_data {m a : ℕ} (hm : 10 ≤ m) (ha : 2 ≤ a) : ∃ c : ℕ,
    ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ A P₁ : Smooth, SeedTrialOpCorrection (m + 3) a q A →
          SeedTrialOpWaveBase (m + 2) a q A P₁ →
          (∀ w : Outer, ‖w.2.2‖ = 1 → 1 / 2 * q.K < 1 + q.ε * w.1 → 1 + q.ε * w.1 < q.K →
            (A : Outer → ℝ) w = 0) →
          ∀ (P : Cover → ℝ) (low : ℝ), SeedResidualFinalBase q P A low →
            1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ low → ∀ (y₀ : UnitSphere) {r : ℝ}, 0 ≤ r → r ≤ ε ^ c →
              ∀ z : q.fieldSpace, SeedTrialOpInBall q m y₀ r z →
                SeedResidualFinalData (m + 2) a 0 q g P A P₁ low z := by
  obtain ⟨c₁, h₁⟩ := exists_seedTrialOpTotal_family (m := m) (mid := 0) hm (by omega) ha
  obtain ⟨c₂, h₂⟩ := exists_seedTrialOpBall_low (h := 0) (m := m) (by omega)
  obtain ⟨M₁, hs⟩ := exists_seedTrialOpFar_spreadable 0 0 a ha
  obtain ⟨M₂, hd⟩ := exists_seedTrialOpHatDamp_spreadable 0 0 a
  obtain ⟨c₃, h₃⟩ := exists_seedTrialOpFarGood 0 0 a (max M₁ M₂)
  refine ⟨c₁ + c₂ + c₃, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h₁ ℓ Ω₀ hℓ, h₂ ℓ Ω₀ hℓ, h₃ ℓ Ω₀ hℓ] with ε h₁ h₂ h₃
  intro p hp hpε q hε hqℓ hα hΩ g hg A P₁ hA hP hsupp P low hbase hcut y₀ r hr hrε z hz
  subst hε
  have hle {c : ℕ} (hc : c ≤ c₁ + c₂ + c₃) : r ≤ q.ε ^ c :=
    hrε.trans (pow_le_pow_of_le_one q.eps_pos.le q.eps_lt_one.le hc)
  obtain ⟨F, G⟩ := h₁ p hp hpε q rfl hqℓ hα hΩ g hg A P₁ hA hP y₀ hr (hle (by omega))
  obtain ⟨hball, -⟩ := h₂ p hp hpε q rfl hqℓ hα hΩ g hg (some y₀) z hz (hle (by omega))
  obtain ⟨-, -, hgood⟩ := h₃ p hp hpε q rfl hqℓ hα hΩ A le_rfl (hA.of_le (by omega))
  obtain ⟨H, -⟩ := hgood (m := m) (by omega) (some y₀) z hz (hle (by omega))
  obtain ⟨s₂, s₁, s₀, s₀'⟩ := hs q A _ (H.of_le (M' := M₁) (le_max_left _ _))
  have hd := hd q A _ (H.of_le (M' := M₂) (le_max_right _ _))
  have hne {t : ℝ} {k : ℕ} (h : 1 ≤ q.ε⁻¹ ^ k * (2 * t)) : t ≠ 0 := by
    rintro rfl
    rw [mul_zero, mul_zero] at h
    exact absurd h (by norm_num)
  -- the coefficients of the background, from a point with `κ = 1`
  have hpoint : SeedTrialOpFarRegion q ((0, (0, 0), (y₀ : Space)) : Outer) :=
    ⟨mem_sphere_zero_iff_norm.1 y₀.2, by rw [mul_zero]; norm_num, by
      rw [mul_zero, add_zero]
      exact q.one_le_K⟩
  exact
    { profile := hg
      far := fun x h₄ h₅ => ((H.place _ hpoint).far.all x h₄ h₅).of_le (by omega)
      edge := H.edge
      base := hbase
      cutoff := hcut
      support := hsupp
      wave := hP
      second := s₂
      first := s₁
      gap := s₀
      rate := s₀'
      damp := hd
      ball := hball
      slope := fun w hw => hne (hA.low w hw)
      radial := fun w hw => hne (((H.radial ha).place w hw).low)
      small := ⟨m, _, F.small z hz⟩
      smallDamping := ⟨m, _, G.small z hz⟩ }

end NLW
