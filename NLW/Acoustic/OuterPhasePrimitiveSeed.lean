module

public import NLW.Acoustic.OuterPhasePrimitiveInward
public import NLW.Acoustic.OuterPhasePrimitiveDefect
import all NLW.Acoustic.OuterPhasePrimitiveInward
import NLW.Radial.CutScale
import NLW.Acoustic.OuterPhaseExpandRadial
import NLW.Acoustic.OuterPhaseExpandRegion
import NLW.Acoustic.SeedTaperRadialJets
import NLW.Acoustic.SeedWaveCoefficient
import NLW.Angular.InwardRadialReplacement
import NLW.Radial.LogDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward side of (2.11) for the actual histories

Theorem 2. On `1 - ε² ≤ κ ≤ K` the profile is assumed to be the tapered inward potential of a
history plus a profile `E` with small first two derivatives, except that its second derivative in
`κ` is within a small number of some `b` with `0 ≤ 2 κ² b ≤ 2` up to a small number. This is the
layer near `κ = 1`. The waves have the decay `exp (-Λ² (κ - 1) / 256)` for `κ ≥ 1`, which
compensates the factor `κ²` for `Λ ≥ 23`. Under these assumptions the description
`OuterPhaseInwardAt` holds with any prescribed `η_*`.
-/

public section

noncomputable section

open Filter Function Set Metric
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The decay of the inward waves compensates `κ²`. -/
theorem outerPhase_sq_mul_decay_le {Λ κ : ℝ} (hΛ : 23 ≤ Λ) (hκ : 1 ≤ κ) :
    κ ^ 2 * Real.exp (-(1 / 256 * Λ ^ 2 * (κ - 1))) ≤ 1 := by
  have h₁ : κ ≤ Real.exp (κ - 1) := by
    have := Real.add_one_le_exp (κ - 1)
    linarith only [this]
  have h₂ : 2 ≤ 1 / 256 * Λ ^ 2 := by nlinarith only [hΛ]
  have h₃ : κ ^ 2 ≤ Real.exp (2 * (κ - 1)) := by
    calc κ ^ 2 ≤ Real.exp (κ - 1) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hκ) h₁ 2
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  calc _ ≤ Real.exp (2 * (κ - 1)) * Real.exp (-(1 / 256 * Λ ^ 2 * (κ - 1))) :=
        mul_le_mul_of_nonneg_right h₃ (Real.exp_nonneg _)
    _ = Real.exp ((2 - 1 / 256 * Λ ^ 2) * (κ - 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h₂])
        (sub_nonneg.mpr hκ))

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- Powers of `κ ≤ K = ε^(-1/32)` are paid for by `ε^(1/2)`. -/
private theorem sq_mul_rpow_le {e κ : ℝ} (he : 0 < e) (hκ₀ : 0 ≤ κ) (hκ : κ ≤ radialCut e) :
    κ ^ 2 * e ^ (1 / 2 : ℝ) ≤ e ^ (1 / 4 : ℝ) * e ^ (3 / 16 : ℝ) := by
  have h₁ : κ ^ 2 ≤ e ^ (-1 / 16 : ℝ) := by
    calc κ ^ 2 ≤ radialCut e ^ 2 := pow_le_pow_left₀ hκ₀ hκ 2
      _ = e ^ (-1 / 16 : ℝ) := by
          unfold radialCut
          rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
          norm_num
  refine (mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg he.le _)).trans_eq ?_
  rw [← Real.rpow_add he, ← Real.rpow_add he]
  norm_num

/-- The inward side of (2.11): the description `OuterPhaseInwardAt` for a profile `Gc` which on the
orbit of the clock through `θ` is near the point the tapered inward potential of the history plus a
profile `E`. For every `0 < η_* ≤ 1 / 2` and all small `ε`, depending on the history and on `η_*`,
the description holds at all points with `1 - ε² ≤ κ ≤ K`, if `E` has the description without waves
with the second radial derivative `b` and an error `η`, where `κ² η ≤ τ` and `-τ ≤ 2 κ² b ≤ 2` with
`τ = η_* / (1000 c²)`. The history has `N ≥ 56033280`, `Λ ≥ 23` and `ℓ > 0`. The constant `c` is any
number at least `491520³`, and `K₂` depends on the history only. The bounds of `E` are hypotheses.
-/
theorem exists_outerPhaseInwardAt (hN' : 56033280 ≤ N) (hΛ' : 23 ≤ Λ) (hℓ : 0 < seedTaperEll N Λ aStar)
    {c : ℝ} (hc' : outerPhaseExpandConst ≤ c) :
    ∃ K₂ ≥ (0 : ℝ), ∀ ηs > (0 : ℝ), ηs ≤ 1 / 2 → ∃ δ₀ > (0 : ℝ),
    ∀ u : H.Index, u.eps < δ₀ → ∀ (Gc : Seed → ℝ) (θ : Angles) (κ : ℝ), 1 - u.eps ^ 2 ≤ κ →
      κ ≤ radialCut u.eps → ∀ (n : UnitSphere) (E : Profile → ℝ) (b η : ℝ) (w : ℕ → OuterPhaseWave),
        0 ≤ η → κ ^ 2 * η ≤ ηs / (1000 * c ^ 2) → -(ηs / (1000 * c ^ 2)) ≤ 2 * κ ^ 2 * b → 2 * κ ^ 2 * b ≤ 2 →
        OuterPhaseLeading u.radius u.eps η 0 b ∅ w E κ n →
        (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc =ᶠ[𝓝 (0, κ, (n : Space))]
          fun q ↦ rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q + E q) →
        ∃ (s : Finset (H.OuterPhaseInwardIndex u)) (δ g₁ g₂ g₀ η' η₁ η₂ : ℝ), 0 ≤ η' ∧ 0 ≤ η₂ ∧
          OuterPhaseInwardAt u.radius u.eps K₂ c Λ N ηs (u.eps⁻¹ • seedTaperRates N)
            (fun x : H.OuterPhaseInwardIndex u ↦ angularTemporal N x.2)
            (fun x _ ↦ -angularRadial N Λ x.2) (H.outerPhaseInwardProfile u) (H.outerPhaseInwardPhase u)
              Gc θ κ n s δ g₁ g₂ g₀ η' η₁ η₂ := by
  obtain ⟨K₂, hK₂, hact⟩ := H.exists_outerPhaseInward_active
  obtain ⟨C₀, hC₀, hexp⟩ := H.exists_outerPhaseInward_expansion hN'
  refine ⟨K₂, hK₂, fun ηs hηs hηs' ↦ ?_⟩
  have hc : 1 ≤ c := one_le_outerPhaseExpandConst.trans hc'
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hc₂ : 1 ≤ c ^ 2 := one_le_pow₀ hc
  set τ := ηs / (1000 * c ^ 2) with hτdef
  have hτ : 0 < τ := by positivity
  have hcτ : c ^ 2 * τ = ηs / 1000 := by
    rw [hτdef]
    field_simp
  have hτ₁ : τ ≤ 1 / 2000 := by
    have h := le_mul_of_one_le_left hτ.le hc₂
    linarith only [h, hcτ, hηs']
  obtain ⟨δ₁, hδ₁, hrad⟩ := H.exists_outerPhaseExpand_radial hℓ hτ
  have hΛ₁ : (23 : ℝ) ≤ Λ := by exact_mod_cast hΛ'
  have hΛ₀ : (0 : ℝ) < Λ := by linarith only [hΛ₁]
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let C : ℝ := C₀ + 4 * N * (4 * (K₂ + K₂ ^ 2))
  have hC : 0 ≤ C := by positivity
  let A : ℝ := 40 * N * (c ^ 3 * (Λ : ℝ) ^ 4 * ((1 + 2 * K₂) * K₂))
  have hA : 0 ≤ A := by positivity
  -- The bounds of `ε`.
  have hpow (a B : ℝ) (ha : 0 < a) {t : ℝ} (ht : 0 < t) : ∀ᶠ e : ℝ in 𝓝[>] 0, B * e ^ a < t := by
    have h₁ : ContinuousAt (fun e : ℝ ↦ B * e ^ a) 0 :=
      (continuous_const.mul (Real.continuous_rpow_const ha.le)).continuousAt
    have h₂ : (fun e : ℝ ↦ B * e ^ a) 0 < t := by
      beta_reduce
      rwa [Real.zero_rpow ha.ne', mul_zero]
    exact nhdsWithin_le_nhds (h₁.eventually_lt continuousAt_const h₂)
  obtain ⟨δ₂, hδ₂, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((hpow (1 / 4) C (by norm_num) hτ).and (hpow (1 / 4) A (by norm_num)
      (show 0 < ηs / 4 by positivity))).and
      ((hpow (15 / 8) 1 (by norm_num) one_pos).and
        (hpow 2 (10 * (Λ : ℝ) ^ 2) (by norm_num) one_pos)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro u hu Gc θ κ hκ hκK n E b η w hη hκη hb hb' hE hG
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  obtain ⟨⟨e₁, e₂⟩, e₃, e₄⟩ := hs ⟨he, hu.trans_le (min_le_right _ _)⟩
  have e₄' : 10 * (Λ : ℝ) ^ 2 * u.eps ^ 2 < 1 := by
    rw [← Real.rpow_two u.eps]
    exact e₄
  have hsq : u.eps ^ 2 ≤ 1 / (10 * (Λ : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [e₄']
  have hκ₀ : 1 / 2 ≤ κ := by
    have h₁ : 1 / (10 * (Λ : ℝ) ^ 2) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      nlinarith only [hΛ₁]
    linarith only [hκ, hsq, h₁]
  have hκp : 0 < κ := by linarith only [hκ₀]
  have hstart : u.start < κ := by
    have h₁ : u.eps ^ 2 < u.eps ^ (1 / 8 : ℝ) := by
      have h₂ : u.eps ^ 2 = u.eps ^ (15 / 8 : ℝ) * u.eps ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add he, ← Real.rpow_two]
        norm_num
      rw [h₂]
      rw [one_mul] at e₃
      exact mul_lt_of_lt_one_left (Real.rpow_pos_of_pos he _) e₃
    have h₃ : u.start = 1 - u.eps ^ (1 / 8 : ℝ) := rfl
    linarith only [h₁, h₃, hκ]
  obtain ⟨hg, h₁, h₂⟩ := hrad u (hu.trans_le (min_le_left _ _)) κ
    ⟨hκ₀, hκK.trans (by linarith only [radialCut_pos he])⟩
  obtain ⟨hterms, hwaves⟩ := hact u θ κ hstart n
  obtain ⟨E₀, hE₀, -, hF⟩ := hexp u θ κ hstart n
  set s := H.outerPhaseActiveSet u n
  have hJ : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have hcard : (s.card : ℝ) ≤ 4 * N := H.card_outerPhaseActiveSet_le u n
  have hpow₀ : 0 ≤ u.eps ^ (1 / 2 : ℝ) := Real.rpow_nonneg he.le _
  have hle : u.eps ≤ u.eps ^ (1 / 2 : ℝ) := by
    calc u.eps = u.eps ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hlead := (outerPhaseLeading_of_expansion hJ he he₁ hK₂ (hg.of_le (by simp)) hterms
    (leading_empty hE₀ fun _ ↦ (⟨0, 0, 0, 0, 0⟩ : OuterPhaseWave)) hF).mono he.le
      (η' := C * u.eps ^ (1 / 2 : ℝ)) (by
        have h₃ : (s.card : ℝ) * (4 * u.eps * (K₂ + K₂ ^ 2)) ≤
            4 * N * (4 * (K₂ + K₂ ^ 2)) * u.eps ^ (1 / 2 : ℝ) := by
          calc _ ≤ 4 * N * (4 * u.eps * (K₂ + K₂ ^ 2)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 4 * N * (4 * (K₂ + K₂ ^ 2)) * u.eps := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
        have h₄ : C * u.eps ^ (1 / 2 : ℝ) = C₀ * u.eps ^ (1 / 2 : ℝ) +
            4 * N * (4 * (K₂ + K₂ ^ 2)) * u.eps ^ (1 / 2 : ℝ) := by
          simp only [C]
          ring
        linarith only [h₃, h₄])
  -- The powers of `κ`.
  have hhalf : κ ^ 2 * u.eps ^ (1 / 2 : ℝ) ≤ u.eps ^ (1 / 4 : ℝ) := by
    refine (sq_mul_rpow_le he hκp.le hκK).trans ?_
    exact mul_le_of_le_one_right (Real.rpow_nonneg he.le _) (Real.rpow_le_one he.le he₁ (by norm_num))
  set η' := C * u.eps ^ (1 / 2 : ℝ) + η with hη'def
  have hη'₀ : 0 ≤ η' := by positivity
  have hκη' : κ ^ 2 * η' ≤ 2 * τ := by
    have h₃ := mul_le_mul_of_nonneg_left hhalf hC
    have h₄ : κ ^ 2 * η' = C * (κ ^ 2 * u.eps ^ (1 / 2 : ℝ)) + κ ^ 2 * η := by rw [hη'def]; ring
    linarith only [h₃, h₄, e₁, hκη]
  have hleadG := (hlead.add (leading_empty hE fun x ↦ outerPhaseWaveAt u.radius u.eps
    (outerPhaseExpandTerm u.radius (H.outerPhaseInwardProfile u x))
      (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseInwardPhase u x))
        (0, κ, (n : Space)))).congr hG
  rw [add_zero] at hleadG
  set g₁ := deriv (H.radialPotential u) κ
  set g₂ := deriv (deriv (H.radialPotential u)) κ
  -- The decay of the waves.
  obtain ⟨δ, hδ₀, hδ, hseen⟩ : ∃ δ ≥ (0 : ℝ), κ ^ 2 * δ ≤ 2 ∧ H.OuterPhaseExpandSeen u κ δ n := by
    rcases le_total 1 κ with h | h
    · exact ⟨_, Real.exp_nonneg _, (outerPhase_sq_mul_decay_le hΛ₁ h).trans one_le_two,
        H.outerPhaseExpandSeen_damping u n h⟩
    · refine ⟨1, zero_le_one, ?_, H.outerPhaseExpandSeen_one u n (by linarith only [hκ, hsq])⟩
      have := pow_le_one₀ hκp.le h (n := 2)
      linarith only [this]
  have hactive := (hwaves δ hδ₀ hseen).mono_const (one_pos.trans_le one_le_outerPhaseExpandConst) hc' hΛ₀
    hN₀ hδ₀
  have hκκ : κ ≤ 2 * κ ^ 2 := by nlinarith only [hκ₀]
  refine ⟨s, δ, g₁, g₂ + b, 4, η', 9 * τ, 2 * τ, hη'₀, by positivity,
    ⟨hactive, hleadG, hδ₀, hδ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- The velocity.
    have h₃ := hleadG.radial_first
    set G₁ := fderiv ℝ (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc) (0, κ, (n : Space)) (0, 1, 0)
    change |κ * (2 * G₁) - 1| ≤ _
    have h₄ : κ * (2 * G₁) - 1 = (2 * κ * g₁ - 1) + 2 * κ * (G₁ - g₁) := by ring
    rw [h₄]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * κ)]
    have h₅ : 2 * κ * |G₁ - g₁| ≤ 2 * κ * η' := mul_le_mul_of_nonneg_left h₃ (by positivity)
    have h₆ : κ * η' ≤ 2 * κ ^ 2 * η' := mul_le_mul_of_nonneg_right hκκ hη'₀
    linarith only [h₁, h₅, h₆, hκη']
  · linarith only [(abs_le.mp h₂).1, hb]
  · rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h₂).1, (abs_le.mp h₂).2, hb, hb', hτ₁]
  · linarith only [hτ₁]
  · -- The budget.
    have h₃ : 8 * u.eps * N * (c ^ 3 * (Λ : ℝ) ^ 4 * (κ ^ 2 + 2 * κ) * ((1 + 2 * K₂) * K₂)) ≤ ηs / 4 := by
      have h₄ : κ ^ 2 + 2 * κ ≤ 5 * κ ^ 2 := by linarith only [hκκ]
      have h₅ : κ ^ 2 * u.eps ≤ u.eps ^ (1 / 4 : ℝ) := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)) hhalf
        calc u.eps = u.eps ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
      have h₆ : 0 ≤ 8 * u.eps * N * (c ^ 3 * (Λ : ℝ) ^ 4 * ((1 + 2 * K₂) * K₂)) := by positivity
      calc _ = 8 * u.eps * N * (c ^ 3 * (Λ : ℝ) ^ 4 * ((1 + 2 * K₂) * K₂)) * (κ ^ 2 + 2 * κ) := by ring
        _ ≤ 8 * u.eps * N * (c ^ 3 * (Λ : ℝ) ^ 4 * ((1 + 2 * K₂) * K₂)) * (5 * κ ^ 2) :=
            mul_le_mul_of_nonneg_left h₄ h₆
        _ = A * (κ ^ 2 * u.eps) := by
            simp only [A]
            ring
        _ ≤ A * u.eps ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h₅ hA
        _ ≤ _ := e₂.le
    have h₄ : 2 * (9 * τ) * (4 + 16 * c ^ 2 + 2 * κ ^ 2 * η') ≤ 18 * τ * (21 * c ^ 2) := by
      have h₅ : 4 + 16 * c ^ 2 + 2 * κ ^ 2 * η' ≤ 21 * c ^ 2 := by linarith only [hκη', hτ₁, hc₂]
      have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 18 * τ by positivity)
      linarith only [h₆]
    have h₅ : τ ≤ c ^ 2 * τ := le_mul_of_one_le_left hτ.le hc₂
    linarith only [h₃, h₄, h₅, hκη', hcτ, hηs]

/-- The first inequality of (2.11) on the inward side for the actual histories. For all small `ε`,
depending on the history, and `1 - ε² ≤ κ ≤ K`: a profile `Gc` which on the orbit of the clock
through `θ` is near the point the tapered inward potential plus a profile `E` with `κ² |∂_κ E| ≤ a
ε`, `a ≥ 0`, satisfies `(κ - 1 / R)₊ ≤ (32 c + 4 a + 20) ε` with `c = 491520³`, if `R ≥ 1 / (2 κ)`
at the point. The history has `N ≥ 56033280`, `Λ ≥ 23` and `ℓ > 0`. The lower bound of `R` and the
bound of `E` are hypotheses. -/
theorem exists_outerPhase_inward_defect (hN' : 56033280 ≤ N) (hΛ' : 23 ≤ Λ)
    (hℓ : 0 < seedTaperEll N Λ aStar) : ∃ δ₀ > (0 : ℝ),
    ∀ u : H.Index, u.eps < δ₀ → ∀ (Gc : Seed → ℝ) (θ : Angles) (κ : ℝ), 1 - u.eps ^ 2 ≤ κ →
      κ ≤ radialCut u.eps → ∀ (n : UnitSphere) (E : Profile → ℝ) {a : ℝ}, 0 ≤ a →
        DifferentiableAt ℝ E (0, κ, (n : Space)) →
        κ ^ 2 * |fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0)| ≤ a * u.eps →
        (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc =ᶠ[𝓝 (0, κ, (n : Space))]
          fun q ↦ rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q + E q) →
        1 / (2 * κ) ≤ phaseGraphRadial (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc)
          (0, κ, (n : Space)) →
        max (κ - 1 / phaseGraphRadial (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc)
          (0, κ, (n : Space))) 0 ≤ (32 * outerPhaseExpandConst + 4 * a + 20) * u.eps := by
  obtain ⟨K₂, hK₂, hact⟩ := H.exists_outerPhaseInward_active
  obtain ⟨C', hC', hexp⟩ := H.exists_outerPhaseInward_expansion hN'
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let C : ℝ := C' + 4 * N * K₂
  have hC : 0 ≤ C := by positivity
  obtain ⟨C₀, hC₀, h₀⟩ := exists_eventually_seed_wave_radial_log_jet 0 hℓ
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ₁, hδ₁, hrad⟩ := H.exists_outerPhaseExpand_radial hℓ (by norm_num : (0 : ℝ) < 1 / 8)
  have hΛ₁ : (23 : ℝ) ≤ Λ := by exact_mod_cast hΛ'
  have hℓ₀ : 0 ≤ C₀ * seedTaperEll N Λ aStar := mul_nonneg hC₀ hℓ.le
  have hpow (a B : ℝ) (ha : 0 < a) {t : ℝ} (ht : 0 < t) : ∀ᶠ e : ℝ in 𝓝[>] 0, B * e ^ a < t := by
    have h₁ : ContinuousAt (fun e : ℝ ↦ B * e ^ a) 0 :=
      (continuous_const.mul (Real.continuous_rpow_const ha.le)).continuousAt
    have h₂ : (fun e : ℝ ↦ B * e ^ a) 0 < t := by
      beta_reduce
      rwa [Real.zero_rpow ha.ne', mul_zero]
    exact nhdsWithin_le_nhds (h₁.eventually_lt continuousAt_const h₂)
  obtain ⟨δ₂, hδ₂, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((h₀.and ((hpow (1 / 4) (4 * C) (by norm_num) one_pos).and
      (hpow (1 / 4) (2 * (C₀ * seedTaperEll N Λ aStar)) (by norm_num) one_pos))).and
      ((hpow (15 / 8) 1 (by norm_num) one_pos).and
        (hpow 2 (10 * (Λ : ℝ) ^ 2) (by norm_num) one_pos)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro u hu Gc θ κ hκ hκK n E a ha hEd hE hG hR
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  obtain ⟨⟨k₀, e₁, e₂⟩, e₃, e₄⟩ := hs ⟨he, hu.trans_le (min_le_right _ _)⟩
  have e₄' : 10 * (Λ : ℝ) ^ 2 * u.eps ^ 2 < 1 := by
    rw [← Real.rpow_two u.eps]
    exact e₄
  have hsq : u.eps ^ 2 ≤ 1 / (10 * (Λ : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [e₄']
  have hκ₀ : 1 / 2 ≤ κ := by
    have h₁ : 1 / (10 * (Λ : ℝ) ^ 2) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      nlinarith only [hΛ₁]
    linarith only [hκ, hsq, h₁]
  have hκp : 0 < κ := by linarith only [hκ₀]
  have hstart : u.start < κ := by
    have h₁ : u.eps ^ 2 < u.eps ^ (1 / 8 : ℝ) := by
      have h₂ : u.eps ^ 2 = u.eps ^ (15 / 8 : ℝ) * u.eps ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add he, ← Real.rpow_two]
        norm_num
      rw [h₂]
      rw [one_mul] at e₃
      exact mul_lt_of_lt_one_left (Real.rpow_pos_of_pos he _) e₃
    have h₃ : u.start = 1 - u.eps ^ (1 / 8 : ℝ) := rfl
    linarith only [h₁, h₃, hκ]
  obtain ⟨hg, -, -⟩ := hrad u (hu.trans_le (min_le_left _ _)) κ
    ⟨hκ₀, hκK.trans (by linarith only [radialCut_pos he])⟩
  obtain ⟨hterms, hwaves⟩ := hact u θ κ hstart n
  obtain ⟨E₀, hE₀, hE₀', hF⟩ := hexp u θ κ hstart n
  have hhalf : κ ^ 2 * u.eps ^ (1 / 2 : ℝ) ≤ u.eps ^ (1 / 4 : ℝ) := by
    refine (sq_mul_rpow_le he hκp.le hκK).trans ?_
    exact mul_le_of_le_one_right (Real.rpow_nonneg he.le _) (Real.rpow_le_one he.le he₁ (by norm_num))
  have hsplit : u.eps ^ (3 / 2 : ℝ) = u.eps ^ (1 / 2 : ℝ) * u.eps := by
    rw [← Real.rpow_add_one he.ne']
    norm_num
  obtain ⟨δ, hδ₀, hδ, hseen⟩ : ∃ δ ≥ (0 : ℝ), κ ^ 2 * δ ≤ 2 ∧ H.OuterPhaseExpandSeen u κ δ n := by
    rcases le_total 1 κ with h | h
    · exact ⟨_, Real.exp_nonneg _, (outerPhase_sq_mul_decay_le hΛ₁ h).trans one_le_two,
        H.outerPhaseExpandSeen_damping u n h⟩
    · refine ⟨1, zero_le_one, ?_, H.outerPhaseExpandSeen_one u n (by linarith only [hκ, hsq])⟩
      have := pow_le_one₀ hκp.le h (n := 2)
      linarith only [this]
  have hc₀ : (0 : ℝ) ≤ outerPhaseExpandConst := zero_le_one.trans one_le_outerPhaseExpandConst
  have hfine₀ := abs_outerPhase_radial_sub_le he (by linarith only [hΛ₁]) hN₀ hc₀ hδ₀ hK₂
    (hg.differentiableAt (by simp)) hterms (hwaves δ hδ₀ hseen).waves
      (hE₀.regular.differentiableAt (by simp)) hE₀' hF
  set G₁ := fderiv ℝ (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc) (0, κ, (n : Space)) (0, 1, 0)
  set T₁ := fderiv ℝ (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u)) (0, κ, (n : Space)) (0, 1, 0)
  set E₁ := fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0)
  set g₁ := deriv (H.radialPotential u) κ
  have hreg : DifferentiableAt ℝ (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u))
      (0, κ, (n : Space)) :=
    ((outerPhaseLeading_of_expansion (H.packet u).radius_ge_one he he₁ hK₂ (hg.of_le (by simp)) hterms
      (leading_empty hE₀ fun _ ↦ (⟨0, 0, 0, 0, 0⟩ : OuterPhaseWave)) hF).regular).differentiableAt
        (by simp)
  have hG₁ : G₁ = T₁ + E₁ := by
    change fderiv ℝ _ _ _ = _
    rw [hG.fderiv_eq, fderiv_fun_add hreg hEd, add_apply]
  have hfine : |T₁ - g₁| ≤ 4 * outerPhaseExpandConst * δ * u.eps + C * u.eps ^ (3 / 2 : ℝ) := by
    refine hfine₀.trans ?_
    have h₁ : u.eps ^ 2 ≤ u.eps ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4 * N * K₂ by positivity)
    have h₃ : C * u.eps ^ (3 / 2 : ℝ) = C' * u.eps ^ (3 / 2 : ℝ) +
        4 * N * K₂ * u.eps ^ (3 / 2 : ℝ) := by
      simp only [C]
      ring
    linarith only [h₂, h₃]
  -- The radial background.
  have hradial : κ * (2 * κ * g₁ - 1) ≤ 1 * u.eps := by
    have hα := (H.scales u).alpha_pos
    have hL : 0 < u.eps ^ 2 * seedTaperEll N Λ aStar := mul_pos (pow_pos he 2) hℓ
    have b₀ : |κ * H.radialVelocity u κ - 1| ≤ C₀ * (u.eps ^ 2 * seedTaperEll N Λ aStar * κ) :=
      k₀ u.alpha hα (H.scales u).alpha_lt (H.scales u).round (H.scales u).log_round (H.slope u)
        (H.slope_smooth u).1 (H.slope_ode u) (H.slope_compare u) κ
          ⟨hκ₀, hκK.trans (by linarith only [radialCut_pos he])⟩
    have h₂ : g₁ = H.radialVelocity u κ / 2 :=
      (hasDerivAt_inwardRadialPotential hα hL (H.slope_smooth u).1 hκp).deriv
    have h₃ : 2 * κ * g₁ - 1 = κ * H.radialVelocity u κ - 1 := by rw [h₂]; ring
    have h₄ : κ * (2 * κ * g₁ - 1) ≤ κ * (C₀ * (u.eps ^ 2 * seedTaperEll N Λ aStar * κ)) := by
      rw [h₃]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans b₀) hκp.le
    refine h₄.trans ?_
    have h₅ : κ ^ 2 * u.eps ≤ u.eps ^ (1 / 4 : ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)) hhalf
      calc u.eps = u.eps ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
    have h₆ : C₀ * seedTaperEll N Λ aStar * (κ ^ 2 * u.eps) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left h₅ hℓ₀).trans ?_
      have : 0 ≤ C₀ * seedTaperEll N Λ aStar * u.eps ^ (1 / 4 : ℝ) :=
        mul_nonneg hℓ₀ (Real.rpow_nonneg he.le _)
      linarith only [e₂, this]
    calc _ = C₀ * seedTaperEll N Λ aStar * (κ ^ 2 * u.eps) * u.eps := by ring
      _ ≤ 1 * u.eps := mul_le_mul_of_nonneg_right h₆ he.le
  -- The remainder.
  have hrest : κ ^ 2 * (C * u.eps ^ (3 / 2 : ℝ)) ≤ u.eps / 4 := by
    rw [hsplit]
    calc _ = C * (κ ^ 2 * u.eps ^ (1 / 2 : ℝ)) * u.eps := by ring
      _ ≤ 1 / 4 * u.eps := by
          refine mul_le_mul_of_nonneg_right ?_ he.le
          have := mul_le_mul_of_nonneg_left hhalf hC
          linarith only [this, e₁]
      _ = _ := by ring
  refine outerPhase_coefficient_far hκp hR ?_ ?_
  · have := one_le_outerPhaseExpandConst
    exact mul_nonneg (by linarith only [this, ha]) he.le
  · rw [le_div_iff₀ (by positivity)]
    change (κ * (2 * G₁) - 1) * (2 * κ) ≤ _
    have h₁ := (abs_le.mp hfine).2
    have h₂ : κ ^ 2 * (T₁ - g₁) ≤ κ ^ 2 * (4 * outerPhaseExpandConst * δ * u.eps + C * u.eps ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg κ)
    have h₃ : κ ^ 2 * E₁ ≤ a * u.eps := (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg κ)).trans hE
    have h₄ : κ ^ 2 * δ * (4 * outerPhaseExpandConst * u.eps) ≤ 2 * (4 * outerPhaseExpandConst * u.eps) :=
      mul_le_mul_of_nonneg_right hδ (by positivity)
    rw [hG₁]
    linarith only [h₂, h₃, h₄, hrest, hradial, he]

end SeedTaperHistory

end NLW
