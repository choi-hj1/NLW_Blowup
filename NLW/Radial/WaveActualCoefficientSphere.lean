module

public import NLW.Radial.WaveActualCoefficientPoint

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large coefficient at the points of the sphere

Lemma 6.2. At the points of the sphere with `1 - ε^(1/8) < κ ≤ K` the derivatives of the large
coefficient `χ (1/R_b - 1/R^app)` in the variables `(x, R y, θ)` are of order `ε`, and its
derivative in `x` is given by the second derivative of the leading fast coefficient of the chart up
to an error of order `ε^(3/2)`. These are consequences of the assumed bounds `WaveActualBudget` and
`WaveActualLayer`, for all small `ε`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cover" => (ℝ × ℝ) × ℝ × Space

/-- The velocity `2 ∂_κ (χ_K U)` of a correction `U` of the radial background, tapered to zero at
`κ = K / 2`, in the variables `(x, R y, θ)`. -/
@[expose] noncomputable def waveActualVelocity (ε R K : ℝ) (U : Cover → ℝ)
    (w : InwardSpherePoint) : ℝ :=
  2 * ε⁻¹ * waveActualRadial (fun w => inwardRadialCutoff (waveActualKappa ε w / K) *
    U (waveActualCover ε R w)) w

/-- The large coefficient `χ (1/R_b - 1/R^app)` in the variables `(x, R y, θ)`, where `R^app` is the
velocity of the radial background with the tapered correction `U`. -/
@[expose] noncomputable def waveActualScaled (ε α L : ℝ) (v : ℝ → ℝ) (R K : ℝ) (U : Cover → ℝ) :
    InwardSpherePoint → ℝ :=
  waveActualLarge (fun w => waveActualLeft ε (waveActualKappa ε w)) (waveActualBase α L v ε)
    (waveActualVelocity ε R K U)

theorem WaveActualLocal.mono {m r : ℕ} {A A' ε D₁ β : ℝ} {T h c Q : InwardSpherePoint → ℝ}
    {f : ℕ → InwardSpherePoint → ℝ} {z : InwardSpherePoint}
    (H : WaveActualLocal m r A ε D₁ β T h c Q f z) (hA : A ≤ A') (hε : 0 ≤ ε) (hD : 0 ≤ D₁)
    (hβ : 0 ≤ β) : WaveActualLocal m r A' ε D₁ β T h c Q f z :=
  { taper := H.taper.mono hA
    taper_radial := H.taper_radial.mono (mul_le_mul_of_nonneg_right hA hε)
    slow := H.slow.mono (mul_le_mul_of_nonneg_right hA (by positivity))
    slow_radial := H.slow_radial.mono (mul_le_mul_of_nonneg_right hA (by positivity))
    cutoff := H.cutoff.mono hA
    cutoff_radial := H.cutoff_radial
    layer := H.layer.mono (mul_le_mul_of_nonneg_right hA (by positivity))
    fast := fun j hj => (H.fast j hj).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA hβ) (by positivity)) }

/-- The powers of `ε` in the error of the reciprocal expansion. -/
theorem eventually_waveActualError_le (ℓ : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    waveActualError ε (radialCut ε) (ε ^ (-1 / 128 : ℝ)) (ε ^ 2 * ℓ) ≤ ε ^ (3 / 2 : ℝ) := by
  have hpow (p : ℝ) (hp : 0 < p) :
      Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
  have h := (((hpow (3 / 8) (by norm_num)).add (hpow (13 / 32) (by norm_num))).add
      ((hpow (45 / 32) (by norm_num)).mul_const ℓ)).add (hpow (23 / 16) (by norm_num))
  simp only [zero_add, zero_mul] at h
  filter_upwards [self_mem_nhdsWithin, h.eventually (Iio_mem_nhds one_pos)] with ε hε hb
  have hε : 0 < ε := hε
  have hb : ε ^ (3 / 8 : ℝ) + ε ^ (13 / 32 : ℝ) + ε ^ (45 / 32 : ℝ) * ℓ +
    ε ^ (23 / 16 : ℝ) < 1 := hb
  have e₁ (n : ℕ) (p : ℝ) : (ε ^ p) ^ n = ε ^ (p * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  have h₁ : ε ^ 2 * radialCut ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 8 =
      ε ^ (3 / 2 : ℝ) * ε ^ (3 / 8 : ℝ) := by
    rw [radialCut, e₁, e₁, ← Real.rpow_natCast ε 2, ← Real.rpow_add hε, ← Real.rpow_add hε,
      ← Real.rpow_add hε]
    norm_num
  have h₂ : ε ^ 2 * radialCut ε ^ 3 = ε ^ (3 / 2 : ℝ) * ε ^ (13 / 32 : ℝ) := by
    rw [radialCut, e₁, ← Real.rpow_natCast ε 2, ← Real.rpow_add hε, ← Real.rpow_add hε]
    norm_num
  have h₃ : ε * (ε ^ 2 * ℓ) * radialCut ε ^ 3 = ε ^ (3 / 2 : ℝ) * (ε ^ (45 / 32 : ℝ) * ℓ) := by
    have h₄ : ε * ε ^ 2 * radialCut ε ^ 3 = ε ^ (3 / 2 : ℝ) * ε ^ (45 / 32 : ℝ) := by
      rw [← pow_succ', radialCut, e₁, ← Real.rpow_natCast ε 3, ← Real.rpow_add hε,
        ← Real.rpow_add hε]
      norm_num
    linear_combination ℓ * h₄
  have h₄ : ε ^ 3 * radialCut ε ^ 2 = ε ^ (3 / 2 : ℝ) * ε ^ (23 / 16 : ℝ) := by
    rw [radialCut, e₁, ← Real.rpow_natCast ε 3, ← Real.rpow_add hε, ← Real.rpow_add hε]
    norm_num
  rw [waveActualError, h₁, h₂, h₃, h₄, ← mul_add, ← mul_add, ← mul_add]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hε.le _) hb.le

/-- Lemma 6.2 and (5.7) at the points of the sphere with `1 - ε^(1/8) < κ ≤ K`. For the correction
by an inward stage with the bounds `WaveActualBudget` and a layer with the bounds `WaveActualLayer`,
the derivatives of order at most `m` of the large coefficient in the variables `(x, R y, θ)` are at
most `C ε`. Its derivative in `x` is `ε χ κ² c χ_K (2 ∂ₓ² f₀)` up to `C ε^(3/2)`, where `c` and `f₀`
are the cutoff and the leading fast coefficient of the chart at this point, or zero. The constant
`C` is chosen before `ℓ`, and it depends on `m`, the largest stage, the labels and `B` only. -/
theorem exists_eventually_waveActualScaled {N Λ : ℕ} (A : IncidentLabels N Λ) (m M : ℕ)
    (hm : 1 ≤ m) {B : ℝ} (hB : 0 ≤ B) : ∃ C ≥ (0 : ℝ), ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      |Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε| ≤ α → ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
    ∀ {a aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {r : ℕ}, r ≤ M →
      ∀ {R : ℝ} {Q : Cover → ℝ}, ∀ hD : 1 ≤ D, R * ε = J → a = 1 - ε ^ (1 / 8 : ℝ) →
      WaveActualBudget (m + 2) r B ε P S → WaveActualLayer (m + 1) B ε R (radialCut ε) Q →
      ∀ {w : InwardSpherePoint}, ‖w.2.1‖ = R → a < waveActualKappa ε w →
        waveActualKappa ε w ≤ radialCut ε →
        WaveActualJet m (waveActualScaled ε α (ε ^ 2 * ℓ) v R (radialCut ε)
          (seedInwardCorrection P S A r ε + Q)) w (C * ε) ∧
        ∃ c f, WaveActualChart P S A (zero_lt_one.trans_le hD) ε w c f ∧
          |waveActualRadial (waveActualScaled ε α (ε ^ 2 * ℓ) v R (radialCut ε)
            (seedInwardCorrection P S A r ε + Q)) w -
              ε * (waveActualLeft ε (waveActualKappa ε w) * waveActualKappa ε w ^ 2 *
                (c w * inwardRadialCutoff (waveActualKappa ε w / radialCut ε) *
                  (2 * waveActualRadial (waveActualRadial (f 0)) w)))| ≤ C * ε ^ (3 / 2 : ℝ) := by
  obtain ⟨A₁, hA₁, h₁⟩ := exists_waveActualLocal A m M hB
  obtain ⟨A₂, hA₂, h₂⟩ := exists_waveActual_cutoff_jets m
  obtain ⟨A₃, hA₃, h₃⟩ := exists_eventually_waveActualBase_jets m
  let A₀ : ℝ := A₁ + A₂ + A₃
  have l₁ : A₁ ≤ A₀ := by change A₁ ≤ A₁ + A₂ + A₃; linarith only [hA₂, hA₃]
  have l₂ : A₂ ≤ A₀ := by change A₂ ≤ A₁ + A₂ + A₃; linarith only [hA₁, hA₃]
  have l₃ : A₃ ≤ A₀ := by change A₃ ≤ A₁ + A₂ + A₃; linarith only [hA₁, hA₂]
  have hA₀ : 1 ≤ A₀ := hA₁.trans l₁
  choose C hC A' hA' h₄ using fun r : ℕ => exists_waveActual_local m r hm hA₀
  let C₀ : ℝ := ∑ r ∈ Finset.range (M + 1), C r
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun r _ => hC r
  have hCr (r : ℕ) (hr : r ≤ M) : C r ≤ C₀ :=
    Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range_succ_iff.2 hr)
  refine ⟨2 * C₀, by positivity, fun ℓ hℓ => ?_⟩
  filter_upwards [self_mem_nhdsWithin, h₃ ℓ hℓ, eventually_waveActualError_le ℓ,
    (eventually_all_finset (Finset.range (M + 1))).2 fun r _ =>
      eventually_seed_wave_budget_small m (A' r) ℓ,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256))]
    with ε hε hbase herr hbud hε₂
  intro α hα hα₂ hround hlog v hv a aStar J D d P S r hr R Q hD hRJ haε H HQ w hw hκ hκK
  have hε : 0 < ε := hε
  have hε₂ : ε < 1 / 256 := hε₂
  have hε₁ : ε ≤ 1 := hε₂.le.trans (by norm_num)
  have hK : 1 ≤ radialCut ε :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hD₁ : 1 ≤ ε ^ (-1 / 128 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  obtain ⟨hsmall, hsmall'⟩ := hbud r (Finset.mem_range_succ_iff.2 hr)
  have ha : 1 / 2 ≤ a := by
    have h₅ : ε ^ (1 / 8 : ℝ) ≤ (1 / 256 : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow hε.le hε₂.le (by norm_num)
    have h₆ : (1 / 256 : ℝ) ^ (1 / 8 : ℝ) = 1 / 2 := by
      rw [show (1 / 256 : ℝ) = (1 / 2) ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h₆] at h₅
    linarith only [h₅, haε]
  have hκ₂ : 1 / 2 ≤ waveActualKappa ε w := ha.trans hκ.le
  have hκ₀ : 0 < waveActualKappa ε w := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ₂
  obtain ⟨c, f, hc, hloc, heq⟩ := h₁ P S hr hε hε₁ hD hK hRJ haε hsmall H HQ hw hκ hκK
  obtain ⟨hχ, hχ', -, -⟩ := h₂ hε hε₁ hK w
  obtain ⟨hr₁, hr₂⟩ := hbase α hα hα₂ hround hlog v hv w hκ₂ hκK
  have hη : 0 ≤ ε ^ (7 / 8 : ℝ) := Real.rpow_nonneg hε.le _
  have hfac : WaveActualFactors m A₀ ε (radialCut ε) (ε ^ 2 * ℓ)
      (fun w => waveActualLeft ε (waveActualKappa ε w)) (waveActualBase α (ε ^ 2 * ℓ) v ε) w :=
    { left := hχ.mono l₂
      left_radial := hχ'.trans (mul_le_mul_of_nonneg_right l₂ hη)
      ratio := hr₁.mono (mul_le_mul_of_nonneg_right l₃
        (mul_nonneg (by positivity) (zero_le_one.trans hK)))
      smooth := hr₂ }
  have hβ₀ : 0 ≤ ((1 + waveActualKappa ε w) ^ 2)⁻¹ := by positivity
  have hβ : ((1 + waveActualKappa ε w) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right hκ₀.le))
  have hβκ : ((1 + waveActualKappa ε w) ^ 2)⁻¹ * waveActualKappa ε w ^ 2 ≤ 1 := by
    rw [inv_mul_le_one₀ (by positivity)]
    exact pow_le_pow_left₀ hκ₀.le (le_add_of_nonneg_left zero_le_one) 2
  have hV : waveActualVelocity ε R (radialCut ε) (seedInwardCorrection P S A r ε + Q) =ᶠ[𝓝 w]
      fun w => 2 * ε⁻¹ * waveActualRadial (waveActualCorrection r ε
        (fun w => inwardRadialCutoff (waveActualKappa ε w / radialCut ε))
        (fun w => S.physicalSlow P r ε (waveActualPhysical ε w)) c
        (fun w => Q (waveActualCover ε R w)) f) w := by
    filter_upwards [waveActualRadial_congr heq] with u hu
    rw [waveActualVelocity, hu]
  obtain ⟨h₅, h₆⟩ := h₄ r hε hε₁ hK (by positivity) hD₁ hsmall hsmall' hβ hβκ hκ₂ hκK
    (hloc.mono l₁ hε.le (zero_le_one.trans hD₁) hβ₀) hfac hV
  have p₁ : ε ^ (3 / 2 : ℝ) ≤ ε := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have p₂ : ε * ε ^ (7 / 8 : ℝ) ≤ ε ^ (3 / 2 : ℝ) := by
    calc
      _ = ε ^ (1 : ℝ) * ε ^ (7 / 8 : ℝ) := by rw [Real.rpow_one]
      _ = ε ^ (1 + 7 / 8 : ℝ) := (Real.rpow_add hε _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have p₃ : 0 ≤ ε ^ (3 / 2 : ℝ) := Real.rpow_nonneg hε.le _
  refine ⟨h₅.mono ?_, c, f, hc, h₆.trans ?_⟩
  · calc
      _ ≤ C₀ * (ε + ε) := mul_le_mul (hCr r hr) (add_le_add_right (herr.trans p₁) ε)
        (h₅.nonneg |> fun h => by
          have : 0 ≤ waveActualError ε (radialCut ε) (ε ^ (-1 / 128 : ℝ)) (ε ^ 2 * ℓ) := by
            unfold waveActualError
            have := zero_le_one.trans hK
            positivity
          positivity) hC₀
      _ = _ := by ring
  · calc
      _ ≤ C₀ * (ε ^ (3 / 2 : ℝ) + ε ^ (3 / 2 : ℝ)) := by
        have h₇ : 0 ≤ waveActualError ε (radialCut ε) (ε ^ (-1 / 128 : ℝ)) (ε ^ 2 * ℓ) := by
          unfold waveActualError
          have := zero_le_one.trans hK
          positivity
        exact mul_le_mul (hCr r hr) (add_le_add p₂ herr) (by positivity) hC₀
      _ = _ := by ring

end NLW
