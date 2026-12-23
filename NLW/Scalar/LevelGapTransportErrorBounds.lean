module

public import NLW.Scalar.LevelGapRealizedRows
public import NLW.Scalar.LevelGapDriftSlowBound
public import NLW.Scalar.LevelGapDriftEnvelope

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Transport, lower-source and differentiated-weight costs at a level gap

Proof of Lemma 9.4 (scalar level gap). The absorption theorem
`integral_scheduled_gap_signed_annular_squares_le_of_absorbed` consumes, for each of the five error
parts of the signed density, a pointwise bound by a small multiple of the principal square plus a
stage budget times the source density. This module produces such bounds from the realized projection
and separated costs `exists_realized_level_gap_insertion_remainder_costs`: any pairing which costs
projected row mass plus a separated row mass with a high scale power is paid by the source density,
with a stage budget depending only on the level and on the active count.

Caveats. Lower-source estimates are not proved here: only the transport-commutator and
differentiated-weight costs and the pairing lemmas are. Also, the budget `D` is chosen after the
schedule parameters `h`, `δ` are fixed, so it may depend on them. -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- An order-zero annular entry, identified almost everywhere with its Weyl
operator, pays projected row mass plus a separated mass of any order. -/
theorem level_gap_order_zero_entry_pairing_le
    {μ : Measure Space} [SFinite μ] {H K C : ℝ} (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C)
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hA : Measurable A)
    (hi : Integrable A μ) (hb : ∀ z y, ‖q z y‖ ≤ A z)
    (hs : ∀ z y, q z y ≠ 0 → y ∈ annularBand H K C)
    (n : ℕ) (hn : Integrable (fun z ↦ ‖z‖ ^ n * A z) μ)
    (Q : L² →L[ℂ] L²) (hQ : ∀ u : L², Q u =ᵐ[volume] weylFourierOp μ q u) (u v : L²) :
    ‖inner ℂ v (Q u)‖ ≤
      ((∫ z, A z ∂μ) / 2) *
        (‖levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C) v‖ ^ 2 +
          ‖levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C) u‖ ^ 2) +
      ((K / (2 * C))⁻¹ ^ n * (∫ z, ‖z‖ ^ n * A z ∂μ) * H ^ n / 2) *
        (‖v‖ ^ 2 + ‖u‖ ^ 2) := by
  obtain ⟨R, hR, hbound⟩ :=
    exists_level_gap_order_zero_annular_pairing hH hK hC hq hA hi hb hs n hn
  have he : Q u = R u := Lp.ext ((hQ u).trans (hR u).symm)
  rw [he]
  refine (hbound u v).trans_eq ?_
  ring

/-- The separated clause of the realized costs, applied to a scalar multiple
of the identity, pays the full row mass with a high scale power. -/
theorem level_gap_rows_separated_sq_le {z : GapL²} {H F Dext ρ : ℝ} {N : ℕ}
    (hH : 0 < H)
    (hsep : ∀ (θ : ℝ) (_hθ : θ ∈ Icc (0 : ℝ) 1) (E₁ E₂ : L² →L[ℂ] L²) {L : ℝ}, 0 ≤ L →
      ‖E₁‖ ≤ L * H ^ N → ‖E₂‖ ≤ L * H ^ N →
      ‖(θ * Real.exp (-F)) • (E₁ (T z.fst) - E₂ (T z.snd))‖ ^ 2 ≤ (Dext * L ^ 2) * ρ) :
    Real.exp (-F) ^ 2 * (H ^ N) ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ 2 * Dext * ρ := by
  let E : L² →L[ℂ] L² := ((H ^ N : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L²
  have hHN : 0 ≤ H ^ N := pow_nonneg hH.le N
  have hE : ‖E‖ ≤ 1 * H ^ N := by
    refine (norm_smul_le ((H ^ N : ℝ) : ℂ) (ContinuousLinearMap.id ℂ L²)).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hHN, one_mul]
    exact mul_le_of_le_one_right hHN ContinuousLinearMap.norm_id_le
  have h0 : ‖(0 : L² →L[ℂ] L²)‖ ≤ 1 * H ^ N := by
    rw [norm_zero]
    positivity
  have hθ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h₁ := hsep 1 hθ E 0 zero_le_one hE h0
  have h₂ := hsep 1 hθ 0 E zero_le_one h0 hE
  have hn (u : L²) : ‖E (T u)‖ = H ^ N * ‖u‖ := by
    change ‖((H ^ N : ℝ) : ℂ) • T u‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hHN, LinearIsometryEquiv.norm_map]
  have he : 0 ≤ Real.exp (-F) := (Real.exp_pos _).le
  change ‖(1 * Real.exp (-F)) • (E (T z.fst) - 0)‖ ^ 2 ≤ _ at h₁
  change ‖(1 * Real.exp (-F)) • (0 - E (T z.snd))‖ ^ 2 ≤ _ at h₂
  rw [sub_zero, one_mul, norm_smul, hn, Real.norm_of_nonneg he] at h₁
  rw [zero_sub, one_mul, norm_smul, norm_neg, hn, Real.norm_of_nonneg he] at h₂
  calc
    _ = (Real.exp (-F) * (H ^ N * ‖z.fst‖)) ^ 2 + (Real.exp (-F) * (H ^ N * ‖z.snd‖)) ^ 2 := by
      ring
    _ ≤ Dext * 1 ^ 2 * ρ + Dext * 1 ^ 2 * ρ := add_le_add h₁ h₂
    _ = 2 * Dext * ρ := by ring

/-- Scalar bookkeeping: a pairing bounded by projected row mass and by a
separated row mass with a squared scale power is paid by the two realized
costs. The factor `hq` is the quarter scale weight, at most one. -/
theorem level_gap_projected_separated_cost_le
    {E hq Hk g₁ g₂ s₁ s₂ B₀ B₁ b₀ b₁ Dc Dx ρ x : ℝ}
    (hE : 0 ≤ E) (hq0 : 0 ≤ hq) (hq1 : hq ≤ 1) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hB₀ : 0 ≤ B₀) (hB₀' : B₀ ≤ b₀) (hB₁ : 0 ≤ B₁) (hb₁ : 0 ≤ b₁)
    (hB₁' : B₁ ≤ b₁ * Hk ^ 2)
    (hx : |x| ≤ 4 * B₀ * (g₁ ^ 2 + g₂ ^ 2) + 4 * B₁ * (s₁ ^ 2 + s₂ ^ 2))
    (hloc : E * hq * (g₁ + g₂) ^ 2 ≤ Dc * ρ)
    (hsep : E * Hk ^ 2 * (s₁ ^ 2 + s₂ ^ 2) ≤ 2 * Dx * ρ) :
    E * hq * |x| ≤ (4 * b₀ * Dc + 8 * b₁ * Dx) * ρ := by
  have hG : g₁ ^ 2 + g₂ ^ 2 ≤ (g₁ + g₂) ^ 2 := by nlinarith only [mul_nonneg hg₁ hg₂]
  have hS : 0 ≤ s₁ ^ 2 + s₂ ^ 2 := by positivity
  have hEq : 0 ≤ E * hq := mul_nonneg hE hq0
  have h1 : E * hq * (g₁ ^ 2 + g₂ ^ 2) ≤ Dc * ρ :=
    (mul_le_mul_of_nonneg_left hG hEq).trans hloc
  have hDc : 0 ≤ Dc * ρ := (by positivity : 0 ≤ E * hq * (g₁ ^ 2 + g₂ ^ 2)).trans h1
  have h2 : B₀ * (E * hq * (g₁ ^ 2 + g₂ ^ 2)) ≤ b₀ * (Dc * ρ) :=
    mul_le_mul hB₀' h1 (by positivity) (hB₀.trans hB₀')
  have hES : 0 ≤ E * (s₁ ^ 2 + s₂ ^ 2) := mul_nonneg hE hS
  have h3 : B₁ * (hq * (E * (s₁ ^ 2 + s₂ ^ 2))) ≤ b₁ * (2 * Dx * ρ) :=
    calc
      _ ≤ B₁ * (E * (s₁ ^ 2 + s₂ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hES hq1) hB₁
      _ ≤ (b₁ * Hk ^ 2) * (E * (s₁ ^ 2 + s₂ ^ 2)) := mul_le_mul_of_nonneg_right hB₁' hES
      _ = b₁ * (E * Hk ^ 2 * (s₁ ^ 2 + s₂ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsep hb₁
  calc
    _ ≤ E * hq * (4 * B₀ * (g₁ ^ 2 + g₂ ^ 2) + 4 * B₁ * (s₁ ^ 2 + s₂ ^ 2)) :=
      mul_le_mul_of_nonneg_left hx hEq
    _ = 4 * (B₀ * (E * hq * (g₁ ^ 2 + g₂ ^ 2))) + 4 * (B₁ * (hq * (E * (s₁ ^ 2 + s₂ ^ 2)))) := by
      ring
    _ ≤ 4 * (b₀ * (Dc * ρ)) + 4 * (b₁ * (2 * Dx * ρ)) := by linarith only [h2, h3]
    _ = _ := by ring

/-- The order-zero Weyl block of an annular family pays projected and
separated row mass, with the moment order `2 m + 5` converted into the
scale power `H ^ m` by the high moment bound. -/
theorem level_gap_annular_block_pairing_le
    {H K C c₀ cm : ℝ} (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C) (m : ℕ)
    (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²) (q : Fin 2 → Fin 2 → Space → Space → ℂ)
    {A : Space → ℝ} (hQ : ∀ k l v, Q k l v =ᵐ[volume] weylFourierOp Σ (q k l) v)
    (hqm : ∀ k l, Measurable (Function.uncurry (q k l)))
    (hband : ∀ k l z y, q k l z y ≠ 0 → y ∈ annularBand H K C)
    (hAm : Measurable A) (hb : ∀ k l z y, ‖q k l z y‖ ≤ A z)
    (hi : Integrable A Σ) (hi₀ : (∫ z, A z ∂Σ) ≤ c₀)
    (hn : Integrable (fun z ↦ ‖z‖ ^ (2 * m + 5) * A z) Σ)
    (hn₀ : (∫ z, ‖z‖ ^ (2 * m + 5) * A z ∂Σ) ≤ cm * H⁻¹ ^ (m + 5)) (z : GapL²) :
    let G := enlargedThresholdProjection C H K
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ B₀ ≤ c₀ / 2 ∧ 0 ≤ B₁ ∧
      B₁ ≤ (K / (2 * C))⁻¹ ^ (2 * m + 5) * cm * H ^ m / 2 ∧
      |inner ℝ z (levelGapWeylBlock Q z)| ≤
        4 * B₀ * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) + 4 * B₁ * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
  intro G
  have hA0 (y : Space) : 0 ≤ A y := (norm_nonneg _).trans (hb 0 0 y 0)
  let κ := (K / (2 * C))⁻¹ ^ (2 * m + 5)
  have hκ : 0 ≤ κ := by
    have : 0 < K / (2 * C) := div_pos hK (by linarith)
    positivity
  let B₀ := (∫ z, A z ∂Σ) / 2
  let B₁ := κ * (∫ z, ‖z‖ ^ (2 * m + 5) * A z ∂Σ) * H ^ (2 * m + 5) / 2
  have hentry (k l : Fin 2) (u v : L²) :
      ‖inner ℂ v (Q k l u)‖ ≤
        B₀ * (‖levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C) v‖ ^ 2 +
          ‖levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C) u‖ ^ 2) +
        B₁ * (‖v‖ ^ 2 + ‖u‖ ^ 2) :=
    level_gap_order_zero_entry_pairing_le hH hK hC (hqm k l) hAm hi (hb k l) (hband k l)
      (2 * m + 5) hn (Q k l) (hQ k l) u v
  have hblock := level_gap_weyl_block_quadratic_bound (H := H) (K := K) (C := C)
    (B₀ := B₀) (B₁ := B₁) Q z hentry
  have hI : 0 ≤ ∫ z, ‖z‖ ^ (2 * m + 5) * A z ∂Σ :=
    integral_nonneg fun y ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (hA0 y)
  refine ⟨B₀, B₁, div_nonneg (integral_nonneg hA0) two_pos.le,
    div_le_div_of_nonneg_right hi₀ two_pos.le, by positivity, ?_, hblock⟩
  have hpow : H ^ (2 * m + 5) * H⁻¹ ^ (m + 5) = H ^ m := by
    rw [show 2 * m + 5 = m + (m + 5) by omega, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hH.ne', one_pow, mul_one]
  calc
    B₁ ≤ κ * (cm * H⁻¹ ^ (m + 5)) * H ^ (2 * m + 5) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn₀ hκ) (pow_nonneg hH.le _)) two_pos.le
    _ = κ * cm * H ^ m / 2 := by rw [← hpow]; ring

/-- Proof of Lemma 9.4 (scalar level gap), differentiated weight row. For the actual Hill pair `z`
of a compact adjoint test and an order-zero annular block `Q` (the physical Weyl block of `P` cut
off by `χ`, given through its amplitude envelopes), the differentiated-weight error `W' t * ⟪z, Q
z⟫` is bounded by a stage budget times the scheduled source density, with no principal square (that
is, `ε = 0`). The budget depends only on the level and on the active count. -/
theorem exists_level_gap_differentiated_weight_cost
    {t₀ C h δ : ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) (hExt : ∀ i t y, y ∉ S → B i (t, y) = 0)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀
      (fun t ↦ sourceScheduleScale h δ t ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hH : ∀ t > t₀, sourceScheduleScale h δ t ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    {K : ℕ → ℝ} (hC : 2 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    {A widths : ℕ → ℝ} (hwid : ∀ j, 0 < widths j) (hA : ∀ j, 1 ≤ A j)
    (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop) (γ : ℝ)
    {c₀ : ℝ} {c : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hc : ∀ m, 0 ≤ c m) :
    ∃ D : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ D i n) ∧
      ∀ (i : ℕ) (kernels : ℕ → ST × Space → ℝ) (bphys : ℝ)
        {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ},
      (∀ k l, ContDiff ℝ ∞ (g k l)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)),
        (∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ)) →
        (∀ t y, p₂ (t, y) = (scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
          (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) →
      ∀ (Q : ℝ → Fin 2 → Fin 2 → L² →L[ℂ] L²)
        (q : ℝ → Fin 2 → Fin 2 → Space → Space → ℂ) (E : ℝ → ℕ → Space → ℝ) (t : ℝ),
        t₀ < t → 0 ≤ t → 1 ≤ Real.log (sourceScheduleScale h δ t)⁻¹ →
        (∀ k l v, Q t k l v =ᵐ[volume] weylFourierOp Σ (q t k l) v) →
        (∀ k l, Measurable (Function.uncurry (q t k l))) →
        (∀ k l z y, q t k l z y ≠ 0 →
          y ∈ annularBand (sourceScheduleScale h δ t) (K i) (C / 2)) →
        (∀ m, Measurable (E t m)) →
        (∀ m k l z y, ‖q t k l z y‖ ≤ E t m z) →
        (∀ m, Integrable (E t m) Σ ∧ (∫ z, E t m z ∂Σ) ≤ c₀) →
        (∀ m, Integrable (fun z ↦ ‖z‖ ^ (2 * m + 5) * E t m z) Σ ∧
          (∫ z, ‖z‖ ^ (2 * m + 5) * E t m z ∂Σ) ≤
            c m * (sourceScheduleScale h δ t)⁻¹ ^ (m + 5)) →
        let H := sourceScheduleScale h δ
        let r := levelRamp (A i) (Real.sqrt (A i))
        let F := smoothLevel γ (δ / 32) A widths i
        let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
          spacetimeSchwartzSliceL2 p₂ t)
        let W' := (2 * r t * deriv r t - r t ^ 2 * (2 * deriv F t + δ / 2)) *
          (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ))
        let pairs := physicalLevelTestPairs H A kernels w
        let X := lpNorm (levelWeightedOutput (levelDelayLog h δ t)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs widths K γ h δ C⁻¹ (t, ξ)))
          (pairs 0 t)) 2 volume
        let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs widths K γ h δ C (t, ξ))⁻¹ •
          weightedLevelTestFourier (physicalLevelOperator B g V bphys w) (t, ξ)) 2 volume
        |W' * inner ℝ z (levelGapWeylBlock (Q t) z)| ≤
          D i (delayedLevelCount A hs t) * (H t ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  have hC₁ : 1 ≤ C := one_le_two.trans hC
  have hC₂ : 1 ≤ C / 2 := by linarith
  have hCp : 0 < C := zero_lt_one.trans_le hC₁
  have hKp (j : ℕ) : 0 < K j := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK j))
  have hA₀ (j : ℕ) : 0 ≤ A j := zero_le_one.trans (hA j)
  have hR (j : ℕ) : 1 ≤ Real.sqrt (A j) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (hA j)
  obtain ⟨Dc, Dext, hDc, hDext, hcost⟩ :=
    exists_realized_level_gap_insertion_remainder_costs hS hExt hlow hhigh hH hB hh hh₁ hδ
      hC₁ hK hsep
  choose Dw hDw hwb using fun j ↦
    exists_level_gap_schedule_weight_derivative_bound (A := A) (widths := widths) (γ := γ)
      hh hδ (hR j) j
  let κ (j n : ℕ) : ℝ := (K j / (2 * (C / 2)))⁻¹ ^ (2 * (2 * (2 * n + 20)) + 5)
  have hκ (j n : ℕ) : 0 ≤ κ j n := by
    have : 0 < K j / (2 * (C / 2)) := div_pos (hKp j) (by linarith)
    positivity
  refine ⟨fun j n ↦ Dw j * (4 * (c₀ / 2) * Dc j n +
    8 * (κ j n * c (2 * (2 * n + 20)) / 2) * Dext), fun j n ↦ ?_, ?_⟩
  · have := hκ j n
    have := hc (2 * (2 * n + 20))
    have := hDc j n
    have := (hDw j).le
    positivity
  intro i kernels bphys g V w hg hV hw hwc p₁ p₂ hp₁ hp₂ Q q E t ht₀ ht hlog hQ hqm hband
    hEm hEb hEi hEn H r F z W' pairs X Y
  beta_reduce
  obtain ⟨hloc, hsepc⟩ := hcost hwid hA₀ hs t ht₀ ht hlog γ bphys i i le_rfl kernels hg hV hw
    hwc p₁ p₂ (fun y ↦ hp₁ t y) (fun y ↦ hp₂ t y)
  set n := delayedLevelCount A hs t with hn
  have hHt := hH t ht₀
  have hHp : 0 < H t := hHt.1
  have hsepz := level_gap_rows_separated_sq_le (z := z) (N := 2 * n + 20) hHp hsepc
  let m := 2 * (2 * n + 20)
  obtain ⟨B₀, B₁, hB₀, hB₀', hB₁, hB₁', hblock⟩ := level_gap_annular_block_pairing_le
    (H := H t) (K := K i) (C := C / 2) (c₀ := c₀) (cm := c m) hHp (hKp i) hC₂ m (Q t) (q t)
    (hQ := hQ) hqm hband (hEm m) (hEb m) (hEi m).1 (hEi m).2 (hEn m).1 (hEn m).2 z
  have hq0 : 0 ≤ H t ^ (1 / 2 : ℝ) := Real.rpow_nonneg hHp.le _
  have hq1 : H t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hHp.le hHt.2 (by norm_num)
  have hpow : H t ^ m = (H t ^ (2 * n + 20)) ^ 2 := pow_mul' _ _ _
  have hB₁'' : B₁ ≤ (κ i n * c m / 2) * (H t ^ (2 * n + 20)) ^ 2 := by
    refine hB₁'.trans_eq ?_
    rw [← hpow]
    ring
  have hfin := level_gap_projected_separated_cost_le (E := Real.exp (-F t) ^ 2)
    (by positivity) hq0 hq1 (norm_nonneg _) (norm_nonneg _) hB₀ hB₀' hB₁
    (by have := hκ i n; have := hc m; positivity) hB₁'' hblock hloc hsepz
  have hW : |W'| ≤ Dw i * (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)) := hwb i t
  have hexp : Real.exp (-2 * F t) = Real.exp (-F t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hexp] at hW
  calc
    |W' * inner ℝ z (levelGapWeylBlock (Q t) z)| =
        |W'| * |inner ℝ z (levelGapWeylBlock (Q t) z)| := abs_mul _ _
    _ ≤ Dw i * (Real.exp (-F t) ^ 2 * H t ^ (1 / 2 : ℝ)) *
        |inner ℝ z (levelGapWeylBlock (Q t) z)| :=
      mul_le_mul_of_nonneg_right hW (abs_nonneg _)
    _ = Dw i * (Real.exp (-F t) ^ 2 * H t ^ (1 / 2 : ℝ) *
        |inner ℝ z (levelGapWeylBlock (Q t) z)|) := by ring
    _ ≤ Dw i * ((4 * (c₀ / 2) * Dc i n + 8 * (κ i n * c m / 2) * Dext) *
        (H t ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2))) :=
      mul_le_mul_of_nonneg_left hfin (hDw i).le
    _ = _ := by ring

private theorem ae_fourier_gap_schwartz_slice {f : ST → ℝ} {a : ℝ}
    (p : 𝓢(Space, ℂ)) (hp : ∀ x, p x = (f (a, x) : ℂ)) :
    (T (p.toLp 2 volume) : L²) =ᵐ[volume] (fun ξ ↦ weightedLevelTestFourier f (a, ξ)) := by
  change ((𝓕 (p.toLp 2 volume) : L²) : Space → ℂ) =ᵐ[volume] _
  rw [SchwartzMap.toLp_fourier_eq]
  refine ((𝓕 p : 𝓢(Space, ℂ)).coeFn_toLp two_ne_zero volume).trans ?_
  refine .of_forall fun ξ ↦ ?_
  rw [SchwartzMap.fourier_coe, funext hp]
  rfl

/-- The two source norms of the scheduled density at a time are the
annular-tail norms of the Schwartz displacement, velocity and adjoint
output slices. -/
theorem level_gap_density_norms_eq_annular_tail
    {A widths K : ℕ → ℝ} (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    (hwid : ∀ j, 0 < widths j) (hA : ∀ j, 0 ≤ A j)
    {h δ t γ C c : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (kernels : ℕ → ST × Space → ℝ) (s st U : 𝓢(Space, ℂ))
    (hs₁ : ∀ y, s y = (w (t, y) : ℂ))
    (hst : ∀ y, st y = (physicalLevelTimeDerivative w (t, y) : ℂ))
    (hU : ∀ y, U y = (physicalLevelOperator B g V c w (t, y) : ℂ)) :
    let H := sourceScheduleScale h δ t
    let J := sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs t
    let Δ := fun k ↦ smoothStageIncrement A widths δ k t
    let q := physicalLevelTestPairs (sourceScheduleScale h δ) A kernels w
    lpNorm (levelWeightedOutput (levelDelayLog h δ t)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs widths K γ h δ C⁻¹ (t, ξ)))
      (q 0 t)) 2 volume =
        annularTailX J K Δ (γ * t) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume)) ∧
    lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs widths K γ h δ C (t, ξ))⁻¹ •
      weightedLevelTestFourier (physicalLevelOperator B g V c w) (t, ξ)) 2 volume =
        annularTailY J K Δ (γ * t) C H (T (U.toLp 2 volume)) := by
  intro H J Δ q
  have hsF := ae_fourier_gap_schwartz_slice s hs₁
  have hstF := ae_fourier_gap_schwartz_slice st hst
  have hUF := ae_fourier_gap_schwartz_slice U hU
  have hnorms := physical_gap_scheduled_source_slice_norms (K := K) (width := fun _ ↦ 1)
    (γ := γ) (C := C) (r := 1) (b := c) hs hwid hA hh hh₁ hδ ht hB hg hV hw hwc
  constructor
  · have hsrc := hnorms.2.2.2.1
    have hq₀ : q 0 t = levelIdentityPair H
        (fun ξ ↦ weightedLevelTestFourier w (t, ξ))
        (fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (t, ξ)) :=
      physicalLevelTestPairs_zero_eq_identity (sourceScheduleScale h δ) A kernels w t
    have he := physicalLevelTestPairs_zero_eq_identity (sourceScheduleScale h δ) A
      (levelPhysicalCutoffKernels 1 (sourceScheduleScale h δ) g
        (levelTransitionLo K (fun _ ↦ 1)) (levelTransitionHi K (fun _ ↦ 1))) w t
    rw [hq₀, ← he, hsrc]
    unfold annularTailX
    have h₁ : (fun ξ ↦ annularTailPlus J K Δ (γ * t) C H ξ •
          (japaneseBracket ξ • T (s.toLp 2 volume) ξ))
        =ᵐ[volume] fun ξ ↦ annularTailPlus J K Δ (γ * t) C H ξ •
          (japaneseBracket ξ • weightedLevelTestFourier w (t, ξ)) := by
      filter_upwards [hsF] with ξ hξ
      rw [hξ]
    have h₂ : (fun ξ ↦ annularTailVelocity J K Δ (γ * t) C H ξ • T (st.toLp 2 volume) ξ)
        =ᵐ[volume] fun ξ ↦ annularTailVelocity J K Δ (γ * t) C H ξ •
          weightedLevelTestFourier (physicalLevelTimeDerivative w) (t, ξ) := by
      filter_upwards [hstF] with ξ hξ
      rw [hξ]
    have h₁N := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) h₁.symm)
    have h₂N := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) h₂.symm)
    change lpNorm _ 2 volume = lpNorm _ 2 volume at h₁N h₂N
    change Real.sqrt (lpNorm _ 2 volume ^ 2 + lpNorm _ 2 volume ^ 2) =
      Real.sqrt (lpNorm _ 2 volume ^ 2 + lpNorm _ 2 volume ^ 2)
    rw [h₁N, h₂N]
  · have hsrc := hnorms.2.2.2.2
    rw [hsrc]
    unfold annularTailY
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [hUF] with ξ hξ
    rw [hξ]

/-- The squared level ramp lies between zero and one. -/
theorem levelRamp_sq_le_one (A R t : ℝ) :
    0 ≤ levelRamp A R t ^ 2 ∧ levelRamp A R t ^ 2 ≤ 1 := by
  change 0 ≤ Real.smoothTransition ((t - (A - R)) / R) ^ 2 ∧
    Real.smoothTransition ((t - (A - R)) / R) ^ 2 ≤ 1
  exact ⟨sq_nonneg _, pow_le_one₀ (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)⟩

/-- Proof of Lemma 9.4 (scalar level gap), transport commutator row. For the actual Hill pair `z` of
a compact adjoint test and the actual physical Weyl amplitude of the cutoff block, the divided
commutator `L` of the block with the physical drift exists on Schwartz rows, and every real number
with the modulus of its block pairing, weighted by `W t`, is bounded by a stage budget times the
scheduled source density, with no principal square (`ε = 0`). The transport error `W t * ⟪z, B Q z -
Q B z⟫` is such a number once its rows are identified with the block of `L`. -/
theorem exists_level_gap_transport_commutator_cost
    {t₀ C h δ : ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) (hExt : ∀ i t y, y ∉ S → B i (t, y) = 0)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀
      (fun t ↦ sourceScheduleScale h δ t ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hH : ∀ t > t₀, sourceScheduleScale h δ t ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    {K : ℕ → ℝ} (hC : 2 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    {A widths : ℕ → ℝ} (hwid : ∀ j, 0 < widths j) (hA : ∀ j, 0 ≤ A j)
    (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop) (γ : ℝ)
    {c₀ : ℝ} {c : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hc : ∀ m, 0 ≤ c m) :
    ∃ D : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ D i n) ∧
      ∀ (i : ℕ) (kernels : ℕ → ST × Space → ℝ) (bphys : ℝ)
        {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ},
      (∀ k l, ContDiff ℝ ∞ (g k l)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)),
        (∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ)) →
        (∀ t y, p₂ (t, y) = (scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
          (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) →
      ∀ (V₀ : ℝ → ℝ) (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (χ : ℝ → ℝ)
        (m : ST → LevelMetric) (y₀ : Space) (E : ℝ → ℕ → Space → ℝ) (t : ℝ),
        t₀ < t → 0 ≤ t → 1 ≤ Real.log (sourceScheduleScale h δ t)⁻¹ →
        let H := sourceScheduleScale h δ
        let qa := fun k l ↦ levelGapPhysicalAmplitude V₀ P χ 0 m H (levelGapFastPhase h δ)
          y₀ k l t
        let M := fun (j : ℕ) (p : Space × Space) ↦
          E t j p.1 * levelGapDriftDensity B t p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5
        (∀ k l, Measurable (Function.uncurry (qa k l))) →
        (∀ k l z x, qa k l z x ≠ 0 → x ∈ annularBand (H t) (K i) (C / 2)) →
        (∀ j, Measurable (E t j)) → (∀ j z, 0 ≤ E t j z) →
        (∀ j k l z x, ‖qa k l z x‖ ≤ E t j z) →
        (∀ j k l z x y, ‖qa k l z x - qa k l z y‖ ≤ H t * E t j z * ‖x - y‖) →
        (∀ j, Integrable (M j) (Σ.prod volume) ∧ (∫ p, M j p ∂(Σ.prod volume)) ≤ c₀) →
        (∀ j, Integrable (fun p ↦ (‖p.1‖ + ‖p.2‖) ^ (2 * j + 5) * M j p) (Σ.prod volume) ∧
          (∫ p, (‖p.1‖ + ‖p.2‖) ^ (2 * j + 5) * M j p ∂(Σ.prod volume)) ≤
            c j * (H t)⁻¹ ^ (j + 5)) →
        let r := levelRamp (A i) (Real.sqrt (A i))
        let F := smoothLevel γ (δ / 32) A widths i
        let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
          spacetimeSchwartzSliceL2 p₂ t)
        let W := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
        let pairs := physicalLevelTestPairs H A kernels w
        let X := lpNorm (levelWeightedOutput (levelDelayLog h δ t)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs widths K γ h δ C⁻¹ (t, ξ)))
          (pairs 0 t)) 2 volume
        let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs widths K γ h δ C (t, ξ))⁻¹ •
          weightedLevelTestFourier (physicalLevelOperator B g V bphys w) (t, ξ)) 2 volume
        let d := levelScaledGraphDriftAmplitude B t (H t)
        ∃ L : Fin 2 → Fin 2 → L² →L[ℂ] L²,
          (∀ k l (v : 𝓢(Space, ℂ)), L k l (T (v.toLp 2)) =ᵐ[volume] fun x ↦
            ((H t : ℝ) : ℂ)⁻¹ *
              (weylFourierOp Σ (qa k l) (weylFourierOp volume d (𝓕 v : 𝓢(Space, ℂ))) x -
                weylFourierOp volume d (weylFourierOp Σ (qa k l) (𝓕 v : 𝓢(Space, ℂ))) x)) ∧
          ∀ e : ℝ, |e| = |inner ℝ z (levelGapWeylBlock L z)| →
            |W * e| ≤ D i (delayedLevelCount A hs t) * (H t ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  have hC₁ : 1 ≤ C := one_le_two.trans hC
  have hC₂ : 1 ≤ C / 2 := by linarith
  have hCp : 0 < C := zero_lt_one.trans_le hC₁
  have hKp (j : ℕ) : 0 < K j := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK j))
  obtain ⟨Dc, Dext, hDc, hDext, hcost⟩ :=
    exists_realized_level_gap_insertion_remainder_costs hS hExt hlow hhigh hH hB hh hh₁ hδ
      hC₁ hK hsep
  obtain ⟨bs, hbs, -⟩ := exists_levelGapDriftDensity_slices hB
    (fun j t ↦ HasCompactSupport.intro hS (fun y hy ↦ hExt j t y hy))
  let P4 (j : ℕ) : ℝ := (2 + 2 * (C / 2) * K j) ^ 4
  let κ (j n : ℕ) : ℝ := (K j / (2 * (C / 2)))⁻¹ ^ (2 * (2 * (2 * n + 20)) + 5)
  have hκ (j n : ℕ) : 0 ≤ κ j n := by
    have : 0 < K j / (2 * (C / 2)) := div_pos (hKp j) (by linarith)
    positivity
  have hP4 (j : ℕ) : 0 ≤ P4 j := by
    have := hKp j
    positivity
  refine ⟨fun j n ↦ 4 * (P4 j * c₀) * Dc j n +
    8 * (κ j n * P4 j * c (2 * (2 * n + 20))) * Dext, fun j n ↦ ?_, ?_⟩
  · have := hκ j n
    have := hP4 j
    have := hc (2 * (2 * n + 20))
    have := hDc j n
    positivity
  intro i kernels bphys g V w hg hV hw hwc p₁ p₂ hp₁ hp₂ V₀ P χ m y₀ E t ht₀ ht hlog
    H qa M hqm hband hEm hE0 hEb hlip hM hMn r F z W pairs X Y d
  obtain ⟨hloc, hsepc⟩ := hcost hwid hA hs t ht₀ ht hlog γ bphys i i le_rfl kernels hg hV hw
    hwc p₁ p₂ (fun y ↦ hp₁ t y) (fun y ↦ hp₂ t y)
  set n := delayedLevelCount A hs t with hn
  have hHt := hH t ht₀
  have hHp : 0 < H t := hHt.1
  have hsepz := level_gap_rows_separated_sq_le (z := z) (N := 2 * n + 20) hHp hsepc
  let mm := 2 * (2 * n + 20)
  obtain ⟨L, hL, hbound⟩ := exists_level_gap_actual_drift_block_quadratic_bound
    (V := V₀) (S₀ := P) (χ := χ) (g := m) (H := H) (θ := levelGapFastPhase h δ) (a := t)
    (K := K i) (C := C / 2) hHp hHt.2 (hKp i) hC₂ (bs t) (hbs t) y₀ (hEm mm) (hE0 mm)
    (2 * mm + 5) hqm (hEb mm) (hlip mm) hband (hM mm).1 (hMn mm).1
  refine ⟨L, hL, fun e he ↦ ?_⟩
  beta_reduce
  have hD0 (y : Space) : 0 ≤ levelGapDriftDensity B t y := by
    unfold levelGapDriftDensity
    positivity
  have hM0 (p : Space × Space) : 0 ≤ M mm p := by
    have := hE0 mm p.1
    have := hD0 p.2
    positivity
  have hI₀ : 0 ≤ ∫ p, M mm p ∂(Σ.prod volume) := integral_nonneg hM0
  have hI₁ : 0 ≤ ∫ p, (‖p.1‖ + ‖p.2‖) ^ (2 * mm + 5) * M mm p ∂(Σ.prod volume) :=
    integral_nonneg fun p ↦ mul_nonneg (by positivity) (hM0 p)
  have hx := hbound z
  rw [← he] at hx
  have hpow : H t ^ (2 * mm + 5) * (H t)⁻¹ ^ (mm + 5) = (H t ^ (2 * n + 20)) ^ 2 := by
    rw [show 2 * mm + 5 = mm + (mm + 5) by omega, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hHp.ne', one_pow, mul_one]
    exact pow_mul' _ _ _
  have hB₁ : κ i n * P4 i * (∫ p, (‖p.1‖ + ‖p.2‖) ^ (2 * mm + 5) * M mm p ∂(Σ.prod volume)) *
      H t ^ (2 * mm + 5) ≤ (κ i n * P4 i * c mm) * (H t ^ (2 * n + 20)) ^ 2 := by
    rw [← hpow]
    calc
      _ ≤ κ i n * P4 i * (c mm * (H t)⁻¹ ^ (mm + 5)) * H t ^ (2 * mm + 5) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMn mm).2
          (mul_nonneg (hκ i n) (hP4 i))) (pow_nonneg hHp.le _)
      _ = _ := by ring
  have hq0 : 0 ≤ H t ^ (1 / 2 : ℝ) := Real.rpow_nonneg hHp.le _
  have hq1 : H t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hHp.le hHt.2 (by norm_num)
  have hfin := level_gap_projected_separated_cost_le (E := Real.exp (-F t) ^ 2)
    (B₀ := P4 i * ∫ p, M mm p ∂(Σ.prod volume))
    (B₁ := κ i n * P4 i * (∫ p, (‖p.1‖ + ‖p.2‖) ^ (2 * mm + 5) * M mm p ∂(Σ.prod volume)) *
      H t ^ (2 * mm + 5))
    (by positivity) hq0 hq1 (norm_nonneg _) (norm_nonneg _)
    (mul_nonneg (hP4 i) hI₀) (mul_le_mul_of_nonneg_left (hM mm).2 (hP4 i))
    (by have := hκ i n; have := hP4 i; positivity)
    (by have := hκ i n; have := hP4 i; have := hc mm; positivity) hB₁
    (hx.trans_eq (by ring)) hloc hsepz
  have hexp : Real.exp (-2 * F t) = Real.exp (-F t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  obtain ⟨hr0, hr1⟩ := levelRamp_sq_le_one (A i) (Real.sqrt (A i)) t
  have hW : |W| ≤ Real.exp (-F t) ^ 2 * H t ^ (1 / 2 : ℝ) := by
    change |r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)| ≤ _
    rw [hexp, abs_of_nonneg (by positivity)]
    calc
      _ = r t ^ 2 * (Real.exp (-F t) ^ 2 * H t ^ (1 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hr1
  calc
    |W * e| = |W| * |e| := abs_mul _ _
    _ ≤ Real.exp (-F t) ^ 2 * H t ^ (1 / 2 : ℝ) * |e| :=
      mul_le_mul_of_nonneg_right hW (abs_nonneg _)
    _ ≤ _ := hfin

end NLW
