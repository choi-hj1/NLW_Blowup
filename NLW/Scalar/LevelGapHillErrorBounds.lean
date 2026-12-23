module

public import NLW.Scalar.LevelGapScheduledError
public import NLW.Scalar.LevelGapHillMoments
import NLW.Scalar.LevelGapHillEnvelope
import all NLW.Scalar.LevelGapDisplacementEstimate
import all NLW.Scalar.LevelGapIntegratedSquares
public import NLW.Scalar.LevelGapDriftSlowBound

/-! # Physical Hill error rows

The ordered products and the slow derivative are estimated on each active
slice using a low shift moment on the enlarged annulus and a high shift
moment off it. The two bounds do not require a lower bound on the ramp.
The cutoff-kernel moment lemma is uniform on the time tail of a fixed
schedule; it does not assert uniformity across a family of schedules. -/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap ComplexConjugate
  Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ
local notation "Σ" => (volume + Measure.dirac (0 : Space))

private theorem hill_error_power {H : ℝ} (hH : 0 < H) (_hH₁ : H ≤ 1)
    (n loss : ℕ) :
    H ^ (4 * (n + 3) + loss : ℕ) * H ^ (-(((4 * (n + 3) + loss : ℕ) : ℝ) + loss) / 2) =
      H ^ (2 * (n + 3) : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hH, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

private theorem hill_error_weighted {H F r Loc Far L D P Z ρ v : ℝ} {n loss : ℕ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hr : r ^ 2 ≤ 1)
    (_hP : 0 ≤ P) (_hZ : 0 ≤ Z) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hlocal : Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * P ≤ Loc * ρ)
    (hfar : Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * H ^ (2 * (n + 3) : ℕ) * Z ≤ Far * ρ)
    (hv : |v| ≤ L * P + D * (H ^ (4 * (n + 3) + loss : ℕ) *
      H ^ (-(((4 * (n + 3) + loss : ℕ) : ℝ) + loss) / 2)) * Z) :
    |(r ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)) * v| ≤ (L * Loc + D * Far) * ρ := by
  rw [hill_error_power hH hH₁] at hv
  have hexp : Real.exp (-2 * F) = Real.exp (-F) ^ 2 := by
    rw [show -2 * F = -F + -F by ring, Real.exp_add, pow_two]
  have hw : 0 ≤ Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) := by positivity
  rw [hexp, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ r ^ 2 * Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ))]
  calc
    _ ≤ (Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ)) * |v| :=
      mul_le_mul_of_nonneg_right (by rw [mul_assoc]; exact mul_le_of_le_one_left hw hr) (abs_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hv hw).trans (by
      calc
        _ = L * (Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * P) +
            D * (Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * H ^ (2 * (n + 3) : ℕ) * Z) := by ring
        _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hlocal hL)
          (mul_le_mul_of_nonneg_left hfar hD)).trans_eq (by ring))

/-- Proof of Lemma 9.4, scalar level gap: the actual slow Hill derivative contributes only to the
density budget (so its absorption coefficient can be zero). `n` is the active count; the high moment
is taken at `4 * (n + 3) + loss`. The constants in the bound are independent of the slice scale. -/
theorem physical_gap_slow_hill_error_le
    {K C L D Loc Far ε : ℝ} (hK : 0 < K) (hC : 1 ≤ C)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hε : 0 ≤ ε) (n loss : ℕ)
    {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} {g : ST → LevelMetric}
    {H θ : ℝ → ℝ} {t l u F r X Y : ℝ} (hH : 0 < H t) (hH₁ : H t ≤ 1) (hr : r ^ 2 ≤ 1)
    (hχ : ∀ k ∉ Icc l u, χ k = 0)
    (hband : ∀ y ξ, levelGapAngularRadius (g (t, y)) (H t) ξ ∈ Icc l u →
      ξ ∈ annularBand (H t) K C) (y₀ : Space)
    (Qslow : Blocks) (Chi : GapL² →L[ℝ] GapL²) (z : GapL²) (E : Space → ℝ) :
    let m := 4 * (n + 3) + loss
    let q i j := levelGapShiftAmplitude (levelGapSlowEntry S χ g H θ t i j)
      (levelGapSlowEntry S χ g H θ t i j y₀)
    let G := enlargedThresholdProjection C (H t) K
    let ρ := H t ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
    let w := Real.exp (-F) ^ 2 * H t ^ (1 / 2 : ℝ)
    (∀ i j, Measurable (Function.uncurry (q i j))) →
    (∀ i j s ξ, ‖q i j s ξ‖ ≤ E s) →
    (∀ i j v, Qslow i j v =ᵐ[volume] weylFourierOp Σ (q i j) v) →
    Measurable E → Integrable E Σ → Integrable (fun s ↦ ‖s‖ ^ m * E s) Σ →
    (∫ s, E s ∂Σ) ≤ L →
    (∫ s, ‖s‖ ^ m * E s ∂Σ) ≤ D * H t ^ (-((m : ℝ) + loss) / 2) →
    w * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) ≤ Loc * ρ →
    w * H t ^ (2 * (n + 3) : ℕ) * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ Far * ρ →
    |(r ^ 2 * Real.exp (-2 * F) * H t ^ (1 / 2 : ℝ)) *
      inner ℝ z (levelGapWeylBlock Qslow z)| ≤
      ε * (r ^ 2 * w * (H t)⁻¹ * ‖Chi z‖ ^ 2) +
        (2 * L * Loc + (2 * (K / (2 * C))⁻¹ ^ m * D) * Far) * ρ := by
  intro m q G ρ w hqm hq hQ hEm hEi hEmom hLo hHi hlocal hfar
  let b := (K / (2 * C))⁻¹ ^ m
  have hb : 0 ≤ b := pow_nonneg (inv_nonneg.mpr (div_nonneg hK.le
    (mul_nonneg two_pos.le (zero_le_one.trans hC)))) _
  have hbound := level_gap_slow_block_quadratic_bound hH hK hC hχ hband y₀
    hEm hEi m hEmom Qslow hqm hq hQ z
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLo two_pos.le)
    (show 0 ≤ ‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHi hb) two_pos.le)
    (pow_nonneg hH.le m)) (show 0 ≤ ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 by positivity)
  have hv : |inner ℝ z (levelGapWeylBlock Qslow z)| ≤
      2 * L * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) +
        (2 * b * D) * (H t ^ m * H t ^ (-((m : ℝ) + loss) / 2)) *
          (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) :=
    hbound.trans ((add_le_add h₁ h₂).trans_eq (by dsimp only [b]; ring))
  have he := hill_error_weighted (loss := loss) hH hH₁ hr (by positivity) (by positivity)
    (mul_nonneg two_pos.le hL) (mul_nonneg (mul_nonneg two_pos.le hb) hD) hlocal hfar hv
  exact he.trans (le_add_of_nonneg_left (mul_nonneg hε (by dsimp only [w]; positivity)))

private theorem hill_pair_moment {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {A B : Space → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ s, 0 ≤ A s) (hB : ∀ s, 0 ≤ B s) {m : ℕ} {L V : ℝ}
    (ha : Integrable (fun s ↦ A s * (1 + ‖s‖) ^ 5) μ)
    (hb : Integrable (fun s ↦ B s * (1 + ‖s‖) ^ 5) ν)
    (ha' : Integrable (fun s ↦ A s * (1 + ‖s‖) ^ (m + 5)) μ)
    (hb' : Integrable (fun s ↦ B s * (1 + ‖s‖) ^ (m + 5)) ν)
    (hLa : (∫ s, A s * (1 + ‖s‖) ^ 5 ∂μ) ≤ L)
    (hLb : (∫ s, B s * (1 + ‖s‖) ^ 5 ∂ν) ≤ L)
    (hVa : (∫ s, A s * (1 + ‖s‖) ^ (m + 5) ∂μ) ≤ V)
    (hVb : (∫ s, B s * (1 + ‖s‖) ^ (m + 5) ∂ν) ≤ V) :
    let M (s : Space × Space) := (‖s.1‖ + ‖s.2‖) ^ m *
      (A s.1 * B s.2 * (1 + (‖s.1‖ + ‖s.2‖)) ^ 5)
    Integrable M (μ.prod ν) ∧ (∫ s, M s ∂μ.prod ν) ≤ 2 ^ m * (2 * L * V) := by
  intro M
  obtain ⟨hi, h⟩ := level_gap_composed_fifth_moment hAm hBm hA hB m ha hb ha' hb'
  have ha₀ : 0 ≤ ∫ s, A s * (1 + ‖s‖) ^ 5 ∂μ :=
    integral_nonneg fun s ↦ mul_nonneg (hA s) (by positivity)
  have hV₀ : 0 ≤ V := (integral_nonneg fun s ↦ mul_nonneg (hA s) (by positivity)).trans hVa
  have hb₀ : 0 ≤ ∫ s, B s * (1 + ‖s‖) ^ 5 ∂ν :=
    integral_nonneg fun s ↦ mul_nonneg (hB s) (by positivity)
  refine ⟨hi, h.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (add_le_add (mul_le_mul hVa hLb hb₀ hV₀)
    (mul_le_mul hLa hVb (integral_nonneg fun s ↦ mul_nonneg (hB s) (by positivity))
      (ha₀.trans hLa))).trans_eq (by ring)

/-- Proof of Lemma 9.4, scalar level gap: the signed ordered Hill defect for the physical Hill
action, its adjoint row and the two actual Weyl squares. The two factor moments are budgeted
separately, so that the high moment loss is paid only once. The error fits the absorption estimate
with zero small coefficient. -/
theorem physical_gap_ordered_hill_error_le
    {K C L D Loc Far ε : ℝ} (hK : 0 < K) (hC : 1 ≤ C)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hε : 0 ≤ ε) (n loss : ℕ)
    {H F r X Y : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hr : r ^ 2 ≤ 1)
    (V : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (q c s : GapMatrixShiftKernel) (Q Chi R : Blocks)
    (A B : Fin 4 → Fin 2 → Fin 2 → Space → ℝ)
    (f : Fin 2 → 𝓢(Space, ℂ)) (z Az AstarQz : GapL²) (p : Fin 4 → GapL²) :
    let a := annularHillMatrixKernel H V g₀ g₁
    let l j := (gapOrderedFactors a q c s j).1
    let b j := (gapOrderedFactors a q c s j).2
    let m := 4 * (n + 3) + loss
    let G := enlargedThresholdProjection C H K
    let ρ := H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
    let w := Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ)
    let J := (2 + 2 * C * K) ^ 4
    let M₀ := 32 * J * (2 * L * L)
    let M₁ := 32 * J * (K / (2 * C))⁻¹ ^ m * 2 ^ m * (2 * L * D)
    (∀ i j v, Q i j v =ᵐ[volume] weylFourierOp q.measure (fun s ξ ↦ q.amplitude s ξ i j) v) →
    (∀ i j v, Chi i j v =ᵐ[volume] weylFourierOp c.measure (fun s ξ ↦ c.amplitude s ξ i j) v) →
    (∀ i j v, R i j v =ᵐ[volume] weylFourierOp s.measure (fun v ξ ↦ s.amplitude v ξ i j) v) →
    (∀ t i j, Measurable (A t i j)) → (∀ t i j, Measurable (B t i j)) →
    (∀ t i j z, 0 ≤ A t i j z) → (∀ t i j z, 0 ≤ B t i j z) →
    (∀ t i j, Measurable (Function.uncurry fun v ξ ↦ (l t).amplitude v ξ i j)) →
    (∀ t i j, Measurable (Function.uncurry fun v ξ ↦ (b t).amplitude v ξ i j)) →
    (∀ t i j v ξ, ‖(l t).amplitude v ξ i j‖ ≤ A t i j v * (1 + H * ‖ξ‖) ^ 2) →
    (∀ t i j v ξ, ‖(b t).amplitude v ξ i j‖ ≤ B t i j v * (1 + H * ‖ξ‖) ^ 2) →
    (∀ t i j v ξ η, ‖(l t).amplitude v ξ i j - (l t).amplitude v η i j‖ ≤
      H * A t i j v * (1 + H * ‖ξ‖ + H * ‖η‖) ^ 2 * ‖ξ - η‖) →
    (∀ t i j v ξ η, ‖(b t).amplitude v ξ i j - (b t).amplitude v η i j‖ ≤
      H * B t i j v * (1 + H * ‖ξ‖ + H * ‖η‖) ^ 2 * ‖ξ - η‖) →
    (∀ t i k j, (∀ v ξ, (l t).amplitude v ξ i k ≠ 0 → ξ ∈ annularBand H K C) ∨
      (∀ v ξ, (b t).amplitude v ξ k j ≠ 0 → ξ ∈ annularBand H K C)) →
    (∀ t i j, Integrable (fun v ↦ A t i j v * (1 + ‖v‖) ^ 5) (l t).measure ∧
      (∫ v, A t i j v * (1 + ‖v‖) ^ 5 ∂(l t).measure) ≤ L ∧
      Integrable (fun v ↦ A t i j v * (1 + ‖v‖) ^ (m + 5)) (l t).measure ∧
      (∫ v, A t i j v * (1 + ‖v‖) ^ (m + 5) ∂(l t).measure) ≤
        D * H ^ (-((m : ℝ) + loss) / 2)) →
    (∀ t i j, Integrable (fun v ↦ B t i j v * (1 + ‖v‖) ^ 5) (b t).measure ∧
      (∫ v, B t i j v * (1 + ‖v‖) ^ 5 ∂(b t).measure) ≤ L ∧
      Integrable (fun v ↦ B t i j v * (1 + ‖v‖) ^ (m + 5)) (b t).measure ∧
      (∫ v, B t i j v * (1 + ‖v‖) ^ (m + 5) ∂(b t).measure) ≤
        D * H ^ (-((m : ℝ) + loss) / 2)) →
    (∀ i j v ξ, ‖c.amplitude v ξ i j‖ ≤ B 2 i j v) →
    (∀ i j v ξ, ‖s.amplitude v ξ i j‖ ≤ B 3 i j v) →
    (∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j) →
    (∀ j, (T (physicalGapRow Az j) : L²) =ᵐ[volume] a.action (fun k ↦ f k) j) →
    (∀ j, (T (physicalGapRow AstarQz j) : L²) =ᵐ[volume]
      a.adjoint.action (q.action (fun k ↦ f k)) j) →
    (∀ t i, (T (physicalGapRow (p t) i) : L²) =ᵐ[volume]
      (l t).principalProductAction (b t) (fun k ↦ f k) i) →
    w * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) ≤ Loc * ρ →
    w * H ^ (2 * (n + 3) : ℕ) * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ Far * ρ →
    |(r ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)) * H⁻¹ *
      (inner ℝ z (AstarQz - p 0) + inner ℝ z (levelGapWeylBlock Q Az - p 1) -
        inner ℝ z ((levelGapWeylBlock Chi).adjoint (levelGapWeylBlock Chi z) - p 2) -
        inner ℝ z ((levelGapWeylBlock R).adjoint (levelGapWeylBlock R z) - p 3))| ≤
      ε * (r ^ 2 * w * H⁻¹ * ‖levelGapWeylBlock Chi z‖ ^ 2) + (M₀ * Loc + M₁ * Far) * ρ := by
  intro a l b m G ρ w J M₀ M₁ hQ hChi hR hAm hBm hA hB hlm hbm hl hb hlLip hbLip
    hsupp hAi hBi hc hs hz hAz hstar hp hlocal hfar
  let P := ‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2
  let Z := ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2
  let V₁ := H ^ (-((m : ℝ) + loss) / 2)
  let μ t := (l t).measure.prod (b t).measure
  let U t i k j (v : Space × Space) := A t i k v.1 * B t k j v.2 * (1 + (‖v.1‖ + ‖v.2‖)) ^ 5
  let M t i k j (v : Space × Space) := A t i k v.1 * B t k j v.2 * J * (1 + (‖v.1‖ + ‖v.2‖)) ^ 5
  let d (v : Space × Space) := ‖v.1‖ + ‖v.2‖
  have hU t i k j := hill_pair_moment (hAm t i k) (hBm t k j) (hA t i k) (hB t k j)
    (hAi t i k).1 (hBi t k j).1 (hAi t i k).1 (hBi t k j).1
    (hAi t i k).2.1 (hBi t k j).2.1 (hAi t i k).2.1 (hBi t k j).2.1 (m := 0)
  have hUi (t i k j) : Integrable (U t i k j) (μ t) ∧
      (∫ v, U t i k j v ∂μ t) ≤ 2 * L * L := by
    simpa only [U, pow_zero, one_mul] using hU t i k j
  have hHigh (t i k j) : Integrable (fun v ↦ d v ^ m * U t i k j v) (μ t) ∧
      (∫ v, d v ^ m * U t i k j v ∂μ t) ≤ 2 ^ m * (2 * L * (D * V₁)) :=
    hill_pair_moment (hAm t i k) (hBm t k j) (hA t i k) (hB t k j)
      (hAi t i k).1 (hBi t k j).1 (hAi t i k).2.2.1 (hBi t k j).2.2.1
      (hAi t i k).2.1 (hBi t k j).2.1 (hAi t i k).2.2.2 (hBi t k j).2.2.2
  obtain ⟨v, hv, _, hbound⟩ := exists_physical_gap_stage_ordered_rows a q c s
    hH hH₁ hK hC A B m hAm hBm hA hB hlm hbm hl hb hlLip hbLip hsupp
    (fun t i k j ↦ (hUi t i k j).1) (fun t i k j ↦ (hHigh t i k j).1) f z p hz hp
  obtain ⟨E, hEm, hE, hEi, hEa⟩ := exists_annular_hill_envelope hH.le V g₀ g₁
  have hBi₀ (t i j) : Integrable (B t i j) (b t).measure := by
    refine (hBi t i j).1.mono' (hBm t i j).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hB t i j x)]
    exact le_mul_of_one_le_right (hB t i j x) (one_le_pow₀
      (le_add_of_nonneg_right (norm_nonneg x)))
  obtain ⟨_, heq⟩ := physical_gap_stage_hill_defects_eq a q c s hH.le hH₁ Q Chi R
    hQ hChi hR (fun _ _ ↦ E) (B 2) (B 3) (fun _ _ ↦ hEm) (fun _ _ ↦ hE)
    (fun _ _ ↦ hEi 2) (hbm 1) hEa (hbm 0) (hBm 2) (hB 2) (hBi₀ 2) (hbm 2) hc
    (hBm 3) (hB 3) (hBi₀ 3) (hbm 3) hs f z Az v p hz hAz hv
  have he₀ : AstarQz = v 0 := physical_gap_eq_of_fourier_rows fun j ↦ (hstar j).trans (hv 0 j).symm
  let inv := (K / (2 * C))⁻¹ ^ m
  have hinv : 0 ≤ inv := pow_nonneg (inv_nonneg.mpr (div_nonneg hK.le
    (mul_nonneg two_pos.le (zero_le_one.trans hC)))) _
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hM (t i k j) : (∫ o, M t i k j o ∂μ t) ≤ J * (2 * L * L) := by
    have he : M t i k j = fun o ↦ J * U t i k j o := by funext o; dsimp only [M, U]; ring
    rw [he, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hUi t i k j).2 hJ
  have hM' (t i k j) : (∫ o, d o ^ m * M t i k j o ∂μ t) ≤ J * (2 ^ m * (2 * L * (D * V₁))) := by
    have he : (fun o ↦ d o ^ m * M t i k j o) = fun o ↦ J * (d o ^ m * U t i k j o) := by
      funext o; dsimp only [M, U]; ring
    rw [he, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hHigh t i k j).2 hJ
  have hrow (i : Fin 2) : ‖G (physicalGapRow z i)‖ ^ 2 ≤ P ∧ ‖physicalGapRow z i‖ ^ 2 ≤ Z := by
    fin_cases i
    · exact ⟨le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_right (sq_nonneg _)⟩
    · exact ⟨le_add_of_nonneg_left (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)⟩
  have hterm (t i k j) :
      (∫ o, M t i k j o ∂μ t) * (‖G (physicalGapRow z i)‖ ^ 2 + ‖G (physicalGapRow z j)‖ ^ 2) / 2 +
      (inv * ∫ o, d o ^ m * M t i k j o ∂μ t) * H ^ m *
        (‖physicalGapRow z i‖ ^ 2 + ‖physicalGapRow z j‖ ^ 2) / 2 ≤
      J * (2 * L * L) * P + J * inv * 2 ^ m * (2 * L * D) * (H ^ m * V₁) * Z := by
    have hx := add_le_add (hrow i).1 (hrow j).1
    have hy := add_le_add (hrow i).2 (hrow j).2
    refine (add_le_add (div_le_div_of_nonneg_right (mul_le_mul (hM t i k j) hx
      (by positivity) (by positivity)) two_pos.le)
      (div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM' t i k j) hinv)
          (pow_nonneg hH.le _)) hy (by positivity) ?_) two_pos.le)).trans_eq (by ring)
    exact mul_nonneg (mul_nonneg hinv (mul_nonneg hJ (by positivity))) (pow_nonneg hH.le _)
  have hcost : H⁻¹ * |gapSignedSum (fun t ↦ inner ℝ z (v t - p t))| ≤
      M₀ * P + M₁ * (H ^ m * V₁) * Z := by
    refine hbound.trans ((Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hterm t i k j).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    dsimp only [M₀, M₁, inv]
    ring
  have hcost' : |H⁻¹ * gapSignedSum (fun t ↦ inner ℝ z (v t - p t))| ≤
      M₀ * P + M₁ * (H ^ m * V₁) * Z := by
    rwa [abs_mul, abs_of_nonneg (inv_nonneg.mpr hH.le)]
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hM₁ : 0 ≤ M₁ := by
    change 0 ≤ 32 * J * inv * 2 ^ m * (2 * L * D)
    positivity
  have hw := hill_error_weighted (loss := loss) hH hH₁ hr
    (show 0 ≤ P by dsimp only [P]; positivity) (show 0 ≤ Z by dsimp only [Z]; positivity)
    hM₀ hM₁ hlocal hfar hcost'
  rw [heq, ← he₀, ← mul_assoc] at hw
  exact hw.trans (le_add_of_nonneg_left (mul_nonneg hε (by dsimp only [w]; positivity)))

private theorem hill_error_moment_mono {E : Space → ℝ} (hEm : Measurable E)
    (hE : ∀ x, 0 ≤ E x) {k j : ℕ} (hkj : k ≤ j)
    (hi : Integrable (fun x ↦ E x * (1 + ‖x‖) ^ j) Σ) :
    Integrable (fun x ↦ ‖x‖ ^ k * E x) Σ ∧
      (∫ x, ‖x‖ ^ k * E x ∂Σ) ≤ ∫ x, E x * (1 + ‖x‖) ^ j ∂Σ := by
  have hb (x : Space) : ‖x‖ ^ k * E x ≤ E x * (1 + ‖x‖) ^ j := by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hE x)
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hkj)
  have h : Integrable (fun x ↦ ‖x‖ ^ k * E x) Σ :=
    hi.mono' ((continuous_norm.measurable.pow_const k).mul hEm).aestronglyMeasurable
      (.of_forall fun x ↦ by
        change ‖‖x‖ ^ k * E x‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hE x))]
        exact hb x)
  exact ⟨h, integral_mono h hi hb⟩

/-- Proof of Lemma 9.4, scalar level gap: low and stretched spatial jet budgets on the actual
fixed-frequency slow derivative suffice for the slow absorption row. The density coefficient is
independent of the physical scale and the fast phase. -/
theorem physical_gap_slow_hill_error_le_of_jets
    {K C L D Loc Far ε : ℝ} (hK : 0 < K) (hC : 1 ≤ C)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hε : 0 ≤ ε) (n : ℕ)
    {U : Set Space} (hU : IsCompact U)
    {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} {g : ST → LevelMetric}
    {H θ : ℝ → ℝ} {t l u F r X Y : ℝ} (hH : 0 < H t) (hH₁ : H t ≤ 1) (hr : r ^ 2 ≤ 1)
    (hχ : ∀ k ∉ Icc l u, χ k = 0)
    (hband : ∀ y ξ, levelGapAngularRadius (g (t, y)) (H t) ξ ∈ Icc l u →
      ξ ∈ annularBand (H t) K C) (y₀ : Space)
    (Qslow : Blocks) (Chi : GapL² →L[ℝ] GapL²) (z : GapL²) :
    let p := 2 * (n + 3) + 5
    let m := 2 * p
    let f (ij : Fin 2 × Fin 2) := levelGapSlowEntry S χ g H θ t ij.1 ij.2
    let q i j := levelGapShiftAmplitude (f (i,j)) (f (i,j) y₀)
    let G := enlargedThresholdProjection C (H t) K
    let ρ := H t ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
    let w := Real.exp (-F) ^ 2 * H t ^ (1 / 2 : ℝ)
    let I := ∫ s : Space, japaneseBracket s ^ (-4 : ℤ)
    let L' := 2 ^ (5 : ℕ) * compactFourierDecayConstant 5 U * L * I + L
    let D' := (2 ^ (m + 5) * compactFourierDecayConstant (p + 5) U * D) * I + D
    (∀ ij, ContDiff ℝ ∞ (Function.uncurry (f ij))) →
    (∀ ij ξ, tsupport (fun y ↦ f ij y ξ - f ij y₀ ξ) ⊆ U) →
    (∀ ij j, j ≤ 10 → ∀ y ξ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f ij x ξ - f ij y₀ ξ) y‖ ≤ L) →
    (∀ ij j, j ≤ 2 * (p + 5) → ∀ y ξ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f ij x ξ - f ij y₀ ξ) y‖ ≤ D * (H t)⁻¹ ^ (p + 5)) →
    (∀ ij ξ, ‖f ij y₀ ξ‖ ≤ L) → (∀ ij ξ, ‖f ij y₀ ξ‖ ≤ D * (H t)⁻¹ ^ (p + 5)) →
    (∀ i j v, Qslow i j v =ᵐ[volume] weylFourierOp Σ (q i j) v) →
    w * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) ≤ Loc * ρ →
    w * H t ^ (2 * (n + 3) : ℕ) * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ Far * ρ →
    |(r ^ 2 * Real.exp (-2 * F) * H t ^ (1 / 2 : ℝ)) *
      inner ℝ z (levelGapWeylBlock Qslow z)| ≤
      ε * (r ^ 2 * w * (H t)⁻¹ * ‖Chi z‖ ^ 2) +
        (2 * L' * Loc + (2 * (K / (2 * C))⁻¹ ^ m * D') * Far) * ρ := by
  intro p m f q G ρ w I L' D' hf hs hlo hhi helo hehi hQ hloc hfar
  obtain ⟨E, hEm, hE, hb, hi₀, h₀, hi₁, h₁⟩ := exists_level_gap_shift_envelope_low_high
    (f := f) (e := fun ij ↦ f ij y₀) hU hH hL hD p (fun ij ξ ↦ ((hf ij).comp
      (contDiff_id.prodMk contDiff_const)).sub contDiff_const) hs hlo hhi helo hehi
  obtain ⟨hEi, hEL⟩ := hill_error_moment_mono hEm hE (Nat.zero_le 5) hi₀
  obtain ⟨hEj, hED⟩ := hill_error_moment_mono hEm hE (Nat.le_add_right m 5) hi₁
  have hL' : 0 ≤ L' := (integral_nonneg fun x ↦ mul_nonneg (hE x) (by positivity)).trans h₀
  have hD' : 0 ≤ D' := nonneg_of_mul_nonneg_left
    ((integral_nonneg fun x ↦ mul_nonneg (hE x) (by positivity)).trans h₁) (by positivity)
  have hp : m = 4 * (n + 3) + 10 := by dsimp only [m, p]; omega
  have he : (H t)⁻¹ ^ (p + 5) = H t ^ (-((m : ℝ) + (10 : ℕ)) / 2) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hH.le]
    congr 1
    dsimp only [m]
    push_cast
    ring
  have hqm (i j : Fin 2) : Measurable (Function.uncurry (q i j)) :=
    measurable_levelGapShiftAmplitude (hf (i,j)).continuous.measurable
      (((hf (i,j)).comp (contDiff_const.prodMk contDiff_id)).continuous.measurable)
  have hEi' : Integrable E Σ := by simpa only [pow_zero, one_mul] using hEi
  have hEL' : (∫ x, E x ∂Σ) ≤ L' := by
    have hEL' := hEL.trans h₀
    simpa only [pow_zero, one_mul] using hEL'
  have hED' := hED.trans h₁
  change (∫ x, ‖x‖ ^ m * E x ∂Σ) ≤ D' * (H t)⁻¹ ^ (p + 5) at hED'
  rw [he, hp] at hED'
  rw [hp] at hEj
  have hcost := physical_gap_slow_hill_error_le (F := F) (X := X) (Y := Y)
    (L := L') (D := D') (Loc := Loc) (Far := Far) hK hC hL' hD' hε n 10 hH hH₁ hr hχ hband
    y₀ Qslow Chi z E hqm (fun i j ↦ hb (i,j)) hQ hEm hEi' hEj hEL' hED' hloc hfar
  change _ ≤ ε * (r ^ 2 * w * (H t)⁻¹ * ‖Chi z‖ ^ 2) +
    (2 * L' * Loc + (2 * (K / (2 * C))⁻¹ ^ (4 * (n + 3) + 10 : ℕ) * D') * Far) * ρ at hcost
  rw [← hp] at hcost
  exact hcost

private theorem hill_error_reflected_moment (a : GapMatrixShiftKernel)
    {E : Space → ℝ} (hE : Measurable E) (d : ℕ) {L : ℝ}
    (hi : Integrable (fun x ↦ E x * (1 + ‖x‖) ^ d) a.measure)
    (hb : (∫ x, E x * (1 + ‖x‖) ^ d ∂a.measure) ≤ L) :
    Integrable (fun x ↦ E (-x) * (1 + ‖x‖) ^ d) a.adjoint.measure ∧
      (∫ x, E (-x) * (1 + ‖x‖) ^ d ∂a.adjoint.measure) ≤ L := by
  let F : Space → ℝ := fun x ↦ E (-x) * (1 + ‖x‖) ^ d
  have hF : Measurable F := (hE.comp measurable_neg).mul
    ((measurable_const.add continuous_norm.measurable).pow_const _)
  have he : F ∘ (fun x : Space ↦ -x) = fun x ↦ E x * (1 + ‖x‖) ^ d := by
    funext x
    simp only [Function.comp_apply, F, neg_neg, norm_neg]
  change Integrable F (a.measure.map Neg.neg) ∧ (∫ x, F x ∂a.measure.map Neg.neg) ≤ L
  rw [integrable_map_measure hF.aestronglyMeasurable measurable_neg.aemeasurable,
    integral_map measurable_neg.aemeasurable hF.aestronglyMeasurable, he]
  refine ⟨hi, ?_⟩
  change (∫ x, (F ∘ (fun x : Space ↦ -x)) x ∂a.measure) ≤ L
  rwa [he]

private theorem hill_error_measurable_adjoint (a : GapMatrixShiftKernel)
    (ha : ∀ i j, Measurable (Function.uncurry fun x ξ ↦ a.amplitude x ξ i j)) (i j : Fin 2) :
    Measurable (Function.uncurry fun x ξ ↦ a.adjoint.amplitude x ξ i j) :=
  Complex.continuous_conj.measurable.comp
    ((ha j i).comp (measurable_fst.neg.prodMk measurable_snd))

private theorem hill_error_profile_support {V : ℝ → ℝ} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {χ : ℝ → ℝ} {g : ST → LevelMetric} {H θ : ℝ → ℝ} {t l u K C : ℝ}
    (hχ : ∀ k ∉ Icc l u, χ k = 0)
    (hband : ∀ y ξ, levelGapAngularRadius (g (t, y)) (H t) ξ ∈ Icc l u →
      ξ ∈ annularBand (H t) K C) (j : Fin 3) (y₀ : Space) (i k : Fin 2) (x ξ : Space) :
    (levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V S χ j g H θ t) y₀).amplitude x ξ i k ≠ 0 →
      ξ ∈ annularBand (H t) K C := by
  intro hn
  by_contra hx
  have hz (y : Space) : levelGapPhysicalProfile V S χ j g H θ t y ξ = 0 :=
    levelGapProfiles_eq_zero_of_cutoff_zero (hχ _ (fun hm ↦ hx (hband y ξ hm))) j (θ t)
  apply hn
  by_cases h : x = 0
  · simp only [levelGapPhysicalMatrixKernel, Matrix.of_apply, levelGapShiftAmplitude,
      compactWeylShiftAmplitude, ite_eq_left h, hz, Matrix.zero_apply, Complex.ofReal_zero]
  · simp only [levelGapPhysicalMatrixKernel, Matrix.of_apply, levelGapShiftAmplitude,
      compactWeylShiftAmplitude, ite_eq_right h, hz, Matrix.zero_apply, Complex.ofReal_zero,
      sub_zero, Real.fourier_eq, smul_zero, integral_zero]

/-- Proof of Lemma 9.4, scalar level gap: the four physical principal rows have the ordered Hill
absorption bound. It suffices to budget the three cutoff kernels and the generator, without any
separate estimates on adjoints or products. -/
theorem physical_gap_ordered_hill_error_le_of_kernel_moments
    {K C L D Loc Far ε : ℝ} (hK : 0 < K) (hC : 1 ≤ C)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hε : 0 ≤ ε) (n loss : ℕ)
    {V : ℝ → ℝ} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} {g : ST → LevelMetric}
    {H θ : ℝ → ℝ} {t l u F r X Y : ℝ} (hH : 0 < H t) (hH₁ : H t ≤ 1) (hr : r ^ 2 ≤ 1)
    (hχ : ∀ k ∉ Icc l u, χ k = 0)
    (hband : ∀ y ξ, levelGapAngularRadius (g (t, y)) (H t) ξ ∈ Icc l u →
      ξ ∈ annularBand (H t) K C) (y₀ : Space)
    (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (Q Chi R : Blocks) (f : Fin 2 → 𝓢(Space, ℂ)) (z Az AstarQz : GapL²) (p : Fin 4 → GapL²) :
    let a := annularHillMatrixKernel (H t) (V (θ t)) g₀ g₁
    let W j := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V S χ j g H θ t) y₀
    let m := 4 * (n + 3) + loss
    let G := enlargedThresholdProjection C (H t) K
    let ρ := H t ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
    let w := Real.exp (-F) ^ 2 * H t ^ (1 / 2 : ℝ)
    let J := (2 + 2 * C * K) ^ 4
    let M₀ := 32 * J * (2 * L * L)
    let M₁ := 32 * J * (K / (2 * C))⁻¹ ^ m * 2 ^ m * (2 * L * D)
    (∀ i j v, Q i j v =ᵐ[volume] weylFourierOp Σ (fun x ξ ↦ (W 0).amplitude x ξ i j) v) →
    (∀ i j v, Chi i j v =ᵐ[volume] weylFourierOp Σ (fun x ξ ↦ (W 1).amplitude x ξ i j) v) →
    (∀ i j v, R i j v =ᵐ[volume] weylFourierOp Σ (fun x ξ ↦ (W 2).amplitude x ξ i j) v) →
    (∀ j i k, Measurable (Function.uncurry fun x ξ ↦ (W j).amplitude x ξ i k)) →
    (∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∀ i j x ξ, ‖a.amplitude x ξ i j‖ ≤ E x * (1 + H t * ‖ξ‖) ^ 2) ∧
      (∀ i j x ξ η, ‖a.amplitude x ξ i j - a.amplitude x η i j‖ ≤
        H t * E x * (1 + H t * ‖ξ‖ + H t * ‖η‖) ^ 2 * ‖ξ - η‖) ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ L ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (m + 5)) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ (m + 5) ∂Σ) ≤ D * H t ^ (-((m : ℝ) + loss) / 2)) →
    (∀ k i j, ∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∀ x ξ, ‖(W k).amplitude x ξ i j‖ ≤ E x) ∧
      (∀ x ξ η, ‖(W k).amplitude x ξ i j - (W k).amplitude x η i j‖ ≤ H t * E x * ‖ξ - η‖) ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ L ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (m + 5)) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ (m + 5) ∂Σ) ≤ D * H t ^ (-((m : ℝ) + loss) / 2)) →
    (∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j) →
    (∀ j, (T (physicalGapRow Az j) : L²) =ᵐ[volume] a.action (fun k ↦ f k) j) →
    (∀ j, (T (physicalGapRow AstarQz j) : L²) =ᵐ[volume]
      a.adjoint.action ((W 0).action (fun k ↦ f k)) j) →
    (∀ q i, (T (physicalGapRow (p q) i) : L²) =ᵐ[volume]
      (gapOrderedFactors a (W 0) (W 1) (W 2) q).1.principalProductAction
        (gapOrderedFactors a (W 0) (W 1) (W 2) q).2 (fun k ↦ f k) i) →
    w * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) ≤ Loc * ρ →
    w * H t ^ (2 * (n + 3) : ℕ) * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ Far * ρ →
    |(r ^ 2 * Real.exp (-2 * F) * H t ^ (1 / 2 : ℝ)) * (H t)⁻¹ *
      (inner ℝ z (AstarQz - p 0) + inner ℝ z (levelGapWeylBlock Q Az - p 1) -
        inner ℝ z ((levelGapWeylBlock Chi).adjoint (levelGapWeylBlock Chi z) - p 2) -
        inner ℝ z ((levelGapWeylBlock R).adjoint (levelGapWeylBlock R z) - p 3))| ≤
      ε * (r ^ 2 * w * (H t)⁻¹ * ‖levelGapWeylBlock Chi z‖ ^ 2) + (M₀ * Loc + M₁ * Far) * ρ := by
  intro a W m G ρ w J M₀ M₁ hQ hc hr' hWm hgen hprof hz hAz hstar hp hloc hfar
  obtain ⟨E, hEm, hE, hEb, hEl, hiE, hLE, hiE', hDE⟩ := hgen
  choose U hUm hU hUb hUl hiU hLU hiU' hDU using hprof
  let A : Fin 4 → Fin 2 → Fin 2 → Space → ℝ :=
    ![fun _ _ x ↦ E (-x), U 0, fun i j x ↦ U 1 j i (-x), fun i j x ↦ U 2 j i (-x)]
  let B : Fin 4 → Fin 2 → Fin 2 → Space → ℝ := ![U 0, fun _ _ ↦ E, U 1, U 2]
  have ha := measurable_level_gap_hill_kernel (H t) (V (θ t)) g₀ g₁
  have hb₁ (x : Space) : 1 ≤ (1 + H t * ‖x‖) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hH.le (norm_nonneg x)))
  have hb₂ (x y : Space) : 1 ≤ (1 + H t * ‖x‖ + H t * ‖y‖) ^ 2 :=
    one_le_pow₀ ((le_add_of_nonneg_right (mul_nonneg hH.le (norm_nonneg x))).trans
      (le_add_of_nonneg_right (mul_nonneg hH.le (norm_nonneg y))))
  have hWb (k i j x ξ) := (hUb k i j x ξ).trans
    (le_mul_of_one_le_right (hU k i j x) (hb₁ ξ))
  have hWl (k i j x ξ η) := (hUl k i j x ξ η).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (mul_nonneg hH.le (hU k i j x)) (hb₂ ξ η)) (norm_nonneg _))
  have hs (k i j) := hill_error_profile_support (V := V) (S := S) (θ := θ) hχ hband k y₀ i j
  refine physical_gap_ordered_hill_error_le (F := F) (X := X) (Y := Y)
    (Loc := Loc) (Far := Far) hK hC hL hD hε n loss hH hH₁ hr (V (θ t)) g₀ g₁
    (W 0) (W 1) (W 2) Q Chi R A B f z Az AstarQz p hQ hc hr' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (hUb 1) (hUb 2) hz hAz hstar hp hloc hfar
  · intro q i j
    fin_cases q
    · exact hEm.comp measurable_neg
    · exact hUm 0 i j
    · exact (hUm 1 j i).comp measurable_neg
    · exact (hUm 2 j i).comp measurable_neg
  · intro q i j
    fin_cases q
    · exact hUm 0 i j
    · exact hEm
    · exact hUm 1 i j
    · exact hUm 2 i j
  · intro q i j x
    fin_cases q
    · exact hE (-x)
    · exact hU 0 i j x
    · exact hU 1 j i (-x)
    · exact hU 2 j i (-x)
  · intro q i j x
    fin_cases q
    · exact hU 0 i j x
    · exact hE x
    · exact hU 1 i j x
    · exact hU 2 i j x
  · intro q i j
    fin_cases q
    · exact hill_error_measurable_adjoint a ha i j
    · exact hWm 0 i j
    · exact hill_error_measurable_adjoint (W 1) (hWm 1) i j
    · exact hill_error_measurable_adjoint (W 2) (hWm 2) i j
  · intro q i j
    fin_cases q
    · exact hWm 0 i j
    · exact ha i j
    · exact hWm 1 i j
    · exact hWm 2 i j
  · intro q i j x ξ
    fin_cases q
    · change ‖conj (a.amplitude (-x) ξ j i)‖ ≤ _
      rw [Complex.norm_conj]; exact hEb j i (-x) ξ
    · exact hWb 0 i j x ξ
    · change ‖conj ((W 1).amplitude (-x) ξ j i)‖ ≤ _
      rw [Complex.norm_conj]; exact hWb 1 j i (-x) ξ
    · change ‖conj ((W 2).amplitude (-x) ξ j i)‖ ≤ _
      rw [Complex.norm_conj]; exact hWb 2 j i (-x) ξ
  · intro q i j x ξ
    fin_cases q
    · exact hWb 0 i j x ξ
    · exact hEb i j x ξ
    · exact hWb 1 i j x ξ
    · exact hWb 2 i j x ξ
  · intro q i j x ξ η
    fin_cases q
    · change ‖conj (a.amplitude (-x) ξ j i) - conj (a.amplitude (-x) η j i)‖ ≤ _
      rw [← map_sub, Complex.norm_conj]; exact hEl j i (-x) ξ η
    · exact hWl 0 i j x ξ η
    · change ‖conj ((W 1).amplitude (-x) ξ j i) - conj ((W 1).amplitude (-x) η j i)‖ ≤ _
      rw [← map_sub, Complex.norm_conj]; exact hWl 1 j i (-x) ξ η
    · change ‖conj ((W 2).amplitude (-x) ξ j i) - conj ((W 2).amplitude (-x) η j i)‖ ≤ _
      rw [← map_sub, Complex.norm_conj]; exact hWl 2 j i (-x) ξ η
  · intro q i j x ξ η
    fin_cases q
    · exact hWl 0 i j x ξ η
    · exact hEl i j x ξ η
    · exact hWl 1 i j x ξ η
    · exact hWl 2 i j x ξ η
  · intro q i k j
    fin_cases q
    · exact Or.inr (hs 0 k j)
    · exact Or.inl (hs 0 i k)
    · exact Or.inr (hs 1 k j)
    · exact Or.inr (hs 2 k j)
  · intro q i j
    fin_cases q
    · obtain ⟨hi, hl⟩ := hill_error_reflected_moment a hEm 5 hiE hLE
      obtain ⟨hi', hd⟩ := hill_error_reflected_moment a hEm (m + 5) hiE' hDE
      exact ⟨hi, hl, hi', hd⟩
    · exact ⟨hiU 0 i j, hLU 0 i j, hiU' 0 i j, hDU 0 i j⟩
    · obtain ⟨hi, hl⟩ := hill_error_reflected_moment (W 1) (hUm 1 j i) 5 (hiU 1 j i) (hLU 1 j i)
      obtain ⟨hi', hd⟩ := hill_error_reflected_moment (W 1) (hUm 1 j i) (m + 5) (hiU' 1 j i) (hDU 1 j i)
      exact ⟨hi, hl, hi', hd⟩
    · obtain ⟨hi, hl⟩ := hill_error_reflected_moment (W 2) (hUm 2 j i) 5 (hiU 2 j i) (hLU 2 j i)
      obtain ⟨hi', hd⟩ := hill_error_reflected_moment (W 2) (hUm 2 j i) (m + 5) (hiU' 2 j i) (hDU 2 j i)
      exact ⟨hi, hl, hi', hd⟩
  · intro q i j
    fin_cases q
    · exact ⟨hiU 0 i j, hLU 0 i j, hiU' 0 i j, hDU 0 i j⟩
    · exact ⟨hiE, hLE, hiE', hDE⟩
    · exact ⟨hiU 1 i j, hLU 1 i j, hiU' 1 i j, hDU 1 i j⟩
    · exact ⟨hiU 2 i j, hLU 2 i j, hiU' 2 i j, hDU 2 i j⟩

/-- For the separated Hill cost, one extra unit in the moment count pays
for the inverse scale of the physical displacement row. -/
theorem physical_gap_hill_far_mass_le
    {H F₀ F C B : ℝ} {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {u du U : Space → ℂ} (hH : 0 < H) (hsmall : H ≤ Real.exp (-1)) (hF : F₀ ≤ F)
    (hB : 0 ≤ B) (hΔ : ∀ j ∈ levels, Δ j ≤ Real.log H⁻¹ / 32)
    (hu : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • u ξ)) 2 volume)
    (hdu : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • du ξ) 2 volume)
    (hU : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume)
    (z : GapL²) (hz : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 ≤ B * H⁻¹ ^ 2 * annularTailMass u du U ^ 2) :
    let X := annularTailX levels K Δ F₀ C H u du
    let Y := annularTailY levels K Δ F₀ C H U
    Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * H ^ (2 * (levels.card + 1 + 3)) *
      (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ 8 * B * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro X Y
  have h := level_gap_separated_mass_sq_le hH hsmall hF hΔ hu hdu hU
    (n := 2 * (levels.card + 3)) le_rfl
  have he : Real.exp (-F) ^ 2 = Real.exp (-2 * F) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hp : H ^ (2 * (levels.card + 1 + 3)) * H⁻¹ ^ 2 = H ^ (2 * (levels.card + 3)) := by
    rw [show 2 * (levels.card + 1 + 3) = 2 * (levels.card + 3) + 2 by omega, pow_add,
      mul_assoc, ← mul_pow, mul_inv_cancel₀ hH.ne', one_pow, mul_one]
  have hpow : H ^ (2 : ℕ) ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH
      (hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))) (by norm_num)
  calc
    _ ≤ Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * H ^ (2 * (levels.card + 1 + 3)) *
        (B * H⁻¹ ^ 2 * annularTailMass u du U ^ 2) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = B * (Real.exp (-2 * F) * H ^ (1 / 2 : ℝ) * H ^ (2 * (levels.card + 3)) *
        annularTailMass u du U ^ 2) := by rw [he, ← hp]; ring
    _ ≤ B * (8 * H ^ (2 : ℕ) * (X ^ 2 + Y ^ 2)) := mul_le_mul_of_nonneg_left h hB
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num : 0 ≤ (8 : ℝ)))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) hB).trans_eq (by ring)

/-- The three physical cutoff kernels share one pair of moment budgets on
all active slices of a fixed schedule. The high moment order matches the
ordered error bound with loss ten. -/
theorem exists_physical_gap_hill_cutoff_kernel_budgets
    {s₀ h δ l u c : ℝ} (hh : 0 < h) (hc : 0 < c) (hl : 0 < l) (hlu : l ≤ u)
    {V : ℝ → ℝ} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hprof : ∀ k, ContDiff ℝ ∞ (levelGapProfiles V S χ k))
    (hper : ∀ k v, Function.Periodic (fun θ ↦ levelGapProfiles V S χ k (v, θ)) Real.pi)
    (hχ : ∀ v ∉ Icc l u, χ v = 0)
    {U : Set Space} (hU : IsCompact U) {y₀ : Space} (hy₀ : y₀ ∉ U)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hext : ∀ t x, x ∉ U → ∀ i j, g i j (t, x) = g₀ i j)
    (hell : ∀ a > s₀, ∀ (x ξ : Space), c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k))) (n : ℕ) :
    let H := sourceScheduleScale h δ
    let m := 4 * (n + 3) + 10
    let W t k := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V S χ k
      (fun z : ST ↦ levelScheduleMetric g z.1 z.2) H (levelGapFastPhase h δ) t) y₀
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ t > s₀, ∀ k i j,
      Measurable (Function.uncurry fun x ξ ↦ (W t k).amplitude x ξ i j) ∧
      ∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
        (∀ x ξ, ‖(W t k).amplitude x ξ i j‖ ≤ E x) ∧
        (∀ x ξ η, ‖(W t k).amplitude x ξ i j - (W t k).amplitude x η i j‖ ≤ H t * E x * ‖ξ - η‖) ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (m + 5)) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ (m + 5) ∂Σ) ≤ D * H t ^ (-((m : ℝ) + (10 : ℕ)) / 2) := by
  intro H m W
  let p := 2 * (n + 3) + 5
  have hs (k : Fin 3) (v : ℝ) (hv : v ∉ Icc l u) (θ : ℝ) :=
    levelGapProfiles_eq_zero_of_cutoff_zero (V := V) (S := S) (hχ v hv) k θ
  choose L D hL hD hb using fun (k : Fin 3) (i j : Fin 2) ↦
    exists_scheduled_physical_hill_amplitude_bounds hh hc hl hlu k (hprof k) (hper k) (hs k)
      hU hy₀ hg hext hell hH hlow hhigh i j p
  have hsum {b : Fin 3 → Fin 2 → Fin 2 → ℝ} (hb : ∀ k i j, 0 ≤ b k i j) (k i j) :
      b k i j ≤ ∑ k, ∑ i, ∑ j, b k i j :=
    (Finset.single_le_sum (fun j _ ↦ hb k i j) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hb k i j) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ hb k i j) (Finset.mem_univ k)))
  refine ⟨∑ k, ∑ i, ∑ j, L k i j, ∑ k, ∑ i, ∑ j, D k i j,
    Finset.sum_nonneg (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hL k i j),
    Finset.sum_nonneg (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hD k i j), ?_⟩
  intro t ht k i j
  refine ⟨measurable_physical_hill_profile_amplitude hl k (hprof k) (hs k) hg t H _ y₀ i j, ?_⟩
  obtain ⟨E, hEm, hE, hEb, hEl, hEi, hEL, hEi', hED⟩ := hb k i j t ht
  have hm : m = 2 * p := by dsimp only [m, p]; omega
  have hHp : 0 < H t := mul_pos hh (Real.exp_pos _)
  have he : (H t)⁻¹ ^ (p + 5) = H t ^ (-((m : ℝ) + (10 : ℕ)) / 2) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hHp.le, hm]
    congr 1
    push_cast
    ring
  refine ⟨E, hEm, hE, hEb, hEl, hEi, hEL.trans (hsum hL k i j), hm ▸ hEi', ?_⟩
  rw [hm] at he ⊢
  rw [← he]
  exact hED.trans (mul_le_mul_of_nonneg_right (hsum hD k i j) (by positivity))

private theorem hill_error_quadratic_increment {H : ℝ} (hH : 0 ≤ H)
    (g : Fin 3 → Fin 3 → ℂ) (ξ η : Space) :
    let b (x : Space) (i : Fin 3) := ((H * ((2 * Real.pi) • x) i : ℝ) : ℂ)
    ‖(∑ i, ∑ j, g i j * b ξ i * b ξ j) - ∑ i, ∑ j, g i j * b η i * b η j‖ ≤
      H * ((2 * Real.pi) ^ 2 * ∑ i, ∑ j, ‖g i j‖) *
        (1 + H * ‖ξ‖ + H * ‖η‖) ^ 2 * ‖ξ - η‖ := by
  intro b
  let T₀ := 2 * Real.pi
  have hT : 0 ≤ T₀ := Real.two_pi_pos.le
  have hb (x : Space) (i : Fin 3) : ‖b x i‖ ≤ H * T₀ * ‖x‖ := by
    change ‖((H * (T₀ • x) i : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hH, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hH
    have h := PiLp.norm_apply_le (T₀ • x) i
    rw [norm_smul, Real.norm_eq_abs T₀, abs_of_nonneg hT] at h
    exact h
  have hsub (i : Fin 3) : b ξ i - b η i = b (ξ - η) i := by
    simp only [b, smul_sub, PiLp.sub_apply, mul_sub, Complex.ofReal_sub]
  let N := H * ‖ξ‖ + H * ‖η‖
  have hN : 0 ≤ N := add_nonneg (mul_nonneg hH (norm_nonneg _)) (mul_nonneg hH (norm_nonneg _))
  have hN' : N ≤ (1 + N) ^ 2 := by nlinarith only [hN, sq_nonneg N]
  have hp (i j : Fin 3) : ‖b ξ i * b ξ j - b η i * b η j‖ ≤
      H * T₀ ^ 2 * (1 + N) ^ 2 * ‖ξ - η‖ := by
    rw [show b ξ i * b ξ j - b η i * b η j =
      (b ξ i - b η i) * b ξ j + b η i * (b ξ j - b η j) by ring, hsub i, hsub j]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ (H * T₀ * ‖ξ - η‖) * (H * T₀ * ‖ξ‖) + (H * T₀ * ‖η‖) * (H * T₀ * ‖ξ - η‖) :=
        add_le_add (mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) (by positivity))
          (mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) (by positivity))
      _ = (H * T₀ ^ 2 * N) * ‖ξ - η‖ := by dsimp only [N]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN' (by positivity)) (norm_nonneg _)
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, mul_assoc, ← mul_sub]
  calc
    _ ≤ ∑ i, ∑ j, ‖g i j‖ * (H * T₀ ^ 2 * (1 + N) ^ 2 * ‖ξ - η‖) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hp i j) (norm_nonneg _)))
    _ = _ := by simp only [← Finset.sum_mul]; dsimp only [N, T₀]; ring

/-- Covector increments of the actual generator are controlled by the same
Fourier density as its quadratic growth, including at the exterior atom. -/
theorem norm_annular_hill_matrix_kernel_sub_le {H : ℝ} (hH : 0 ≤ H) (V : ℝ)
    (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (x ξ η : Space) (i j : Fin 2) :
    let E := if x = 0 then 1 + |V| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖
      else (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖𝓕 (g₁ k l) x‖
    let a := annularHillMatrixKernel H V g₀ g₁
    ‖a.amplitude x ξ i j - a.amplitude x η i j‖ ≤ H * E *
      (1 + H * ‖ξ‖ + H * ‖η‖) ^ 2 * ‖ξ - η‖ := by
  intro E a
  have hE : 0 ≤ E := by dsimp only [E]; split <;> positivity
  have hR : 0 ≤ H * E * (1 + H * ‖ξ‖ + H * ‖η‖) ^ 2 * ‖ξ - η‖ := by positivity
  by_cases hx : x = 0
  · fin_cases i <;> fin_cases j <;>
      simp only [a, annularHillMatrixKernel, Matrix.of_apply, hx, ite_true] <;>
      try (first | change ‖(0 : ℂ) - 0‖ ≤ _ | change ‖(1 : ℂ) - 1‖ ≤ _)
    all_goals try (rw [sub_self, norm_zero]; exact hR)
    let P (y : Space) := ∑ k, ∑ l, g₀ k l * ((H * ((2 * Real.pi) • y) k : ℝ) : ℂ) *
      ((H * ((2 * Real.pi) • y) l : ℝ) : ℂ)
    change ‖-(P ξ + (V : ℂ)) - -(P η + (V : ℂ))‖ ≤ _
    have h := hill_error_quadratic_increment hH g₀ ξ η
    rw [neg_sub_neg, add_sub_add_right_eq_sub, norm_sub_rev]
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (norm_nonneg _))
    apply mul_le_mul_of_nonneg_left _ hH
    rw [show E = 1 + |V| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖ by simp only [E, hx, ite_true]]
    exact le_add_of_nonneg_left (by positivity)
  · fin_cases i <;> fin_cases j <;>
      simp only [a, annularHillMatrixKernel, Matrix.of_apply, hx, ite_false] <;>
      try change ‖(0 : ℂ) - 0‖ ≤ _
    all_goals try (rw [sub_self, norm_zero]; exact hR)
    let P (y : Space) := ∑ k, ∑ l, ((H * ((2 * Real.pi) • y) k : ℝ) : ℂ) *
      ((H * ((2 * Real.pi) • y) l : ℝ) : ℂ) * 𝓕 (g₁ k l) x
    change ‖-P ξ - -P η‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev]
    have h := hill_error_quadratic_increment hH (fun k l ↦ 𝓕 (g₁ k l) x) ξ η
    dsimp only at h
    have he (k l : Fin 3) (b c : ℂ) : 𝓕 (g₁ k l) x * b * c = b * c * 𝓕 (g₁ k l) x := by ring
    simp_rw [he] at h
    simpa only [P, E, hx, ite_false] using h

private theorem hill_generator_moment_le
    (V : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (d : ℕ) (M : ℝ)
    (hM : ∀ i j, (∫ x, ‖𝓕 (g₁ i j) x‖ * (1 + ‖x‖) ^ d) ≤ M) :
    let E (x : Space) := if x = 0 then 1 + |V| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖
      else (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖𝓕 (g₁ k l) x‖
    Integrable (fun x ↦ E x * (1 + ‖x‖) ^ d) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ d ∂Σ) ≤
        (2 * Real.pi) ^ 2 * (9 * M) + (1 + |V| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖) := by
  intro E
  let κ := (2 * Real.pi) ^ 2
  let A := 1 + |V| + κ * ∑ k, ∑ l, ‖g₀ k l‖
  let f (i j : Fin 3) (x : Space) := ‖𝓕 (g₁ i j) x‖ * (1 + ‖x‖) ^ d
  let I (x : Space) := E x * (1 + ‖x‖) ^ d
  have hf (i j) : Integrable (f i j) := by
    have hi := (integrable_add_measure.mp (integrable_displacement_coefficient_moment (g₁ i j) 0 d)).1
    refine hi.congr ?_
    filter_upwards [ae_iff.mpr (show volume {x : Space | ¬ x ≠ 0} = 0 by
      rw [show {x : Space | ¬ x ≠ 0} = {0} by ext x; simp]; exact measure_singleton _)] with x hx
    simp only [f, ite_eq_right hx]
  have hsum : Integrable (fun x ↦ κ * ∑ i, ∑ j, f i j x) :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf i j).const_mul _
  have he : I =ᵐ[volume] fun x ↦ κ * ∑ i, ∑ j, f i j x := by
    filter_upwards [ae_iff.mpr (show volume {x : Space | ¬ x ≠ 0} = 0 by
      rw [show {x : Space | ¬ x ≠ 0} = {0} by ext x; simp]; exact measure_singleton _)] with x hx
    simp only [I, E, ite_eq_right hx, f, κ, mul_assoc, Finset.sum_mul]
  have hvol := hsum.congr he.symm
  have hdir : Integrable I (Measure.dirac (0 : Space)) := integrable_dirac eNorm_lt_top
  refine ⟨hvol.add_measure hdir, ?_⟩
  change (∫ x, I x ∂Σ) ≤ κ * (9 * M) + A
  rw [integral_add_measure hvol hdir, integral_congr_ae he, integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf i j)]
  have hI0 : I 0 = A := by simp only [I, E, A, κ, ite_true, norm_zero, add_zero, one_pow, mul_one]
  rw [integral_dirac, hI0]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, f i j x := by
      exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ (fun j _ ↦ hf i j)
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, M := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hM i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]; ring

/-- Uniform moments of the metric deviation give the actual generator's
ordered-error envelope; the constant metric and potential are charged at the
atom in both budgets. -/
theorem exists_physical_gap_hill_generator_kernel_budget
    {A L D : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D) (m loss : ℕ) :
    ∃ L' D' : ℝ, 0 ≤ L' ∧ 0 ≤ D' ∧
    ∀ {H V : ℝ} (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → 𝓢(Space, ℂ)),
    0 < H → H ≤ 1 → (1 + |V| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖) ≤ A →
    (∀ i j, (∫ x, ‖𝓕 (g₁ i j) x‖ * (1 + ‖x‖) ^ 5) ≤ L) →
    (∀ i j, (∫ x, ‖𝓕 (g₁ i j) x‖ * (1 + ‖x‖) ^ (m + 5)) ≤ D * H ^ (-((m : ℝ) + loss) / 2)) →
    let a := annularHillMatrixKernel H V g₀ g₁
    ∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∀ i j x ξ, ‖a.amplitude x ξ i j‖ ≤ E x * (1 + H * ‖ξ‖) ^ 2) ∧
      (∀ i j x ξ η, ‖a.amplitude x ξ i j - a.amplitude x η i j‖ ≤
        H * E x * (1 + H * ‖ξ‖ + H * ‖η‖) ^ 2 * ‖ξ - η‖) ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ L' ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (m + 5)) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ (m + 5) ∂Σ) ≤ D' * H ^ (-((m : ℝ) + loss) / 2) := by
  let κ := (2 * Real.pi) ^ 2
  refine ⟨κ * (9 * L) + A, κ * (9 * D) + A, by positivity, by positivity, ?_⟩
  intro H V g₀ g₁ hH hH₁ ha hLo hHi a
  let E (x : Space) := if x = 0 then 1 + |V| + κ * ∑ k, ∑ l, ‖g₀ k l‖
    else κ * ∑ k, ∑ l, ‖𝓕 (g₁ k l) x‖
  obtain ⟨hi, h0⟩ := hill_generator_moment_le V g₀ g₁ 5 L hLo
  obtain ⟨hi', h1⟩ := hill_generator_moment_le V g₀ g₁ (m + 5) _ hHi
  refine ⟨E, ?_, fun x ↦ ?_, fun i j x ξ ↦ norm_annular_hill_matrix_kernel_le H V hH.le g₀ g₁ x ξ i j,
    fun i j x ξ η ↦ norm_annular_hill_matrix_kernel_sub_le hH.le V g₀ g₁ x ξ η i j,
    hi, h0.trans (add_le_add_right ha _), hi', ?_⟩
  · exact Measurable.ite (measurableSet_singleton _) measurable_const
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        (𝓕 (g₁ i j)).continuous.measurable.norm))
  · dsimp only [E]; split <;> positivity
  · let b := H ^ (-((m : ℝ) + loss) / 2)
    have hb : 1 ≤ b := by
      dsimp only [b]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH hH₁
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) two_pos.le)
    refine h1.trans ?_
    change κ * (9 * (D * b)) + _ ≤ (κ * (9 * D) + A) * b
    rw [add_mul]
    exact add_le_add (le_of_eq (by ring)) (ha.trans (le_mul_of_one_le_right hA hb))

end NLW
