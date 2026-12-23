module

public import NLW.Radial.WaveActualCoefficientDecay
public import NLW.Radial.WaveActualCoefficientWords

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivative of the large coefficient and the incident waves

Lemma 6.2 and (5.7). The leading term of the derivative in `x` of the large coefficient is written
with the cutoff of the chart in the chord distance and with the second derivative in `x` of the
leading fast coefficient. The waves of the wave test have a planar cutoff and the derivative in the
fast axial variable only. Under the hypotheses of the theorem, the derivative in `x` of the large
coefficient, divided by `ε`, has a leading term which differs from the sum of the slopes by at most
a constant times `ε`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space

variable {a aStar J D d : ℝ} {N Λ : ℕ}

private theorem mul_inv_sq_le {κ X : ℝ} (hκ : 0 ≤ κ) (hX : 0 ≤ X) :
    κ ^ 2 * (X * ((1 + κ) ^ 2)⁻¹) ≤ X := by
  have h₁ : κ ^ 2 * ((1 + κ) ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hκ (le_add_of_nonneg_left zero_le_one) 2
  calc
    _ = X * (κ ^ 2 * ((1 + κ) ^ 2)⁻¹) := by ring
    _ ≤ _ := mul_le_of_le_one_right hX h₁

/-- The bound of the second axial derivative of the leading coefficient, and its decay outside the
disk of radius `2.1 D`. -/
private theorem axial_le {r : ℕ} {B ε κ x : ℝ} {u θ : ℝ × ℝ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (hε : 0 < ε)
    (hD : D = ε ^ (-1 / 256 : ℝ)) (hd : 0 < d) (hκ₀ : 0 ≤ κ) (H : WaveActualBudget 2 r B ε P S)
    (k : Fin P.count) (hκ : a < κ) (n : ℕ) :
    |waveActualAxial (S.fast () k 0) n ((κ, x), (u, θ))| ≤ 72 * (B * ((1 + κ) ^ 2)⁻¹) ∧
    (21 / 10 * D ≤ ‖(!₂[u.1, u.2] : EuclideanSpace ℝ (Fin 2))‖ →
      |waveActualAxial (S.fast () k 0) n ((κ, x), (u, θ))| ≤
        72 * (20 ^ 256 * B * ε * ((1 + κ) ^ 2)⁻¹)) := by
  constructor
  · refine abs_waveActualAxial_le (H.rapid k 0 (Nat.zero_le _)) n hκ fun l hl i hi => ?_
    have h₁ := H.fast k 0 (Nat.zero_le _) l hl i hi ⟨(κ, u), hκ.le, mem_univ _⟩
    rw [mul_zero, pow_zero, mul_one, profileSlowWeight, abs_of_nonneg hκ₀] at h₁
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (SlowProfile.jetSeminorm_nonneg _ _ _ _)) h₁
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right Metric.infDist_nonneg))
  · intro hu
    exact abs_waveActualAxial_le (H.rapid k 0 (Nat.zero_le _)) n hκ fun l hl i hi =>
      waveActual_jetSeminorm_le_of_far P S hε hD hd H k hl hi (z := ⟨(κ, u), hκ.le, mem_univ _⟩)
        hκ₀ hu

private theorem scaled_planar {R ε : ℝ} (hε : 0 < ε) (p y : UnitSphere) :
    ‖(!₂[(frameProjection p (ε • R • (y : Space))).1, (frameProjection p (ε • R • (y : Space))).2] :
      EuclideanSpace ℝ (Fin 2))‖ = ε * waveActualPlanar p R y := by
  have h₁ : frameProjection p (ε • R • (y : Space)) = ε • frameProjection p (R • (y : Space)) := by
    rw [← frameProjectionCLM_apply, map_smul, frameProjectionCLM_apply]
  have h₂ : (!₂[(frameProjection p (ε • R • (y : Space))).1,
      (frameProjection p (ε • R • (y : Space))).2] : EuclideanSpace ℝ (Fin 2)) =
      ε • !₂[(frameProjection p (R • (y : Space))).1, (frameProjection p (R • (y : Space))).2] := by
    rw [h₁]
    ext j
    fin_cases j <;> rfl
  rw [h₂, norm_smul, Real.norm_of_nonneg hε.le, waveActualPlanar]

/-- The slope of the incident waves of the chart `k` at a point of the sphere. -/
private noncomputable def slope (P : InwardPacketData N Λ aStar J D d) (ε K R : ℝ)
    (k : Fin P.count) (x : ℝ) (Θ : ℝ × ℝ) (y : UnitSphere) : ℝ :=
  wavePacketIncidentSlope N Λ ε (P.envelope k) (waveActualTaper ε K (D / ε)) Θ
    (wavePacketCoordinates (P.centers k) R (y, x))

private theorem slope_eq {δ : ℝ} {labels : IncidentLabels N Λ}
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {r : ℕ} {B ε K R x : ℝ}
    (H : WaveActualBudget 2 r B ε P S) (p : ∀ k, InitialProfile a labels (P.envelope k))
    (hlead : ∀ k, S.fast () k 0 = (p k).F0) (hQ : ∀ k i, IsIncidentWave N (Λ : ℝ) δ (P.envelope k) i
      (incidentWave N Λ (P.envelope k) i)) (hκa : a < 1 + ε * x) (hκ : 1 - δ < 1 + ε * x)
    (k : Fin P.count) (Θ : ℝ × ℝ) (y : UnitSphere) :
    slope P ε K R k x Θ y = waveActualLeft ε (1 + ε * x) * inwardRadialCutoff ((1 + ε * x) / K) *
      waveActualBump ((D / ε)⁻¹ •
        wavePacketAngular (wavePacketCoordinates (P.centers k) R (y, x))) *
        ((1 + ε * x) ^ 2 * (2 * waveActualAxial (S.fast () k 0) labels.d ((1 + ε * x, x),
          (frameProjection (P.centers k) (ε • R • (y : Space)), (2 * Real.pi) • Θ +
            ((Λ : ℝ) / labels.P) • frameProjection (P.centers k) (R • (y : Space)))))) := by
  have hF : RapidProfile a univ (p k).F0.representative := hlead k ▸ H.rapid k 0 (Nat.zero_le _)
  rw [slope, wavePacketIncidentSlope_eq_waveActualAxial (p k) hF (hQ k) hκa hκ, hlead k]
  rfl

/-- The sum of the slopes over the disjoint regions of the charts. -/
@[expose] noncomputable def waveActualSlopeSum (P : InwardPacketData N Λ aStar J D d) (ε K R : ℝ)
    (x : ℝ) (Θ : ℝ × ℝ) (y : UnitSphere) : ℝ :=
  ∑ k, (wavePacketRegion (P.centers k) R (6 * (D / ε))).indicator (fun y =>
    wavePacketIncidentSlope N Λ ε (P.envelope k) (waveActualTaper ε K (D / ε)) Θ
      (wavePacketCoordinates (P.centers k) R (y, x))) y

private theorem slopeSum_eq (P : InwardPacketData N Λ aStar J D d) {ε R : ℝ} (hε : 0 < ε)
    (hD : 0 < D) (hR : 0 < R) (hRJ : R * ε = J) (K x : ℝ) (Θ : ℝ × ℝ) {y : UnitSphere}
    {k : Fin P.count} (hy : y ∈ wavePacketRegion (P.centers k) R (6 * (D / ε))) :
    waveActualSlopeSum P ε K R x Θ y = slope P ε K R k x Θ y := by
  rw [waveActualSlopeSum, Finset.sum_eq_single k]
  · exact indicator_of_mem hy _
  · intro i _ hik
    refine indicator_of_notMem (fun hi => ?_) _
    have h₁ := P.geometry.outer_separated hik
    have h₂ : D / ε / R = D / J := by rw [div_div, mul_comm ε, hRJ]
    exact disjoint_left.1 (disjoint_wavePacketRegion hR (div_pos hD hε)
      (p := P.centers i) (p' := P.centers k) (by rw [h₂]; exact h₁)) hi hy
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem abs_slope_le {δ : ℝ} {labels : IncidentLabels N Λ}
    (P : InwardPacketData N Λ aStar J D d) (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    {r : ℕ} {B ε K R x : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (hD : D = ε ^ (-1 / 256 : ℝ)) (hd : 0 < d)
    (H : WaveActualBudget 2 r B ε P S) (p : ∀ k, InitialProfile a labels (P.envelope k))
    (hlead : ∀ k, S.fast () k 0 = (p k).F0) (hQ : ∀ k i, IsIncidentWave N (Λ : ℝ) δ (P.envelope k) i
      (incidentWave N Λ (P.envelope k) i)) (ha : 0 ≤ a) (hκa : a < 1 + ε * x)
    (hκ : 1 - δ < 1 + ε * x) (k : Fin P.count) (Θ : ℝ × ℝ) (y : UnitSphere)
    (hfar : 21 / 10 * (D / ε) ≤ waveActualPlanar (P.centers k) R y) :
    |slope P ε K R k x Θ y| ≤ 144 * (20 ^ 256 * B * ε) := by
  have hκ₀ : 0 ≤ 1 + ε * x := ha.trans hκa.le
  rw [slope_eq P S H p hlead hQ hκa hκ, abs_mul]
  have h₁ := (axial_le (κ := 1 + ε * x) (x := x) (u := frameProjection (P.centers k)
    (ε • R • (y : Space))) (θ := (2 * Real.pi) • Θ + ((Λ : ℝ) / labels.P) •
      frameProjection (P.centers k) (R • (y : Space))) P S hε hD hd hκ₀ H k hκa labels.d).2 (by
        rw [scaled_planar hε]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hfar hε.le)
        field_simp)
  set X := waveActualAxial (S.fast () k 0) labels.d ((1 + ε * x, x),
    (frameProjection (P.centers k) (ε • R • (y : Space)), (2 * Real.pi) • Θ +
      ((Λ : ℝ) / labels.P) • frameProjection (P.centers k) (R • (y : Space))))
  have h₂ : |waveActualLeft ε (1 + ε * x) * inwardRadialCutoff ((1 + ε * x) / K) *
      waveActualBump ((D / ε)⁻¹ •
        wavePacketAngular (wavePacketCoordinates (P.centers k) R (y, x)))| ≤ 1 := by
    have g₁ := waveActualLeft_mem_Icc ε (1 + ε * x)
    have g₂ : inwardRadialCutoff ((1 + ε * x) / K) ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have g₃ := waveActualBump.nonneg (x := (D / ε)⁻¹ •
      wavePacketAngular (wavePacketCoordinates (P.centers k) R (y, x)))
    have g₄ := waveActualBump.le_one (x := (D / ε)⁻¹ •
      wavePacketAngular (wavePacketCoordinates (P.centers k) R (y, x)))
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg g₁.1 g₂.1) g₃)]
    exact (mul_le_mul (mul_le_mul g₁.2 g₂.2 g₂.1 zero_le_one) g₄ g₃ (by norm_num)).trans_eq
      (by norm_num)
  refine (mul_le_of_le_one_left (abs_nonneg _) h₂).trans ?_
  rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (1 + ε * x) ^ 2 * (2 * (72 * (20 ^ 256 * B * ε * ((1 + (1 + ε * x)) ^ 2)⁻¹))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ zero_le_two) (sq_nonneg _)
    _ = 144 * ((1 + ε * x) ^ 2 * (20 ^ 256 * B * ε * ((1 + (1 + ε * x)) ^ 2)⁻¹)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_inv_sq_le hκ₀ (by positivity)) (by norm_num)

private theorem chart_diff_le {δ : ℝ} {labels : IncidentLabels N Λ}
    (P : InwardPacketData N Λ aStar J D d) (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    {r : ℕ} {B ε K R x : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 ≤ B) (hD : D = ε ^ (-1 / 256 : ℝ))
    (hD₀ : 0 < D) (hd : 0 < d) (hR : 0 < R) (hRJ : R * ε = J)
    (H : WaveActualBudget 2 r B ε P S) (p : ∀ k, InitialProfile a labels (P.envelope k))
    (hlead : ∀ k, S.fast () k 0 = (p k).F0) (hQ : ∀ k i, IsIncidentWave N (Λ : ℝ) δ (P.envelope k) i
      (incidentWave N Λ (P.envelope k) i)) (ha : 0 ≤ a) (hκa : a < 1 + ε * x)
    (hκ : 1 - δ < 1 + ε * x) (k : Fin P.count) (Θ : ℝ × ℝ) (y : UnitSphere)
    (hy : 0 < sphereFrame (P.centers k) (y : Space) 2) :
    |waveActualLeft ε (1 + ε * x) * (1 + ε * x) ^ 2 *
      (waveActualCutoff D hD₀ (J • (P.centers k : Space)) ε (waveActualScale R (x, Θ, y)) *
        inwardRadialCutoff ((1 + ε * x) / K) * (2 * waveActualRadial (waveActualRadial
          (waveActualFast (S.fast () k 0) labels.d (P.centers k) ((Λ : ℝ) / labels.P) ε))
            (waveActualScale R (x, Θ, y)))) - slope P ε K R k x Θ y| ≤
              (288 + 144 * 20 ^ 256) * B * ε := by
  have hκ₀ : 0 ≤ 1 + ε * x := ha.trans hκa.le
  have h₁ := (axial_le (κ := 1 + ε * x) (x := x) (u := frameProjection (P.centers k)
    (ε • R • (y : Space))) (θ := (2 * Real.pi) • Θ + ((Λ : ℝ) / labels.P) •
      frameProjection (P.centers k) (R • (y : Space))) P S hε hD hd hκ₀ H k hκa labels.d).2
  have h₂ := abs_waveActualRadial_radial_fast_sub_le (H.rapid k 0 (Nat.zero_le _)) labels.d
    (P.centers k) ((Λ : ℝ) / labels.P) hε.le hε₁ (w := waveActualScale R (x, Θ, y)) hκa
    (B := B * ((1 + (1 + ε * x)) ^ 2)⁻¹) fun l hl i hi => by
      have h₁ := H.fast k 0 (Nat.zero_le _) l hl i hi ⟨(1 + ε * x,
        frameProjection (P.centers k) (ε • R • (y : Space))), hκa.le, mem_univ _⟩
      rw [mul_zero, pow_zero, mul_one, profileSlowWeight, abs_of_nonneg hκ₀] at h₁
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (SlowProfile.jetSeminorm_nonneg _ _ _ _)) h₁
      exact le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_right Metric.infDist_nonneg))
  rw [slope_eq P S H p hlead hQ hκa hκ]
  change |waveActualRadial (waveActualRadial (waveActualFast (S.fast () k 0) labels.d (P.centers k)
    ((Λ : ℝ) / labels.P) ε)) (waveActualScale R (x, Θ, y)) -
      waveActualAxial (S.fast () k 0) labels.d
      ((1 + ε * x, x), (frameProjection (P.centers k) (ε • R • (y : Space)), (2 * Real.pi) • Θ +
        ((Λ : ℝ) / labels.P) • frameProjection (P.centers k) (R • (y : Space))))| ≤ _ at h₂
  set X := waveActualAxial (S.fast () k 0) labels.d ((1 + ε * x, x),
    (frameProjection (P.centers k) (ε • R • (y : Space)), (2 * Real.pi) • Θ +
      ((Λ : ℝ) / labels.P) • frameProjection (P.centers k) (R • (y : Space))))
  set Z := waveActualRadial (waveActualRadial (waveActualFast (S.fast () k 0) labels.d
    (P.centers k) ((Λ : ℝ) / labels.P) ε)) (waveActualScale R (x, Θ, y))
  set c := waveActualCutoff D hD₀ (J • (P.centers k : Space)) ε
    (waveActualScale R (x, Θ, y)) with hc
  set b := waveActualBump ((D / ε)⁻¹ •
    wavePacketAngular (wavePacketCoordinates (P.centers k) R (y, x))) with hb
  have g₁ := waveActualLeft_mem_Icc ε (1 + ε * x)
  have g₂ : inwardRadialCutoff ((1 + ε * x) / K) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have g₃ : c ∈ Icc (0 : ℝ) 1 := radialCutoff_mem_Icc _ _ _
  have g₄ : b ∈ Icc (0 : ℝ) 1 := ⟨waveActualBump.nonneg, waveActualBump.le_one⟩
  set χ := waveActualLeft ε (1 + ε * x)
  set T := inwardRadialCutoff ((1 + ε * x) / K)
  set β := ((1 + (1 + ε * x)) ^ 2)⁻¹
  have hβ : 0 ≤ β := by positivity
  have h₃ : |(c - b) * X| ≤ 72 * (20 ^ 256 * B * ε * β) := by
    by_cases hfar : 21 / 10 * (D / ε) ≤ waveActualPlanar (P.centers k) R y
    · rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (h₁ ?_)
      · exact abs_le.2 ⟨by linarith only [g₃.1, g₄.2], by linarith only [g₃.2, g₄.1]⟩
      · rw [scaled_planar hε]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hfar hε.le)
        field_simp
    · have hnear := (not_le.1 hfar).le
      have hDε : 0 < D / ε := div_pos hD₀ hε
      have e₁ : b = 1 := waveActualBump_eq_one hDε (by
        rw [waveActual_norm_angular_coordinates]
        linarith only [hnear, hDε])
      have e₂ : c = 1 := by
        refine radialCutoff_eq_one _ _ ?_
        have h₄ := (waveActualPlanar_bounds hR (P.centers k) y).2 hy
        have h₅ : R * dist y (P.centers k) ≤ 3 * (D / ε) := by
          refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
          refine h₄.trans ?_
          have h₆ := pow_le_pow_left₀ (norm_nonneg _) hnear 2
          change waveActualPlanar (P.centers k) R y ^ 2 ≤ _ at h₆
          have h₇ := sq_nonneg (D / ε)
          nlinarith only [h₆, h₇]
        have h₆ : ε • (waveActualScale R (x, Θ, (y : Space))).2.1 - J • (P.centers k : Space) =
            J • ((y : Space) - (P.centers k : Space)) := by
          change ε • R • (y : Space) - _ = _
          rw [smul_smul, mul_comm ε, hRJ, smul_sub]
        have h₇ : ‖J‖ = R * ε := by rw [← hRJ, Real.norm_of_nonneg (by positivity)]
        rw [h₆, norm_smul, ← dist_eq_norm, h₇]
        change R * ε * dist y (P.centers k) ≤ _
        calc
          _ = ε * (R * dist y (P.centers k)) := by ring
          _ ≤ ε * (3 * (D / ε)) := mul_le_mul_of_nonneg_left h₅ hε.le
          _ = _ := by field_simp
      rw [e₁, e₂, sub_self, zero_mul, abs_zero]
      positivity
  have e : χ * (1 + ε * x) ^ 2 * (c * T * (2 * Z)) - χ * T * b * ((1 + ε * x) ^ 2 * (2 * X)) =
      χ * T * ((1 + ε * x) ^ 2 * (2 * (c * (Z - X) + (c - b) * X))) := by ring
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg g₁.1 g₂.1)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_mul g₁.2 g₂.2 g₂.1 zero_le_one).trans_eq
    (one_mul 1))).trans ?_
  rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg _)]
  have h₄ : |c * (Z - X)| ≤ 144 * (B * β) * ε := by
    rw [abs_mul, abs_of_nonneg g₃.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) g₃.2).trans h₂
  calc
    _ ≤ (1 + ε * x) ^ 2 * (2 * (144 * (B * β) * ε + 72 * (20 ^ 256 * B * ε * β))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add h₄ h₃)) zero_le_two) (sq_nonneg _)
    _ = (1 + ε * x) ^ 2 * (((288 + 144 * 20 ^ 256) * B * ε) * β) := by ring
    _ ≤ _ := mul_inv_sq_le hκ₀ (by positivity)

/-- Lemma 6.2 and (5.7): the leading term of `ε⁻¹ ∂ₓ` of the large coefficient at a point of the
sphere, written with the factors `c`, `f` of the chart at this point, and the sum of the slopes of
the incident waves over the regions of the charts differ by at most a constant times `ε`. The
constant is `(288 + 144 * 20 ^ 256) B`. Among the hypotheses are the bounds `WaveActualBudget` of
the stage, that its leading fast coefficients are those of the incident waves (`hlead`), and that
`κ` is in the interval `κ > 1 - δ` where the incident waves are smooth. -/
theorem abs_leading_sub_waveActualSlopeSum_le {δ : ℝ} {labels : IncidentLabels N Λ}
    (P : InwardPacketData N Λ aStar J D d) (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    {r : ℕ} {B ε K R x : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 ≤ B) (hD : D = ε ^ (-1 / 256 : ℝ))
    (hD₀ : 0 < D) (hd : 0 < d) (hRJ : R * ε = J)
    (H : WaveActualBudget 2 r B ε P S) (p : ∀ k, InitialProfile a labels (P.envelope k))
    (hlead : ∀ k, S.fast () k 0 = (p k).F0) (hQ : ∀ k i, IsIncidentWave N (Λ : ℝ) δ (P.envelope k) i
      (incidentWave N Λ (P.envelope k) i)) (ha : 0 ≤ a) (hκa : a < 1 + ε * x)
    (hκ : 1 - δ < 1 + ε * x) (Θ : ℝ × ℝ) (y : UnitSphere) {c : InwardSpherePoint → ℝ}
    {f : ℕ → InwardSpherePoint → ℝ}
    (hc : WaveActualChart P S labels hD₀ ε (waveActualScale R (x, Θ, y)) c f) :
    |waveActualLeft ε (1 + ε * x) * (1 + ε * x) ^ 2 * (c (waveActualScale R (x, Θ, y)) *
      inwardRadialCutoff ((1 + ε * x) / K) * (2 * waveActualRadial (waveActualRadial (f 0))
        (waveActualScale R (x, Θ, y)))) - waveActualSlopeSum P ε K R x Θ y| ≤
          (288 + 144 * 20 ^ 256) * B * ε := by
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  have hR : 0 < R := by
    by_contra! h
    exact hJ.not_ge (hRJ ▸ mul_nonpos_of_nonpos_of_nonneg h hε.le)
  have hDε : 0 < D / ε := div_pos hD₀ hε
  have hpt : J⁻¹ • ε • (waveActualScale R (x, Θ, (y : Space))).2.1 = (y : Space) := by
    change J⁻¹ • ε • R • (y : Space) = _
    rw [smul_smul ε, mul_comm ε, hRJ, inv_smul_smul₀ hJ.ne']
  have hDJ : 4 * D / J = 4 * (D / ε) / R := by
    rw [← hRJ]
    field_simp
  have hdist (k : Fin P.count) : dist (J⁻¹ • ε • (waveActualScale R (x, Θ, (y : Space))).2.1)
      (P.centers k : Space) = dist y (P.centers k) := by rw [hpt, Subtype.dist_eq]
  rcases hc with ⟨k, hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  · rw [hdist] at hk
    have h₁ : 4 * D / J < 1 := by
      rw [div_lt_one hJ]
      linarith only [P.chart_inside, hD₀]
    have h₂ := waveActual_sphereFrame_pos (hk.trans_lt h₁)
    have h₃ : waveActualPlanar (P.centers k) R y < 6 * (D / ε) := by
      refine ((waveActualPlanar_bounds hR (P.centers k) y).1.trans
        (mul_le_mul_of_nonneg_left hk hR.le)).trans_lt ?_
      rw [hDJ, mul_div_cancel₀ _ hR.ne']
      linarith only [hDε]
    rw [slopeSum_eq P hε hD₀ hR hRJ K x Θ (waveActual_mem_region_iff.2 ⟨h₂, h₃⟩)]
    exact chart_diff_le P S hε hε₁ hB hD hD₀ hd hR hRJ H p hlead hQ ha hκa hκ k Θ y h₂
  · have h₀ : 0 ≤ 20 ^ 256 * B * ε := by positivity
    have h₁ : 144 * (20 ^ 256 * B * ε) ≤ (288 + 144 * 20 ^ 256) * B * ε := by
      have h₂ : 0 ≤ 288 * B * ε := by positivity
      linarith only [h₂, show (288 + 144 * 20 ^ 256) * B * ε = 288 * B * ε +
        144 * (20 ^ 256 * B * ε) by ring]
    simp only [zero_mul, mul_zero, zero_sub, abs_neg]
    by_cases hy : ∃ k, y ∈ wavePacketRegion (P.centers k) R (6 * (D / ε))
    · obtain ⟨k, hy⟩ := hy
      rw [slopeSum_eq P hε hD₀ hR hRJ K x Θ hy]
      refine (abs_slope_le P S hε hB hD hd H p hlead hQ ha hκa hκ k Θ y ?_).trans h₁
      have h₂ := hk k
      rw [hdist, hDJ, div_lt_iff₀ hR] at h₂
      have h₃ := (waveActualPlanar_bounds hR (P.centers k) y).2 hy.1
      have h₄ : (4 * (D / ε)) ^ 2 ≤ (R * dist y (P.centers k)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (h₂.trans_eq (mul_comm _ _)).le 2
      have h₅ : 0 ≤ waveActualPlanar (P.centers k) R y := norm_nonneg _
      refine (abs_le_of_sq_le_sq' ?_ h₅).2
      have h₆ := sq_nonneg (D / ε)
      nlinarith only [h₃, h₄, h₆]
    · have h₂ : waveActualSlopeSum P ε K R x Θ y = 0 :=
        Finset.sum_eq_zero fun k _ => indicator_of_notMem (fun h => hy ⟨k, h⟩) _
      rw [h₂, abs_zero]
      exact h₀.trans ((le_mul_of_one_le_left h₀ (by norm_num)).trans h₁)

end NLW
