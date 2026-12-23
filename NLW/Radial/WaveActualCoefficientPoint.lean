module

public import NLW.Radial.WaveActualCoefficientSlow
public import NLW.Radial.WaveActualCoefficientRadial
public import NLW.Acoustic.BaseFamilySeedEstInward

import all NLW.Angular.InwardGraphJetBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The correction of the interior approximation near a point of the sphere

Section 3.5, the passage from the charts to the sphere, and Lemma 6.2, the large coefficient. Near
each point of the sphere at most one chart contributes to the inward correction. There the
correction of the radial background, tapered to zero at `κ = K / 2`, has the factors and bounds of
`WaveActualLocal`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cover" => (ℝ × ℝ) × ℝ × Space

variable {a aStar J D d : ℝ} {N Λ : ℕ}

/-- The point `(θ, κ, y)` of the cover of the outer chart with the scaled variables `(x, R y, θ)`.
-/
@[expose] noncomputable def waveActualCover (ε R : ℝ) (w : InwardSpherePoint) : Cover :=
  (w.2.2, waveActualKappa ε w, R⁻¹ • w.2.1)

/-- The bounds of the coefficients of one stage of the inward histories which are used for the large
coefficient ((3.30)). The derivatives are of order at most `m`, the weights in `κ` and in the
distance to the support of the envelope have the powers `2` and `256`, and `D₁ = ε^(-1/128)`.
-/
structure WaveActualBudget (m r : ℕ) (B ε : ℝ) (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) : Prop where
  rapid : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative
  fast : ∀ k j, j ≤ r + 2 → ∀ l ≤ m, ∀ w ≤ m, ∀ z : profileDomain a,
    profileSlowWeight (tsupport (P.envelope k)) 2 256 z * (S.fast () k j).jetSeminorm l w z ≤
      B * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j)
  slow : ∀ j ≤ r, ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ m → ∀ t ≥ a, ∀ y : UnitSphere,
    |scaledSphereWord J w (fun x ↦ iteratedDerivWithin l (fun s ↦ (S.slow () j).value (s, x))
      (Ici a) t) y| ≤ B * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j + 2)

/-- The bounds of the tapered layer potential `Q` used for the large coefficient (Proposition 4.3
and Corollary 4.4). On the unit sphere it is periodic in the angles with the period `2 π`. Near the
points of the sphere with `1 - ε^(1/8) < κ ≤ K` it is smooth, and at these points its derivatives of
order at most `m` in the variables `(x, R y, θ)` are at most `B ε⁴`. -/
structure WaveActualLayer (m : ℕ) (B ε R K : ℝ) (Q : Cover → ℝ) : Prop where
  periodic₁ : ∀ θ κ (y : UnitSphere), Q (θ + (2 * Real.pi, 0), κ, y) = Q (θ, κ, y)
  periodic₂ : ∀ θ κ (y : UnitSphere), Q (θ + (0, 2 * Real.pi), κ, y) = Q (θ, κ, y)
  jets : ∀ w : InwardSpherePoint, ‖w.2.1‖ = R → 1 - ε ^ (1 / 8 : ℝ) < waveActualKappa ε w →
    waveActualKappa ε w ≤ K → WaveActualJet m (fun w => Q (waveActualCover ε R w)) w (B * ε ^ 4)

theorem seedInwardCorrection_waveActualCover (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ) (r : ℕ)
    {ε R : ℝ} (hR : R * ε = J) (hR₀ : R ≠ 0) (w : InwardSpherePoint) :
    seedInwardCorrection P S A r ε (waveActualCover ε R w) =
      S.physicalCorrection P A r ε (waveActualPhysical ε w) := by
  have h : J • R⁻¹ • w.2.1 = ε • w.2.1 := by
    rw [smul_smul, ← hR, mul_comm R, mul_assoc, mul_inv_cancel₀ hR₀, mul_one]
  change S.physicalCorrection P A r ε (waveActualKappa ε w, J • R⁻¹ • w.2.1, w.2.2) = _
  rw [h]
  rfl

private theorem cutoff_eq (hD : 0 < D) (c : Space) (ε : ℝ) (w : InwardSpherePoint) :
    physicalCutoff hD c (waveActualPhysical ε w) = waveActualCutoff D hD c ε w := rfl

/-- Near a point of a chart the inward correction is the slow part plus the fast part of this
chart. -/
theorem waveActual_physicalCorrection_chart (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ) (r : ℕ)
    {ε : ℝ} (hε : ε ≠ 0) (hD : 0 < D) (k : Fin P.count) {w : InwardSpherePoint}
    (hw : dist (J⁻¹ • ε • w.2.1) (P.centers k : Space) ≤ 4 * D / J) :
    (fun w => S.physicalCorrection P A r ε (waveActualPhysical ε w)) =ᶠ[𝓝 w] fun w =>
      S.physicalSlow P r ε (waveActualPhysical ε w) +
        waveActualCutoff D hD (J • (P.centers k : Space)) ε w * ∑ j ∈ Finset.range (r + 3),
          ε ^ (j + 2) * waveActualFast (S.fast () k j) A.d (P.centers k) ((Λ : ℝ) / A.P) ε w := by
  have hc : Continuous fun w => inwardGraphUnitCoordinates J (waveActualPhysical ε w) :=
    (contDiff_inwardGraphUnitCoordinates J).continuous.comp (continuous_waveActualPhysical ε)
  have h := (S.sphereCorrection_eventuallyEq_add_taperedFast P A r ε k
    (inwardGraphUnitCoordinates J (waveActualPhysical ε w)) hw)
  filter_upwards [hc.continuousAt.eventually h] with v hv
  have h₁ := congrFun (S.sphereTaperedFast_inwardGraphUnitCoordinates_eq P A r ε k hD)
    (waveActualPhysical ε v)
  rw [Function.comp_apply, cutoff_eq] at h₁
  rw [InwardSequenceStage.physicalCorrection, hv, add_sub_cancel_left, h₁]
  simp only [inwardSphereFastCoefficient_waveActualPhysical _ _ _ _ hε]

/-- Away from the charts the inward correction is the slow part. -/
theorem waveActual_physicalCorrection_slow (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ) (r : ℕ)
    {ε : ℝ} {w : InwardSpherePoint}
    (hw : ∀ k, 4 * D / J < dist (J⁻¹ • ε • w.2.1) (P.centers k : Space)) :
    (fun w => S.physicalCorrection P A r ε (waveActualPhysical ε w)) =ᶠ[𝓝 w] fun w =>
      S.physicalSlow P r ε (waveActualPhysical ε w) := by
  have hc : Continuous fun w => inwardGraphUnitCoordinates J (waveActualPhysical ε w) :=
    (contDiff_inwardGraphUnitCoordinates J).continuous.comp (continuous_waveActualPhysical ε)
  have h := S.sphereCorrection_eventuallyEq_sphereSlow P A r ε
    (inwardGraphUnitCoordinates J (waveActualPhysical ε w)) hw
  filter_upwards [hc.continuousAt.eventually h] with v hv
  rw [InwardSequenceStage.physicalCorrection, hv, sub_self, add_zero]

/-- The factors of the chart which contributes near a point, or zero if there is none. -/
@[expose] def WaveActualChart (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ) (hD : 0 < D)
    (ε : ℝ) (w : InwardSpherePoint) (c : InwardSpherePoint → ℝ)
    (f : ℕ → InwardSpherePoint → ℝ) : Prop :=
  (∃ k : Fin P.count, dist (J⁻¹ • ε • w.2.1) (P.centers k : Space) ≤ 4 * D / J ∧
    c = waveActualCutoff D hD (J • (P.centers k : Space)) ε ∧
    f = fun j => waveActualFast (S.fast () k j) A.d (P.centers k) ((Λ : ℝ) / A.P) ε) ∨
  ((∀ k, 4 * D / J < dist (J⁻¹ • ε • w.2.1) (P.centers k : Space)) ∧
    c = (fun _ => 0) ∧ f = fun _ _ => 0)

private theorem jet_zero {n : ℕ} {w : InwardSpherePoint} {B : ℝ} (hB : 0 ≤ B) :
    WaveActualJet n (fun _ : InwardSpherePoint => (0 : ℝ)) w B :=
  (WaveActualJet.const n (0 : ℝ) w).mono (by rwa [abs_zero])

private theorem fast_jet {m r : ℕ} {B ε : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha : 0 ≤ a) (H : WaveActualBudget m r B ε P S) (k : Fin P.count)
    {j : ℕ} (hj : j ≤ r + 2) {w : InwardSpherePoint} (hw : a < waveActualKappa ε w) :
    WaveActualJet m (waveActualFast (S.fast () k j) A.d (P.centers k) ((Λ : ℝ) / A.P) ε) w
      ((1 + |(Λ : ℝ) / A.P|) ^ m * 6 ^ m * B * ((1 + waveActualKappa ε w) ^ 2)⁻¹ *
        (ε ^ (-1 / 128 : ℝ)) ^ (8 * j)) := by
  have hκ : 0 < waveActualKappa ε w := ha.trans_lt hw
  refine (waveActualJet_fast (H.rapid k j hj) A.d (P.centers k) ((Λ : ℝ) / A.P)
    (by rwa [abs_of_pos hε]) hw (B := B * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j) *
      ((1 + waveActualKappa ε w) ^ 2)⁻¹) fun l hl i hi => ?_).mono (le_of_eq (by ring))
  have h := H.fast k j hj l hl i hi ⟨(waveActualKappa ε w,
    frameProjection (P.centers k) (ε • w.2.1)), hw.le, mem_univ _⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (SlowProfile.jetSeminorm_nonneg _ _ _ _)) h
  rw [profileSlowWeight, abs_of_pos hκ]
  exact le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_right Metric.infDist_nonneg))

/-- Section 6.1, the setting of (5.7) near a point `w` of the sphere with `1 - ε^(1/8) < κ ≤ K`: the
tapered correction by an inward stage with the bounds `WaveActualBudget` and a layer with the bounds
`WaveActualLayer` has the form of `waveActualCorrection`, with the bounds `WaveActualLocal` and the
decay `(1 + κ)^(-2)` of the fast coefficients. The constant depends on the order, the largest stage,
the labels and the bound `B` only. -/
theorem exists_waveActualLocal (A : IncidentLabels N Λ) (m M : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ A₀ ≥ (1 : ℝ), ∀ {a aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {r : ℕ}, r ≤ M →
      ∀ {ε R K : ℝ} {Q : Cover → ℝ}, 0 < ε → ε ≤ 1 → ∀ hD : 1 ≤ D, 1 ≤ K → R * ε = J →
      a = 1 - ε ^ (1 / 8 : ℝ) → ε * (ε ^ (-1 / 128 : ℝ)) ^ 8 ≤ 1 →
      WaveActualBudget (m + 2) r B ε P S → WaveActualLayer (m + 1) B ε R K Q →
      ∀ {w : InwardSpherePoint}, ‖w.2.1‖ = R → a < waveActualKappa ε w →
        waveActualKappa ε w ≤ K →
        ∃ c f, WaveActualChart P S A (zero_lt_one.trans_le hD) ε w c f ∧
          WaveActualLocal m r A₀ ε (ε ^ (-1 / 128 : ℝ)) ((1 + waveActualKappa ε w) ^ 2)⁻¹
            (fun w => inwardRadialCutoff (waveActualKappa ε w / K))
            (fun w => S.physicalSlow P r ε (waveActualPhysical ε w)) c
            (fun w => Q (waveActualCover ε R w)) f w ∧
          (fun w => inwardRadialCutoff (waveActualKappa ε w / K) *
            (seedInwardCorrection P S A r ε + Q) (waveActualCover ε R w)) =ᶠ[𝓝 w]
              waveActualCorrection r ε (fun w => inwardRadialCutoff (waveActualKappa ε w / K))
                (fun w => S.physicalSlow P r ε (waveActualPhysical ε w)) c
                (fun w => Q (waveActualCover ε R w)) f := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_waveActual_cutoff_jets (m + 1)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_waveActual_slow m M
  obtain ⟨C₃, hC₃, h₃⟩ := exists_waveActualCutoff_jets (m + 1)
  let F : ℝ := (1 + |(Λ : ℝ) / A.P|) ^ (m + 2) * 6 ^ (m + 2) * B
  have hF : 0 ≤ F := by positivity
  have hC₁₀ := zero_le_one.trans hC₁
  have hCB : 0 ≤ C₂ * B := mul_nonneg hC₂ hB
  let A₀ : ℝ := C₁ + C₂ * B + C₃ + F + B
  have l₁ : C₁ ≤ A₀ := by change _ ≤ C₁ + C₂ * B + C₃ + F + B; linarith only [hCB, hC₃, hF, hB]
  have l₂ : C₂ * B ≤ A₀ := by
    change _ ≤ C₁ + C₂ * B + C₃ + F + B; linarith only [hC₁₀, hC₃, hF, hB]
  have l₃ : C₃ ≤ A₀ := by change _ ≤ C₁ + C₂ * B + C₃ + F + B; linarith only [hC₁₀, hCB, hF, hB]
  have l₄ : F ≤ A₀ := by change _ ≤ C₁ + C₂ * B + C₃ + F + B; linarith only [hC₁₀, hCB, hC₃, hB]
  have l₅ : B ≤ A₀ := by change _ ≤ C₁ + C₂ * B + C₃ + F + B; linarith only [hC₁₀, hCB, hC₃, hF]
  refine ⟨A₀, hC₁.trans l₁, ?_⟩
  intro a aStar J D d P S r hr ε R K Q hε hε₁ hD hK hRJ haε hsmall H HQ w hw hκ hκK
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  have hR : R ≠ 0 := fun h => by rw [h, zero_mul] at hRJ; exact hJ.ne hRJ
  have hR₀ : 0 < R := by
    by_contra! h
    exact hJ.not_ge (hRJ ▸ mul_nonpos_of_nonpos_of_nonneg h hε.le)
  have ha : 0 ≤ a := by
    rw [haε, sub_nonneg]
    exact Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hκ₀ : 0 < waveActualKappa ε w := ha.trans_lt hκ
  have hD₁ : 1 ≤ ε ^ (-1 / 128 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hε' : |ε| ≤ 1 := by rwa [abs_of_pos hε]
  obtain ⟨-, -, hT, hT'⟩ := h₁ hε hε₁ hK w
  let y : UnitSphere := ⟨R⁻¹ • w.2.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, hw, norm_inv, Real.norm_of_nonneg hR₀.le,
      inv_mul_cancel₀ hR]⟩
  have hy : ε • w.2.1 = J • (y : Space) := by
    change _ = J • R⁻¹ • w.2.1
    rw [smul_smul, ← hRJ, mul_comm R, mul_assoc, mul_inv_cancel₀ hR, mul_one]
  obtain ⟨hs, hs'⟩ := h₂ P S hB hr hε hε₁ hD₁ hsmall
    (fun j hj l v hlv t ht y => H.slow j hj l v (hlv.trans (Nat.le_succ _)) t ht y) y hκ hy
  have hQ := HQ.jets w hw (by rwa [← haε]) hκK
  have hcov (v : InwardSpherePoint) : (seedInwardCorrection P S A r ε + Q) (waveActualCover ε R v) =
      S.physicalCorrection P A r ε (waveActualPhysical ε v) + Q (waveActualCover ε R v) := by
    rw [Pi.add_apply, seedInwardCorrection_waveActualCover P S A r hRJ hR]
  have base {c : InwardSpherePoint → ℝ} {f : ℕ → InwardSpherePoint → ℝ}
      (hc : WaveActualJet (m + 1) c w A₀) (hc' : ∀ᶠ v in 𝓝 w, waveActualRadial c v = 0)
      (hf : ∀ j < r + 3, WaveActualJet (m + 2) (f j) w (A₀ * ((1 + waveActualKappa ε w) ^ 2)⁻¹ *
        (ε ^ (-1 / 128 : ℝ)) ^ (8 * j))) :
      WaveActualLocal m r A₀ ε (ε ^ (-1 / 128 : ℝ)) ((1 + waveActualKappa ε w) ^ 2)⁻¹
        (fun w => inwardRadialCutoff (waveActualKappa ε w / K))
        (fun w => S.physicalSlow P r ε (waveActualPhysical ε w)) c
        (fun w => Q (waveActualCover ε R w)) f w :=
    { taper := hT.mono l₁
      taper_radial := (hT'.of_le (Nat.le_succ m)).mono (mul_le_mul_of_nonneg_right l₁ hε.le)
      slow := hs.mono (mul_le_mul_of_nonneg_right l₂ (by positivity))
      slow_radial := hs'.mono (mul_le_mul_of_nonneg_right l₂ (by positivity))
      cutoff := hc
      cutoff_radial := hc'
      layer := hQ.mono (mul_le_mul_of_nonneg_right l₅ (by positivity))
      fast := hf }
  by_cases hk : ∃ k : Fin P.count, dist (J⁻¹ • ε • w.2.1) (P.centers k : Space) ≤ 4 * D / J
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨hc, hc'⟩ := h₃ hD (J • (P.centers k : Space)) hε' w
    refine ⟨_, _, Or.inl ⟨k, hk, rfl, rfl⟩, base (hc.mono l₃) hc' fun j hj => ?_, ?_⟩
    · refine (fast_jet P S A hε hε₁ ha H k (by omega) hκ).mono ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l₄ (by positivity))
        (by positivity)
    · filter_upwards [waveActual_physicalCorrection_chart P S A r hε.ne' hD₀ k hk] with v hv
      rw [hcov, hv, waveActualCorrection]
  · have hk' : ∀ k, 4 * D / J < dist (J⁻¹ • ε • w.2.1) (P.centers k : Space) :=
      fun k => lt_of_not_ge fun h => hk ⟨k, h⟩
    have hA₀ : 0 ≤ A₀ := hC₁₀.trans l₁
    refine ⟨_, _, Or.inr ⟨hk', rfl, rfl⟩, base (jet_zero hA₀) (Eventually.of_forall fun v =>
      waveActualRadial_eq_zero (differentiableAt_const _) fun _ => rfl)
        fun j _ => jet_zero (by positivity), ?_⟩
    filter_upwards [waveActual_physicalCorrection_slow P S A r hk'] with v hv
    rw [hcov, hv, waveActualCorrection, zero_mul, add_zero]

end NLW
