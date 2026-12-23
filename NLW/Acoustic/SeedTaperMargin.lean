module

public import NLW.Acoustic.SeedTaperFlux
import all NLW.Acoustic.SeedTaperOutgoingGood
import NLW.Angular.EnvelopeSign
import NLW.Angular.FrameSupport
import NLW.Angular.Potential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sign margin in all charts

Section 3.3, (3.25), and Lemma 3.10. The leading terms of the mean tilt are at most `-aStar/(2 Λ²
N)`, for `d > 0` and `aStar ≥ 0`, at every point of every chart: on the packets by the choice of the
envelopes, and at the other points since there the envelope vanishes and the function `F` is
constant.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ

/-- The flux of an envelope which vanishes near a point has derivative zero there. -/
private theorem fderiv_flux_eq_zero {N : ℕ} {Λ : ℝ} {lam : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (h : ∀ᶠ z in 𝓝 y, lam z = 0) (w : ℝ × ℝ) :
    fderiv ℝ (angularFluxX N Λ lam) y w = 0 ∧ fderiv ℝ (angularFluxY N Λ lam) y w = 0 := by
  have hP : angularPotential N (245760 * 0 / (Λ ^ 2 * N)) = fun _ ↦ 0 := by
    funext θ
    unfold angularPotential
    simp only [mul_zero, zero_div, zero_mul, Finset.sum_const_zero]
  have hz (θ v : Angles) : fderiv ℝ (fun _ : Angles ↦ (0 : ℝ)) θ v = 0 := by
    rw [fderiv_fun_const]
    rfl
  have h1 : angularFluxX N Λ lam =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [h] with z hz'
    unfold angularFluxX
    rw [hz', hP]
    simp only [hz, mul_zero]
    exact angularMean_const 0
  have h2 : angularFluxY N Λ lam =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [h] with z hz'
    unfold angularFluxY
    rw [hz', hP]
    simp only [hz, mul_zero]
    exact angularMean_const 0
  rw [h1.fderiv_eq, h2.fderiv_eq, fderiv_fun_const]
  exact ⟨rfl, rfl⟩

/-- The points of a packet chart are close to the packet center. -/
private theorem SeedTaperPacketFamily.dist_center_le {ι : Type*} {N Λ : ℕ} {aStar : ℝ}
    (P : SeedTaperPacketFamily ι N Λ aStar) {i : ι} {l : Fin (P.packet i).count} {y : ℝ × ℝ}
    (hy : y ∈ P.atlas.disk ⟨i, .inl l⟩) :
    dist (P.atlas.point ⟨i, .inl l⟩ y : Space) ((P.packet i).centers l : Space) ≤
      8 * (P.D i / P.J i) := by
  have hJ := P.J_pos i
  have hD : 0 < P.D i := by linarith only [P.D_ge i]
  have h1 : frameChartPlanarNorm y < 5 * P.D i := hy
  have h2 : ‖frameChart ((P.packet i).centers l) (P.J i) y -
      P.J i • ((P.packet i).centers l : Space)‖ ≤ 8 * P.D i := by
    have h3 := norm_frameChart_sub_center_sq_le ((P.packet i).centers l) (J := P.J i) (y := y)
      (by linarith only [h1, P.J_ge i, hD])
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h3.trans ?_)
    nlinarith only [h4, hD]
  rw [P.point_dist _ hy, dist_eq_norm]
  have h4 : (P.J i)⁻¹ • frameChart ((P.packet i).centers l) (P.J i) y -
      ((P.packet i).centers l : Space) = (P.J i)⁻¹ • (frameChart ((P.packet i).centers l)
        (P.J i) y - P.J i • ((P.packet i).centers l : Space)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]
  change ‖(P.J i)⁻¹ • frameChart ((P.packet i).centers l) (P.J i) y -
    ((P.packet i).centers l : Space)‖ ≤ _
  rw [h4, norm_smul, norm_inv, Real.norm_of_nonneg hJ.le]
  refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hJ.le)).trans_eq ?_
  field_simp

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The correction is constant at distance more than `3 D` from the packet centers. -/
private theorem correction_far (hd : 0 < d) (u : H.Index) (v : UnitSphere)
    (hv : ∀ l, 3 * u.packetScale / u.radius < dist v ((H.packet u).centers l)) :
    (H.packet u).correction v = -2 * (aStar / ((Λ : ℝ) ^ 2 * N)) := by
  have hJ : 0 < u.radius := (H.scales u).radius_pos
  refine ((H.packet u).outside_packets v fun i q hq ↦ ?_).1
  by_contra! h
  have h1 : dist q ((H.packet u).centers i) < u.packetScale / u.radius :=
    (H.packet u).geometry.inner_subset i hq
  have h2 := dist_triangle v q ((H.packet u).centers i)
  have h3 : d / u.radius ≤ u.packetScale / u.radius :=
    div_le_div_of_nonneg_right (H.scales u).d_le hJ.le
  have h4 : 0 < d / u.radius := div_pos hd hJ
  have h5 := hv i
  rw [mul_div_assoc] at h5
  linarith only [h, h1, h2, h3, h4, h5]

/-- Section 3.3, (3.25): the leading terms of the mean tilt in a chart. -/
theorem chart_margin (hd : 0 < d) (ha : 0 ≤ aStar) (k : H.family.ChartIndex) {y : ℝ × ℝ}
    (hy : y ∈ H.family.atlas.disk k) :
    2 * seedTaperEll N Λ aStar + angularEnvelopeFunctional N Λ (H.family.chartEnvelope k y) +
        (H.packet k.1).correction (H.family.atlas.point k y) / 2 -
      (fderiv ℝ (angularFluxX N Λ (H.family.chartEnvelope k)) y (1, 0) +
        fderiv ℝ (angularFluxY N Λ (H.family.chartEnvelope k)) y (0, 1)) / 4 ≤
      -(aStar / ((Λ : ℝ) ^ 2 * N)) / 2 := by
  let v := H.family.atlas.point k y
  have hJ : 0 < k.1.radius := (H.scales k.1).radius_pos
  have hD : 0 < k.1.packetScale := (by norm_num : (0 : ℝ) < 20).trans_le (H.scales k.1).twenty_le
  have hDJ : 0 < k.1.packetScale / k.1.radius := div_pos hD hJ
  have hΛ₀ : (0 : ℝ) < Λ := Nat.cast_pos.2 (zero_lt_four.trans_le hΛ)
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.2 hN
  -- The case of a vanishing envelope and a constant correction.
  have hfar (h₀ : ∀ᶠ z in 𝓝 y, H.family.chartEnvelope k z = 0)
      (hv : ∀ l, 3 * k.1.packetScale / k.1.radius < dist v ((H.packet k.1).centers l)) :
      2 * seedTaperEll N Λ aStar + angularEnvelopeFunctional N Λ (H.family.chartEnvelope k y) +
          (H.packet k.1).correction v / 2 -
        (fderiv ℝ (angularFluxX N Λ (H.family.chartEnvelope k)) y (1, 0) +
          fderiv ℝ (angularFluxY N Λ (H.family.chartEnvelope k)) y (0, 1)) / 4 ≤
        -(aStar / ((Λ : ℝ) ^ 2 * N)) / 2 := by
    have h1 : angularEnvelopeFunctional N Λ 0 = 0 :=
      (angular_envelope_bounds hN (show (4 : ℝ) ≤ Λ by exact_mod_cast hΛ)).1
    have h2 : seedTaperEll N Λ aStar = aStar / ((Λ : ℝ) ^ 2 * N) / 16 := by
      unfold seedTaperEll
      ring
    have h3 : 0 ≤ aStar / ((Λ : ℝ) ^ 2 * N) := by positivity
    rw [h₀.self_of_nhds, h1, H.correction_far hd k.1 v hv, (fderiv_flux_eq_zero h₀ (1, 0)).1,
      (fderiv_flux_eq_zero h₀ (0, 1)).2, h2]
    linarith only [h3]
  obtain ⟨u, l | c⟩ := k
  · by_cases hl : dist v ((H.packet u).centers l) ≤ 3 * u.packetScale / u.radius
    · have h1 := H.margin u l v hl
      have h2 : frameProjection ((H.packet u).centers l) (u.radius • (v : Space)) = y :=
        H.family.atlas.frameProjection_point hy
      dsimp only at h1
      rw [h2] at h1
      exact h1
    · push Not at hl
      refine hfar ?_ fun j ↦ ?_
      · have h1 : y ∉ tsupport ((H.packet u).envelope l) := by
          intro h2
          have h3 := (H.packet u).envelope_inside_taper l y h2
          have h4 : u.radius • (v : Space) = frameChart ((H.packet u).centers l) u.radius y := by
            change u.radius • (H.family.atlas.point ⟨u, .inl l⟩ y : Space) = _
            rw [H.family.atlas.coe_point hy]
            exact smul_inv_smul₀ hJ.ne' _
          rw [← h4, dist_smul₀, Real.norm_of_nonneg hJ.le] at h3
          have h5 := (div_lt_iff₀ hJ).1 hl
          change 3 * u.packetScale < dist (v : Space) ((H.packet u).centers l) * u.radius at h5
          linarith only [h3, h5]
        exact (isClosed_tsupport _).isOpen_compl.eventually_mem h1 |>.mono
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      · by_cases hj : j = l
        · rw [hj]
          exact hl
        · -- The other centers are far.
          have h1 : dist (v : Space) ((H.packet u).centers l : Space) ≤
              8 * (u.packetScale / u.radius) :=
            H.family.dist_center_le hy
          have h2 := (H.packet u).geometry.outer_separated hj
          have h3 := dist_triangle_left ((H.packet u).centers j) ((H.packet u).centers l) v
          rw [mul_div_assoc]
          change dist v ((H.packet u).centers l) ≤ _ at h1
          linarith only [h1, h2, h3, hDJ]
  · refine hfar (Eventually.of_forall fun _ ↦ rfl) fun j ↦ ?_
    have h1 := c.2.2.2 y hy j
    have h2 : (v : Space) = u.radius⁻¹ • frameChart c.1.1 u.radius y :=
      H.family.atlas.coe_point hy
    change 4 * u.packetScale / u.radius <
      dist (u.radius⁻¹ • frameChart c.1.1 u.radius y) ((H.packet u).centers j : Space) at h1
    rw [← h2, mul_div_assoc] at h1
    change _ < dist (v : Space) ((H.packet u).centers j : Space)
    rw [mul_div_assoc]
    linarith only [h1, hDJ]

end SeedTaperHistory

end NLW
