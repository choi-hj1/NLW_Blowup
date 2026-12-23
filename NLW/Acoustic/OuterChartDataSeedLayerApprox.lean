module

public import NLW.Acoustic.OuterChartDataSeedApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The approximate flat solution given by the transition layer

Section 4.2, (4.13), Section 3.3, the normal charts, and Section 4.4. On charts whose radii are
small compared with the radii of the spheres, the inward potential plus the layer potential
satisfies the hypotheses of the comparison of the Cauchy data in the flat equation, under the
assumptions of `outerChartApprox_of_layer`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K P : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ R : ℝ}
  {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} {N Λ : ℕ} {ℓ : ℝ} {m J : ℕ}

local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀
local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}

/-- Families of the class have a common bound near an initial radius. -/
private theorem band_bound {F : 𝕂 → Lift → ℝ} (hF : SeedTaperClass (𝔸).toSeedTaperWindow F)
    (hR : 2 ≤ R) (hRhi : R + 1 ≤ hi) (j : P → 𝕂) : ∃ D, 0 ≤ D ∧ ∀ i,
      ∀ q ∈ outerChartBand R (S.disk (j i).1), |F (j i) (outerChartLiftPoint q)| ≤ D := by
  obtain ⟨D, hD, h⟩ := (hF.outerChart_layer_band hR hRhi j 0).bound
  exact ⟨D, hD, h⟩

private theorem layer_mem (hR : 2 ≤ R) (hRhi : R + 1 ≤ hi) (k : 𝕂) {q : OuterChartPoint}
    (hq : q ∈ outerChartBand R (S.disk k.1)) : outerChartLiftPoint q ∈ (𝔸).dom k :=
  outerChartBand_mem_layer hR hRhi hq

variable {r : P → ℝ} {t : ℝ} (hR : 2 ≤ R) (hRhi : R + 1 ≤ hi)
include hR hRhi

/-- The metric term in the tilt of the graphs is `O(ε)`. -/
private theorem tiltRest_le (hs : T.Small M hi ε₀ hM hhi hε₀) (j : P → 𝕂)
    (hYr : ∀ i, ∀ y ∈ S.disk (j i).1, y.1 ^ 2 + y.2 ^ 2 ≤ r i ^ 2)
    (hJ : OuterChartFlatScale S (fun i ↦ (j i).1) r) : ∃ D, 0 ≤ D ∧ ∀ i,
      ∀ q ∈ outerChartBand R (S.disk (j i).1),
        |hs.graph.outerChartTiltRest (j i) (outerChartLiftPoint q)| ≤
          D * S.eps (S.base (j i).1) := by
  have h (v : Fin 2) := band_bound (SeedTaperAtlas.outerChartFlat_class hs.rise_good.1 v) hR hRhi j
  obtain ⟨a, ha, h₀⟩ := h 0
  obtain ⟨b, hb, h₁⟩ := h 1
  obtain ⟨C, hC⟩ := hJ 1
  refine ⟨|C| * (a ^ 2 + b ^ 2), by positivity, fun i q hq ↦ ?_⟩
  have hρ := S.radius_pos (S.base (j i).1)
  have he := S.eps_pos (S.base (j i).1)
  let u := (𝔸).outerChartFlat 0 (T.rise ε₀) (j i) (outerChartLiftPoint q)
  let v := (𝔸).outerChartFlat 1 (T.rise ε₀) (j i) (outerChartLiftPoint q)
  have hu : u ^ 2 ≤ a ^ 2 := sq_le_sq.mpr ((h₀ i q hq).trans (le_abs_self _))
  have hv : v ^ 2 ≤ b ^ 2 := sq_le_sq.mpr ((h₁ i q hq).trans (le_abs_self _))
  have h₂ : (q.2.1.1 * u + q.2.1.2 * v) ^ 2 ≤ r i ^ 2 * (a ^ 2 + b ^ 2) := by
    have h₃ : (q.2.1.1 * u + q.2.1.2 * v) ^ 2 ≤ (q.2.1.1 ^ 2 + q.2.1.2 ^ 2) * (u ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg (q.2.1.1 * v - q.2.1.2 * u)]
    exact h₃.trans (mul_le_mul (hYr i _ hq.2) (add_le_add hu hv) (by positivity) (sq_nonneg _))
  change |(S.radius (S.base (j i).1) ^ 2)⁻¹ * (q.2.1.1 * u + q.2.1.2 * v) ^ 2| ≤ _
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (S.radius (S.base (j i).1) ^ 2)⁻¹ * (r i ^ 2 * (a ^ 2 + b ^ 2)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = r i ^ 2 / S.radius (S.base (j i).1) ^ 2 * (a ^ 2 + b ^ 2) := by
      rw [div_eq_inv_mul, mul_assoc]
    _ ≤ |C| * S.eps (S.base (j i).1) * (a ^ 2 + b ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h₄ := hC i
      rw [pow_one] at h₄
      exact h₄.trans (mul_le_mul_of_nonneg_right (le_abs_self C) he.le)
    _ = _ := by ring

variable (ht₀ : S.time = 10 * N) (hsh : S.shear = (Λ : ℝ) / ((10 * N : ℕ) : ℝ))
include ht₀ hsh

omit hR hRhi in
private theorem tilt_eq (hs : T.Small M hi ε₀ hM hhi hε₀) (k : 𝕂) (q : OuterChartPoint) :
    outerChartTiltPart (outerChartActualFrame N Λ) (S.eps (S.base k.1))
      (fun q ↦ T.rise ε₀ k (outerChartLiftPoint q)) q =
        hs.graph.outerChartTilt k (outerChartLiftPoint q) :=
  SeedTaperGraph.outerChartTilt_lift (g := hs.graph) (A := (𝔸)) ht₀ hsh k q

/-- The normalized time coefficient of the transition approximation in the flat charts. -/
private theorem exists_density (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ}
    (hw : (𝔸).Good w) (ht : ∀ k : 𝕂, S.eps (S.base k.1) ≤ t → ∀ q ∈ (𝔸).dom k,
      1 / 4 ≤ hs.graph.outerChartVel w k q) (j : P → 𝕂) (hj : ∀ i, S.eps (S.base (j i).1) ≤ t)
    (hYr : ∀ i, ∀ y ∈ S.disk (j i).1, y.1 ^ 2 + y.2 ^ 2 ≤ r i ^ 2)
    (hJ : OuterChartFlatScale S (fun i ↦ (j i).1) r) : ∃ D, 0 ≤ D ∧ ∀ i,
      ∀ q ∈ outerChartBand R (S.disk (j i).1),
        |((hs.graph.outerChartVel w (j i) (outerChartLiftPoint q))⁻¹ -
          outerChartTiltPart (outerChartActualFrame N Λ) (S.eps (S.base (j i).1))
            (fun q ↦ T.rise ε₀ (j i) (outerChartLiftPoint q)) q) / S.eps (S.base (j i).1) ^ 2 -
          (outerChartSeedDensity T (j i).1 q.2.1 +
            layerRoot (outerChartSeedDensity T (j i).1 q.2.1) q.1)| ≤
              D * S.eps (S.base (j i).1) := by
  obtain ⟨E, hE, hEe⟩ := hs.graph.exists_outerChartDensity_eq hs.velocity_le hw ht
  obtain ⟨a, ha, h₁⟩ := band_bound hE hR hRhi j
  obtain ⟨b, hb, h₂⟩ := tiltRest_le hR hRhi hs j hYr hJ
  refine ⟨a + b, add_nonneg ha hb, fun i q hq ↦ ?_⟩
  have hd := layer_mem (hM := hM) (hhi := hhi) (hε₀ := hε₀) hR hRhi (j i) hq
  have he := S.eps_pos (S.base (j i).1)
  have h₃ := hEe (j i) (hj i) _ hd
  have h₄ : hs.coeff.gap (j i) (outerChartLiftPoint q) =
      outerChartSeedDensity T (j i).1 q.2.1 := by
    have h₅ := SeedTaperTraces.trace_mem_dom T hd
    exact T.gap_prop.indep (j i).1 _ h₅ _ ⟨h₅.1, mem_univ _⟩ rfl
  rw [h₄, outerChartSeed_root_eq hs hd] at h₃
  rw [tilt_eq ht₀ hsh hs]
  refine (congrArg abs h₃).trans_le ?_
  have h₆ := h₁ i q hq
  have h₇ := h₂ i q hq
  change |S.eps (S.base (j i).1) * E (j i) (outerChartLiftPoint q) - 1 / 4 *
    hs.graph.outerChartTiltRest (j i) (outerChartLiftPoint q)| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos he, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  nlinarith [mul_le_mul_of_nonneg_left h₆ he.le, abs_nonneg
    (hs.graph.outerChartTiltRest (j i) (outerChartLiftPoint q))]

omit hR hRhi ht₀ hsh in
/-- The factor of the metric term is smaller than every power of `ε`. -/
private theorem metric_factor (j : P → K) (hJ : OuterChartFlatScale S j r) (m a : ℕ) :
    ∃ C, ∀ i, |r i ^ 2 / S.radius (S.base (j i)) ^ 2 /
      (2 * S.eps (S.base (j i)) ^ 2 * S.eps (S.base (j i)) ^ m)| ≤
        C * S.eps (S.base (j i)) ^ a := by
  obtain ⟨C, hC⟩ := hJ (a + (m + 2))
  refine ⟨C, fun i ↦ ?_⟩
  have he := S.eps_pos (S.base (j i))
  have hρ := S.radius_pos (S.base (j i))
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  refine (hC i).trans ?_
  have h₁ : 0 ≤ C * S.eps (S.base (j i)) ^ (a + (m + 2)) := by
    refine le_trans ?_ (hC i)
    positivity
  have h₂ : C * S.eps (S.base (j i)) ^ a *
      (2 * S.eps (S.base (j i)) ^ 2 * S.eps (S.base (j i)) ^ m) =
        2 * (C * S.eps (S.base (j i)) ^ (a + (m + 2))) := by
    rw [pow_add, pow_add]
    ring
  rw [h₂]
  linarith

/-- Section 4.4, for the transition layer of Section 4.2 near a radius `R ≥ 2`. The relative
velocity `w` has residual `O(ε^J)` in the layer equation, the inward potential has residual
`O(ε^m)`, `m ≤ J + 2`, and the angular denominators of the atlas are those of the angular
construction. The velocity of the approximation is at least `1 / 4` for `ε ≤ t`. The charts `j i`
with `ε ≤ t` lie in disks of radius `r i ≥ 1`, where `r²/J²` is smaller than every power of `ε`, and
the potential along the graphs has derivatives of polynomial growth in `1 / ε`. Then the inward
potential plus the layer potential is an approximate flat solution with residual `O(ε^m)`. -/
theorem outerChartApprox_of_layer (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : 𝕂 → Lift → ℝ} (hw : (𝔸).Good w) (hin : OuterChartInwardResidual T ℓ m)
    (hm : m ≤ J + 2) (hres : ∃ G, (𝔸).Good G ∧ ∀ k, ∀ q ∈ (𝔸).dom k,
      hs.coeff.res w k q = S.eps (S.base k.1) ^ J * G k q)
    (ht : ∀ k : 𝕂, S.eps (S.base k.1) ≤ t → ∀ q ∈ (𝔸).dom k,
      1 / 4 ≤ hs.graph.outerChartVel w k q) (j : P → 𝕂) (hj : ∀ i, S.eps (S.base (j i).1) ≤ t)
    (hr : ∀ i, 1 ≤ r i) (hYr : ∀ i, ∀ y ∈ S.disk (j i).1, y.1 ^ 2 + y.2 ^ 2 ≤ r i ^ 2)
    (hJ : OuterChartFlatScale S (fun i ↦ (j i).1) r)
    (hΦ : OuterChartBandGrowth R (fun i ↦ S.eps (S.base (j i).1)) (fun i ↦ S.disk (j i).1)
      (fun i ↦ outerChartSeedTrace hs w (j i))) :
      OuterChartApprox (outerChartActualFrame N Λ) (fun i ↦ S.eps (S.base (j i).1))
        (fun i ↦ S.disk (j i).1) R (fun i ↦ S.eps (S.base (j i).1) ^ 2 * ℓ) m
        (fun i ↦ outerChartSeedDensity T (j i).1)
        (fun i q ↦ T.rise ε₀ (j i) (outerChartLiftPoint q))
        (fun i q ↦ hs.graph.outerChartVel w (j i) (outerChartLiftPoint q))
        (fun i ↦ outerChartSeedTrace hs w (j i))
        fun i p ↦ hs.graph.outerChartField w (j i) (outerChartLiftPoint p) := by
  have hY (i : P) : IsOpen (S.disk (j i).1) := S.disk_open _
  have hε (i : P) : 0 < S.eps (S.base (j i).1) ∧ S.eps (S.base (j i).1) ≤ 1 :=
    ⟨S.eps_pos _, S.eps_le_one _⟩
  have hd (i : P) {q : OuterChartPoint} (hq : q ∈ outerChartBand R (S.disk (j i).1)) :
      outerChartLiftPoint q ∈ (𝔸).dom (j i) := layer_mem hR hRhi (j i) hq
  have hA := hs.rise_good.1.outerChart_layer_band hR hRhi j
  have hV := (hs.graph.outerChartVel_good hw).1.outerChart_layer_band hR hRhi j
  have hsm (i : P) (q : OuterChartPoint) (hq : q ∈ outerChartBand R (S.disk (j i).1)) :=
    SeedTaperGraph.outerChartField_smooth_lift (g := hs.graph) hs.speed_le hw (hd i hq)
  have hc := SeedTaperAtlas.Good.const (𝔸)
  have hSi := hs.coeff.speed_one_good.inv (by norm_num) hs.speed_le
  have hW := (((((hc (-1)).add hs.coeff.charge_good).add
    ((SeedTaperAtlas.Good.eps (𝔸)).mul hs.coeff.slope_good)).add
      ((hs.coeff.root_good.mul ((hs.coeff.rate_good.mul hw.one).add hw.one.dirR)).mul
        hSi)).1).outerChart_layer_band hR hRhi j
  have hpot (i : P) (q : OuterChartPoint) (hq : q ∈ outerChartBand R (S.disk (j i).1)) :=
    SeedTaperGraph.outerChartField_trace (g := hs.graph) hs.speed_le hw (hd i hq)
  have hvel (i : P) (q : OuterChartPoint) (hq : q ∈ outerChartBand R (S.disk (j i).1)) :=
    SeedTaperGraph.outerChartField_velocity_lift (g := hs.graph) hs.speed_le hw (hd i hq)
  have hrad (i : P) (q : OuterChartPoint) (hq : q ∈ outerChartBand R (S.disk (j i).1)) :=
    SeedTaperGraph.outerChartField_radial_lift (g := hs.graph) hs.speed_le hw (hd i hq)
  obtain ⟨E, hE, hEe⟩ := exists_outerChart_model_eq hs hw hin hm hres ht
  obtain ⟨M₀, hM₀, hMe⟩ := hs.graph.exists_outerChartMass hs.velocity_le hw
  have hmetric := outerChartMetricPart_growth (F := outerChartActualFrame N Λ) hY hε hA hV hW hΦ
    (fun i q hq ↦ (hsm i q hq).self_of_nhds) hpot hvel hrad hr hYr
  have hfac := metric_factor (fun i ↦ (j i).1) hJ m
  refine ⟨hA, hV, ⟨1 / 4, by norm_num, fun i q hq ↦ ht (j i) (hj i) _ (hd i hq)⟩, hsm, hpot, hvel,
    ⟨_, hW, hrad⟩, ⟨_, (hE.outerChart_layer_band hR hRhi j).add hY (hmetric.small hY hε hfac),
      fun i q hq ↦ ?_⟩, ⟨_, hM₀.outerChart_layer_band hR hRhi j, fun i q hq ↦ ?_⟩,
        exists_density hR hRhi ht₀ hsh hs hw ht j hj hYr hJ⟩
  · have hp : outerChartLiftPoint (outerChartHeightPoint (S.eps (S.base (j i).1))
        (fun q ↦ T.rise ε₀ (j i) (outerChartLiftPoint q)) q) =
          hs.graph.map (j i) (outerChartLiftPoint q) := rfl
    have h₁ := outerChart_flatResidual_lift (S := (𝔸)) (N := N) (Λ := Λ) ht₀ hsh
      (fun i ↦ S.eps i.1 ^ 2 * ℓ) (G := hs.graph.outerChartField w) (k := j i)
      (q := outerChartHeightPoint (S.eps (S.base (j i).1))
        (fun q ↦ T.rise ε₀ (j i) (outerChartLiftPoint q)) q) hq.2
      (SeedTaperGraph.outerChartField_smooth (g := hs.graph) hs.speed_le hw (hd i hq))
    have h₂ := outerChartMetricPart_lift (A := (𝔸)) (N := N) (Λ := Λ) hsh
      (hs.graph.outerChartField w) (j i) (outerChartHeightPoint (S.eps (S.base (j i).1))
        (fun q ↦ T.rise ε₀ (j i) (outerChartLiftPoint q)) q)
    rw [← h₂, hp, hEe (j i) (hj i) _ (hd i hq)] at h₁
    refine h₁.trans ?_
    have he := (hε i).1.ne'
    have hρ := (S.radius_pos (S.base (j i).1)).ne'
    have hr₀ : r i ≠ 0 := (zero_lt_one.trans_le (hr i)).ne'
    change _ + (S.radius (S.base (j i).1) ^ 2)⁻¹ * outerChartMetricPart _
      (S.eps (S.base (j i).1)) _ _ / (2 * S.eps (S.base (j i).1) ^ 2) = _
    field_simp
  · rw [tilt_eq ht₀ hsh hs]
    exact hMe (j i) _ (hd i hq)

end NLW
