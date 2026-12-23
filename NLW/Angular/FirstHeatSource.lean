module

public import NLW.Angular.ChartSourceJets
public import NLW.Angular.TaperJets

import NLW.Angular.TransportDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The tapered first heat source on a single chart

The diagonal slow source extends the differentiated incident mean smoothly in
time. Its projection to ambient unit coordinates is tapered at chord radii
`3 * D / J` and `4 * D / J`. The mixed derivative constants are uniform in
the chart center and both scale parameters.
-/

public section

open Filter
open scoped ContDiff

namespace NLW

/-- The slow extension of the first incident heat source in ambient unit coordinates. -/
@[expose] noncomputable def projectedIncidentSource (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (p : UnitSphere) (J : ℝ) (t : ℝ) (x : Space) : ℝ :=
  slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
    (incidentVelocity N Λ) (angularDamping N Λ) t (frameProjection p (J • x))

/-- The projected slow source is jointly smooth in time and ambient position. -/
theorem contDiff_projectedIncidentSource {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (p : UnitSphere) (J : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (projectedIncidentSource N Λ lam p J)) := by
  have hamp_eq : incidentAmplitude N Λ lam =
      fun y => (245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))) • lam y := by
    funext y
    rw [incidentAmplitude, smul_eq_mul, div_mul_eq_mul_div]
  have hamp : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) := by
    rw [hamp_eq]
    exact (contDiff_const (c := (245760 : ℝ) / ((Λ : ℝ) ^ 2 * (N : ℝ)))).smul hlam
  have hslow := contDiff_slowIncidentSource
    (s := (Finset.univ : Finset (AngularIndex N))) (a := fun _ => incidentAmplitude N Λ lam)
    (fun _ _ => hamp)
    (incidentVelocity N Λ) (angularDamping N Λ)
  have hscale : ContDiff ℝ ∞ (fun q : ℝ × Space => J • q.2) :=
    (contDiff_const (c := J)).smul contDiff_snd
  have hcoords : ContDiff ℝ ∞ (fun q : ℝ × Space => (q.1, frameProjection p (J • q.2))) :=
    contDiff_fst.prodMk ((contDiff_frameProjection p).comp hscale)
  rw [Function.uncurry_def]
  unfold projectedIncidentSource
  have hcomp := hslow.fun_comp hcoords
  exact hcomp

/-- The inner chord radius is positive at the admissible scales. -/
theorem first_heat_inner_pos {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) :
    0 < 3 * D / J :=
  div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hD)) (zero_lt_one.trans_le hJ)

/-- The two chord radii are strictly ordered at the admissible scales. -/
theorem first_heat_radii_lt {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) :
    3 * D / J < 4 * D / J :=
  (div_lt_div_iff_of_pos_right (zero_lt_one.trans_le hJ)).mpr
    (mul_lt_mul_of_pos_right (by norm_num) (zero_lt_one.trans_le hD))

/-- The single-chart first heat source, with inner and outer chord radii
`3 * D / J` and `4 * D / J` on the unit sphere. -/
@[expose] noncomputable def firstHeatSource (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (p : UnitSphere) {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) : ℝ → Space → ℝ :=
  chartTaperedSource p (first_heat_inner_pos hJ hD) (first_heat_radii_lt hJ hD)
    (projectedIncidentSource N Λ lam p J)

/-- The first heat source is jointly smooth, including across both taper radii. -/
theorem contDiff_firstHeatSource {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (p : UnitSphere) {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) :
    ContDiff ℝ ∞ (Function.uncurry (firstHeatSource N Λ lam p hJ hD)) :=
  contDiff_chartTaperedSource_of_contDiff p (first_heat_inner_pos hJ hD) (first_heat_radii_lt hJ hD)
    (contDiff_projectedIncidentSource hlam p J)

/-- The first heat source vanishes at and beyond the outer chord radius. -/
theorem firstHeatSource_eq_zero {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (p : UnitSphere) {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D)
    (t : ℝ) {x : Space} (hx : 4 * D / J ≤ dist x (p : Space)) :
    firstHeatSource N Λ lam p hJ hD t x = 0 :=
  chartTaperedSource_eq_zero p (first_heat_inner_pos hJ hD) (first_heat_radii_lt hJ hD)
    (projectedIncidentSource N Λ lam p J) t hx

/-- On a common closed time slab and the closed inner chord ball, the tapered
source is exactly the differentiated angular mean of the squared incident field,
for every fixed radial phase. The slab endpoint is independent of the envelope
and the chart. -/
theorem exists_firstHeatSource_eq_incident_mean_common_slab {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
      ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam →
        (∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) →
        ∀ (p : UnitSphere) {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D)
          (t : ℝ), a ≤ t → ∀ (x : Space), dist x (p : Space) ≤ 3 * D / J →
          ∀ phase : ℝ, firstHeatSource N Λ lam p hJ hD t x =
            (1 / 4) * deriv (fun r : ℝ => r ^ 2 * angularMean
              (fun θ => qIn N Λ lam r (frameProjection p (J • x)) θ phase ^ 2)) t := by
  obtain ⟨δ, hδ, hδ₁, heq⟩ := exists_incident_heat_source_eventuallyEq_common_slab hN hΛ
  refine ⟨1 - δ, sub_nonneg.mpr hδ₁, sub_lt_self _ hδ, ?_⟩
  intro lam hlam hrange p J D hJ hD t ht x hx phase
  unfold firstHeatSource
  rw [chartTaperedSource_eq_of_dist_le p _ _ _ t hx]
  exact ((heq lam hlam hrange ((t, frameProjection p (J • x)), phase) ht).eq_of_nhds).symm

private theorem exists_bound_projectedIncidentSource_jets {N Λ : ℕ} (hN : 1 ≤ N)
    {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) (n m : ℕ) {d M : ℝ}
    (hd : d < (Λ : ℝ) ^ 2 / 128)
    (hjet : ∀ j ≤ n + m + 1, ∀ y, ‖iteratedFDeriv ℝ j lam y‖ ≤ M) :
    ∃ C > 0, ∀ (p : UnitSphere) (J : ℝ), 0 ≤ J → ∀ t : ℝ, 0 ≤ t →
      ∀ k ≤ n, ∀ x : Space,
        ‖iteratedFDeriv ℝ k (fun z : Space =>
          iteratedDeriv m (fun s => projectedIncidentSource N Λ lam p J s z) t) x‖ ≤
          (C * Real.exp (-d * t)) * J ^ k := by
  have hjets (k : ℕ) (hk : k ≤ n) :=
    exists_bound_mixed_jets_slowIncidentSource_frameProjection hN hlam k m hd
      (fun j hj => hjet j (hj.trans (by omega)))
  clear hjet
  induction n with
  | zero =>
    obtain ⟨C, hC, hb⟩ := hjets 0 le_rfl
    refine ⟨C + 1, add_pos_of_nonneg_of_pos hC zero_lt_one, fun p J hJ t ht k hk x => ?_⟩
    have hk₀ := Nat.eq_zero_of_le_zero hk
    subst k
    rw [mul_right_comm]
    exact (hb p J hJ t ht x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (pow_nonneg hJ _)) (Real.exp_pos _).le)
  | succ n ih =>
    obtain ⟨A, hA, hAjet⟩ := ih (fun k hk => hjets k (Nat.le_succ_of_le hk))
    obtain ⟨B, _, hBjet⟩ := hjets (n + 1) le_rfl
    refine ⟨max A B, hA.trans_le (le_max_left _ _), fun p J hJ t ht k hk x => ?_⟩
    by_cases hkn : k ≤ n
    · exact (hAjet p J hJ t ht k hkn x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (Real.exp_pos _).le) (pow_nonneg hJ _))
    · have heq : k = n + 1 := by omega
      subst k
      rw [mul_right_comm]
      exact (hBjet p J hJ t ht x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (pow_nonneg hJ _)) (Real.exp_pos _).le)

/-- Through word length `n` and at time derivative order `m`, the tapered
source has a uniform exponential bound from envelope jets through order
`n + m + 1`. The constant is chosen before the chart center and the scales. -/
theorem exists_bound_iteratedDeriv_scaledSphereWord_firstHeatSource {N Λ : ℕ}
    (hN : 1 ≤ N) {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) (n m : ℕ) {d M : ℝ}
    (hd : d < (Λ : ℝ) ^ 2 / 128)
    (hjet : ∀ j ≤ n + m + 1, ∀ y, ‖iteratedFDeriv ℝ j lam y‖ ≤ M) :
    ∃ C ≥ 0, ∀ {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) (p : UnitSphere)
      (t : ℝ), 0 ≤ t → ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
        |iteratedDeriv m (fun s =>
          scaledSphereWord J w (fun z => firstHeatSource N Λ lam p hJ hD s (z : Space)) y) t| ≤
          C * Real.exp (-d * t) := by
  obtain ⟨A, hA, hAjet⟩ := exists_bound_projectedIncidentSource_jets hN hlam n m hd hjet
  obtain ⟨B, hB, hword⟩ := exists_bound_iteratedDeriv_scaledSphereWord_chartTaperedSource n
  refine ⟨B * A, mul_nonneg hB hA.le, fun {J D} hJ hD p t ht w hw y => ?_⟩
  rw [mul_assoc]
  exact hword hJ hD (first_heat_inner_pos hJ hD) (first_heat_radii_lt hJ hD) p
    (contDiff_projectedIncidentSource hlam p J) m t (mul_pos hA (Real.exp_pos _))
    (fun k hk z => hAjet p J (zero_le_one.trans hJ) t ht k hk (z : Space)) w hw y

/-- Each mixed time and sphere-word derivative has rapid decay at time scale
one, with a constant uniform in the center and the two scales. -/
theorem exists_bound_iteratedDeriv_scaledSphereWord_firstHeatSource_scale_one {N Λ : ℕ}
    (hN : 1 ≤ N) (hΛ : 0 < Λ) {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (n m j : ℕ) {M : ℝ}
    (hjet : ∀ k ≤ n + m + 1, ∀ y, ‖iteratedFDeriv ℝ k lam y‖ ≤ M) :
    ∃ C ≥ 0, ∀ {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) (p : UnitSphere)
      (t : ℝ), 0 ≤ t → ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
        |iteratedDeriv m (fun s =>
          scaledSphereWord J w (fun z => firstHeatSource N Λ lam p hJ hD s (z : Space)) y) t| ≤
          C * ((1 + t) ^ j)⁻¹ := by
  let d := (Λ : ℝ) ^ 2 / 256
  have hΛ₀ : 0 < (Λ : ℝ) := Nat.cast_pos.mpr hΛ
  have hd₀ : 0 < d := by dsimp [d]; positivity
  have hd : d < (Λ : ℝ) ^ 2 / 128 := by
    dsimp [d]
    linarith only [sq_pos_of_pos hΛ₀]
  obtain ⟨A, hA, hAword⟩ :=
    exists_bound_iteratedDeriv_scaledSphereWord_firstHeatSource hN hlam n m hd hjet
  obtain ⟨B, hB, hpoly⟩ := exists_nonneg_exp_neg_half_mul_add_pow_le
    (mul_pos (by norm_num : (0 : ℝ) < 2) hd₀) j
  refine ⟨A * B, mul_nonneg hA hB, fun {J D} hJ hD p t ht w hw y => ?_⟩
  have hpow : 0 < (1 + t) ^ j := pow_pos (add_pos_of_pos_of_nonneg zero_lt_one ht) _
  rw [← div_eq_mul_inv, le_div_iff₀ hpow]
  have hpoly' := hpoly (b := 2 * d) (u := t) le_rfl ht
  rw [mul_comm (2 : ℝ) d, mul_div_cancel_right₀ d (by norm_num : (2 : ℝ) ≠ 0)] at hpoly'
  calc
    _ ≤ (A * Real.exp (-d * t)) * (1 + t) ^ j :=
      mul_le_mul_of_nonneg_right (hAword hJ hD p t ht w hw y) hpow.le
    _ ≤ A * B := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpoly' hA

/-- The first heat source satisfies intrinsic source decay on scale one
starting at any nonnegative time, in particular the common slab endpoint. -/
theorem hasScaledSphereSourceDecay_firstHeatSource {N Λ : ℕ}
    (hN : 1 ≤ N) (hΛ : 0 < Λ) {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hjet : ∀ n : ℕ, ∃ M : ℝ, ∀ k ≤ n, ∀ y, ‖iteratedFDeriv ℝ k lam y‖ ≤ M)
    (p : UnitSphere) {J D a : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) (ha : 0 ≤ a) :
    HasScaledSphereSourceDecay J a 1 (firstHeatSource N Λ lam p hJ hD) := by
  intro w j
  obtain ⟨M, hM⟩ := hjet (w.length + 1)
  obtain ⟨C, hC, hb⟩ := exists_bound_iteratedDeriv_scaledSphereWord_firstHeatSource_scale_one
    hN hΛ hlam w.length 0 j (by simpa only [Nat.add_zero] using hM)
  refine ⟨C, hC, fun t ht y => ?_⟩
  simpa only [iteratedDeriv_zero, div_one] using hb hJ hD p t (ha.trans ht) w le_rfl y

end NLW
