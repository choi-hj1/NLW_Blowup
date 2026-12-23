module

public import NLW.Angular.InwardLogHeat
public import NLW.Angular.InwardSequence
public import NLW.Angular.InverseWords
public import NLW.Angular.ProfileJets
public import NLW.Angular.TaperSeparation

import all NLW.Angular.EnvelopeWords
import all NLW.Angular.InwardLogHeat
import all NLW.Angular.InwardOffSupportStep
import NLW.Angular.HeatRegularity
import NLW.Angular.InwardAnnulusJets
import NLW.Angular.InwardFactorBounds
import NLW.Angular.InwardResidualHeat
import NLW.Angular.InwardUniformHeat
import NLW.Angular.NormalExtension
import NLW.Angular.PacketLocalSource
import NLW.Angular.RotationWords
import NLW.Angular.TaperJets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Heat forcing on the closed inward packet annulus -/

public section

open Function Set Metric
open scoped BigOperators ContDiff
open Finset

namespace NLW

open SlowProfile

/-- Subtraction of the slow coefficient cancels each all-slow or radial product
before the time derivative in the heat source. -/
theorem inward_logCoeff_sub_slow_eq_fast_sector {A : Type*} [CommRing A] [Algebra ℚ A]
    (O : ProfileOperators A) (κ : A) (F H Gb : ℕ → A) (i : ℕ) :
    logCoeff κ (profileVelocity O F H Gb) i - logCoeff κ (profileVelocity O 0 H Gb) i =
      inwardLogSector O κ F H Gb i (fun _ c ↦ ∃ v, c v = .fast) := by
  classical
  have hzero (j : ℕ) : inwardVelocityFactor O 0 H Gb j .fast = 0 := by
    simp [inwardVelocityFactor, profileVelocity, profilePotential]
  have hfast : inwardLogSector O κ 0 H Gb i (fun _ c ↦ ∃ v, c v = .fast) = 0 := by
    unfold inwardLogSector
    refine sum_eq_zero fun l _ ↦ ?_
    apply smul_eq_zero_of_right
    refine sum_eq_zero fun d _ ↦ sum_eq_zero fun c hc ↦ ?_
    simp only [mem_filter] at hc
    obtain ⟨v, hv⟩ := hc.2.2
    rw [prod_eq_zero (mem_univ v) (by rw [hv, hzero]), mul_zero]
  have hslow :
      inwardLogSector O κ F H Gb i (fun _ c ↦ (∀ v, c v ≠ .fast) ∧ ∃ v, c v = .slow) =
      inwardLogSector O κ 0 H Gb i (fun _ c ↦ (∀ v, c v ≠ .fast) ∧ ∃ v, c v = .slow) := by
    unfold inwardLogSector
    refine sum_congr rfl fun l _ ↦ congrArg (_ • ·) (sum_congr rfl fun d _ ↦ ?_)
    refine sum_congr rfl fun c hc ↦ congrArg (κ ^ l * ·) (prod_congr rfl fun v _ ↦ ?_)
    simp only [mem_filter] at hc
    have hv := hc.2.2.1 v
    cases he : c v with
    | fast => exact (hv he).elim
    | slow => rfl
    | radial => rfl
  rw [← sub_sub_sub_cancel_right _ _ (logCoeff κ (profileVelocity O 0 0 Gb) i),
    inward_logCoeff_sub_radial_eq_sectors, inward_logCoeff_sub_radial_eq_sectors,
    hfast, zero_add, ← hslow, add_sub_cancel_right]

/-- The annular chart correction is the time derivative of the sector with
a fast velocity factor. -/
theorem inwardOscillatoryHeatProfile_eq_fast_sector {a : ℝ}
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a)) (i : ℕ) :
    inwardOscillatoryHeatProfile P d Λ c ℓ F H hH i =
      (1 / 2 : ℚ) • kappaDerivation a
        (inwardLogSector (inwardProfileOperators a P d Λ) (kappa a) F
          (fun j ↦ zeroMode (H j) (hH j)) (radialPotentialCoeff a c ℓ) i
          (fun _ v ↦ ∃ j, v j = .fast)) := by
  rw [inwardOscillatoryHeatProfile_eq_sub_inwardLogHeatProfile]
  dsimp only [inwardLogHeatProfile]
  rw [← smul_sub, ← map_sub, sub_sub_sub_cancel_right, inward_logCoeff_sub_slow_eq_fast_sector]

/-- A small factor in the fast velocity jets passes through the actual chart
heat correction, at a cost of one radial derivative. -/
theorem jetSeminorm_inwardOscillatoryHeatProfile_le_of_fast_small {a : ℝ}
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (i n q : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D₁ C η : ℝ} (hD₁ : 1 ≤ D₁) (hC : 0 ≤ C) (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    let O := inwardProfileOperators a P d Λ
    let V := fun j ↦ zeroMode (H j) (hH j)
    let Gb := radialPotentialCoeff a c ℓ
    (∀ j < i, ∀ k ≤ n + 1,
      (inwardVelocityFactor O F V Gb j .fast).jetSeminorm k q z ≤
        (C * η) * D₁ ^ (8 * (j - 1)) / (1 + z.val.1) ^ (2 * i)) →
    (∀ j < i, ∀ k ≤ n + 1,
      (inwardVelocityFactor O F V Gb j .slow).jetSeminorm k q z ≤ C * D₁ ^ (8 * (j - 2) + 2)) →
    (∀ j < i, ∀ k ≤ n + 1,
      (inwardVelocityFactor O F V Gb j .radial).jetSeminorm k q z ≤ C * (1 + z.val.1) ^ (j - 2)) →
    (inwardOscillatoryHeatProfile P d Λ c ℓ F H hH i).jetSeminorm n q z ≤
      (1 / 2 : ℝ) * inwardLogBudget i (n + 1) C * (η * D₁ ^ (8 * (i - 2))) := by
  intro O V Gb hf hs hg
  rw [inwardOscillatoryHeatProfile_eq_fast_sector, jetSeminorm_rat_smul]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Complex.norm_div,
    norm_one, Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left (jetSeminorm_kappaDerivation_le _ _ _ _) (by norm_num)).trans
  have hb := weighted_fast_sector_le O F V Gb i (n + 1) q 0 z hz hD₁ hC hη hη₁
    (by simpa only [Nat.add_zero] using hf) hs hg
  simp only [pow_zero, div_one] at hb
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)


/-- The heat defect on the sphere is the tapered sum of oscillatory chart
corrections. The untapered slow chart cancels the scalar slow source. -/
theorem inwardStepHeatSource_sub_slow_eq_sum {N Λ : ℕ} {a aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (c : ℕ → ℝ) (ℓ : ℝ) (i : ℕ) (F : Fin P.count → ℕ → SlowProfile a)
    (H : ℕ → InwardSmoothBackground a) (hD : 1 ≤ D) {t : ℝ} (ht : a ≤ t)
    (y : UnitSphere) :
    let Hc := fun j ↦ Complex.ofRealCLM ∘ (H j).value
    let K := fun k j ↦ inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt (Hc j)
    let hK := fun k j ↦ contDiffOn_inwardChartSlowPotential (P.centers k)
      P.chart_pos P.chart_lt P.chart_inside
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth)
    inwardStepHeatSource P A c ℓ i F H t y - (inwardSlowHeatSource a c ℓ Hc i t (y : Space)).re =
      sumChartTaperedJointMean P.radius_ge_one hD Finset.univ P.centers
        (fun k ↦ inwardOscillatoryHeatProfile A.P A.d Λ c ℓ (F k) (K k) (hK k) i) t y := by
  intro Hc K hK
  let hHc (j : ℕ) := Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth
  let Ky (j : ℕ) := inwardChartSlowPotential y J P.chart_pos P.chart_lt (Hc j)
  let hKy (j : ℕ) := contDiffOn_inwardChartSlowPotential y
    P.chart_pos P.chart_lt P.chart_inside (hHc j)
  let R₀ := inwardLogHeatProfile A.P A.d Λ 0 (fun j ↦ zeroMode (Ky j) (hKy j))
    (radialPotentialCoeff a c ℓ) i
  let R (k : Fin P.count) := inwardOscillatoryHeatProfile A.P A.d Λ c ℓ (F k) (K k) (hK k) i
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hy : dist y y < min ((5 * D) / J) (3 * D / J) := by
    rw [dist_self]
    exact lt_min (div_pos P.chart_pos hJ) P.taper_pos
  have he := inwardPacketHeatSourceAmbient_re_eq_local_sum P.radius_ge_one hD
    P.chart_pos P.chart_lt P.chart_inside A.P A.d Λ c ℓ Hc hHc F P.centers i y t ht y hy
  change inwardStepHeatSource P A c ℓ i F H t y =
    sumChartTaperedJointMean P.radius_ge_one hD Finset.univ
      (fun k : Option (Fin P.count) ↦ k.elim y P.centers) (fun k ↦ k.elim R₀ R) t y at he
  rw [he, sumChartTaperedJointMean, Fintype.sum_option]
  change chartTaperedSource y _ _ (R₀.projectedJointMean y J) t y + _ - _ = _
  have hslow : chartTaperedSource y P.taper_pos P.taper_lt (R₀.projectedJointMean y J) t y =
      (inwardSlowHeatSource a c ℓ Hc i t (y : Space)).re := by
    rw [chartTaperedSource, radialCutoff_eq_one _ _ (by simpa only [sub_self, norm_zero] using P.taper_pos.le),
      one_mul, SlowProfile.projectedJointMean,
      R₀.jointMean_apply ⟨(t, frameProjection y (J • (y : Space))), ht, mem_univ _⟩]
    change (inwardLogHeatProfile A.P A.d Λ 0 _ _ i _ 0).re = _
    rw [inwardLogHeatProfile_apply_zero,
      inward_joint_heat_source_slow_eq A.P A.d Λ c ℓ Ky hKy]
    exact congrArg Complex.re (inwardSlowHeatSource_chart_eq y y hJ P.chart_pos P.chart_lt
      P.chart_inside (by simpa only [dist_self, mul_zero] using P.chart_pos.le) c ℓ Hc i t)
  rw [hslow, add_sub_cancel_left]
  rfl

/-- On a neighborhood of either closed annular edge, the defect is given by
the single chart belonging to that packet. -/
theorem inwardStepHeatSource_sub_slow_eqOn_annulus_chart {N Λ : ℕ} {a aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (c : ℕ → ℝ) (ℓ : ℝ) (i : ℕ) (F : Fin P.count → ℕ → SlowProfile a)
    (H : ℕ → InwardSmoothBackground a) (hD : 1 ≤ D) {t : ℝ} (ht : a ≤ t)
    {k : Fin P.count} {y : UnitSphere} (hy : dist y (P.centers k) ≤ 4 * D / J) :
    let Hc := fun j ↦ Complex.ofRealCLM ∘ (H j).value
    let K := fun j ↦ inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt (Hc j)
    let hK := fun j ↦ contDiffOn_inwardChartSlowPotential (P.centers k)
      P.chart_pos P.chart_lt P.chart_inside
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth)
    EqOn (fun z : UnitSphere ↦ inwardStepHeatSource P A c ℓ i F H t z -
        (inwardSlowHeatSource a c ℓ Hc i t (z : Space)).re)
      (fun z : UnitSphere ↦ chartTaperedSource (P.centers k) P.taper_pos P.taper_lt
        ((inwardOscillatoryHeatProfile A.P A.d Λ c ℓ (F k) K hK i).projectedJointMean
          (P.centers k) J) t z) (Metric.ball y (D / J)) := by
  intro Hc K hK z hz
  let R (l : Fin P.count) := inwardOscillatoryHeatProfile A.P A.d Λ c ℓ (F l)
    (fun j ↦ inwardChartSlowPotential (P.centers l) J P.chart_pos P.chart_lt (Hc j))
    (fun j ↦ contDiffOn_inwardChartSlowPotential (P.centers l)
      P.chart_pos P.chart_lt P.chart_inside (Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth)) i
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hD₀ := zero_lt_one.trans_le hD
  let s := nearbyPacketCenters Finset.univ P.centers J D y
  have hk : k ∈ s := mem_nearbyPacketCenters.mpr
    ⟨mem_univ _, hy.trans_lt (div_lt_div_of_pos_right (by linarith) hJ)⟩
  have hcard : s.card ≤ 1 := P.geometry.card_nearbyPacketCenters_le_one hJ hD₀ _ _
  have hs : s = {k} := by
    ext l
    exact ⟨fun hl ↦ mem_singleton.mpr (Finset.card_le_one.mp hcard l hl k hk),
      fun hl ↦ (mem_singleton.mp hl).symm ▸ hk⟩
  calc
    _ = sumChartTaperedJointMean P.radius_ge_one hD Finset.univ P.centers R t z :=
      inwardStepHeatSource_sub_slow_eq_sum P A c ℓ i F H hD ht z
    _ = sumChartTaperedJointMean P.radius_ge_one hD s P.centers R t z :=
      sumChartTaperedJointMean_eqOn_nearbyPacketCenters P.radius_ge_one hD _ _ _ _ _ hz
    _ = _ := by rw [hs, sumChartTaperedJointMean, sum_singleton]


private theorem scaledSphereWord_le_of_point_jets {J : ℝ} (hJ : 1 ≤ J)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (y : UnitSphere)
    (w : List (Fin 3 × Fin 3)) {L : ℕ} (hw : w.length ≤ L)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n ≤ L, ‖iteratedFDeriv ℝ n f (y : Space)‖ ≤ B * J ^ n) :
    |scaledSphereWord J w (fun z ↦ f z) y| ≤ ((L : ℝ) + 1) ^ L * B := by
  let v := w.map fun ij ↦ angularGenerator ij.1 ij.2
  have hv : v.length = w.length := List.length_map _
  have hvnorm : ∀ g ∈ v, ‖g‖ ≤ 1 := by
    intro g hg
    obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hg
    exact norm_angularGenerator_le_one ij.1 ij.2
  have hy : ‖(y : Space)‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp y.property).le
  have hpos := zero_lt_one.trans_le hJ
  have hjets (n : ℕ) (hn : n ≤ w.length) :
      ‖iteratedFDeriv ℝ n f (y : Space)‖ ≤ B * J ^ w.length :=
    (hb n (hn.trans hw)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ hn) hB)
  have hrot := norm_iteratedFDeriv_rotationWord_le_of_add_le (J := 1) le_rfl v hvnorm hf hy
    hjets 0 (by rw [zero_add, hv])
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hv] at hrot
  rw [scaledSphereWord_restrict J w hf, scaledAngularWord_eq_rotationWord J w hf, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) _)]
  change (J⁻¹) ^ w.length * |rotationWord 1 v f (y : Space)| ≤ _
  calc
    _ ≤ (J⁻¹) ^ w.length *
        (((w.length : ℝ) + 1) ^ w.length * (B * J ^ w.length)) :=
      mul_le_mul_of_nonneg_left hrot (by positivity)
    _ = ((w.length : ℝ) + 1) ^ w.length * B := by rw [inv_pow]; field_simp
    _ ≤ _ := by
      have hlen : (w.length : ℝ) ≤ L := by exact_mod_cast hw
      have hbase : (1 : ℝ) ≤ (L : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hB
      exact (pow_le_pow_left₀ (by positivity) (add_le_add hlen (le_refl (1 : ℝ))) _).trans
        (pow_le_pow_right₀ hbase hw)

/-- At a single sphere point, slow-profile jets through order m + L control
the mth radial derivative of each scaled rotation word of length at most L
on the tapered source. -/
theorem exists_bound_mixed_scaledSphereWord_chartTaperedJointMean_at (L : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a D J : ℝ} (_hJ : 1 ≤ J) (_hD : 1 ≤ D)
      (hr : 0 < 3 * D / J) (hrR : 3 * D / J < 4 * D / J)
      (p y : UnitSphere) (R : SlowProfile a) (m : ℕ) {t : ℝ} (ht : a ≤ t)
      {B : ℝ} (_hB : 0 ≤ B),
      (∀ n ≤ m + L, R.jetSeminorm n 0 ⟨(t, frameProjection p (J • (y : Space))), ht,
        mem_univ _⟩ ≤ B) →
      ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ L →
        |iteratedDerivWithin m (fun u ↦ scaledSphereWord J w
          (fun z ↦ chartTaperedSource p hr hrR (R.projectedJointMean p J) u (z : Space)) y)
          (Ici a) t| ≤ C * B := by
  obtain ⟨Q, hQ, hcut⟩ := exists_bound_iteratedFDeriv_chartTaperedSource L
  let T := ∑ j ∈ Finset.range (L + 1), Q j
  have hT : 0 ≤ T := sum_nonneg fun j _ ↦ hQ j
  refine ⟨((L : ℝ) + 1) ^ L * T, by positivity, ?_⟩
  intro a D J hJ hD hr hrR p y R m t ht B hB hb w hw
  let f := chartTaperedSource p hr hrR (R.projectedJointMean p J)
  let g (x : Space) := iteratedDerivWithin m (fun u ↦ f u x) (Ici a) t
  let g₀ (x : Space) := iteratedDerivWithin m
    (fun u ↦ R.projectedJointMean p J u x) (Ici a) t
  have hg₀ := R.contDiff_and_norm_mixed_projectedJointMean_le p (zero_le_one.trans hJ) ht m 0
  have he : g = chartTaperedSource p hr hrR (fun _ ↦ g₀) t := by
    funext x
    exact iteratedDerivWithin_const_mul_field _ _
  have hg : ContDiff ℝ ∞ g := by
    rw [he]
    exact ((contDiff_radialCutoff hr hrR).comp (contDiff_id.sub contDiff_const)).mul hg₀.1
  have hcomm := scaledSphereWord_iteratedDerivWithin_comm (J := J)
    (u := fun u z ↦ f u z) (R.contDiffOn_chartTapered_projectedJointMean p J hr hrR)
    (fun _ _ _ ↦ rfl) m w ht y
  rw [← hcomm]
  change |scaledSphereWord J w (fun z ↦ g z) y| ≤ _
  rw [mul_assoc]
  apply scaledSphereWord_le_of_point_jets hJ hg y w hw (mul_nonneg hT hB)
  intro j hj
  have hjet (k : ℕ) (hk : k ≤ L) :
      ‖iteratedFDeriv ℝ k g₀ (y : Space)‖ ≤ B * J ^ k :=
    (hg₀.2 k y).trans (mul_le_mul_of_nonneg_right
      (hb (k + m) (by omega)) (pow_nonneg (zero_le_one.trans hJ) _))
  have hle : Q j ≤ T := single_le_sum (fun k _ ↦ hQ k) (mem_range.mpr (by omega))
  rw [he]
  exact (hcut hJ hD hr hrR p (t := t) hg₀.1 hB hjet j hj).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hB)
      (pow_nonneg (zero_le_one.trans hJ) _))


/-- The physical inward heat source differs from its scalar slow part by
arbitrarily small powers of epsilon on the closed chord annulus. The
constants are uniform in the moving start and the packet index. The
estimate holds on the whole radial half-line, including the slab through
twice the radial taper scale, and begins at logarithmic degree two. -/
theorem exists_inwardStepHeatSource_sub_slow_annulus_le_rpow
    {ι : Type*} {a ε D D₁ J d : ι → ℝ} {aStar : ℝ} {N Λ i : ℕ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (A : IncidentLabels N Λ) (c : ℕ → ℝ) (ℓ : ℝ) (_hi : 2 ≤ i)
    (F : ∀ u, Fin (P u).count → ℕ → SlowProfile (a u))
    (H : ∀ u, ℕ → InwardSmoothBackground (a u))
    (ha : ∀ u, 0 ≤ a u) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hS : ∀ u k, (tsupport ((P u).envelope k)).Nonempty)
    (hfast : ∀ n q b s : ℕ, ∃ B ≥ (0 : ℝ), ∀ u k j, j + 1 < i →
      ∀ l ≤ n, ∀ w ≤ q, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z *
          (F u k j).jetSeminorm l w z ≤ B * D₁ u ^ (8 * j))
    (hslow : ∀ n b : ℕ, ∃ B ≥ (0 : ℝ), ∀ u j, j + 2 < i →
      ∀ m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
      ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin m
          (fun s ↦ (H u j).value (s, x)) (Ici (a u)) t) y| ≤
          B * D₁ u ^ (8 * j + 2) / (1 + t / D₁ u ^ 2) ^ b)
    (m L : ℕ) (α : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u k (t : Ici (a u)) (y : UnitSphere),
      3 * D u ≤ dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) →
      dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) ≤ 4 * D u →
      ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ L →
        |iteratedDerivWithin m (fun s ↦ scaledSphereWord (J u) w (fun z ↦
          inwardStepHeatSource (P u) A c ℓ i (F u) (H u) s z -
            (inwardSlowHeatSource (a u) c ℓ (fun j ↦ Complex.ofRealCLM ∘ (H u j).value)
              i s (z : Space)).re) y) (Ici (a u)) t| ≤ C * ε u ^ α := by
  classical
  let β := max 0 (α + ((i - 2 : ℕ) : ℝ) / 16)
  have hβ : 0 ≤ β := le_max_left _ _
  have hη₀ (u : ι) : 0 ≤ ε u ^ β := Real.rpow_nonneg (hε u).le _
  have hη₁ (u : ι) : ε u ^ β ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) hβ).trans_eq (Real.rpow_zero _)
  have hDge (u : ι) : 1 ≤ D u := by
    rw [hD u, ← Real.rpow_zero (ε u)]
    exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by norm_num)
  let I := Σ u : ι, Fin (P u).count × Fin (i - 1)
  let S (v : I) := tsupport ((P v.1).envelope v.2.1)
  have hf (n q b s : ℕ) : ∃ B ≥ (0 : ℝ), ∀ v : I,
      ∀ l ≤ n, ∀ z : profileDomain (a v.1),
        profileSlowWeight (S v) b s z * (F v.1 v.2.1 v.2.2).jetSeminorm l q z ≤
          B * D₁ v.1 ^ (8 * (v.2.2 : ℕ)) := by
    obtain ⟨B, hB, hb⟩ := hfast n q b s
    exact ⟨B, hB, fun v l hl z ↦ hb v.1 v.2.1 v.2.2 (by have := v.2.2.isLt; omega)
      l hl q le_rfl z⟩
  let n₀ := m + L
  choose B hB hb using fun q : ℕ ↦ exists_weighted_inward_annulus_jets_le_rpow
    (fun v : I ↦ F v.1 v.2.1 v.2.2) (fun v ↦ hε v.1) (fun v ↦ hε₁ v.1)
    (fun v ↦ hD v.1) (fun v ↦ hscale v.1) (fun v ↦ hD₁ v.1) (M := i)
    (fun v : I ↦ show (v.2.2 : ℕ) ≤ i by have := v.2.2.isLt; omega)
    hf (by norm_num : (0 : ℝ) < 1 / 20) (n₀ + 2) q (2 * i) 0 β
  let Bf := B 0 + B 1
  have hBf : 0 ≤ Bf := add_nonneg (hB 0) (hB 1)
  choose Ch hCh hch using hslow
  obtain ⟨Cs, hCs, hcs⟩ := exists_uniform_inward_packet_velocity_factor_bounds i A.d c ℓ
    (fun _ _ ↦ 0) Ch (fun _ _ ↦ le_rfl) hCh
  let Cf := 2 * (|(A.d : ℝ)⁻¹| + 1) * Bf
  have hCf : 0 ≤ Cf := by dsimp only [Cf]; positivity
  let E := Cf + Cs n₀ 0
  have hE : 0 ≤ E := add_nonneg hCf (hCs n₀ 0)
  let Q := (1 / 2 : ℝ) * inwardLogHeatBudget i n₀ E
  have hQ : 0 ≤ Q := mul_nonneg (by norm_num) (inwardLogHeatBudget_pos i n₀ hE).le
  obtain ⟨T, hT, htaper⟩ := exists_bound_mixed_scaledSphereWord_chartTaperedJointMean_at L
  refine ⟨T * Q, mul_nonneg hT hQ, ?_⟩
  intro u k t y hlo hhi w hw
  let Hc := fun j ↦ Complex.ofRealCLM ∘ (H u j).value
  let K := fun j ↦ inwardChartSlowPotential ((P u).centers k) (J u)
    (P u).chart_pos (P u).chart_lt (Hc j)
  let hK := fun j ↦ contDiffOn_inwardChartSlowPotential ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (H u j).smooth)
  let R := inwardOscillatoryHeatProfile A.P A.d Λ c ℓ (F u k) K hK i
  let O := inwardProfileOperators (a u) A.P A.d Λ
  let V := fun j ↦ zeroMode (K j) (hK j)
  let Gb := radialPotentialCoeff (a u) c ℓ
  let z : profileDomain (a u) := ⟨(t, frameProjection ((P u).centers k) (J u • (y : Space))),
    t.property, mem_univ _⟩
  have hJ₀ := zero_lt_one.trans_le (P u).radius_ge_one
  have hD₀ := zero_lt_one.trans_le (hDge u)
  have hD₁₀ := zero_le_one.trans (hD₁ u)
  have hz : 0 ≤ z.val.1 := (ha u).trans t.property
  have hdist : (1 / 20 : ℝ) * D u ≤ infDist z.val.2 (tsupport ((P u).envelope k)) :=
    inward_chord_annulus_le_infDist hD₀ (hJ u) (hS u k) ((P u).envelope_disk k) hlo hhi
  have hy : dist y ((P u).centers k) ≤ 4 * D u / J u := by
    rw [Subtype.dist_eq, le_div_iff₀ hJ₀, mul_comm]
    simpa only [dist_smul₀, Real.norm_of_nonneg hJ₀.le] using hhi
  have hhalf : a u ≤ (t : ℝ) := t.property
  have hjetF (j : ℕ) (hj : j + 1 < i) (l : ℕ) (hl : l ≤ n₀ + 2)
      (q : ℕ) (hq : q ≤ 1) :
      (F u k j).jetSeminorm l q z ≤
        (Bf * ε u ^ β) * D₁ u ^ (8 * j) / (1 + z.val.1) ^ (2 * i) := by
    let v : I := ⟨u, k, ⟨j, by omega⟩⟩
    have hqB : B q ≤ Bf := by
      obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
      · exact le_add_of_nonneg_right (hB 1)
      · exact le_add_of_nonneg_left (hB 0)
    have hh : profileSlowWeight (tsupport ((P u).envelope k)) (2 * i) 0 z *
        (F u k j).jetSeminorm l q z ≤ B q * ε u ^ β := hb q v l hl z hdist
    have htime : 0 < (1 + z.val.1) ^ (2 * i) := by positivity
    apply (le_div_iff₀ htime).2
    rw [mul_comm ((F u k j).jetSeminorm l q z)]
    calc
      _ ≤ B q * ε u ^ β := by
        simpa only [profileSlowWeight, abs_of_nonneg hz, pow_zero, mul_one] using hh
      _ ≤ Bf * ε u ^ β := mul_le_mul_of_nonneg_right hqB (hη₀ u)
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hBf (hη₀ u)) (one_le_pow₀ (hD₁ u))
  obtain ⟨hfv, _, _⟩ := inwardVelocityFactor_bounds_of_potential_jets A.P A.d Λ (F u k) 0 0
    i (n₀ + 1) 0 0 z hz (hD₁ u) (mul_nonneg hBf (hη₀ u)) (le_refl 0) (le_refl 0)
    (by simpa only [Nat.add_zero, zero_add] using hjetF)
    (fun _ _ _ _ ↦ by rw [Pi.zero_apply, jetSeminorm_zero]; simp)
    (fun _ _ _ _ ↦ by rw [Pi.zero_apply, jetSeminorm_zero]; simp)
  have hsv := hcs (ha u) (hDge u) (hJ u) (hD₁ u) A.P Λ ((P u).centers)
    (fun (_ : Fin (P u).count) ↦ 0) (fun j ↦ (H u j).value) (fun j ↦ (H u j).smooth)
    (fun _ _ _ _ _ _ _ _ _ z' ↦ by rw [Pi.zero_apply, jetSeminorm_zero]; simp)
    (fun n b j hj l v hv s hs x ↦ hch n b u j hj l v hv s hs x)
  have hpow : ε u ^ β * D₁ u ^ (8 * (i - 2)) ≤ ε u ^ α := by
    calc
      _ ≤ ε u ^ β * (ε u ^ (-(1 / 128 : ℝ))) ^ (8 * (i - 2)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hD₁ u)) (hscale u) _) (hη₀ u)
      _ = ε u ^ (β - ((i - 2 : ℕ) : ℝ) / 16) := by
        rw [← Real.rpow_mul_natCast (hε u).le, ← Real.rpow_add (hε u), Nat.cast_mul, Nat.cast_ofNat]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by
        have hh := le_max_right 0 (α + ((i - 2 : ℕ) : ℝ) / 16)
        dsimp only [β]
        linarith only [hh])
  have hR (n : ℕ) (hn : n ≤ n₀) : R.jetSeminorm n 0 z ≤ Q * ε u ^ α := by
    have hslow₀ := hCs n₀ 0
    have hslowE : Cs n₀ 0 ≤ E := le_add_of_nonneg_left hCf
    have hfastE : Cf ≤ E := le_add_of_nonneg_right hslow₀
    refine (jetSeminorm_inwardOscillatoryHeatProfile_le_of_fast_small A.P A.d Λ c ℓ (F u k)
      K hK i n 0 z hz (hD₁ u) hE (hη₀ u) (hη₁ u) ?_ ?_ ?_).trans ?_
    · intro j hj l hl
      have hh := hfv j hj l (hl.trans (Nat.succ_le_succ hn))
      change (inwardVelocityFactor O (F u k) V Gb j .fast).jetSeminorm l 0 z ≤ _
      refine hh.trans ?_
      simp only [mul_zero, add_zero]
      rw [← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfastE (hη₀ u)) (pow_nonneg hD₁₀ _)) (by positivity)
    · intro j hj l hl
      have hh := hsv n₀ 0 (.inl k) j hj l (hl.trans (Nat.succ_le_succ hn)) z .slow
      change (inwardVelocityFactor O (F u k) V Gb j .slow).jetSeminorm l 0 z ≤ _
      refine hh.trans ?_
      apply (div_le_self (by positivity) (one_le_pow₀ ?_)).trans
        (mul_le_mul_of_nonneg_right hslowE (pow_nonneg hD₁₀ _))
      exact le_add_of_nonneg_right (by positivity)
    · intro j hj l hl
      have hh := hsv n₀ 0 (.inl k) j hj l (hl.trans (Nat.succ_le_succ hn)) z .radial
      change (inwardVelocityFactor O (F u k) V Gb j .radial).jetSeminorm l 0 z ≤ _
      exact hh.trans (mul_le_mul_of_nonneg_right hslowE (by positivity))
    · exact mul_le_mul
        (mul_le_mul_of_nonneg_left (inwardLogBudget_le_inwardLogHeatBudget i hn hE) (by norm_num))
        hpow (mul_nonneg (hη₀ u) (pow_nonneg hD₁₀ _)) hQ
  have heq : EqOn (fun s ↦ scaledSphereWord (J u) w (fun x ↦
      inwardStepHeatSource (P u) A c ℓ i (F u) (H u) s x -
        (inwardSlowHeatSource (a u) c ℓ Hc i s (x : Space)).re) y)
    (fun s ↦ scaledSphereWord (J u) w (fun x ↦ chartTaperedSource ((P u).centers k)
      (P u).taper_pos (P u).taper_lt (R.projectedJointMean ((P u).centers k) (J u)) s x) y)
    (Ici (a u)) := fun s hs ↦ scaledSphereWord_eqOn_of_isOpen (J u) w isOpen_ball
      (inwardStepHeatSource_sub_slow_eqOn_annulus_chart (P u) A c ℓ i (F u) (H u) (hDge u) hs hy)
      (mem_ball_self (div_pos hD₀ hJ₀))
  rw [iteratedDerivWithin_congr heq hhalf, mul_assoc]
  exact htaper (P u).radius_ge_one (hDge u) (P u).taper_pos (P u).taper_lt
    ((P u).centers k) y R m hhalf (mul_nonneg hQ (Real.rpow_nonneg (hε u).le _)) hR w hw


/-- The joint fast and slow budgets of a varying-start history give a
single heat-defect constant for all its available degrees and stages,
with both chord endpoints and the initial radial endpoint included. -/
theorem InwardSequenceStage.exists_inward_heat_defect_annulus_le_rpow
    {ι : Type*} {a ε D D₁ J d : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (A : IncidentLabels N Λ) (c : ℕ → ℝ) (ℓ : ℝ)
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (ha : ∀ u, 0 ≤ a u) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hS : ∀ u k, (tsupport ((P u).envelope k)).Nonempty)
    (hbound : ∀ n q b s : ℕ, ∃ B ≥ (0 : ℝ),
      (∀ r ≤ M, ∀ u k j, j ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ q, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z *
          ((S u r).fast () k j).jetSeminorm l w z ≤ B * D₁ u ^ (8 * j)) ∧
      (∀ r ≤ M, ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ a u, ∀ y : UnitSphere,
          |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
            (fun s ↦ ((S u r).slow () j).value (s, x)) (Ici (a u)) t) y| ≤
            B * D₁ u ^ (8 * j + 2) / (1 + t / D₁ u ^ 2) ^ b))
    (m L : ℕ) (α : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ i, 2 ≤ i → i ≤ r + 3 →
      ∀ u k (t : Ici (a u)) (y : UnitSphere),
        3 * D u ≤ dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) →
        dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) ≤ 4 * D u →
        ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ L →
          |iteratedDerivWithin m (fun s ↦ scaledSphereWord (J u) w (fun z ↦
            inwardStepHeatSource (P u) A c ℓ i ((S u r).fast ()) ((S u r).slow ()) s z -
              (inwardSlowHeatSource (a u) c ℓ
                (fun j ↦ Complex.ofRealCLM ∘ ((S u r).slow () j).value)
                i s (z : Space)).re) y) (Ici (a u)) t| ≤ C * ε u ^ α := by
  classical
  let I := {i : Fin (M + 4) // 2 ≤ i.val}
  let U (j : I) := {v : ι × ℕ // v.2 ≤ M ∧ j.val.val ≤ v.2 + 3}
  have hdegree (j : I) := exists_inwardStepHeatSource_sub_slow_annulus_le_rpow
    (ι := U j) (fun v ↦ P v.val.1) A c ℓ j.property
    (fun v ↦ (S v.val.1 v.val.2).fast ()) (fun v ↦ (S v.val.1 v.val.2).slow ())
    (fun v ↦ ha v.val.1) (fun v ↦ hε v.val.1) (fun v ↦ hε₁ v.val.1)
    (fun v ↦ hD v.val.1) (fun v ↦ hD₁ v.val.1) (fun v ↦ hscale v.val.1)
    (fun v ↦ hJ v.val.1) (fun v ↦ hS v.val.1)
    (fun n q b s ↦ by
      obtain ⟨B, hB, hb, _⟩ := hbound n q b s
      exact ⟨B, hB, fun v k d hd l hl w hw z ↦
        hb v.val.2 v.property.1 v.val.1 k d (by have := v.property.2; omega) l hl w hw z⟩)
    (fun n b ↦ by
      obtain ⟨B, hB, _, hb⟩ := hbound n 0 b 0
      exact ⟨B, hB, fun v d hd l w hw t ht y ↦
        hb v.val.2 v.property.1 v.val.1 d (by have := v.property.2; omega) l w hw t ht y⟩)
    m L α
  choose B hB hb using hdegree
  refine ⟨∑ j : I, B j, sum_nonneg (fun j _ ↦ hB j), ?_⟩
  intro r hr i hi hir u k t y hlo hhi w hw
  let j : I := ⟨⟨i, by omega⟩, hi⟩
  let v : U j := ⟨(u, r), hr, hir⟩
  exact (hb j v k t y hlo hhi w hw).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (fun j _ ↦ hB j) (mem_univ j)) (Real.rpow_nonneg (hε u).le _))

end NLW
