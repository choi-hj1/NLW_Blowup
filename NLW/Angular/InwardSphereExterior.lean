module

public import NLW.Angular.InwardSpherePatch
public import NLW.Angular.InwardPhysicalScale
public import NLW.Angular.InwardNormalCorrector
public import NLW.Angular.InwardRadialTaper

import all NLW.Angular.InwardSpherePatch
import all NLW.Angular.InwardTaper
import NLW.Angular.FrameSupport
import NLW.Angular.TaperSeparation
import NLW.Angular.TaperJets
import NLW.Angular.LabelComposition
import NLW.Angular.RoundDefect
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity

/-! # Exterior jets after the inward phase change

Spatial positions in the estimates are measured in physical coordinates.
The phase change then has a polynomial cost in the small parameter.
-/

public section

open Set Metric Filter
open NLW.SlowProfile
open scoped ContDiff Topology

namespace NLW

private theorem inwardSpherePhaseCost_physical_le {ε μ : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    inwardSpherePhaseCost 1 (μ / ε) ε ≤ (1 + |μ|) * ε⁻¹ := by
  have hInv : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.2 hε₁
  have hInv₀ := inv_nonneg.mpr hε.le
  unfold inwardSpherePhaseCost
  simp only [abs_one, mul_one, abs_of_nonneg hInv₀, abs_div, abs_of_pos hε]
  rw [add_mul, one_mul, div_eq_mul_inv]
  exact max_le
    (max_le (hInv.trans (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hInv₀)))
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hInv₀)))
    (max_le (hInv.trans (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hInv₀)))
      (add_le_add_left hInv _))

/-- Reconstruction from slow and lattice jets on an exterior set costs at most
one inverse power of epsilon per physical derivative. The conclusion includes
the independent torus derivatives, the axial phase change and the spatial
translation of the torus angles. -/
theorem exists_norm_inwardSphereFastCoefficient_jets_le_rpow
    {ι : Type*} {a ε : ι → ℝ} (F : ∀ i, SlowProfile (a i))
    (E : ∀ i, Set (profileDomain (a i))) (p : ι → UnitSphere) (d : ℕ) (μ : ℝ)
    (hF : ∀ i, RapidProfile (a i) univ (F i).representative)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hjet : ∀ n j : ℕ, ∀ A : ℝ, ∃ C ≥ (0 : ℝ), ∀ i, ∀ z ∈ E i,
      (F i).jetSeminorm n j z ≤ C * ε i ^ A)
    (n : ℕ) (A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ i (z : InwardSpherePoint) (ht : a i ≤ z.1),
      (⟨(z.1, frameProjection (p i) z.2.1), ht, mem_univ _⟩ : profileDomain (a i)) ∈ E i →
      ‖iteratedFDerivWithin ℝ n (inwardSphereFastCoefficient (F i) d (p i) 1
          (μ / ε i) (ε i)) (inwardSphereDomain (a i)) z‖ ≤ C * ε i ^ A := by
  classical
  choose B hB hb using fun l : ℕ ↦ hjet l (n - l) (A + n)
  let b (l : ℕ) : ℝ := (n.choose l : ℝ) * 3 ^ (n - l)
  have hb₀ (l : ℕ) : 0 ≤ b l := by dsimp [b]; positivity
  let T := ∑ l ∈ Finset.range (n + 1), b l * B l
  have hT : 0 ≤ T := Finset.sum_nonneg fun l _ ↦ mul_nonneg (hb₀ l) (hB l)
  refine ⟨(1 + |μ|) ^ n * T, mul_nonneg (by positivity) hT, fun i z ht hout ↦ ?_⟩
  have hz : z ∈ inwardSphereDomain (a i) := ⟨ht, mem_univ _⟩
  let x : profileDomain (a i) := ⟨(z.1, frameProjection (p i) z.2.1), ht, mem_univ _⟩
  let L := inwardSpherePhaseLinear (p i) 1 (μ / ε i) (ε i)
  have hL : ‖L‖ ≤ (1 + |μ|) * (ε i)⁻¹ :=
    (norm_inwardSpherePhaseLinear_le _ _ _ _).trans
      (inwardSpherePhaseCost_physical_le (hε i) (hε₁ i))
  have hsum : (∑ l ∈ Finset.range (n + 1), b l * (F i).jetSeminorm l (n - l) x) ≤
      T * ε i ^ (A + n) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ ↦
      (mul_le_mul_of_nonneg_left (hb l i x hout) (hb₀ l)).trans_eq (mul_assoc _ _ _).symm
  have h := (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
    (F i) (hF i) d (p i) 1 (μ / ε i) (ε i)).2 n z hz
  simp only [one_smul] at h
  change _ ≤ ‖L‖ ^ n * (∑ l ∈ Finset.range (n + 1), b l *
    (F i).jetSeminorm l (n - l) x) at h
  refine h.trans ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hL n) hsum
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hb₀ l) (by
      unfold SlowProfile.jetSeminorm profileJetSeminorm
      exact tsum_nonneg fun q ↦ mul_nonneg
        (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _) (norm_nonneg _)))
    (pow_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (hε i).le)) _)).trans_eq ?_)
  rw [mul_pow, inv_pow, ← Real.rpow_natCast (ε i) n, ← Real.rpow_neg (hε i).le]
  calc
    _ = ((1 + |μ|) ^ n * T) * (ε i ^ (-(n : ℝ)) * ε i ^ (A + n)) := by ring
    _ = _ := by rw [← Real.rpow_add (hε i), show -(n : ℝ) + (A + n) = A by ring]


/-- The normal corrector's centered temporal primitive retains exterior
smallness after the axial substitution and the translation of the angles.
The lattice weight needed by temporal inversion is taken before composition. -/
theorem exists_norm_inward_normal_corrector_physical_jets_le_rpow
    {ι : Type*} {a ε : ι → ℝ} (E : ∀ i, Set (profileDomain (a i)))
    (f b : ∀ i, SlowProfile (a i))
    (p : ι → UnitSphere) (P d : ℕ) (μ : ℝ)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hb : ∀ i, SlowProfile.angularMean (b i) = b i)
    (hf : ∀ i, RapidProfile (a i) univ (f i - b i).representative)
    (hsub : ∀ n j A : ℕ, ∃ C ≥ (0 : ℝ), ∀ i, ∀ z ∈ E i,
      (f i - b i).jetSeminorm n j z ≤ C * ε i ^ A)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ i (z : InwardSpherePoint) (ht : a i ≤ z.1),
      (⟨(z.1, frameProjection (p i) z.2.1), ht, mem_univ _⟩ : profileDomain (a i)) ∈ E i →
      ‖iteratedFDerivWithin ℝ n (inwardSphereFastCoefficient
          (fastTemporalInverse P (f i - SlowProfile.angularMean (f i))) d (p i) 1 (μ / ε i) (ε i))
          (inwardSphereDomain (a i)) z‖ ≤ C * ε i ^ q := by
  let F i := fastTemporalInverse P (f i - SlowProfile.angularMean (f i))
  have hF (i : ι) : RapidProfile (a i) univ (F i).representative := by
    have heq : F i = fastTemporalInverse P (f i - b i) := by
      have hz : fastTemporalInverse P (b i) = 0 := by
        rw [← fastTemporalInverse_sub_angularMean, hb, sub_self, map_zero]
      dsimp only [F]
      rw [fastTemporalInverse_sub_angularMean, map_sub, hz, sub_zero]
    rw [heq]
    apply SlowProfile.rapid_representative_of_weighted_jets
    intro l j k m
    obtain ⟨B, _, hB⟩ := (hf i).exists_jet_majorant l (j + 1) k m
    refine ⟨(P : ℝ) * (B * profileJetLatticeConstant), fun z ↦ ?_⟩
    let W := profileSlowWeight univ k m z.val
    have hW := zero_le_one.trans (one_le_profile_slow_weight univ k m z.val)
    have hS := ((hf i).summable_weighted_jet l (j + 1) k m z.property).tsum_le_tsum
      (hB z.val z.property) (summable_inv_lattice_weight_pow_eight.mul_left B)
    have hsum : W * (f i - b i).jetSeminorm l (j + 1) z ≤ B * profileJetLatticeConstant := by
      unfold SlowProfile.jetSeminorm profileJetSeminorm
      rw [← tsum_mul_left]
      calc
        _ = ∑' q : WaveLattice, latticeWeight q ^ (j + 1) * W *
            ‖iteratedFDerivWithin ℝ l (fun y ↦ (f i - b i).representative y q)
              (profileDomain (a i)) z.val‖ := tsum_congr fun _ ↦ by ac_rfl
        _ ≤ _ := by simpa only [W, tsum_mul_left, profileJetLatticeConstant] using hS
    change W * (fastTemporalInverse P (f i - b i)).jetSeminorm l j z ≤ _
    exact (mul_le_mul_of_nonneg_left (jetSeminorm_fastTemporalInverse_le P _ l j z) hW).trans
      ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg P)))
  have hJ (l j : ℕ) (t : ℝ) :
      ∃ C ≥ (0 : ℝ), ∀ i, ∀ z ∈ E i, (F i).jetSeminorm l j z ≤ C * ε i ^ t := by
    obtain ⟨m, hm⟩ := exists_nat_ge t
    obtain ⟨C, hC, h⟩ := inward_corrector_exterior_jet_bound E f b hb P hsub l j m
    refine ⟨C, hC, fun i z hz ↦ (h i z hz).trans ?_⟩
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (hε i) (hε₁ i) hm) hC
  exact exists_norm_inwardSphereFastCoefficient_jets_le_rpow F E p d μ hF hε hε₁ hJ n q


/-- Convert a physical ambient position to the unit-coordinate argument of
the spherical patch, leaving radius and original torus angles fixed. -/
@[expose] noncomputable def inwardSphereUnitCoordinates (J : ℝ) (z : InwardSpherePoint) :
    InwardSpherePoint :=
  (z.1, J⁻¹ • z.2.1, z.2.2)

private theorem contDiff_inwardSphereUnitCoordinates (J : ℝ) :
    ContDiff ℝ ∞ (inwardSphereUnitCoordinates J) := by
  unfold inwardSphereUnitCoordinates
  fun_prop

private noncomputable def physicalCutoff {D : ℝ} (hD : 0 < D) (c : Space)
    (z : InwardSpherePoint) : ℝ :=
  radialCutoff (show 0 < 3 * D by positivity) (show 3 * D < 4 * D by linarith)
    (z.2.1 - c)

private theorem contDiff_physicalCutoff {D : ℝ} (hD : 0 < D) (c : Space) :
    ContDiff ℝ ∞ (physicalCutoff hD c) :=
  (contDiff_radialCutoff _ _).comp (by fun_prop)

private theorem exists_bound_physicalCutoff (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ {D a : ℝ} (hD : 1 ≤ D) (c : Space) (j : ℕ), j ≤ n →
      ∀ z ∈ inwardSphereDomain a,
        ‖iteratedFDerivWithin ℝ j (physicalCutoff (zero_lt_one.trans_le hD) c)
          (inwardSphereDomain a) z‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := exists_bound_iteratedFDeriv_radialCutoff_three_four n
  refine ⟨B, hB, ?_⟩
  intro D a hD c j hj z hz
  have hD₀ := zero_lt_one.trans_le hD
  let g : Space → ℝ := fun x ↦ radialCutoff (show 0 < 3 * D by positivity)
    (show 3 * D < 4 * D by linarith) (x - c)
  have hg : ContDiff ℝ ∞ g := (contDiff_radialCutoff _ _).comp (by fun_prop)
  have hc := contDiff_physicalCutoff hD₀ c
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_inwardSphereDomain a)
    (hc.contDiffAt.of_le (by simp)) hz]
  change ‖iteratedFDeriv ℝ j (g ∘ spherePositionProjection) z‖ ≤ B
  rw [spherePositionProjection.iteratedFDeriv_comp_right hg z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) norm_spherePositionProjection_le)).trans ?_
  have h := hb (J := 1) zero_lt_one hD₀
    (by simpa only [div_one] using (show 0 < 3 * D by positivity))
    (by simpa only [div_one] using (show 3 * D < 4 * D by linarith))
    c j hj (spherePositionProjection z)
  simp only [div_one] at h
  exact h.trans (mul_le_of_le_one_right hB
    (pow_le_one₀ (div_nonneg zero_le_one hD₀.le) ((one_div_le_one_div_of_le zero_lt_one hD).trans_eq (div_one _))))

/-- In the closed physical `3D`–`4D` taper annulus, the projected point
has distance at least one from the actual envelope support when `20 ≤ D`.
This uses the support disk of radius `2D` in the packet construction. -/
theorem InwardPacketData.one_le_infDist_envelope_of_taper_annulus
    {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (hD : 20 ≤ D) (hd : 0 < d) (hdD : d ≤ D) (k : Fin P.count) (v : UnitSphere)
    (hinner : 3 * D / J ≤ dist v (P.centers k))
    (houter : dist v (P.centers k) ≤ 4 * D / J) :
    1 ≤ infDist (frameProjection (P.centers k) (J • (v : Space)))
      (tsupport (P.envelope k)) := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  let y := frameProjection (P.centers k) (J • (v : Space))
  have hdist := dist_sphereDilation hJ v (P.centers k)
  have hchord : 3 * D ≤ ‖J • (v : Space) - J • (P.centers k : Space)‖ := by
    rw [← dist_eq_norm]
    change 3 * D ≤ dist (sphereDilation hJ v) (sphereDilation hJ (P.centers k))
    rw [hdist, mul_comm J]
    exact (div_le_iff₀ hJ).mp hinner
  have hemi : J • (v : Space) ∈ frameChartHemisphere (P.centers k) J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ (P.centers k) (sphereDilation hJ v)
    rw [hdist, mul_comm J]
    exact ((le_div_iff₀ hJ).mp houter).trans_lt (by linarith only [P.chart_inside, hD])
  have hy : frameChartPlanarNorm y ≤ J := (frameProjection_mem_disk hemi).le
  have hny : (21 / 10 : ℝ) * D ≤ frameChartPlanarNorm y := by
    have hroot : Real.sqrt 2 ≤ (10 / 7 : ℝ) := by
      by_contra! hlt
      have hsq := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 10 / 7) two_ne_zero
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
      norm_num at hsq
    have h := norm_frameChart_sub_center_le (P.centers k) hy
    rw [frameChart_frameProjection hemi] at h
    linarith only [hchord, h, mul_le_mul_of_nonneg_right hroot (norm_nonneg
      (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)))]
  have hK : (tsupport (P.envelope k)).Nonempty := by
    obtain ⟨u, hu⟩ := P.packets_nonempty hd hdD k
    have hdist' : dist u u ≤ (d / J) / 20 := by
      rw [dist_self]
      positivity
    have he := (P.envelope_on_core k u hu u hdist').2
    exact ⟨_, subset_closure (Function.mem_support.mpr (he.trans_ne one_ne_zero))⟩
  apply (le_infDist hK).2
  intro x hx
  have hx' : frameChartPlanarNorm x < 2 * D := P.envelope_disk k hx
  rw [dist_eq_norm]
  linarith only [hD, hny, hx', frameChartPlanarNorm_sub_le y x,
    frameChartPlanarNorm_le_two_mul_norm (y - x)]

namespace InwardSequenceStage

private theorem sphereTaperedFast_unitCoordinates_eq
    {a aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ) (k : Fin P.count) (hD : 0 < D) :
    S.sphereTaperedFast P A r ε k ∘ inwardSphereUnitCoordinates J =
      fun z ↦ physicalCutoff hD (J • (P.centers k : Space)) z *
        ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) *
          inwardSphereFastCoefficient (S.fast () k j) A.d (P.centers k) 1
            ((Λ : ℝ) / A.P / ε) ε z := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  funext z
  simp only [Function.comp_apply]
  unfold sphereTaperedFast sphereChartFast inwardSphereUnitCoordinates
    physicalCutoff inwardSphereFastCoefficient
  simp only [one_smul, smul_smul, mul_inv_cancel₀ hJ.ne']
  rw [← radialCutoff_packet_scale hJ hD (by positivity) (by linarith) P.taper_pos P.taper_lt,
    smul_sub, smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]

/-- The actual patched potential minus its slow part is rapidly small after
both phases are substituted. The distance condition is imposed only on charts
whose closed physical taper balls meet the point, and measures distance from
the topological support of the corresponding envelope. The input jet budget
is the distance-one exterior conclusion of varying-start induction. -/
theorem exists_norm_sphereCorrection_sub_slow_physical_jets_le_rpow
    {ι : Type*} {ε J D : ι → ℝ} {aStar d : ℝ} {N Λ M : ℕ}
    (P : ∀ i, InwardPacketData N Λ aStar (J i) (D i) d)
    (A : IncidentLabels N Λ)
    (S : ∀ i, ℕ → InwardSequenceStage (1 - ε i ^ (1 / 8 : ℝ))
      (fun _ : Unit ↦ (P i).count))
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1) (hD : ∀ i, 1 ≤ D i)
    (hF : ∀ i r, r ≤ M → ∀ k j, j ≤ r + 2 →
      RapidProfile (1 - ε i ^ (1 / 8 : ℝ)) univ ((S i r).fast () k j).representative)
    (hfast : ∀ n j : ℕ, ∀ q : ℝ, ∃ C ≥ (0 : ℝ), ∀ i r, r ≤ M →
      ∀ k m, m ≤ r + 2 → ∀ z : profileDomain (1 - ε i ^ (1 / 8 : ℝ)),
        |z.val.1 - 1| ≤ ε i ^ (1 / 8 : ℝ) →
        1 ≤ infDist z.val.2 (tsupport ((P i).envelope k)) →
        ((S i r).fast () k m).jetSeminorm n j z ≤ C * ε i ^ q)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ i r, r ≤ M → ∀ z ∈ inwardSphereDomain (1 - ε i ^ (1 / 8 : ℝ)),
      |z.1 - 1| ≤ ε i ^ (1 / 8 : ℝ) →
      (∀ k : Fin (P i).count, dist z.2.1 (J i • ((P i).centers k : Space)) ≤ 4 * D i →
        1 ≤ infDist (frameProjection ((P i).centers k) z.2.1) (tsupport ((P i).envelope k))) →
      ‖iteratedFDerivWithin ℝ n (fun w ↦
        (S i r).sphereCorrection (P i) A r (ε i) (inwardSphereUnitCoordinates (J i) w) -
        (S i r).sphereSlow (P i) r (ε i) (inwardSphereUnitCoordinates (J i) w))
        (inwardSphereDomain (1 - ε i ^ (1 / 8 : ℝ))) z‖ ≤ C * ε i ^ q := by
  classical
  let a i := 1 - ε i ^ (1 / 8 : ℝ)
  let I := Σ i : ι, Fin (P i).count × {rj : ℕ × ℕ // rj.1 ≤ M ∧ rj.2 ≤ rj.1 + 2}
  let F (x : I) := (S x.1 x.2.2.val.1).fast () x.2.1 x.2.2.val.2
  let E (x : I) : Set (profileDomain (a x.1)) := {z |
    |z.val.1 - 1| ≤ ε x.1 ^ (1 / 8 : ℝ) ∧
      1 ≤ infDist z.val.2 (tsupport ((P x.1).envelope x.2.1))}
  have hjet (l j : ℕ) (b : ℝ) :
      ∃ C ≥ (0 : ℝ), ∀ x : I, ∀ z ∈ E x, (F x).jetSeminorm l j z ≤ C * ε x.1 ^ b := by
    obtain ⟨C, hC, h⟩ := hfast l j b
    exact ⟨C, hC, fun x z hz ↦ h x.1 _ x.2.2.property.1 _ _ x.2.2.property.2 z hz.1 hz.2⟩
  choose B hB hb using fun l : ℕ ↦ exists_norm_inwardSphereFastCoefficient_jets_le_rpow
    (ε := fun x : I ↦ ε x.1) F E (fun x ↦ (P x.1).centers x.2.1) A.d
    ((Λ : ℝ) / A.P) (fun x ↦ hF _ _ x.2.2.property.1 _ _ x.2.2.property.2)
    (fun x ↦ hε x.1) (fun x ↦ hε₁ x.1) hjet l q
  obtain ⟨K, hK, hk⟩ := exists_bound_physicalCutoff n
  let C := ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * K * ((M + 3 : ℝ) * B (n - l))
  have hC : 0 ≤ C := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK) (mul_nonneg (by positivity) (hB _))
  refine ⟨C, hC, fun i r hr z hz hwin hout ↦ ?_⟩
  let s := inwardSphereDomain (a i)
  let f := inwardSphereUnitCoordinates (J i)
  have hf : ContinuousAt f z := (contDiff_inwardSphereUnitCoordinates _).continuous.continuousAt
  have he := Real.rpow_nonneg (hε i).le q
  have hJ := zero_lt_one.trans_le (P i).radius_ge_one
  have hdist (k : Fin (P i).count) :
      dist z.2.1 (J i • ((P i).centers k : Space)) =
        J i * dist (f z).2.1 ((P i).centers k : Space) := by
    unfold f inwardSphereUnitCoordinates
    simp only [dist_eq_norm, ← norm_smul_of_nonneg hJ.le, smul_sub,
      smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
  by_cases hactive : ∃ k : Fin (P i).count,
      dist (f z).2.1 ((P i).centers k : Space) ≤ 4 * D i / J i
  · obtain ⟨k, houter⟩ := hactive
    have hout' := hout k ((hdist k).trans_le
      (by simpa only [mul_comm (J i)] using (le_div_iff₀ hJ).mp houter))
    have heq := ((S i r).sphereCorrection_eventuallyEq_add_taperedFast (P i) A r
      (ε i) k (f z) houter).comp_tendsto hf
    have hgerm : (fun w ↦ (S i r).sphereCorrection (P i) A r (ε i) (f w) -
        (S i r).sphereSlow (P i) r (ε i) (f w)) =ᶠ[𝓝 z]
          (S i r).sphereTaperedFast (P i) A r (ε i) k ∘ f := by
      filter_upwards [heq] with w hw
      exact (congrArg (fun y : ℝ ↦ y - (S i r).sphereSlow (P i) r (ε i) (f w)) hw).trans
        (add_sub_cancel_left _ _)
    rw [(hgerm.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hgerm.eq_of_nhds n,
      sphereTaperedFast_unitCoordinates_eq (P i) (S i r) A r (ε i) k
        (zero_lt_one.trans_le (hD i))]
    let g j := inwardSphereFastCoefficient ((S i r).fast () k j) A.d ((P i).centers k)
      1 ((Λ : ℝ) / A.P / ε i) (ε i)
    let G := fun w ↦ ∑ j ∈ Finset.range (r + 3), ε i ^ (j + 2) * g j w
    have hg (j : ℕ) (hj : j ∈ Finset.range (r + 3)) : ContDiffOn ℝ ∞ (g j) s :=
      (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient _
        (hF i r hr k j (Finset.mem_range_succ_iff.mp hj)) _ _ _ _ _).1
    have hG : ContDiffOn ℝ ∞ G s := ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul (hg j hj)
    have hu := uniqueDiffOn_inwardSphereDomain (a i)
    have hGs (l : ℕ) : ‖iteratedFDerivWithin ℝ l G s z‖ ≤ ((M + 3 : ℝ) * B l) * ε i ^ q := by
      unfold G
      rw [iteratedFDerivWithin_fun_sum_apply hu hz (fun j hj ↦
        ((contDiffOn_const.mul (hg j hj)) z hz).of_le (by simp))]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ B l * ε i ^ q)
        (fun j hj ↦ ?_)).trans ?_)
      · let x : I := ⟨i, k, ⟨(r, j), hr, Finset.mem_range_succ_iff.mp hj⟩⟩
        have hgj : ‖iteratedFDerivWithin ℝ l (g j) s z‖ ≤ B l * ε i ^ q :=
          hb l x z (show a i ≤ z.1 from hz.1) ⟨hwin, hout'⟩
        change ‖iteratedFDerivWithin ℝ l ((ε i ^ (j + 2)) • g j) s z‖ ≤ _
        rw [iteratedFDerivWithin_const_smul_apply ((hg j hj z hz).of_le (by simp)) hu hz,
          norm_smul, Real.norm_of_nonneg (pow_nonneg (hε i).le _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hε i).le (hε₁ i))).trans hgj
      · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hr) _)
          (mul_nonneg (hB _) he)
    change ‖iteratedFDerivWithin ℝ n (fun w ↦
      physicalCutoff (zero_lt_one.trans_le (hD i)) (J i • ((P i).centers k : Space)) w * G w) s z‖ ≤ _
    refine (norm_iteratedFDerivWithin_mul_le (contDiff_physicalCutoff _ _).contDiffOn
      hG hu hz (n := n) (by simp)).trans ?_
    unfold C
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [mul_assoc ((n.choose l : ℝ) * K)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hk (hD i) _ l
      (Finset.mem_range_succ_iff.mp hl) z hz) (Nat.cast_nonneg _))
      (hGs _) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hK)
  · have heq := ((S i r).sphereCorrection_eventuallyEq_sphereSlow (P i) A r
      (ε i) (f z) (fun k ↦ lt_of_not_ge fun h ↦ hactive ⟨k, h⟩)).comp_tendsto hf
    have hgerm : (fun w ↦ (S i r).sphereCorrection (P i) A r (ε i) (f w) -
        (S i r).sphereSlow (P i) r (ε i) (f w)) =ᶠ[𝓝 z] (0 : InwardSpherePoint → ℝ) := by
      filter_upwards [heq] with w hw
      exact sub_eq_zero.mpr hw
    rw [(hgerm.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hgerm.eq_of_nhds n]
    simpa only [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero] using mul_nonneg hC he

end InwardSequenceStage

/-- Physical conversion of the spatial coordinate preserves the actual radial
velocity of the potential difference. The bound consumes one more mixed
potential jet, including at the initial endpoint. -/
theorem norm_iteratedFDerivWithin_inwardSphereVelocity_sub_physical_le
    {a J : ℝ} {G H : InwardSpherePoint → ℝ}
    (hG : ContDiffOn ℝ ∞ G (inwardSphereDomain a))
    (hH : ContDiffOn ℝ ∞ H (inwardSphereDomain a))
    {z : InwardSpherePoint} (hz : z ∈ inwardSphereDomain a) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun w ↦
      inwardSphereVelocity a G (inwardSphereUnitCoordinates J w) -
        inwardSphereVelocity a H (inwardSphereUnitCoordinates J w))
      (inwardSphereDomain a) z‖ ≤
    2 * ‖iteratedFDerivWithin ℝ (n + 1) (fun w ↦
      G (inwardSphereUnitCoordinates J w) - H (inwardSphereUnitCoordinates J w))
      (inwardSphereDomain a) z‖ := by
  let s := inwardSphereDomain a
  let f := inwardSphereUnitCoordinates J
  have hm : MapsTo f s s := fun _ hw ↦ ⟨hw.1, mem_univ _⟩
  have hf := (contDiff_inwardSphereUnitCoordinates J).contDiffOn (s := s)
  have hD : ContDiffOn ℝ ∞ (fun w ↦ G (f w) - H (f w)) s :=
    (hG.comp hf hm).sub (hH.comp hf hm)
  have heq : EqOn (fun w ↦ inwardSphereVelocity a G (f w) - inwardSphereVelocity a H (f w))
      (inwardSphereVelocity a (fun w ↦ G (f w) - H (f w))) s := by
    intro w hw
    change inwardSphereVelocity a G (f w) - inwardSphereVelocity a H (f w) = _
    rw [inwardSphereVelocity_eq_derivWithin (hG.differentiableOn (by simp)) (hm hw),
      inwardSphereVelocity_eq_derivWithin (hH.differentiableOn (by simp)) (hm hw),
      inwardSphereVelocity_eq_derivWithin (hD.differentiableOn (by simp)) hw]
    let line : ℝ → InwardSpherePoint := fun r ↦ (r, (f w).2)
    have hl : DifferentiableOn ℝ line (Ici a) :=
      (differentiable_id.prodMk (differentiable_const (f w).2)).differentiableOn
    have hls : MapsTo line (Ici a) s := fun _ ht ↦ ⟨ht, mem_univ _⟩
    have hgl := ((hG.differentiableOn (by simp)).comp hl hls) w.1 hw.1
    have hhl := ((hH.differentiableOn (by simp)).comp hl hls) w.1 hw.1
    change 2 * derivWithin (G ∘ line) (Ici a) w.1 -
      2 * derivWithin (H ∘ line) (Ici a) w.1 =
        2 * derivWithin ((G ∘ line) - (H ∘ line)) (Ici a) w.1
    rw [derivWithin_sub hgl hhl, mul_sub]
  rw [iteratedFDerivWithin_congr heq hz]
  exact norm_iteratedFDerivWithin_inwardSphereVelocity_le hD hz n


/-- An exterior jet bound survives evaluation on a moving graph, provided the
graph maps the evaluation points into the exterior and has bounded positive
order jets. This is local in the evaluation points, so the exterior need
not itself be a domain of differentiation. -/
theorem exists_norm_exterior_comp_jets_le_rpow
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) (s : ι → Set E) (t : ι → Set F)
    (X : ι → Set E) (f : ι → F → ℝ) (g : ι → E → F)
    (hs : ∀ i, UniqueDiffOn ℝ (s i)) (ht : ∀ i, UniqueDiffOn ℝ (t i))
    (hmap : ∀ i, MapsTo (g i) (s i) (t i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (t i))
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (s i))
    (hfj : ∀ n : ℕ, ∀ q : ℝ, ∃ C ≥ (0 : ℝ), ∀ i, ∀ x ∈ X i, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (f i) (t i) (g i x)‖ ≤ C * ε i ^ q)
    (hgj : ∀ n : ℕ, 0 < n → ∃ C ≥ (0 : ℝ), ∀ i, ∀ x ∈ X i, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (g i) (s i) x‖ ≤ C)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ i, ∀ x ∈ X i, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (f i ∘ g i) (s i) x‖ ≤ C * ε i ^ q := by
  choose A hA hAf using fun j : ℕ ↦ hfj j q
  choose B hB hBg using fun j : ℕ ↦ hgj (j + 1) (Nat.succ_pos j)
  let C := ∑ c : OrderedFinpartition n, A c.length * ∏ j, B (c.partSize j - 1)
  refine ⟨C, Finset.sum_nonneg (fun c _ ↦ mul_nonneg (hA _)
    (Finset.prod_nonneg fun _ _ ↦ hB _)), fun i x hx hxs ↦ ?_⟩
  have h := norm_iteratedFDerivWithin_comp_le_sum_orderedFinpartition (n := n)
    (((hf i) _ (hmap i hxs)).of_le (by simp)) (((hg i) x hxs).of_le (by simp))
    (ht i) (hs i) hxs (hmap i)
  refine h.trans ?_
  unfold C
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hprod : (∏ j : Fin c.length, ‖iteratedFDerivWithin ℝ (c.partSize j) (g i) (s i) x‖) ≤
      ∏ j, B (c.partSize j - 1) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (c.partSize_pos j))
    rw [hm, Nat.succ_sub_one]
    exact hBg m i x hx hxs
  rw [mul_right_comm]
  exact mul_le_mul (hAf _ i x hx hxs) hprod
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (mul_nonneg (hA _) (Real.rpow_nonneg (hε i).le _))

/-- Positive graph velocities with uniformly bounded jets have uniformly
bounded reciprocal jets. The lower bound is the one used in the normal
corrector's exact tilt identity. -/
private theorem exists_bound_exterior_inv_jets
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ι → Set E) (U : ι → E → ℝ) (hs : ∀ i, UniqueDiffOn ℝ (s i))
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (s i))
    (hpos : ∀ i x, x ∈ s i → 1 / 2 ≤ U i x)
    (hjet : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i x, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (U i) (s i) x‖ ≤ C)
    (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i x, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (fun y ↦ (U i y)⁻¹) (s i) x‖ ≤ C := by
  obtain ⟨R, _, hR⟩ := hjet 0
  let K := Icc (1 / 2 : ℝ) R
  have hK : IsCompact K := isCompact_Icc
  have hmaps (i : ι) : MapsTo (U i) (s i) K := by
    intro x hx
    refine ⟨hpos i x hx, ?_⟩
    have h := hR i x hx
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have houter (j : ℕ) :
      ∃ C ≥ (0 : ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y : ℝ ↦ y⁻¹) x‖ ≤ C := by
    have hc : ContinuousOn (iteratedFDeriv ℝ j (fun y : ℝ ↦ y⁻¹)) K := by
      intro x hx
      have hp : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1
      exact ((contDiffAt_inv (𝕜 := ℝ) (n := ∞) hp.ne').continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩
  have houter' (j : ℕ) (q : ℝ) : ∃ C ≥ (0 : ℝ), ∀ i x, x ∈ s i → x ∈ s i →
      ‖iteratedFDerivWithin ℝ j (fun y : ℝ ↦ y⁻¹) (Ioi 0) (U i x)‖ ≤ C * (1 : ℝ) ^ q := by
    obtain ⟨C, hC, hb⟩ := houter j
    refine ⟨C, hC, fun i x _ hx ↦ ?_⟩
    have hp : 0 < U i x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hpos i x hx)
    rw [iteratedFDerivWithin_of_isOpen j isOpen_Ioi hp, Real.one_rpow, mul_one]
    exact hb (U i x) (hmaps i hx)
  have hinner (j : ℕ) (_ : 0 < j) : ∃ C ≥ (0 : ℝ), ∀ i x, x ∈ s i → x ∈ s i →
      ‖iteratedFDerivWithin ℝ j (U i) (s i) x‖ ≤ C := by
    obtain ⟨C, hC, hb⟩ := hjet j
    exact ⟨C, hC, fun i x _ hx ↦ hb i x hx⟩
  obtain ⟨C, hC, h⟩ := exists_norm_exterior_comp_jets_le_rpow
    (fun _ : ι ↦ 1) (fun _ ↦ zero_lt_one) s (fun _ ↦ Ioi (0 : ℝ)) s
    (fun _ y ↦ y⁻¹) U hs (fun _ ↦ isOpen_Ioi.uniqueDiffOn)
    (fun i x hx ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hpos i x hx))
    (fun _ ↦ (contDiffOn_inv (𝕜 := ℝ) (n := ∞)).mono (fun y hy ↦ by
      simpa only [mem_compl_iff, mem_singleton_iff] using (show 0 < y from hy).ne')) hU
    houter' hinner n 0
  refine ⟨C, hC, fun i x hx ↦ ?_⟩
  have heq : (fun y ↦ (U i y)⁻¹) = (fun y : ℝ ↦ y⁻¹) ∘ U i := rfl
  rw [heq]
  simpa only [Real.rpow_zero, mul_one] using h i x hx hx


private theorem exists_bound_exterior_mul_jets
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s X : ι → Set E) (f g : ι → E → ℝ) (w : ι → ℝ)
    (hs : ∀ i, UniqueDiffOn ℝ (s i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (s i)) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (s i))
    (hw : ∀ i, 0 ≤ w i)
    (hfJet : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i, ∀ x ∈ X i, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (f i) (s i) x‖ ≤ C * w i)
    (hgJet : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i, ∀ x ∈ X i, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (g i) (s i) x‖ ≤ C)
    (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i, ∀ x ∈ X i, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (fun y ↦ f i y * g i y) (s i) x‖ ≤ C * w i := by
  choose A hA ha using hfJet
  choose B hB hb using hgJet
  refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * A j * B (n - j),
    Finset.sum_nonneg (fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA _)) (hB _)),
    fun i x hx hxs ↦ ?_⟩
  refine (norm_iteratedFDerivWithin_mul_le (hf i) (hg i) (hs i) hxs (n := n) (by simp)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    _ ≤ (n.choose j : ℝ) * (A j * w i) * B (n - j) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ha j i x hx hxs) (Nat.cast_nonneg _))
        (hb _ i x hx hxs) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA _) (hw i)))
    _ = _ := by ring

/-- Comparing the normalized tilts on the same graph preserves exterior
smallness. The two denominators are the actual graph traces, each bounded
below by one half. The bound applies also when the graph height and its two
derivative terms are supplied by the normal corrector's chart formulas. -/
theorem exists_norm_normalized_graphTilt_sub_jets_le_rpow
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i)
    (s X : ι → Set E) (B dB U V : ι → E → ℝ) (g : ι → E → ℝ × ℝ)
    (hs : ∀ i, UniqueDiffOn ℝ (s i))
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (s i)) (hV : ∀ i, ContDiffOn ℝ ∞ (V i) (s i))
    (hUp : ∀ i x, x ∈ s i → 1 / 2 ≤ U i x) (hVp : ∀ i x, x ∈ s i → 1 / 2 ≤ V i x)
    (hUJet : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i x, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (U i) (s i) x‖ ≤ C)
    (hVJet : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i x, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (V i) (s i) x‖ ≤ C)
    (hsub : ∀ n : ℕ, ∀ q : ℝ, ∃ C ≥ (0 : ℝ), ∀ i, ∀ x ∈ X i, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (fun y ↦ U i y - V i y) (s i) x‖ ≤ C * ε i ^ q)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ i, ∀ x ∈ X i, x ∈ s i →
      ‖iteratedFDerivWithin ℝ n (fun y ↦
        (graphTilt (ε i) (B i y) (U i y) (dB i y) (g i y) -
         graphTilt (ε i) (B i y) (V i y) (dB i y) (g i y)) / ε i ^ 2) (s i) x‖ ≤ C * ε i ^ q := by
  let W i (x : E) := U i x - V i x
  let invU i (x : E) := (U i x)⁻¹
  let invV i (x : E) := (V i x)⁻¹
  have hUne i x hx : U i x ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hUp i x hx)).ne'
  have hVne i x hx : V i x ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hVp i x hx)).ne'
  have hW i : ContDiffOn ℝ ∞ (W i) (s i) := (hU i).sub (hV i)
  have hu i : ContDiffOn ℝ ∞ (invU i) (s i) := (hU i).inv (fun x hx ↦ hUne i x hx)
  have hv i : ContDiffOn ℝ ∞ (invV i) (s i) := (hV i).inv (fun x hx ↦ hVne i x hx)
  let w i := ε i ^ (q + 2)
  have hw i : 0 ≤ w i := Real.rpow_nonneg (hε i).le _
  have hmul := exists_bound_exterior_mul_jets s X W invU w hs hW hu hw
    (fun l ↦ hsub l (q + 2)) (fun l ↦ by
      obtain ⟨C, hC, h⟩ := exists_bound_exterior_inv_jets s U hs hU hUp hUJet l
      exact ⟨C, hC, fun i x _ hx ↦ h i x hx⟩)
  obtain ⟨C, hC, hc⟩ := exists_bound_exterior_mul_jets s X
    (fun i y ↦ W i y * invU i y) invV w hs (fun i ↦ (hW i).mul (hu i)) hv hw hmul
    (fun l ↦ by
      obtain ⟨K, hK, h⟩ := exists_bound_exterior_inv_jets s V hs hV hVp hVJet l
      exact ⟨K, hK, fun i x _ hx ↦ h i x hx⟩) n
  refine ⟨C, hC, fun i x hx hxs ↦ ?_⟩
  let R := fun y ↦ W i y * invU i y * invV i y
  have hR : ContDiffOn ℝ ∞ R (s i) := ((hW i).mul (hu i)).mul (hv i)
  have heq : EqOn (fun y ↦
        (graphTilt (ε i) (B i y) (U i y) (dB i y) (g i y) -
         graphTilt (ε i) (B i y) (V i y) (dB i y) (g i y)) / ε i ^ 2)
      (((ε i ^ 2)⁻¹) • R) (s i) := by
    intro y hy
    change _ = (ε i ^ 2)⁻¹ * ((U i y - V i y) * (U i y)⁻¹ * (V i y)⁻¹)
    unfold graphTilt
    field_simp [(hε i).ne', hUne i y hy, hVne i y hy]
    ring
  rw [iteratedFDerivWithin_congr heq hxs,
    iteratedFDerivWithin_const_smul_apply ((hR x hxs).of_le (by simp)) (hs i) hxs,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (hε i).le _))]
  refine (mul_le_mul_of_nonneg_left (hc i x hx hxs) (inv_nonneg.mpr (pow_nonneg (hε i).le _))).trans_eq ?_
  change (ε i ^ (2 : ℕ))⁻¹ * (C * ε i ^ (q + 2)) = C * ε i ^ q
  rw [← Real.rpow_ofNat, ← Real.rpow_neg (hε i).le, mul_left_comm, ← Real.rpow_add (hε i)]
  congr 2
  ring


/-- The radial cutoff at the physical scale is identically one as a germ
throughout the shrinking slab near one. Comparing two tapered potentials
with the same radial background therefore leaves exactly the mixed jets of
the difference of their corrections. -/
theorem eventually_iteratedFDerivWithin_inwardTaperedGraph_sub_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ (a : ℝ) (Gb : ℝ → ℝ) (G H : ℝ × E → ℝ)
      (n : ℕ) (z : ℝ × E), |z.1 - 1| ≤ ε ^ (1 / 8 : ℝ) →
      let K := ε ^ (-(1 / 32 : ℝ))
      iteratedFDerivWithin ℝ n (fun w ↦ inwardTaperedGraph K Gb G w -
        inwardTaperedGraph K Gb H w) (Ici a ×ˢ univ) z =
        iteratedFDerivWithin ℝ n (fun w ↦ G w - H w) (Ici a ×ˢ univ) z := by
  have hK := (tendsto_atTop.mp
    (tendsto_rpow_neg_nhdsGT_zero (y := -(1 / 32 : ℝ)) (by norm_num))) 12
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hK, hsmall]
    with ε hε hK hε₁
  intro a Gb G H n z hz K
  have hK₀ : 0 < K := (by norm_num : (0 : ℝ) < 12).trans_le hK
  have hz₂ : z.1 ≤ 2 := by
    have h := Real.rpow_le_one (show 0 ≤ ε from (show 0 < ε from hε).le)
      (show ε ≤ 1 from hε₁.le) (by norm_num : 0 ≤ (1 / 8 : ℝ))
    linarith only [(le_abs_self (z.1 - 1)).trans (hz.trans h)]
  have hnear : ∀ᶠ w : ℝ × E in 𝓝 z, w.1 < K / 4 :=
    continuous_fst.continuousAt (Iio_mem_nhds (by linarith only [hz₂, hK] : z.1 < K / 4))
  have heq : (fun w ↦ inwardTaperedGraph K Gb G w - inwardTaperedGraph K Gb H w)
      =ᶠ[𝓝 z] (fun w ↦ G w - H w) := by
    filter_upwards [hnear] with w hw
    have hcut : inwardRadialCutoff (w.1 / K) = 1 :=
      inwardRadialCutoff_eq_one ((div_le_iff₀ hK₀).mpr (by linarith only [hw]))
    simp only [inwardTaperedGraph, hcut, one_mul, add_sub_add_left_eq_sub]
  exact (heq.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq heq.eq_of_nhds n

/-- The exact rounded physical radius absorbs any prescribed fixed inverse
power of epsilon in the round denominator. -/
theorem eventually_inv_round_inward_radius_le_pow_after_loss {ℓ : ℝ}
    (hℓ : 0 < ℓ) (loss q : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      (ε ^ loss)⁻¹ * (1 / (4 * nullSphereRadius (α * (ε ^ 2 * ℓ)) ^ 2)) ≤ ε ^ q := by
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    eventually_inv_four_mul_nullSphereRadius_sq_le_pow hℓ (loss + q)]
    with ε hε hrad
  intro α hα hround
  have hp := pow_pos (show 0 < ε from hε) loss
  refine (mul_le_mul_of_nonneg_left (hrad α hα hround) (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [pow_add, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]


namespace InwardSequenceStage

local notation "baseTime" => (fun e : ℝ ↦ 1 - e ^ (1 / 8 : ℝ))

/-- For the canonical histories at the physical `D` and `D₁` scales, the
patched fast potential is small to every power on the distance-one exterior.
The threshold is common to all finite derivative orders and target powers. -/
theorem History.exists_uniform_sphereCorrection_exterior_jets_of_varying_starts
    {ι : Type*} {ε J D D₁ : ι → ℝ} {aStar d : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    {p : ∀ u k, InitialProfile (baseTime (ε u)) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (baseTime (ε u)) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hc : c 0 = 1)
    (hrec : ∀ (n : ℕ), 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hforcing : ∀ u k, let A := incidentLabels hN hΛ
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (baseTime (ε u)), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (H₀ : ∀ u, InwardSmoothBackground (baseTime (ε u)))
    (hinit : ∀ u (ha : 0 ≤ baseTime (ε u)),
      let a := baseTime (ε u)
      let A := incidentLabels hN hΛ
      let Gb := radialPotentialCoeff a c ℓ
      let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun k ↦ (p u k).firstInwardInput
      let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
      ∃ hR : ∀ k, RapidProfile a univ (R k).representative,
        let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR k))
        S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
          (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hbound : ∀ n j s : ℕ, ∃ B ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
      ∀ i ≤ n, ∀ l ≤ j, ∀ z : profileDomain (baseTime (ε u)),
        profileSlowWeight (tsupport ((P u).envelope k)) 0 s z *
          ((S u r).fast () k m).jetSeminorm i l z ≤ B * D₁ u ^ (8 * m)) :
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (q : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ u, ε u ≤ δ → ∀ r ≤ M, ∀ z ∈ inwardSphereDomain (baseTime (ε u)),
        |z.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) →
        (∀ k : Fin (P u).count, dist z.2.1 (J u • ((P u).centers k : Space)) ≤ 4 * D u →
          1 ≤ infDist (frameProjection ((P u).centers k) z.2.1) (tsupport ((P u).envelope k))) →
        ‖iteratedFDerivWithin ℝ n (fun w ↦
          (S u r).sphereCorrection (P u) (incidentLabels hN hΛ) r (ε u)
              (inwardSphereUnitCoordinates (J u) w) -
            (S u r).sphereSlow (P u) r (ε u) (inwardSphereUnitCoordinates (J u) w))
          (inwardSphereDomain (baseTime (ε u))) z‖ ≤ C * ε u ^ q := by
  have hDge (u : ι) : 1 ≤ D u := by
    rw [hD u, ← Real.rpow_zero (ε u)]
    exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by norm_num)
  obtain ⟨δ, hδ, _, hrapid⟩ := History.exists_uniform_exterior_fast_jets_le_rpow
    hN hΛ (fun u (_ : Unit) ↦ P u) hist hε hε₁ (fun _ ↦ hc) (fun _ ↦ hrec)
    (fun u _ ↦ hforcing u) (fun u _ ↦ hquarter u) (fun u _ ↦ hDge u) (fun u _ ↦ hJ u)
    (fun u _ ↦ H₀ u) (fun u ha ↦ by
      obtain ⟨hR, he⟩ := hinit u ha
      exact ⟨fun _ k ↦ hR k, he⟩)
    (fun u _ ↦ hD₁ u) (fun u _ ↦ by simpa only [neg_div] using hscale u) (fun n j s ↦ by
      obtain ⟨B, hB, hb⟩ := hbound n j s
      exact ⟨B, hB, fun u r hr _ k m hm z _ _ ↦ hb r hr u k m hm n le_rfl j le_rfl z⟩)
  refine ⟨δ, hδ, fun n q ↦ ?_⟩
  let I := {u : ι // ε u ≤ δ}
  let A := incidentLabels hN hΛ
  have hF (u : I) (r : ℕ) (hr : r ≤ M) (k : Fin (P u).count) (j : ℕ) (hj : j ≤ r + 2) :
      RapidProfile (baseTime (ε u)) univ ((S u r).fast () k j).representative := by
    have ha : 0 ≤ baseTime (ε u) :=
      sub_nonneg.mpr (Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num))
    exact (((hist u).bounds r hr).rapid_sphere_fast (P u) (S u r) ha k hj)
  have hfast (n j : ℕ) (q : ℝ) : ∃ C ≥ (0 : ℝ), ∀ (u : I) r, r ≤ M →
      ∀ k m, m ≤ r + 2 → ∀ z : profileDomain (baseTime (ε u)),
        |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) →
        1 ≤ infDist z.val.2 (tsupport ((P u).envelope k)) →
        ((S u r).fast () k m).jetSeminorm n j z ≤ C * ε u ^ q := by
    obtain ⟨C, hC, hb⟩ := hrapid n j 0 0 q
    refine ⟨C, hC, fun u r hr k m _ z ht hz ↦ ?_⟩
    simpa only [profileSlowWeight, pow_zero, mul_one, one_mul] using
      hb u u.property r hr () k m z ht hz
  obtain ⟨C, hC, hb⟩ := exists_norm_sphereCorrection_sub_slow_physical_jets_le_rpow
    (ε := fun u : I ↦ ε u) (fun u : I ↦ P u) A (fun u ↦ S u)
    (fun u ↦ hε u) (fun u ↦ hε₁ u) (fun u ↦ hDge u) hF hfast n q
  exact ⟨C, hC, fun u hu ↦ hb ⟨u, hu⟩⟩

end InwardSequenceStage

end NLW
