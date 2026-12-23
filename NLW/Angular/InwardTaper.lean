module

public import NLW.Angular.InwardHistoryDistance

import NLW.Angular.InwardResidualHeat
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial taper for the inward fast coefficients

The planar taper is one through radius `3D` and zero from radius `4D`.
The error is controlled in the joint slow jets with arbitrary lattice weights.
-/

public section

open Set Filter Metric
open scoped ContDiff Topology

namespace NLW

open SlowProfile

/-- The reference spatial taper at unit scale. -/
@[expose] noncomputable def unitInwardTaper (y : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((16 - (y.1 ^ 2 + y.2 ^ 2)) / 7)

/-- The inward spatial taper, in the planar coordinates of a packet chart. -/
@[expose] noncomputable def inwardSpatialTaper (D : ℝ) (y : ℝ × ℝ) : ℝ :=
  unitInwardTaper (D⁻¹ • y)

private theorem contDiff_unitInwardTaper : ContDiff ℝ ∞ unitInwardTaper :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).div_const 7)

/-- The spatial taper is smooth on the entire chart plane. -/
theorem contDiff_inwardSpatialTaper (D : ℝ) : ContDiff ℝ ∞ (inwardSpatialTaper D) :=
  contDiff_unitInwardTaper.comp (contDiff_id.const_smul D⁻¹)

private theorem inwardSpatialTaper_eq (D : ℝ) (y : ℝ × ℝ) :
    inwardSpatialTaper D y =
      Real.smoothTransition ((16 - (D⁻¹ * frameChartPlanarNorm y) ^ 2) / 7) := by
  unfold inwardSpatialTaper unitInwardTaper
  rw [mul_pow, frameChart_pair_norm_sq]
  congr 2
  change 16 - ((D⁻¹ * y.1) ^ 2 + (D⁻¹ * y.2) ^ 2) = _
  ring

/-- The taper preserves the original coefficient through the closed inner disk. -/
theorem inwardSpatialTaper_eq_one {D : ℝ} (hD : 0 < D) {y : ℝ × ℝ}
    (hy : frameChartPlanarNorm y ≤ 3 * D) : inwardSpatialTaper D y = 1 := by
  rw [inwardSpatialTaper_eq]
  apply Real.smoothTransition.one_of_one_le
  have hb : D⁻¹ * frameChartPlanarNorm y ≤ 3 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hD]
    exact hy
  have hsq := pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hD).le (norm_nonneg _)) hb 2
  linarith

/-- The spatial taper vanishes from the outer radius onward. -/
theorem inwardSpatialTaper_eq_zero {D : ℝ} (hD : 0 < D) {y : ℝ × ℝ}
    (hy : 4 * D ≤ frameChartPlanarNorm y) : inwardSpatialTaper D y = 0 := by
  rw [inwardSpatialTaper_eq]
  apply Real.smoothTransition.zero_of_nonpos
  have hb : 4 ≤ D⁻¹ * frameChartPlanarNorm y := by
    rw [← div_eq_inv_mul, le_div_iff₀ hD]
    exact hy
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hb 2
  linarith

private theorem norm_le_frameChartPlanarNorm (y : ℝ × ℝ) :
    ‖y‖ ≤ frameChartPlanarNorm y := by
  rw [norm_prod_le_iff]
  have hp := frameChart_pair_norm_sq y
  constructor
  · have hs : ‖y.1‖ ^ 2 ≤ frameChartPlanarNorm y ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, hp]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  · have hs : ‖y.2‖ ^ 2 ≤ frameChartPlanarNorm y ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, hp]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

private theorem frameChartPlanarNorm_le_two_mul_norm (y : ℝ × ℝ) :
    frameChartPlanarNorm y ≤ 2 * ‖y‖ := by
  have h := (norm_prod_le_iff.mp (le_refl ‖y‖))
  have h₁ := pow_le_pow_left₀ (norm_nonneg y.1) h.1 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg y.2) h.2 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [frameChart_pair_norm_sq]
  nlinarith only [h₁, h₂, sq_nonneg ‖y‖]

private theorem frameChartPlanarNorm_sub_le (y w : ℝ × ℝ) :
    frameChartPlanarNorm y ≤ frameChartPlanarNorm (y - w) + frameChartPlanarNorm w := by
  change ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ _
  rw [show (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)) =
    (!₂[(y - w).1, (y - w).2] : EuclideanSpace ℝ (Fin 2)) + !₂[w.1, w.2] by
      ext i
      fin_cases i
      · change y.1 = y.1 - w.1 + w.1
        exact (sub_add_cancel _ _).symm
      · change y.2 = y.2 - w.2 + w.2
        exact (sub_add_cancel _ _).symm]
  exact norm_add_le _ _

private theorem continuous_inward_planar_norm : Continuous frameChartPlanarNorm := by
  have he (y : ℝ × ℝ) : frameChartPlanarNorm y = Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by
    rw [← frameChart_pair_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hc : Continuous (fun y : ℝ × ℝ ↦ Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) :=
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt
  rw [show frameChartPlanarNorm = _ from funext he]
  exact hc

/-- At and beyond the inner taper radius, a reference support in the disk of
radius `2D` is at distance at least `D / 2` in the product norm. -/
theorem inward_taper_le_infDist {D : ℝ} {K : Set (ℝ × ℝ)} {y : ℝ × ℝ}
    (hK : K.Nonempty) (hcore : K ⊆ frameChartDisk (2 * D))
    (hy : 3 * D ≤ frameChartPlanarNorm y) : D / 2 ≤ infDist y K := by
  apply (le_infDist hK).2
  intro w hw
  have hw' : frameChartPlanarNorm w < 2 * D := hcore hw
  rw [dist_eq_norm]
  linarith only [hy, hw', frameChartPlanarNorm_sub_le y w,
    frameChartPlanarNorm_le_two_mul_norm (y - w)]

private theorem hasCompactSupport_unitInwardTaper : HasCompactSupport unitInwardTaper := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) 4)
  intro y hy
  rw [mem_closedBall, dist_zero_right]
  by_contra! hn
  have he := inwardSpatialTaper_eq_zero (D := 1) (by norm_num)
    (show 4 * 1 ≤ frameChartPlanarNorm y by
      rw [mul_one]
      exact hn.le.trans (norm_le_frameChartPlanarNorm y))
  exact hy (by simpa [inwardSpatialTaper] using he)

private theorem exists_bound_inward_taper_error_scalar (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ D ≥ 1, ∀ i ≤ n, ∀ z : ProfilePoint,
      ‖iteratedFDeriv ℝ i (fun w : ProfilePoint ↦ inwardSpatialTaper D w.2 - 1) z‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ :=
    hasCompactSupport_unitInwardTaper.exists_bound_iteratedFDeriv contDiff_unitInwardTaper n
  refine ⟨B + 1, by positivity, fun D hD i hi z ↦ ?_⟩
  let L := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let f := inwardSpatialTaper D ∘ L
  have hf : ContDiff ℝ ∞ f := (contDiff_inwardSpatialTaper D).comp L.contDiff
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hfjet : ‖iteratedFDeriv ℝ i f z‖ ≤ B := by
    rw [L.iteratedFDeriv_comp_right (contDiff_inwardSpatialTaper D) z (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ (ℝ × ℝ)))).trans
    change ‖iteratedFDeriv ℝ i (fun y ↦ unitInwardTaper (D⁻¹ • y)) (L z)‖ ≤ B
    rw [iteratedFDeriv_comp_const_smul D⁻¹
      (contDiff_unitInwardTaper.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (pow_nonneg (inv_pos.mpr hD₀).le i)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (inv_pos.mpr hD₀).le ((inv_le_one₀ hD₀).2 hD))).trans (hb i hi _)
  change ‖iteratedFDeriv ℝ i (f - fun _ ↦ (1 : ℝ)) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by simp)) contDiffAt_const]
  refine (norm_sub_le _ _).trans (add_le_add hfjet ?_)
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero, norm_one]
  | succ i => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact zero_le_one

private noncomputable def inwardTaperErrorScalar (D : ℝ) (z : ProfilePoint) : ℂ :=
  Complex.ofRealCLM (inwardSpatialTaper D z.2 - 1)

private theorem contDiff_inwardTaperErrorScalar (D : ℝ) :
    ContDiff ℝ ∞ (inwardTaperErrorScalar D) :=
  Complex.ofRealCLM.contDiff.comp
    (((contDiff_inwardSpatialTaper D).comp contDiff_snd).sub contDiff_const)

/-- The tapered fast profile. Only a scalar spatial multiplier is applied to
each of its lattice coefficients. -/
noncomputable def inwardTaperFast {a : ℝ} (D : ℝ) (F : SlowProfile a) : SlowProfile a :=
  F + zeroMode (inwardTaperErrorScalar D) (contDiff_inwardTaperErrorScalar D).contDiffOn * F

/-- The tapered profile has the original coefficients multiplied by the same
spatial cutoff at every lattice index. -/
theorem inwardTaperFast_apply {a : ℝ} (D : ℝ) (F : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    inwardTaperFast D F z q = (inwardSpatialTaper D z.val.2 : ℂ) * F z q := by
  rw [inwardTaperFast, SlowProfile.add_apply, zeroMode_mul_apply]
  simp only [inwardTaperErrorScalar, Complex.ofRealCLM_apply, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- The taper error and all its joint slow jets vanish on the open core disk. -/
theorem jetSeminorm_inwardTaperFast_sub_eq_zero {a D : ℝ} (hD : 0 < D)
    (F : SlowProfile a) (n j : ℕ) (z : profileDomain a)
    (hz : frameChartPlanarNorm z.val.2 < 3 * D) :
    (inwardTaperFast D F - F).jetSeminorm n j z = 0 := by
  let G := inwardTaperFast D F - F
  have he : G.representative =ᶠ[𝓝[profileDomain a] z.val] 0 := by
    have hopen : IsOpen {w : ProfilePoint | frameChartPlanarNorm w.2 < 3 * D} :=
      isOpen_lt (continuous_inward_planar_norm.comp continuous_snd) continuous_const
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hz), self_mem_nhdsWithin]
      with w hw hwa
    funext q
    rw [G.representative_apply ⟨w, hwa⟩ q]
    change eval ⟨w, hwa⟩ (inwardTaperFast D F - F) q = 0
    rw [map_sub, RapidSeries.sub_apply, eval_apply, eval_apply, inwardTaperFast_apply,
      inwardSpatialTaper_eq_one hD (le_of_lt hw), Complex.ofReal_one, one_mul, sub_self]
  change G.jetSeminorm n j z = 0
  unfold jetSeminorm profileJetSeminorm
  rw [← tsum_zero]
  apply tsum_congr
  intro q
  rw [profile_jet_eq_of_eventuallyEq z.property he, show
    (fun y : ProfilePoint ↦ (0 : ProfilePoint → WaveLattice → ℂ) y q) = 0 from rfl,
    iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]

/-- A single fixed constant controls the spatial taper error by all lower slow
jets at the same lattice weight, with no loss as the radius increases. -/
theorem exists_jetSeminorm_inwardTaperFast_sub_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a D H : ℝ}, 1 ≤ D → (F : SlowProfile a) →
      ∀ (j : ℕ) (z : profileDomain a), (∀ i ≤ n, F.jetSeminorm i j z ≤ H) →
      (inwardTaperFast D F - F).jetSeminorm n j z ≤ C * H := by
  obtain ⟨B, hB, hb⟩ := exists_bound_inward_taper_error_scalar n
  refine ⟨(2 : ℝ) ^ n * B, by positivity, ?_⟩
  intro a D H hD F j z hF
  let R := zeroMode (a := a) (inwardTaperErrorScalar D) (contDiff_inwardTaperErrorScalar D).contDiffOn
  have he : inwardTaperFast D F - F = R * F := by
    unfold inwardTaperFast
    rw [add_comm, add_sub_cancel_right]
  rw [he, mul_assoc]
  apply jetSeminorm_mul_le_of_le R F n j z _ hF
  intro i hi
  rw [jetSeminorm_zeroMode_eq_norm_iteratedFDerivWithin]
  let g := fun w : ProfilePoint ↦ inwardSpatialTaper D w.2 - 1
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_inwardSpatialTaper D).comp contDiff_snd).sub contDiff_const
  change ‖iteratedFDerivWithin ℝ i (Complex.ofRealLI ∘ g) (profileDomain a) z.val‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left hg.contDiffAt.contDiffWithinAt
    (uniqueDiffOn_profile_domain a) z.property (by simp),
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
      (hg.contDiffAt.of_le (by simp)) z.property]
  exact hb D hD i hi z

private theorem inward_taper_scale_le {ε A loss : ℝ} {m s : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hs : A + loss + (m : ℝ) / 16 ≤ (s : ℝ) / 256) :
    ε ^ (-loss) * ((ε ^ (-(1 / 128 : ℝ))) ^ (8 * m) /
        (ε ^ (-(1 / 256 : ℝ)) / 2) ^ s) ≤ (2 : ℝ) ^ s * ε ^ A := by
  have hpow : (ε ^ (-(1 / 128 : ℝ))) ^ (8 * m) = ε ^ (-(m : ℝ) / 16) := by
    rw [← Real.rpow_mul_natCast hε.le]
    congr 1
    push_cast
    ring
  have hpow' : (ε ^ (-(1 / 256 : ℝ))) ^ s = ε ^ (-(s : ℝ) / 256) := by
    rw [← Real.rpow_mul_natCast hε.le]
    congr 1
    ring
  rw [div_pow, hpow, hpow', div_div_eq_mul_div]
  calc
    _ = (2 : ℝ) ^ s * ((ε ^ (-loss) * ε ^ (-(m : ℝ) / 16)) /
        ε ^ (-(s : ℝ) / 256)) := by ring
    _ = (2 : ℝ) ^ s * ε ^ (-loss + (-(m : ℝ) / 16) - (-(s : ℝ) / 256)) := by
      rw [← Real.rpow_add hε, ← Real.rpow_sub hε]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith only [hs])) (by positivity)

/-- Spatial decay of a finite collection of fast coefficients gives arbitrary
powers of the small parameter for the taper error. This holds after any fixed
power loss in the small parameter, with arbitrary time and lattice weights.
The constant is uniform throughout the parameter and chart families. -/
theorem exists_rapid_inwardTaperFast_sub_of_weighted_jets
    {ι : Type*} {κ : ι → Type*} {a : ℝ} {M : ℕ}
    {ε D D₁ : ι → ℝ} {K : ∀ u, κ u → Set (ℝ × ℝ)}
    (F : ∀ u, κ u → ℕ → SlowProfile a)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
    (hK : ∀ u k, (K u k).Nonempty) (hcore : ∀ u k, K u k ⊆ frameChartDisk (2 * D u))
    (hjets : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ M →
      ∀ i ≤ n, ∀ z : profileDomain a,
        profileSlowWeight (K u k) b s z * (F u k m).jetSeminorm i j z ≤
          C * D₁ u ^ (8 * m))
    (n j b : ℕ) (A loss : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ M → ∀ z : profileDomain a,
      ε u ^ (-loss) * (profileSlowWeight (K u k) b 0 z *
        (inwardTaperFast (D u) (F u k m) - F u k m).jetSeminorm n j z) ≤ C * ε u ^ A := by
  obtain ⟨s, hs⟩ := exists_nat_ge (256 * (A + loss + (M : ℝ) / 16))
  obtain ⟨B, hB, hb⟩ := hjets n j b s
  obtain ⟨L, hL, hLbound⟩ := exists_jetSeminorm_inwardTaperFast_sub_le n
  refine ⟨L * B * (2 : ℝ) ^ s, by positivity, ?_⟩
  intro u k m hm z
  have hDge : 1 ≤ D u := by
    rw [hD u, ← Real.rpow_zero (ε u)]
    exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by norm_num)
  have hDpos := zero_lt_one.trans_le hDge
  let d := (D u / 2) ^ s
  let w := profileSlowWeight (K u k) b 0 z
  have hd : 0 < d := pow_pos (div_pos hDpos (by norm_num)) _
  have hw : 0 < w := zero_lt_one.trans_le (one_le_profile_slow_weight _ _ _ _)
  by_cases hz : frameChartPlanarNorm z.val.2 < 3 * D u
  · rw [jetSeminorm_inwardTaperFast_sub_eq_zero hDpos _ _ _ _ hz, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hL hB) (by positivity))
      (Real.rpow_nonneg (hε u).le _)
  · have hdist := inward_taper_le_infDist (hK u k) (hcore u k) (le_of_not_gt hz)
    have hweight : w * d ≤ profileSlowWeight (K u k) b s z := by
      have hp : d ≤ (1 + infDist z.val.2 (K u k)) ^ s :=
        pow_le_pow_left₀ (by positivity) (hdist.trans (le_add_of_nonneg_left zero_le_one)) s
      simpa only [w, profileSlowWeight, pow_zero, mul_one] using
        mul_le_mul_of_nonneg_left hp (pow_nonneg (by positivity : 0 ≤ 1 + |z.val.1|) b)
    have hlocal (i : ℕ) (hi : i ≤ n) :
        (F u k m).jetSeminorm i j z ≤ (B * D₁ u ^ (8 * m)) / (w * d) := by
      apply (le_div_iff₀ (mul_pos hw hd)).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hweight
        ((F u k m).jetSeminorm_nonneg i j z)).trans (hb u k m hm i hi z)
    have hsm : A + loss + (m : ℝ) / 16 ≤ (s : ℝ) / 256 := by
      have hm' : (m : ℝ) ≤ M := by exact_mod_cast hm
      linarith only [hs, hm']
    have hscale : ε u ^ (-loss) * (D₁ u ^ (8 * m) / d) ≤ (2 : ℝ) ^ s * ε u ^ A := by
      dsimp only [d]
      rw [hD u, hD₁ u]
      exact inward_taper_scale_le (hε u) (hε₁ u) hsm
    change ε u ^ (-loss) * (w *
      (inwardTaperFast (D u) (F u k m) - F u k m).jetSeminorm n j z) ≤ _
    calc
      _ ≤ ε u ^ (-loss) * (w * (L * (B * D₁ u ^ (8 * m) / (w * d)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hLbound hDge (F u k m) j z hlocal) hw.le)
          (Real.rpow_nonneg (hε u).le _)
      _ = (L * B) * (ε u ^ (-loss) * (D₁ u ^ (8 * m) / d)) := by
        field_simp [hw.ne', hd.ne']
      _ ≤ (L * B) * ((2 : ℝ) ^ s * ε u ^ A) :=
        mul_le_mul_of_nonneg_left hscale (mul_nonneg hL hB)
      _ = _ := by ring

namespace InwardSequenceStage

/-- All available fast coefficients of an actual inward history have rapid
spatial taper error. The hypotheses on the seed are the polynomial distance
estimates used by the history propagation theorem. -/
theorem History.exists_rapid_inwardTaperFast_sub_of_seed
    {ι : Type*} {a aStar : ℝ} {J D d D₁ ε : ι → ℝ} {N Λ : ℕ}
    {hN₀ : 0 < N} {hΛ : 4 ≤ Λ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
    {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hJ : ∀ u, 12 * D u ≤ J u)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (K : ∀ u, Fin (P u).count → Set (ℝ × ℝ))
    (hK : ∀ u k, (K u k).Nonempty) (hcore : ∀ u k, K u k ⊆ frameChartDisk (2 * D u))
    (hseed : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ i ≤ n, ∀ w ≤ j, ∀ z : profileDomain a, profileSlowWeight (K u k) b s z *
        ((S 0).fast u k m).jetSeminorm i w z ≤ C * D₁ u ^ (8 * m))
    (r : ℕ) (hr : r ≤ M) (n j b : ℕ) (A loss : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ r + 2 → ∀ z : profileDomain a,
      ε u ^ (-loss) * (profileSlowWeight (K u k) b 0 z *
        (inwardTaperFast (D u) ((S r).fast u k m) - (S r).fast u k m).jetSeminorm n j z) ≤
        C * ε u ^ A := by
  have hDge (u : ι) : 1 ≤ D u := by
    rw [hD u, ← Real.rpow_zero (ε u)]
    exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by norm_num)
  have hD₁ge (u : ι) : 1 ≤ D₁ u := by
    rw [hD₁ u, ← Real.rpow_zero (ε u)]
    exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by norm_num)
  have hweighted := History.exists_weighted_fast_jets_of_seed P K hist ha hDge hJ hD₁ge B hB hseed r hr
  apply exists_rapid_inwardTaperFast_sub_of_weighted_jets
    (S r).fast hε hε₁ hD hD₁ hK hcore _ n j b A loss
  intro l w t s
  obtain ⟨C, hC, hb⟩ := hweighted l w t s
  exact ⟨C, hC, fun u k m hm i hi z ↦ hb u k m hm i hi w le_rfl z⟩

end InwardSequenceStage

end NLW
