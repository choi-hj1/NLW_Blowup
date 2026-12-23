module

public import NLW.Angular.ChartEnvelope
public import NLW.Angular.PacketCount
public import NLW.Acoustic.NullCoordinates

import NLW.Angular.RoundDefect
import NLW.Angular.TraceErrors
import NLW.Radial.ScaleLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Balanced inward cutoffs in the projected charts -/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology

namespace NLW

/-- The open packet cores are contained in their cell and occupy a fixed
fraction of its spherical mass. The cell itself has positive mass. -/
theorem AngularPacketGeometry.core_mass_bounds {D r : ℝ} {n : ℕ}
    {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry D r p S) (hr : 0 < r) (hrD : r ≤ D)
    (hD : 20 * D ≤ 2) (i : Fin n) :
    let K := ⋃ q ∈ S i, ball q (r / 20)
    K ⊆ angularCell p i ∧
      D ^ 2 / 1600 ≤ sphereProb.real K ∧
      sphereProb.real (angularCell p i) ≤ 100 * D ^ 2 := by
  intro K
  have hD₀ := hr.trans_le hrD
  have hD₁ : D ≤ 1 := by linarith only [hD]
  have hsub : K ⊆ angularCell p i := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    exact hgeom.packet_subset_cell i q hq
      (ball_subset_ball (by linarith only [hr]) hxq)
  have hdisj : (S i : Set UnitSphere).PairwiseDisjoint (fun q => ball q (r / 20)) := by
    intro q hq w hw hqw
    apply ball_disjoint_ball
    have hsep := hgeom.inner_separated i hq hw hqw
    linarith only [hsep, hr]
  have hcore₂ : r / 20 ≤ 2 := by linarith only [hrD, hD₁]
  have hmass : sphereProb.real K = ((S i).card : ℝ) * ((r / 20) ^ 2 / 4) := by
    dsimp only [K]
    rw [measureReal_biUnion_finset (μ := sphereProb) hdisj (fun _ _ => measurableSet_ball)]
    simp only [sphereProb_real_ball_eq_sq_div_four _ (by positivity : 0 ≤ r / 20)
      hcore₂, Finset.sum_const, nsmul_eq_mul]
  refine ⟨hsub, ?_, ?_⟩
  · rw [hmass]
    have hlower := (hgeom.inner_card_bounds hr hrD hD₁ i).1
    calc
      D ^ 2 / 1600 = (D / r) ^ 2 * ((r / 20) ^ 2 / 4) := by
        field_simp [hr.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlower (by positivity)
  · calc
      _ ≤ sphereProb.real (ball (p i) (20 * D)) :=
        measureReal_mono (hgeom.cell_subset_ball i) (measure_ne_top sphereProb _)
      _ = _ := by
        rw [sphereProb_real_ball_eq_sq_div_four _ (by positivity) hD]
        ring

private theorem hasCompactSupport_of_tsupport_subset_frameChartDisk
    {f : ℝ × ℝ → ℝ} {R : ℝ} (hf : tsupport f ⊆ frameChartDisk R) :
    HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R)
  intro y hy
  have hR : frameChartPlanarNorm y < R := hf (subset_tsupport f hy)
  have hsq := frameChart_pair_norm_sq y
  change frameChartPlanarNorm y ^ 2 = y.1 ^ 2 + y.2 ^ 2 at hsq
  have h₁ : |y.1| ≤ frameChartPlanarNorm y := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at hlt
    nlinarith only [hlt, hsq, sq_nonneg y.2]
  have h₂ : |y.2| ≤ frameChartPlanarNorm y := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at hlt
    nlinarith only [hlt, hsq, sq_nonneg y.1]
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact ⟨h₁.trans hR.le, h₂.trans hR.le⟩

/-- At every admissible physical scale there is a finite nonempty family of
smooth compact planar envelopes, together with the balanced mean correction
at unit-sphere scale. On the exact packet cores the planar envelope is one.
The chordal taper radii 3D/J and 4D/J and the projected slow cutoffs 5D and 6D
satisfy the margin and separation needed for the inward coefficient recursion. -/
theorem exists_inward_envelopes :
    ∃ (a : ℝ) (B C : ℕ → ℝ), 0 < a ∧ a ≤ 1 ∧
      (∀ m, 0 ≤ B m ∧ 0 ≤ C m) ∧
      ∀ {N : ℕ} {Λ J D d : ℝ}, 1 ≤ N → 4 ≤ Λ → 1 ≤ d → d ≤ D → 120 * D ≤ J →
        let scale := Λ ^ 2 * (N : ℝ)
        let Astar := a / scale
        let ℓ := (a / 16) / scale
        let r := 3 * D / J
        let R := 4 * D / J
        0 < ℓ ∧ 2 * ℓ < Astar ∧ 1 ≤ J ∧
          0 < r ∧ r < R ∧ 0 < 5 * D ∧ 5 * D < 6 * D ∧ 6 * D < J ∧ J * r < 5 * D ∧
        ∃ n : ℕ, 0 < n ∧
          ∃ (p : Fin n → UnitSphere) (S : Fin n → Finset UnitSphere)
            (lam : Fin n → ℝ × ℝ → ℝ) (F : Space → ℝ),
            AngularPacketGeometry (D / J) (d / J) p S ∧
            Pairwise (fun i j => r + R ≤ dist (p i) (p j)) ∧
            (∀ i, ContDiff ℝ ∞ (lam i) ∧ HasCompactSupport (lam i) ∧
              tsupport (lam i) ⊆ frameChartDisk (2 * D) ∧
              (∀ y, lam i y ∈ Icc 0 1) ∧
              ∀ y ∈ tsupport (lam i), dist (frameChart (p i) J y) (J • (p i : Space)) < 3 * D) ∧
            Pairwise (fun i j => Disjoint (frameChartSupport (p i) J (4 * D))
              (frameChartSupport (p j) J (4 * D))) ∧
            ContDiff ℝ ∞ F ∧
            (∀ i, (∫ y : UnitSphere in angularCell p i, F (y : Space) ∂sphereProb) = 0) ∧
            (∀ i, (D / d) ^ 2 ≤ ((S i).card : ℝ) ∧ ((S i).card : ℝ) ≤ 9 * (D / d) ^ 2) ∧
            (∀ i,
              let K := ⋃ q ∈ S i, ball q ((d / J) / 20)
              K ⊆ angularCell p i ∧
                (D / J) ^ 2 / 1600 ≤ sphereProb.real K ∧
                sphereProb.real (angularCell p i) ≤ 100 * (D / J) ^ 2) ∧
            (∀ i q, q ∈ S i → ∀ y : UnitSphere, dist y q ≤ (d / J) / 20 →
              dist y (p i) < r ∧ lam i (frameProjection (p i) (J • (y : Space))) = 1) ∧
            (∀ i q, q ∈ S i → ∀ y : UnitSphere, dist y q ≤ (d / 10 + 1) / J →
              frameChartPlanarNorm (frameProjection (p i) (J • (y : Space))) < 3 * D ∧
              frameChart (p i) J (frameProjection (p i) (J • (y : Space))) = J • (y : Space) ∧
              ∀ j, i ≠ j → ∀ z ∈ frameChartSupport (p j) J (4 * D),
                11 * D < dist (J • (y : Space)) (z : Space)) ∧
            (∀ y : UnitSphere, (∀ i q, q ∈ S i → (d / J) / 10 ≤ dist y q) →
              F (y : Space) = -2 * Astar ∧
              ∀ i, dist y (p i) ≤ r → lam i (frameProjection (p i) (J • (y : Space))) = 0) ∧
            (∀ i (y : UnitSphere), dist y (p i) ≤ r →
              2 * ℓ + angularEnvelopeFunctional N Λ
                (lam i (frameProjection (p i) (J • (y : Space)))) +
                F (y : Space) / 2 ≤ -(3 * a / 4) / scale) ∧
            (∀ i m y, ‖iteratedFDeriv ℝ m (lam i) y‖ ≤ C m * (d⁻¹) ^ m) ∧
            (∀ m x, ‖iteratedFDeriv ℝ m (fun y => scale * F y) x‖ ≤ B m * ((d / J)⁻¹) ^ m) := by
  obtain ⟨a, B, ha, ha₁, hB, henvelope⟩ := exists_angular_envelope
  obtain ⟨C, hC, hjet⟩ := exists_frameChartEnvelope_jet_bounds B hB
  refine ⟨a, B, C, ha, ha₁, fun m => ⟨hB m, hC m⟩, ?_⟩
  intro N Λ J D d hN hΛ hd hdD hDJ scale Astar ℓ r R
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have hD := hd₀.trans_le hdD
  have hJ₀ : 0 < J := by linarith only [hD, hDJ]
  have hJ : 1 ≤ J := by linarith only [hd, hdD, hD, hDJ]
  have hdr := div_pos hd₀ hJ₀
  have hdrD := div_le_div_of_nonneg_right hdD hJ₀.le
  have hcap : 20 * (D / J) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hJ₀]
    linarith only [hDJ, hD]
  have hdiv : (D / J) / (d / J) = D / d := by
    field_simp [hJ₀.ne', hd₀.ne']
  have hrscale : J * r = 3 * D := by
    dsimp only [r]
    rw [mul_div_cancel₀ _ hJ₀.ne']
  obtain ⟨hℓ, hℓA, n, hn, p, S, hgeom, L, F, hL, hF, hIcc, hfar, hcore,
    hbalance, hsign, hderiv⟩ := henvelope hN hΛ hdr hdrD
  let LJ := physicalPacketProfile J L
  let lam := fun i => frameChartEnvelope (p i) J D LJ
  have hLJ : ContDiff ℝ ∞ LJ := contDiff_physicalPacketProfile J hL
  have hLJfar (x : Space)
      (hx : ∀ i q, q ∈ S i → d / 10 ≤ dist x (J • (q : Space))) : LJ x = 0 := by
    apply (hfar (J⁻¹ • x) ?_).1
    intro i q hq
    rw [dist_inv_smul_unit_center hJ₀, show d / J / 10 = (d / 10) / J by ring]
    exact div_le_div_of_nonneg_right (hx i q hq) hJ₀.le
  have hamb (m : ℕ) (x : Space) : ‖iteratedFDeriv ℝ m LJ x‖ ≤ B m * (d⁻¹) ^ m := by
    simpa only [mul_div_cancel₀ _ hJ₀.ne'] using
      norm_iteratedFDeriv_physicalPacketProfile_le hJ₀ hL m (fun y => (hderiv m y).1) x
  have hproject (i : Fin n) (y : UnitSphere) (hy : dist y (p i) ≤ r) :
      lam i (frameProjection (p i) (J • (y : Space))) = L (y : Space) := by
    let x := sphereDilation hJ₀ y
    have hnear : dist x (sphereDilation hJ₀ (p i)) ≤ 3 * D := by
      rw [dist_sphereDilation, ← hrscale]
      exact mul_le_mul_of_nonneg_left hy hJ₀.le
    have hhem := mem_frameChartHemisphere_of_dist_lt hJ₀ (p i) x
      (hnear.trans_lt (by linarith only [hD, hDJ]))
    have hback := frameChart_frameProjection hhem
    have hnorm := frameChart_planarNorm_le_chord (p i) J (frameProjection (p i) x)
    rw [hback, ← dist_eq_norm] at hnorm
    change frameChartPlanarNorm (frameProjection (p i) x) ≤
      dist x (sphereDilation hJ₀ (p i)) at hnorm
    change frameChartEnvelope (p i) J D LJ (frameProjection (p i) x) = _
    by_cases hlt : frameChartPlanarNorm (frameProjection (p i) x) < 3 * D
    · rw [frameChartEnvelope_of_lt hlt, hback]
      exact physicalPacketProfile_sphereDilation hJ₀ L y
    · rw [frameChartEnvelope_eq_zero_of_cutoff_le (le_of_not_gt hlt)]
      symm
      apply (hfar (y : Space) ?_).1
      intro j q hq
      by_contra! hqclose
      have hqx : dist x (sphereDilation hJ₀ q) ≤ d / 10 := by
        rw [dist_sphereDilation]
        apply (mul_le_mul_of_nonneg_left hqclose.le hJ₀.le).trans
        rw [← mul_div_assoc, mul_div_cancel₀ _ hJ₀.ne']
      have hpack := mem_ball.mp (hgeom.closedBall_envelope_subset hJ₀ hdD hq
        (mem_closedBall.mpr hqx))
      have hji : i = j := by
        by_contra hij
        have hsep := hgeom.physical_outer_separated hJ₀ hij
        have htri := dist_triangle (sphereDilation hJ₀ (p i)) x (sphereDilation hJ₀ (p j))
        rw [dist_comm (sphereDilation hJ₀ (p i)) x] at htri
        linarith only [hsep, htri, hnear, hpack, hD]
      subst j
      exact hlt (hnorm.trans_lt (hpack.trans (by linarith only [hD])))
  refine ⟨hℓ, hℓA, hJ, div_pos (by positivity) hJ₀,
    div_lt_div_of_pos_right (by linarith only [hD]) hJ₀,
    by positivity, by linarith only [hD], by linarith only [hD, hDJ],
    hrscale.trans_lt (by linarith only [hD]), n, hn, p, S, lam, F, hgeom, ?_, ?_,
    hgeom.pairwise_disjoint_frameChartSupport hJ₀ hD (by linarith only [hD, hDJ]),
    hF, hbalance, ?_, hgeom.core_mass_bounds hdr hdrD hcap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    refine le_trans ?_ (hgeom.outer_separated hij)
    change 3 * D / J + 4 * D / J ≤ 20 * (D / J)
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hD]) hJ₀.le
  · intro i
    have hs := hgeom.tsupport_frameChartEnvelope_subset (i := i) hD hdD hDJ hLJfar
    refine ⟨hgeom.contDiff_frameChartEnvelope hD hdD hDJ hLJ hLJfar,
      hasCompactSupport_of_tsupport_subset_frameChartDisk hs, hs,
      frameChartEnvelope_mem_Icc (p i) J D (fun x => hIcc (J⁻¹ • x)), ?_⟩
    intro y hy
    have hyD : frameChartPlanarNorm y < 2 * D := hs hy
    have hbound : frameChartPlanarNorm y ≤ J :=
      hyD.le.trans (show 2 * D ≤ J by linarith only [hD, hDJ])
    have hsq := norm_frameChart_sub_center_sq_le (p i) hbound
    rw [dist_eq_norm]
    by_contra! h
    have hlower := pow_le_pow_left₀ (show 0 ≤ 3 * D by positivity) h 2
    have hupper := pow_le_pow_left₀ (norm_nonneg _) hyD.le 2
    nlinarith only [hlower, hsq, hupper, sq_pos_of_pos hD]
  · intro i
    have hD₁ : D / J ≤ 1 := by linarith only [hcap]
    simpa only [hdiv] using hgeom.inner_card_bounds hdr hdrD hD₁ i
  · intro i q hq y hy
    have hqnear := mem_ball.mp (hgeom.inner_subset i hq)
    have hyr : dist y (p i) < r := by
      change dist y (p i) < 3 * D / J
      have hr' : d / J / 20 ≤ D / J / 20 :=
        div_le_div_of_nonneg_right hdrD (by norm_num)
      rw [mul_div_assoc]
      linarith only [dist_triangle y q (p i), hy, hqnear, hr', div_pos hD hJ₀]
    exact ⟨hyr, (hproject i y hyr.le).trans (hcore i q hq y hy)⟩
  · intro i q hq y hy
    have hx : sphereDilation hJ₀ y ∈ ball (sphereDilation hJ₀ q) (2 * D) := by
      rw [mem_ball, dist_sphereDilation, mul_comm J, ← lt_div_iff₀ hJ₀]
      exact hy.trans_lt (div_lt_div_of_pos_right (by linarith only [hd, hdD]) hJ₀)
    have h := hgeom.frameChart_packet_neighborhood hJ₀ hD
      (by linarith only [hD, hDJ]) hq hx
    exact ⟨h.2.1, h.2.2.1, fun j hij z hz => h.2.2.2 hij z hz⟩
  · intro y hy
    obtain ⟨hzero, hval⟩ := hfar y hy
    exact ⟨hval, fun i hi => (hproject i y hi).trans hzero⟩
  · intro i y hy
    rw [hproject i y hy]
    exact hsign y
  · exact hjet hd₀ hdD hDJ hgeom hLJ hLJfar hamb
  · exact fun m x => (hderiv m x).2

/-- For each fixed packet spacing and positive radial scale constant, the
rounded reference radius eventually dominates the long heat scale. The short
chart scale fits the packet spacing and is smaller than the heat scale by
the required factor of 120. -/
theorem eventually_inward_envelope_scales {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 1 ≤ d) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      let D := ε ^ (-1 / 256 : ℝ)
      let D₁ := ε ^ (-1 / 128 : ℝ)
      0 < ε ∧ ε ≤ 1 ∧ 1 ≤ d ∧ d ≤ D ∧ 1 ≤ D₁ ∧ 120 * D ≤ D₁ ∧
        ∀ α : ℝ, 0 < α → |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
          D₁ ≤ nullSphereRadius (α * (ε ^ 2 * ℓ)) := by
  have hDtop := tendsto_rpow_neg_nhdsGT_zero (y := -1 / 256) (by norm_num)
  have hdD := (tendsto_atTop.mp hDtop) (max d 120)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < min (1 / 2) (1 / (2 * ℓ)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by norm_num) (by positivity)))
  filter_upwards [hpos, hsmall, hdD, eventually_rounded_radial_scale_le_pow hℓ 1,
    eventually_inv_four_mul_nullSphereRadius_sq_le_pow hℓ 4] with ε hε hεsmall hD hround₁ hround₄
  let D := ε ^ (-1 / 256 : ℝ)
  let D₁ := ε ^ (-1 / 128 : ℝ)
  change max d 120 ≤ D at hD
  have hεhalf : ε ≤ 1 / 2 := hεsmall.le.trans (min_le_left _ _)
  have hε₁ : ε ≤ 1 := hεhalf.trans (by norm_num)
  have hDD₁ : D ≤ D₁ := (trace_scales_bounds hε hε₁).2.1
  have hD₁eq : D₁ = D ^ 2 := by
    change ε ^ (-1 / 128 : ℝ) = (ε ^ (-1 / 256 : ℝ)) ^ (2 : ℕ)
    rw [← Real.rpow_two, ← Real.rpow_mul hε.le]
    norm_num
  have hD₀ : 0 < D := Real.rpow_pos_of_pos hε _
  change 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ d ∧ d ≤ D ∧ 1 ≤ D₁ ∧ 120 * D ≤ D₁ ∧ _
  refine ⟨hε, hε₁, hd, (le_max_left _ _).trans hD,
    (hd.trans ((le_max_left _ _).trans hD)).trans hDD₁, ?_, ?_⟩
  · rw [hD₁eq, pow_two]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hD) hD₀.le
  · intro α hα hround
    let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
    have hαε : α ≤ ε := by simpa only [pow_one] using hround₁ α hα hround
    have hεℓ : ε * (2 * ℓ) ≤ 1 :=
      (le_div_iff₀ (show 0 < 2 * ℓ by positivity)).mp (hεsmall.le.trans (min_le_right _ _))
    have hL : ε ^ 2 * ℓ ≤ 1 / 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hεℓ hε.le, hε₁]
    have hαL : α * (ε ^ 2 * ℓ) ≤ 1 / 2 :=
      (mul_le_of_le_one_left (by positivity) (hαε.trans hε₁)).trans hL
    have hJ : 0 < J := by
      change 0 < nullSphereRadius (α * (ε ^ 2 * ℓ))
      rw [nullSphereRadius]
      exact div_pos (by linarith only [hαL]) (by positivity)
    have hInv : 1 / (4 * J ^ 2) ≤ ε ^ 4 := hround₄ α hα hround
    have hprod := (div_le_iff₀ (show 0 < 4 * J ^ 2 by positivity)).mp hInv
    have hεsq : 4 * ε ^ 2 ≤ 1 := by
      nlinarith only [pow_le_pow_left₀ hε.le hεhalf 2]
    have hsq : 1 ≤ (J * ε) ^ 2 := calc
      1 ≤ ε ^ 4 * (4 * J ^ 2) := hprod
      _ = (4 * ε ^ 2) * (J * ε) ^ 2 := by ring
      _ ≤ (J * ε) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hεsq
    have hJe : 1 ≤ J * ε := by
      by_contra! h
      have hlt : (J * ε) ^ 2 < (1 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ h (mul_nonneg hJ.le hε.le) (by decide)
      rw [one_pow] at hlt
      exact hlt.not_ge hsq
    have hD₁inv : D₁ ≤ ε⁻¹ := by
      change ε ^ (-1 / 128 : ℝ) ≤ ε⁻¹
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
    have hInvJ : ε⁻¹ ≤ J := by
      rw [← one_div]
      exact (div_le_iff₀ hε).mpr hJe
    exact hD₁inv.trans hInvJ

/-- The eventual scale inequalities apply to an actual odd exponent within one of the number `1 + 2
L e^{1/ε}` in (2.5). -/
theorem eventually_exists_odd_inward_envelope_scales {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 1 ≤ d) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      let L := ε ^ 2 * ℓ
      let D := ε ^ (-1 / 256 : ℝ)
      let D₁ := ε ^ (-1 / 128 : ℝ)
      0 < ε ∧ ε ≤ 1 ∧ 1 ≤ d ∧ d ≤ D ∧ 1 ≤ D₁ ∧ 120 * D ≤ D₁ ∧
        ∃ p : ℕ, Odd p ∧ 5 < p ∧ |(p : ℝ) - (1 + 2 * L * Real.exp (1 / ε))| ≤ 1 ∧
          let α : ℝ := 2 / ((p : ℝ) - 1)
          0 < α ∧ |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 ∧
            D₁ ≤ nullSphereRadius (α * L) := by
  filter_upwards [eventually_inward_envelope_scales hℓ hd,
    eventually_exists_odd_radial_scale_exponent hℓ] with ε hscale hodd
  obtain ⟨hε, hε₁, hd, hdD, hD₁, hDD₁, hJ⟩ := hscale
  obtain ⟨p, hp, hp₅, hnear, hα, _, hround, _, _, _⟩ := hodd
  exact ⟨hε, hε₁, hd, hdD, hD₁, hDD₁, p, hp, hp₅, hnear, hα, hround,
    hJ _ hα hround⟩

end NLW
