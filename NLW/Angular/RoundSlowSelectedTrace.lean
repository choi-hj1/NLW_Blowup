module

public import NLW.Angular.InwardGlobalSign
public import NLW.Angular.LayerRoot
public import NLW.Angular.RoundSlowDataCutoff

import all NLW.Angular.EnvelopeWords
import NLW.Angular.InwardLogHeat
import NLW.Angular.InverseEquation
import NLW.Angular.LayerGraphRealization
import NLW.Angular.LowTransfer
import NLW.Angular.MixedLaplacian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Selected inward traces for the round slow data -/

public section

open Filter Metric Set
open scoped ContDiff

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

/-- Every point in the enlarged arc disk retains the physical packet gap. -/
theorem InwardPacketData.packet_gap_of_mem_round_slow_collar
    {N Λ : ℕ} {aStar J D d r : ℝ} (P : InwardPacketData N Λ aStar J D d)
    {p y : UnitSphere} (hp : ∀ i q, q ∈ P.packets i → d / 4 ≤ J * dist p q)
    (hd : r + 3 ≤ 3 * d / 20) (hy : J * sphericalArc y p < r + 2) :
    ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist y q := by
  intro i q hq
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  apply (div_le_iff₀ hJ).2
  have ht := mul_le_mul_of_nonneg_left (dist_triangle p y q) hJ.le
  rw [mul_add, dist_comm p y] at ht
  have hc := mul_le_mul_of_nonneg_left (dist_le_sphericalArc y p) hJ.le
  linarith only [hp i q hq, hd, hy, ht, hc]

/-- The radius-one source vanishes wherever the point has reached the
exterior of every packet, including the portions covered by chart tapers. -/
theorem InwardPacketData.global_first_heat_source_one_eq_zero
    {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (hD : 1 ≤ D) (y : UnitSphere)
    (hy : ∀ i q, q ∈ P.packets i → (d / J) / 10 ≤ dist y q) :
    globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD 1 y = 0 := by
  unfold globalFirstHeatSource
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : dist y (P.centers k) ≤ 4 * D / J
  · have hzero : P.envelope k (frameProjection (P.centers k) (J • (y : Space))) = 0 := by
      by_contra hn
      have hs := P.envelope_inside_taper k _ (subset_closure (Function.mem_support.mpr hn))
      rw [InwardSequenceStage.frameChart_frameProjection_of_mem_inward_taper P k y hk] at hs
      have hJ := zero_lt_one.trans_le P.radius_ge_one
      change dist (sphereDilation hJ y) (sphereDilation hJ (P.centers k)) < 3 * D at hs
      rw [dist_sphereDilation] at hs
      exact hn ((P.outside_packets y hy).2 k ((lt_div_iff₀ hJ).mpr
        (by linarith only [hs])).le)
    have hdiff : Differentiable ℝ (incidentAmplitude N Λ (P.envelope k)) := by
      unfold incidentAmplitude
      exact ((contDiff_const.mul (P.envelope_smooth k)).div_const _).differentiable (by simp)
    have hsrc : projectedIncidentSource N Λ (P.envelope k) (P.centers k) J 1 y = 0 := by
      unfold projectedIncidentSource
      rw [slowIncidentSource_eq_sum (fun _ _ ↦ hdiff)]
      simp only [sub_self, zero_smul, sub_zero, incidentAmplitude, hzero, mul_zero, zero_div,
        zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, Finset.sum_const_zero]
    unfold firstHeatSource chartTaperedSource
    rw [hsrc, mul_zero]
  · exact firstHeatSource_eq_zero _ _ _ _ (le_of_not_ge hk)

private theorem contDiff_background_at_one {a : ℝ} (ha : a < 1)
    (H : InwardSmoothBackground a) (x : Space) : ContDiffAt ℝ ∞ H.value (1, x) :=
  H.smooth.contDiffAt (prod_mem_nhds (Ici_mem_nhds ha) (univ_mem : univ ∈ nhds x))

private theorem contDiff_background_slice {a : ℝ} (ha : a < 1)
    (H : InwardSmoothBackground a) : ContDiff ℝ ∞ (fun x : Space ↦ H.value (1, x)) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    (contDiff_background_at_one ha H x).comp x (contDiff_const.prodMk contDiff_id).contDiffAt

private theorem background_heat_velocity_eq {N Λ : ℕ} {a aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D) (ha : a < 1)
    (H : InwardSmoothBackground a)
    (hheat : SolvesInwardSphericalHeat J
      (globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD) H)
    (y : UnitSphere) (hy : ∀ i q, q ∈ P.packets i → (d / J) / 10 ≤ dist y q) :
    2 * fderiv ℝ H.value (1, (y : Space)) (1, 0) =
      (J ^ 2)⁻¹ * sphericalLaplaceAt (fun x ↦ H.value (1, x)) y / 2 := by
  have hp : HasDerivAt (fun t : ℝ ↦ (t, (y : Space))) (1, 0) 1 :=
    HasDerivAt.prodMk (hasDerivAt_id' (1 : ℝ)) (hasDerivAt_const (1 : ℝ) (y : Space))
  have hd := ((contDiff_background_at_one ha H (y : Space)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hp
  have h := hheat ⟨1, ha.le⟩ y
  have hu := uniqueDiffOn_Ici a 1 ha.le
  have he := (hd.hasDerivWithinAt.derivWithin hu).symm.trans (h.derivWithin hu)
  change fderiv ℝ H.value (1, (y : Space)) (1, 0) =
    globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD 1 y +
      (1 / (2 * J)) ^ 2 * sphereLaplacian (fun x ↦ H.value (1, (x : Space))) y at he
  rw [he, P.global_first_heat_source_one_eq_zero hD y hy, zero_add,
    sphereLaplacian_restrict (contDiff_background_slice ha H) y]
  have hJ := (zero_lt_one.trans_le P.radius_ge_one).ne'
  field_simp [hJ]

private theorem contDiff_background_velocity {a : ℝ} (ha : a < 1)
    (H : InwardSmoothBackground a) :
    ContDiff ℝ ∞ (fun x : Space ↦ fderiv ℝ H.value (1, x) (1, 0)) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    (((contDiff_background_at_one ha H x).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).comp x (contDiff_const.prodMk contDiff_id).contDiffAt

/-- The selected heat trace controls the same second-order coefficient in the
inward velocity and in the stationary potential source on the packet exterior. -/
theorem exists_round_slow_selected_heat_coefficient_bounds
    {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 4 ≤ Λ)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
      ∀ {ε J d : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ d →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ {aStar : ℝ} (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D),
          (∀ k m x, ‖iteratedFDeriv ℝ m (P.envelope k) x‖ ≤ C m) →
          (∀ m x, ‖iteratedFDeriv ℝ m (fun z : Space ↦
            ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B m * ((d / J)⁻¹) ^ m) →
          ∀ H₀ : InwardSmoothBackground a,
            let f := globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD
            inward_adjusted_heat_rule J D₁ P.correction 0 f H₀ →
            SolvesInwardSphericalHeat J f H₀ →
            ∀ (ℓ : ℝ) (n : ℕ) (w : Word), w.length ≤ n →
            ∀ y : UnitSphere,
              (∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist y q) →
              let A := aStar / ((Λ : ℝ) ^ 2 * N)
              |scaledAngularWord J w (fun x ↦
                (2 * ℓ + 2 * fderiv ℝ H₀.value (1, x) (1, 0)) + (A - 2 * ℓ)) y|
                  ≤ K n * ε ^ (1 / 256 : ℝ) ∧
              |scaledAngularWord J w (fun x ↦
                -(J ^ 2)⁻¹ * sphericalLaplaceAt (fun z ↦ H₀.value (1, z)) x / 2 - A) y|
                  ≤ K n * ε ^ (1 / 256 : ℝ) := by
  obtain ⟨K, hK, htrace⟩ := exists_inward_selected_exterior_heat_sign_word_bound hN hΛ B C hC
  refine ⟨K, hK, ?_⟩
  intro ε J d hε hε₁ hd D D₁ a hDD₁ hD₁J aStar P hD henv hcorr H₀ f hheat hsolve
    ℓ n w hw y hy A
  have ha : a < 1 := sub_lt_self _ (Real.rpow_pos_of_pos hε _)
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  let Q (x : Space) := -(J ^ 2)⁻¹ * sphericalLaplaceAt (fun z ↦ H₀.value (1, z)) x / 2 - A
  have hQ : ContDiff ℝ ∞ Q :=
    ((contDiff_const.mul (contDiff_sphericalLaplaceAt
      (contDiff_background_slice ha H₀))).div_const 2).sub contDiff_const
  have hword := htrace hε hε₁ hd hDD₁ hD₁J P hD henv hcorr H₀ hheat ℓ n w hw y hy
  have hsign : (fun z : UnitSphere ↦ Q z) = (fun z : UnitSphere ↦
      -(2 * ℓ + (J ^ 2)⁻¹ * sphereLaplacian (fun v ↦ H₀.value (1, (v : Space))) z / 2) -
        (A - 2 * ℓ)) := by
    funext z
    dsimp only [Q]
    rw [sphereLaplacian_restrict (contDiff_background_slice ha H₀) z]
    ring
  have hQword : |scaledAngularWord J w Q y| ≤ K n * ε ^ (1 / 256 : ℝ) := by
    rw [← congrFun (scaledSphereWord_restrict J w hQ) y, hsign]
    exact hword
  refine ⟨?_, hQword⟩
  let V (x : Space) := (2 * ℓ + 2 * fderiv ℝ H₀.value (1, x) (1, 0)) + (A - 2 * ℓ)
  have hV : ContDiff ℝ ∞ V :=
    (contDiff_const.add (contDiff_const.mul (contDiff_background_velocity ha H₀))).add
      contDiff_const
  let U : Set UnitSphere := {z | ∀ i q, q ∈ P.packets i → (d / J) / 10 < dist z q}
  have hevent : U ∈ nhds y := by
    apply Filter.eventually_all.mpr
    intro i
    apply (Filter.eventually_all_finset (P.packets i)).mpr
    intro q hq
    apply (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
    refine lt_of_lt_of_le ?_ (hy i q hq)
    rw [show (d / J) / 10 = (d / 10) / J by ring]
    exact div_lt_div_of_pos_right (lt_add_one _) hJ
  obtain ⟨s, hsU, hs, hys⟩ := _root_.mem_nhds_iff.mp hevent
  have hVQ : EqOn (fun z : UnitSphere ↦ V z) (fun z : UnitSphere ↦ -Q z) s := by
    intro z hz
    dsimp only [V, Q]
    rw [background_heat_velocity_eq P hD ha H₀ hsolve z (fun i q hq ↦ (hsU hz i q hq).le)]
    ring
  change |scaledAngularWord J w V y| ≤ _
  rw [← congrFun (scaledSphereWord_restrict J w hV) y,
    scaledSphereWord_eqOn_of_isOpen J w hs hVQ hys,
    show (fun z : UnitSphere ↦ -Q z) = (fun z : UnitSphere ↦ (-1 : ℝ) * Q z) by
      simp only [neg_one_mul],
    scaledSphereWord_const_mul]
  simpa only [neg_one_mul, abs_neg, congrFun (scaledSphereWord_restrict J w hQ) y] using hQword

/-- Physical-coordinate jets at a single unit direction bound its scaled
rotation words. A derivative of order `j` in the unit coordinates carries
the compensating factor `J ^ j`. -/
theorem abs_scaledAngularWord_physical_pullback_le
    {J M : ℝ} (hJ : 1 ≤ J) {F : Space → ℝ} (hF : ContDiff ℝ ∞ F)
    (y : UnitSphere) (w : Word)
    (hM : ∀ j ≤ w.length, ‖iteratedFDeriv ℝ j F (J • (y : Space))‖ ≤ M) :
    |scaledAngularWord J w (fun x ↦ F (J • x)) y| ≤
      ((w.length : ℝ) + 1) ^ w.length * M := by
  let L : Space →L[ℝ] Space := J • ContinuousLinearMap.id ℝ Space
  let v := w.map fun ij ↦ angularGenerator ij.1 ij.2
  have hlen : v.length = w.length := List.length_map _
  have hL : ‖L‖ ≤ J := by
    dsimp only [L]
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hJ)]
    exact mul_le_of_le_one_right (zero_le_one.trans hJ) (ContinuousLinearMap.norm_id_le)
  have hF' : ContDiff ℝ ∞ (F ∘ L) := hF.comp L.contDiff
  have hM₀ := (norm_nonneg _).trans (hM 0 (Nat.zero_le _))
  have hjets j (hj : j ≤ w.length) :
      ‖iteratedFDeriv ℝ j (F ∘ L) (y : Space)‖ ≤ M * J ^ w.length := by
    rw [L.iteratedFDeriv_comp_right hF _ (by simp)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j F (J • (y : Space))‖ * ‖L‖ ^ j := by
        simpa only [L, smul_apply, ContinuousLinearMap.id_apply,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (iteratedFDeriv ℝ j F (L (y : Space))).norm_compContinuousLinearMap_le (fun _ ↦ L)
      _ ≤ M * J ^ j := mul_le_mul (hM j hj) (pow_le_pow_left₀ (norm_nonneg _) hL _)
        (by positivity) hM₀
      _ ≤ M * J ^ w.length := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ hj) hM₀
  have hv : ∀ A ∈ v, ‖A‖ ≤ 1 := by
    intro A hA
    obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hA
    exact norm_angularGenerator_le_one ij.1 ij.2
  have hy : ‖(y : Space)‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp y.property).le
  have hrot := norm_iteratedFDeriv_rotationWord_le_of_add_le (J := 1) le_rfl v hv hF' hy
    hjets 0 (by rw [zero_add, hlen])
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hlen] at hrot
  change |scaledAngularWord J w (F ∘ L) y| ≤ _
  rw [scaledAngularWord_eq_rotationWord J w hF', abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (J⁻¹) ^ w.length * (((w.length : ℝ) + 1) ^ w.length * (M * J ^ w.length)) :=
      mul_le_mul_of_nonneg_left hrot (by positivity)
    _ = _ := by
      rw [inv_pow]
      field_simp

/-- Integrating along the radial segment from radius one preserves the
small displacement factor in all physical spatial jets. -/
theorem norm_iteratedFDeriv_round_slow_segment_le
    {F : ℝ × Space → ℝ} (hF : ContDiff ℝ ∞ F)
    {b : Space → ℝ} (hb : ContDiff ℝ ∞ b)
    (x : Space) (n : ℕ) {K B M : ℝ} (hK : 1 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hbK : ∀ j ≤ n, ‖iteratedFDeriv ℝ j b x‖ ≤ K)
    (hdisp : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y ↦ b y - 1) x‖ ≤ B)
    (hjet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ F z (1, 0))
        ((1 - t) + t * b x, x)‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y ↦ F (b y, y) - F (1, y)) x‖ ≤
      2 ^ n * (B * (n.factorial * M * K ^ n)) := by
  have hconst (j : ℕ) : ‖iteratedFDeriv ℝ j (fun _ : Space ↦ (1 : ℝ)) x‖ ≤ K := by
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero, norm_one] using hK
    | succ j =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact zero_le_one.trans hK
  rw [← max_eq_right hK]
  simpa only [iteratedFDerivWithin_univ, mul_one] using
    norm_iteratedFDerivWithin_moving_trace_sub_le
      (s := (univ : Set Space)) (T := (univ : Set (ℝ × Space)))
      convex_univ uniqueDiffOn_univ isOpen_univ hF.contDiffOn
      (a := fun _ ↦ 1) contDiffOn_const hb.contDiffOn (fun _ _ _ _ ↦ mem_univ _)
      n (mem_univ x) hB hM (fun j _ ↦ by simpa only [iteratedFDerivWithin_univ] using hconst j)
      (fun j hj ↦ by simpa only [iteratedFDerivWithin_univ] using hbK j hj)
      (fun j hj ↦ by simpa only [iteratedFDerivWithin_univ] using hdisp j hj)
      (fun t ht j hj ↦ by simpa only [mul_one] using hjet t ht j hj)

/-- At the fixed matching radius, the positive layer root is Lipschitz in
its coefficient on each compact interval of positive coefficients. -/
theorem exists_layer_root_coeff_lipschitz_on_Icc
    (R₀ lo hi : ℝ) (hlo : 0 < lo) :
    ∃ L ≥ (0 : ℝ), ∀ γ γStar : ℝ, γ ∈ Icc lo hi → γStar ∈ Icc lo hi →
      |layerRoot γ R₀ - layerRoot γStar R₀| ≤ L * |γ - γStar| := by
  let g (γ : ℝ) := layerRoot γ R₀
  let d (γ : ℝ) := -(g γ * Real.log (g γ)) / (γ + g γ)
  have hg : ContinuousOn g (Icc lo hi) := by
    intro γ hγ
    exact ((hasDerivAt_layer_root_coeff (r := R₀) (hlo.trans_le hγ.1)).continuousAt).continuousWithinAt
  have hd : ContinuousOn d (Icc lo hi) :=
    (((hg.mul (Real.continuousOn_log.comp hg (fun γ hγ ↦
      (layer_root_pos (r := R₀) (hlo.trans_le hγ.1)).ne'))).neg).div
      (continuousOn_id.add hg) (fun γ hγ ↦
        (add_pos (hlo.trans_le hγ.1) (layer_root_pos (r := R₀) (hlo.trans_le hγ.1))).ne'))
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image hd.norm
  refine ⟨max L 0, le_max_right _ _, fun γ γStar hγ hγStar ↦ ?_⟩
  simp only [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc lo hi) (f := g)
    (fun z hz ↦ (hasDerivAt_layer_root_coeff (r := R₀) (hlo.trans_le hz.1)).differentiableAt)
    (fun z hz ↦ ?_) (convex_Icc lo hi) hγStar hγ
  change ‖deriv g z‖ ≤ max L 0
  rw [(hasDerivAt_layer_root_coeff (r := R₀) (hlo.trans_le hz.1)).deriv]
  exact (hL ⟨z, hz, rfl⟩).trans (le_max_left _ _)

private theorem exists_iteratedFDeriv_bound_on_positive_Icc
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) (n : ℕ)
    {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ M ≥ (0 : ℝ), ∀ j ≤ n, ∀ z ∈ Icc lo hi, ‖iteratedFDeriv ℝ j g z‖ ≤ M := by
  have hs : Icc lo hi ⊆ Ioi (0 : ℝ) := fun z hz ↦ hlo.trans_le hz.1
  have he (j : ℕ) : ∃ M : ℝ, ∀ z ∈ Icc lo hi, ‖iteratedFDeriv ℝ j g z‖ ≤ M := by
    have hc : ContinuousOn (fun z ↦ iteratedFDeriv ℝ j g z) (Icc lo hi) := by
      apply ContinuousOn.congr ((hg.continuousOn_iteratedFDerivWithin
        (by simp : (j : ℕ∞ω) ≤ ∞) isOpen_Ioi.uniqueDiffOn).mono hs)
      intro z hz
      exact (iteratedFDerivWithin_of_isOpen j isOpen_Ioi (hs hz)).symm
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc.norm
    exact ⟨M, fun z hz ↦ hM ⟨z, hz, rfl⟩⟩
  choose M hM using he
  let B := ∑ j ∈ Finset.range (n + 1), |M j|
  refine ⟨B, Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), fun j hj z hz ↦ ?_⟩
  exact (hM j z hz).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (M k)) (Finset.mem_range_succ_iff.mpr hj)))

private theorem contDiffOn_layer_root_fixed (R₀ : ℝ) :
    ContDiffOn ℝ ∞ (fun γ ↦ layerRoot γ R₀) (Ioi 0) := by
  intro γ hγ
  exact ((contDiffAt_layer_root (r := R₀) hγ).comp γ
    (contDiff_prodMk_left R₀).contDiffAt).contDiffWithinAt

private theorem contDiffOn_layer_primitive_fixed (R₀ : ℝ) :
    ContDiffOn ℝ ∞ (fun γ ↦ layerPrimitive γ R₀) (Ioi 0) := by
  unfold layerPrimitive
  exact (((contDiffOn_layer_root_fixed R₀).pow 2).div_const 4).add
    ((contDiffOn_id.mul (contDiffOn_layer_root_fixed R₀)).div_const 2)

/-- The exterior coefficient budget transfers to the layer root through every
fixed physical spatial jet order. The inward-normalized primitive has bounded
jets on the same coefficient interval. -/
theorem exists_layer_root_and_primitive_physical_jet_bounds
    (n : ℕ) (R₀ lo hi H : ℝ) (hlo : 0 < lo) (hH : 0 ≤ H) :
    ∃ L ≥ (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {Γ : Space → ℝ} {ΓStar : ℝ}, ContDiff ℝ ∞ Γ →
      (∀ x, 0 < Γ x) → ΓStar ∈ Icc lo hi →
      ∀ x : Space, Γ x ∈ Icc lo hi →
        (∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y ↦ Γ y - ΓStar) x‖ ≤ H * δ) →
        ∀ j ≤ n,
          ‖iteratedFDeriv ℝ j (fun y ↦ layerRoot (Γ y) R₀ - layerRoot ΓStar R₀) x‖ ≤ L * δ ∧
          ‖iteratedFDeriv ℝ j (fun y ↦ layerPrimitive (Γ y) R₀) x‖ ≤ L := by
  obtain ⟨M, hM, hMb⟩ := exists_iteratedFDeriv_bound_on_positive_Icc
    (contDiffOn_layer_root_fixed R₀) n hlo (hi := hi)
  obtain ⟨P, hP, hPb⟩ := exists_iteratedFDeriv_bound_on_positive_Icc
    (contDiffOn_layer_primitive_fixed R₀) n hlo (hi := hi)
  obtain ⟨L₀, hL₀, hLip⟩ := exists_layer_root_coeff_lipschitz_on_Icc R₀ lo hi hlo
  let K := max 1 H
  let L := L₀ * H + (n.factorial : ℝ) * (M + P) * K ^ n
  have hK : 1 ≤ K := le_max_left _ _
  have hL : 0 ≤ L := by positivity
  refine ⟨L, hL, ?_⟩
  intro δ hδ hδ₁ Γ ΓStar hΓ hΓpos hΓStar x hx hsmall j hj
  have hsub (i : ℕ) (hi : 1 ≤ i) {f : Space → ℝ} (c : ℝ) :
      iteratedFDeriv ℝ i (fun y ↦ f y - c) x = iteratedFDeriv ℝ i f x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    have hd : fderiv ℝ (fun y ↦ f y - c) = fderiv ℝ f :=
      funext fun y ↦ fderiv_sub_const c
    rw [hd]
  have hΓj (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ n) :
      ‖iteratedFDeriv ℝ i Γ x‖ ≤ H * δ := by
    rw [← hsub i hi ΓStar]
    exact hsmall i hij
  have hmaps : range Γ ⊆ Ioi (0 : ℝ) := by rintro _ ⟨y, rfl⟩; exact hΓpos y
  have hfac : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  have hpow := pow_le_pow_right₀ hK hj
  have hprimitive := norm_iteratedFDeriv_comp_le' hmaps isOpen_Ioi.uniqueDiffOn
    (contDiffOn_layer_primitive_fixed R₀) hΓ (by simp : (j : ℕ∞ω) ≤ ∞) x
    (D := K) (fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hΓpos x)]
      exact hPb i (hi.trans hj) _ hx)
    (fun i hi hij ↦ (hΓj i hi (hij.trans hj)).trans
      ((mul_le_of_le_one_right hH hδ₁).trans
        ((le_max_right 1 H).trans (le_self_pow₀ hK (by omega)))))
  refine ⟨?_, hprimitive.trans ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have h0 := hsmall 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      calc
        _ ≤ L₀ * |Γ x - ΓStar| := hLip _ _ hx hΓStar
        _ ≤ (L₀ * H) * δ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h0 hL₀
        _ ≤ L * δ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) hδ.le
    · let z := δ ^ ((j : ℝ)⁻¹)
      have hjr : (j : ℝ) ≠ 0 := by positivity
      have hzj : z ^ j = δ := by
        dsimp only [z]
        rw [← Real.rpow_mul_natCast hδ.le, inv_mul_cancel₀ hjr, Real.rpow_one]
      have hz : z ≤ 1 := Real.rpow_le_one hδ.le hδ₁ (by positivity)
      have hz₀ : 0 ≤ z := Real.rpow_nonneg hδ.le _
      have hroot := norm_iteratedFDeriv_comp_le' hmaps isOpen_Ioi.uniqueDiffOn
        (contDiffOn_layer_root_fixed R₀) hΓ (by simp : (j : ℕ∞ω) ≤ ∞) x
        (D := K * z) (fun i hi ↦ by
          rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hΓpos x)]
          exact hMb i (hi.trans hj) _ hx)
        (fun i hi hij ↦ by
          rw [mul_pow]
          exact (hΓj i hi (hij.trans hj)).trans
            (mul_le_mul ((le_max_right 1 H).trans (le_self_pow₀ hK (by omega)))
              (hzj ▸ pow_le_pow_of_le_one hz₀ hz hij) hδ.le (by positivity)))
      rw [hsub j hjpos]
      calc
        _ ≤ (j.factorial : ℝ) * M * (K * z) ^ j := hroot
        _ = ((j.factorial : ℝ) * M * K ^ j) * δ := by rw [mul_pow, hzj]; ring
        _ ≤ L * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ.le
          exact (mul_le_mul (mul_le_mul hfac (le_add_of_nonneg_right hP) hM (by positivity))
            hpow (by positivity) (by positivity)).trans (le_add_of_nonneg_left (mul_nonneg hL₀ hH))
  · exact (mul_le_mul (mul_le_mul hfac (le_add_of_nonneg_left hM) hP (by positivity))
      hpow (by positivity) (by positivity)).trans (le_add_of_nonneg_left (mul_nonneg hL₀ hH))

private theorem scaledAngularWord_add' (J : ℝ) (w : Word)
    {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space) :
    scaledAngularWord J w (fun y ↦ f y + g y) x =
      scaledAngularWord J w f x + scaledAngularWord J w g x := by
  simpa only [one_mul] using congrFun (scaledAngularWord_add_const_mul J 1 w hf hg) x

private theorem sphericalLaplaceAt_add' {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : Space) :
    sphericalLaplaceAt (fun y ↦ f y + g y) x = sphericalLaplaceAt f x + sphericalLaplaceAt g x := by
  have hd : fderiv ℝ (fun y ↦ f y + g y) = fun y ↦ fderiv ℝ f y + fderiv ℝ g y :=
    funext fun y ↦ fderiv_fun_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)
  have hL : Laplacian.laplacian (fun y ↦ f y + g y) x =
      Laplacian.laplacian f x + Laplacian.laplacian g x :=
    (hf.contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).laplacian_add
      (hg.contDiffAt.of_le (by simp))
  unfold sphericalLaplaceAt
  rw [hL, hd,
    fderiv_fun_add ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
      ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)]
  simp only [add_apply]
  ring

private theorem sphericalLaplaceAt_const' (c : ℝ) (x : Space) :
    sphericalLaplaceAt (fun _ : Space ↦ c) x = 0 := by
  have hd : fderiv ℝ (fun _ : Space ↦ c) = fun _ ↦ 0 :=
    funext fun _ ↦ fderiv_const_apply c
  simp only [sphericalLaplaceAt, InnerProductSpace.laplacian_const, hd, fderiv_const_apply,
    Pi.zero_apply, zero_apply, sub_zero, mul_zero]

/-- Combine the heat coefficients with the physical trace errors. Two extra
rotation orders on the potential error supply the word estimates of the
stationary source used in the round cutoff. -/
theorem round_slow_cutoff_word_bounds_of_trace_errors
    {J ε A K M Rstar Gstar : ℝ} (hJ : 0 < J) {m : ℕ} (y : UnitSphere) (w : Word)
    (hw : w.length ≤ m)
    {V H eR eG : Space → ℝ}
    (hV : ContDiff ℝ ∞ V) (hH : ContDiff ℝ ∞ H)
    (heR : ContDiff ℝ ∞ eR) (heG : ContDiff ℝ ∞ eG)
    (hheatR : |scaledAngularWord J w V y| ≤ K)
    (hheatG : |scaledAngularWord J w (fun x ↦ -(J ^ 2)⁻¹ * sphericalLaplaceAt H x / 2 - A) y| ≤ K)
    (hR : |scaledAngularWord J w eR y| ≤ M)
    (hG : ∀ v : Word, v.length ≤ m + 2 → |scaledAngularWord J v eG y| ≤ M) :
    let Ri := fun x ↦ Rstar + ε ^ 2 * V x + eR x
    let Gi := fun x ↦ Gstar + ε ^ 2 * H x + eG x
    |scaledAngularWord J w (fun x ↦ Ri x - Rstar) y| ≤ ε ^ 2 * K + M ∧
    |scaledAngularWord J w (fun x ↦ -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - A * ε ^ 2) y|
      ≤ ε ^ 2 * K + (9 / 4) * M := by
  intro Ri Gi
  have hRi : (fun x ↦ Ri x - Rstar) = (fun x ↦ ε ^ 2 * V x + eR x) :=
    funext fun x ↦ by dsimp only [Ri]; ring
  refine ⟨?_, ?_⟩
  · rw [hRi, scaledAngularWord_add' J w (contDiff_const.mul hV) heR,
      scaledAngularWord_const_mul J _ w hV]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact add_le_add (mul_le_mul_of_nonneg_left hheatR (sq_nonneg ε)) hR)
  · have hGi (x : Space) :
        sphericalLaplaceAt Gi x = ε ^ 2 * sphericalLaplaceAt H x + sphericalLaplaceAt eG x := by
      unfold Gi
      rw [sphericalLaplaceAt_add' (contDiff_const.add (contDiff_const.mul hH)) heG,
        sphericalLaplaceAt_add' contDiff_const (contDiff_const.mul hH),
        sphericalLaplaceAt_const', zero_add, sphericalLaplaceAt_const_mul _ (hH.contDiffAt.of_le (by simp))]
    let Q (x : Space) := -(J ^ 2)⁻¹ * sphericalLaplaceAt H x / 2 - A
    have hQ : ContDiff ℝ ∞ Q :=
      ((contDiff_const.mul (contDiff_sphericalLaplaceAt hH)).div_const 2).sub contDiff_const
    have hf : (fun x ↦ -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - A * ε ^ 2) =
        (fun x ↦ ε ^ 2 * Q x + (-(J ^ 2)⁻¹ / 2) * sphericalLaplaceAt eG x) := by
      funext x
      rw [hGi]
      dsimp only [Q]
      ring
    have hLap := abs_inv_sq_mul_scaledAngularWord_sphericalLaplaceAt_le hJ heG w y
      (fun ij ↦ hG (w ++ [ij, ij]) (by simpa only [List.length_append, List.length_cons,
        List.length_nil, Nat.zero_add] using Nat.add_le_add_right hw 2))
    rw [hf, congrFun (scaledAngularWord_add_const_mul J (-(J ^ 2)⁻¹ / 2) w
      (contDiff_const.mul hQ) (contDiff_sphericalLaplaceAt heG)) (y : Space),
      congrFun (scaledAngularWord_const_mul J _ w hQ) (y : Space)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_left hheatG (sq_nonneg ε)
    · rw [show -(J ^ 2)⁻¹ / 2 * scaledAngularWord J w (sphericalLaplaceAt eG) y =
          -((J ^ 2)⁻¹ * scaledAngularWord J w (sphericalLaplaceAt eG) y) / 2 by ring,
        abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [hLap]

private theorem norm_round_slow_jet_add_le
    {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : ℕ) (x : Space)
    {A B : ℝ} (ha : ‖iteratedFDeriv ℝ j f x‖ ≤ A) (hb : ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f y + g y) x‖ ≤ A + B := by
  change ‖iteratedFDeriv ℝ j (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp))
    (hg.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add ha hb)

private theorem norm_round_slow_jet_smul_le
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (j : ℕ) (x : Space) {A : ℝ}
    (ha : ‖iteratedFDeriv ℝ j f x‖ ≤ A) :
    ‖iteratedFDeriv ℝ j (fun y ↦ c * f y) x‖ ≤ |c| * A := by
  change ‖iteratedFDeriv ℝ j (fun y ↦ c • f y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

/-- The layer trace at `s₀ = ε ^ 2 * R₀` inherits the heat coefficients
at radius one. Radial integration contributes `ε ^ 2 * (R₀ - c₀)`
to the velocity and the constant `ε ^ 2 * (c₀ - R₀) / 2` to the potential.
The inputs are the separate endpoint, radial derivative, graph, and layer
coefficient budgets in physical coordinates. -/
theorem exists_round_slow_moving_trace_error_jets
    (n : ℕ) (R₀ c₀ lo hi K M : ℝ) (hlo : 0 < lo) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ L ≥ (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {ΓStar : ℝ}, ΓStar ∈ Icc lo hi →
      ∀ {Γ b eV eG u h : Space → ℝ} {V G : ℝ × Space → ℝ},
        ContDiff ℝ ∞ Γ → (∀ x, 0 < Γ x) → ContDiff ℝ ∞ b →
        ContDiff ℝ ∞ eV → ContDiff ℝ ∞ eG → ContDiff ℝ ∞ u → ContDiff ℝ ∞ h →
        ContDiff ℝ ∞ V → ContDiff ℝ ∞ G →
        ∀ x : Space, Γ x ∈ Icc lo hi →
        let δ := ε ^ (1 / 256 : ℝ)
        let ρ := 1 - ε ^ 2 * R₀ + ε ^ 2 * c₀
        let Vlin := fun z : ℝ × Space ↦ V z + (z.1 - 1)
        let Glin := fun z : ℝ × Space ↦ G z - (z.1 - 1) / 2
        (∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y ↦ Γ y - ΓStar) x‖ ≤ M * δ) →
        (∀ j ≤ n, ‖iteratedFDeriv ℝ j b x‖ ≤ K ∧
          ‖iteratedFDeriv ℝ j (fun y ↦ b y - 1) x‖ ≤ M * ε ^ 2 ∧
          ‖iteratedFDeriv ℝ j (fun y ↦ b y - ρ) x‖ ≤ M * ε ^ 3) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
          ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ Vlin z (1, 0)) ((1 - t) + t * b x, x)‖ ≤ M * δ ∧
          ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ Glin z (1, 0)) ((1 - t) + t * b x, x)‖ ≤ M * δ) →
        (∀ j ≤ n, ‖iteratedFDeriv ℝ j eV x‖ ≤ M * (ε ^ 2 * δ) ∧
          ‖iteratedFDeriv ℝ j eG x‖ ≤ M * (ε ^ 2 * δ)) →
        (∀ j ≤ n, ‖iteratedFDeriv ℝ j u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ j h x‖ ≤ M) →
        let eR := fun y ↦ ((Vlin (b y, y) - Vlin (1, y) + eV y) + (-1 : ℝ) * (b y - ρ)) +
          (-(ε ^ 2)) * (layerRoot (Γ y) R₀ - layerRoot ΓStar R₀) + ε ^ 3 * u y
        let eP := fun y ↦ ((Glin (b y, y) - Glin (1, y) + eG y) + (1 / 2 : ℝ) * (b y - ρ)) +
          ε ^ 4 * layerPrimitive (Γ y) R₀ + ε ^ 5 * h y
        ∀ j ≤ n, ‖iteratedFDeriv ℝ j eR x‖ ≤ L * (ε ^ 2 * δ) ∧
          ‖iteratedFDeriv ℝ j eP x‖ ≤ L * (ε ^ 2 * δ) := by
  obtain ⟨P, hP, hlayer⟩ :=
    exists_layer_root_and_primitive_physical_jet_bounds n R₀ lo hi M hlo hM
  let F := 2 ^ n * ((n.factorial : ℝ) * K ^ n)
  let L := F * M ^ 2 + 3 * M + P
  have hF : 0 ≤ F := by positivity
  refine ⟨L, by positivity, ?_⟩
  intro ε hε hε₁ ΓStar hΓStar Γ b eV eG u h V G hΓ hΓpos hb heV heG hu hh hV hG
    x hx δ ρ Vlin Glin hΓjet hbjet hslope hendpoint hlayerjet eR eP j hj
  have hδ : 0 < δ := Real.rpow_pos_of_pos hε _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hεd : ε ≤ δ := by
    rw [← Real.rpow_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hε3 : ε ^ 3 ≤ ε ^ 2 * δ := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hεd (sq_nonneg _)
  have hε4 := (pow_le_pow_of_le_one hε.le hε₁ (by decide : 3 ≤ 4)).trans hε3
  have hε5 := (pow_le_pow_of_le_one hε.le hε₁ (by decide : 3 ≤ 5)).trans hε3
  have hroot : ContDiff ℝ ∞ (fun y ↦ layerRoot (Γ y) R₀) := by
    simpa only [Function.comp_def, contDiffOn_univ] using
      (contDiffOn_layer_root_fixed R₀).comp (s := univ) hΓ.contDiffOn (fun y _ ↦ hΓpos y)
  have hprim : ContDiff ℝ ∞ (fun y ↦ layerPrimitive (Γ y) R₀) := by
    simpa only [Function.comp_def, contDiffOn_univ] using
      (contDiffOn_layer_primitive_fixed R₀).comp (s := univ) hΓ.contDiffOn (fun y _ ↦ hΓpos y)
  have hVlin : ContDiff ℝ ∞ Vlin := hV.add (contDiff_fst.sub contDiff_const)
  have hGlin : ContDiff ℝ ∞ Glin := hG.sub ((contDiff_fst.sub contDiff_const).div_const 2)
  have hseg (U : ℝ × Space → ℝ) (hU : ContDiff ℝ ∞ U)
      (hjet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i ≤ n,
        ‖iteratedFDeriv ℝ i (fun z ↦ fderiv ℝ U z (1, 0)) ((1 - t) + t * b x, x)‖ ≤ M * δ) :
      ‖iteratedFDeriv ℝ j (fun y ↦ U (b y, y) - U (1, y)) x‖ ≤
        F * M ^ 2 * (ε ^ 2 * δ) := by
    refine (norm_iteratedFDeriv_round_slow_segment_le hU hb x j hK
      (mul_nonneg hM (sq_nonneg ε)) (mul_nonneg hM hδ.le)
      (fun i hi ↦ (hbjet i (hi.trans hj)).1) (fun i hi ↦ (hbjet i (hi.trans hj)).2.1)
      (fun t ht i hi ↦ hjet t ht i (hi.trans hj))).trans ?_
    have hfac : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
    have hQ : (2 : ℝ) ^ j * ((j.factorial : ℝ) * K ^ j) ≤ F :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hj)
        (mul_le_mul hfac (pow_le_pow_right₀ hK hj) (by positivity) (by positivity))
        (by positivity) (by positivity)
    calc
      _ = ((2 : ℝ) ^ j * ((j.factorial : ℝ) * K ^ j)) * M ^ 2 * (ε ^ 2 * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hQ (sq_nonneg M)) (by positivity)
  have hJv := hseg Vlin hVlin (fun t ht i hi ↦ (hslope t ht i hi).1)
  have hJg := hseg Glin hGlin (fun t ht i hi ↦ (hslope t ht i hi).2)
  have hCv : ContDiff ℝ ∞ (fun y ↦ Vlin (b y, y) - Vlin (1, y)) :=
    (hVlin.comp (hb.prodMk contDiff_id)).sub (hVlin.comp (contDiff_const.prodMk contDiff_id))
  have hCg : ContDiff ℝ ∞ (fun y ↦ Glin (b y, y) - Glin (1, y)) :=
    (hGlin.comp (hb.prodMk contDiff_id)).sub (hGlin.comp (contDiff_const.prodMk contDiff_id))
  have hbρ : ContDiff ℝ ∞ (fun y ↦ b y - ρ) := hb.sub contDiff_const
  have hBv := norm_round_slow_jet_smul_le hbρ (-1) j x (hbjet j hj).2.2
  have hBg := norm_round_slow_jet_smul_le hbρ (1 / 2) j x (hbjet j hj).2.2
  have hBv' := norm_round_slow_jet_add_le (hCv.add heV) (contDiff_const.mul hbρ) j x
    (norm_round_slow_jet_add_le hCv heV j x hJv (hendpoint j hj).1) hBv
  have hBg' := norm_round_slow_jet_add_le (hCg.add heG) (contDiff_const.mul hbρ) j x
    (norm_round_slow_jet_add_le hCg heG j x hJg (hendpoint j hj).2) hBg
  have hl := hlayer hδ hδ₁ hΓ hΓpos hΓStar x hx hΓjet j hj
  have hR := norm_round_slow_jet_add_le
    (((hCv.add heV).add (contDiff_const.mul hbρ)).add (contDiff_const.mul (hroot.sub contDiff_const)))
    (contDiff_const.mul hu) j x
    (norm_round_slow_jet_add_le ((hCv.add heV).add (contDiff_const.mul hbρ))
      (contDiff_const.mul (hroot.sub contDiff_const)) j x hBv'
      (norm_round_slow_jet_smul_le (hroot.sub contDiff_const) (-(ε ^ 2)) j x hl.1))
    (norm_round_slow_jet_smul_le hu (ε ^ 3) j x (hlayerjet j hj).1)
  have hG' := norm_round_slow_jet_add_le
    (((hCg.add heG).add (contDiff_const.mul hbρ)).add (contDiff_const.mul hprim))
    (contDiff_const.mul hh) j x
    (norm_round_slow_jet_add_le ((hCg.add heG).add (contDiff_const.mul hbρ))
      (contDiff_const.mul hprim) j x hBg'
      (norm_round_slow_jet_smul_le hprim (ε ^ 4) j x hl.2))
    (norm_round_slow_jet_smul_le hh (ε ^ 5) j x (hlayerjet j hj).2)
  have hm3 := mul_le_mul_of_nonneg_left hε3 hM
  have hm5 := mul_le_mul_of_nonneg_right hε5 hM
  have hp4 := mul_le_mul_of_nonneg_right hε4 hP
  constructor
  · refine hR.trans ?_
    simp only [abs_neg, abs_one, one_mul, abs_of_nonneg (sq_nonneg ε),
      abs_of_nonneg (pow_nonneg hε.le 3)]
    dsimp only [L]
    linarith only [hm3, mul_le_mul_of_nonneg_right hε3 hM]
  · refine hG'.trans ?_
    rw [abs_of_nonneg (pow_nonneg hε.le 4), abs_of_nonneg (pow_nonneg hε.le 5),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    dsimp only [L]
    linarith only [hm3, hm5, hp4, mul_nonneg hM (mul_nonneg (sq_nonneg ε) hδ.le)]

/-- The two round slow cutoff estimates on the enlarged arc disk centered
in the packet exterior. The endpoint identities name the retained
radius-one coefficients and their higher-order tails. The layer corrections
are the bounded coefficients of the order-three velocity and order-five
potential remainders. -/
theorem exists_round_slow_selected_trace_collar_bounds
    {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 4 ≤ Λ)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (m : ℕ) (R₀ c₀ lo hi K M : ℝ) (hlo : 0 < lo) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ L ≥ (0 : ℝ), ∀ {ε J d : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ d →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ {aStar : ℝ} (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D),
          (∀ k j x, ‖iteratedFDeriv ℝ j (P.envelope k) x‖ ≤ C j) →
          (∀ j x, ‖iteratedFDeriv ℝ j (fun z : Space ↦
            ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B j * ((d / J)⁻¹) ^ j) →
          ∀ (H₀ : InwardSmoothBackground a) (ℓ Gstar : ℝ),
            let f := globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD
            let A := aStar / ((Λ : ℝ) ^ 2 * N)
            let ΓStar := A - 2 * ℓ
            inward_adjusted_heat_rule J D₁ P.correction 0 f H₀ →
            SolvesInwardSphericalHeat J f H₀ → ΓStar ∈ Icc lo hi →
            ∀ (p : UnitSphere) (r : ℝ),
              (∀ i q, q ∈ P.packets i → d / 4 ≤ J * dist p q) →
              r + 3 ≤ 3 * d / 20 →
              ∀ {Γ b eV eG u h : Space → ℝ} {V G : ℝ × Space → ℝ},
              ContDiff ℝ ∞ Γ → (∀ x, 0 < Γ x) → ContDiff ℝ ∞ b →
              ContDiff ℝ ∞ eV → ContDiff ℝ ∞ eG → ContDiff ℝ ∞ u → ContDiff ℝ ∞ h →
              ContDiff ℝ ∞ V → ContDiff ℝ ∞ G →
              (∀ x : Space, V (1, J • x) = 1 +
                ε ^ 2 * (2 * ℓ + 2 * fderiv ℝ H₀.value (1, x) (1, 0)) + eV (J • x)) →
              (∀ x : Space, G (1, J • x) = Gstar + ε ^ 2 * H₀.value (1, x) + eG (J • x)) →
              let δ := ε ^ (1 / 256 : ℝ)
              let ρ := 1 - ε ^ 2 * R₀ + ε ^ 2 * c₀
              let Vlin := fun z : ℝ × Space ↦ V z + (z.1 - 1)
              let Glin := fun z : ℝ × Space ↦ G z - (z.1 - 1) / 2
              let n := m + 2
              (∀ y : UnitSphere, J * sphericalArc y p < r + 2 →
                let x := J • (y : Space)
                Γ x ∈ Icc lo hi ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun z ↦ Γ z - ΓStar) x‖ ≤ M * δ) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j b x‖ ≤ K ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ b z - 1) x‖ ≤ M * ε ^ 2 ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ b z - ρ) x‖ ≤ M * ε ^ 3) ∧
                (∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
                  ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ Vlin z (1, 0))
                    ((1 - t) + t * b x, x)‖ ≤ M * δ ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ Glin z (1, 0))
                    ((1 - t) + t * b x, x)‖ ≤ M * δ) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j eV x‖ ≤ M * (ε ^ 2 * δ) ∧
                  ‖iteratedFDeriv ℝ j eG x‖ ≤ M * (ε ^ 2 * δ)) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ j h x‖ ≤ M)) →
              let Ri (x : Space) := V (b (J • x), J • x) -
                ε ^ 2 * layerRoot (Γ (J • x)) R₀ + ε ^ 3 * u (J • x)
              let Gi (x : Space) := G (b (J • x), J • x) +
                ε ^ 4 * layerPrimitive (Γ (J • x)) R₀ + ε ^ 5 * h (J • x)
              let Rstar := 1 + ε ^ 2 * (R₀ - c₀ - ΓStar - layerRoot ΓStar R₀)
              ∀ (y : UnitSphere) (w : Word), J * sphericalArc y p < r + 2 → w.length ≤ m →
                |scaledAngularWord J w (fun x ↦ Ri x - Rstar) y| ≤ L * ε ^ (2 + 1 / 256 : ℝ) ∧
                |scaledAngularWord J w (fun x ↦
                  -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - A * ε ^ 2) y|
                    ≤ L * ε ^ (2 + 1 / 256 : ℝ) := by
  obtain ⟨HT, hHT, hheat⟩ := exists_round_slow_selected_heat_coefficient_bounds hN hΛ B C hC
  let n := m + 2
  obtain ⟨E, hE, herr⟩ := exists_round_slow_moving_trace_error_jets n R₀ c₀ lo hi K M hlo hK hM
  let T := ((n : ℝ) + 1) ^ n * E
  have hT : 0 ≤ T := by positivity
  let L := HT m + (9 / 4) * T
  refine ⟨L, add_nonneg (hHT m) (mul_nonneg (by norm_num) hT), ?_⟩
  intro ε J d hε hε₁ hd D D₁ a hDD₁ hD₁J aStar P hD henv hcorr H₀ ℓ Gstar f A ΓStar
    hsel hsolve hΓStar p r hp hgap Γ b eV eG u h V G hΓ hΓpos hb heV heG hu hh hV hG
    hVone hGone δ ρ Vlin Glin n' hbudget Ri Gi Rstar y w hy hw
  have hε2δ : ε ^ 2 * δ = ε ^ (2 + 1 / 256 : ℝ) := by
    dsimp only [δ]
    rw [Real.rpow_add hε]
    norm_num
  have hcoeff := hheat hε hε₁ hd hDD₁ hD₁J P hD henv hcorr H₀ hsel hsolve ℓ m w hw y
    (P.packet_gap_of_mem_round_slow_collar hp hgap hy)
  obtain ⟨hbox, hΓjet, hbjet, hslope, hejet, hlayerjet⟩ := hbudget y hy
  let eR := fun z ↦ ((Vlin (b z, z) - Vlin (1, z) + eV z) + (-1 : ℝ) * (b z - ρ)) +
    (-(ε ^ 2)) * (layerRoot (Γ z) R₀ - layerRoot ΓStar R₀) + ε ^ 3 * u z
  let eP := fun z ↦ ((Glin (b z, z) - Glin (1, z) + eG z) + (1 / 2 : ℝ) * (b z - ρ)) +
    ε ^ 4 * layerPrimitive (Γ z) R₀ + ε ^ 5 * h z
  have hjets : ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j eR (J • (y : Space))‖ ≤ E * (ε ^ 2 * δ) ∧
      ‖iteratedFDeriv ℝ j eP (J • (y : Space))‖ ≤ E * (ε ^ 2 * δ) :=
    herr hε hε₁ hΓStar hΓ hΓpos hb heV heG hu hh hV hG _ hbox hΓjet hbjet hslope hejet hlayerjet
  have hroot : ContDiff ℝ ∞ (fun z ↦ layerRoot (Γ z) R₀) := by
    simpa only [Function.comp_def, contDiffOn_univ] using
      (contDiffOn_layer_root_fixed R₀).comp (s := univ) hΓ.contDiffOn (fun z _ ↦ hΓpos z)
  have hprim : ContDiff ℝ ∞ (fun z ↦ layerPrimitive (Γ z) R₀) := by
    simpa only [Function.comp_def, contDiffOn_univ] using
      (contDiffOn_layer_primitive_fixed R₀).comp (s := univ) hΓ.contDiffOn (fun z _ ↦ hΓpos z)
  have hsV : ContDiff ℝ ∞ Vlin := hV.add (contDiff_fst.sub contDiff_const)
  have hsG : ContDiff ℝ ∞ Glin := hG.sub ((contDiff_fst.sub contDiff_const).div_const 2)
  have hsR : ContDiff ℝ ∞ eR :=
    (((((hsV.comp (hb.prodMk contDiff_id)).sub (hsV.comp (contDiff_const.prodMk contDiff_id))).add
      heV).add (contDiff_const.mul (hb.sub contDiff_const))).add
      (contDiff_const.mul (hroot.sub contDiff_const))).add (contDiff_const.mul hu)
  have hsP : ContDiff ℝ ∞ eP :=
    (((((hsG.comp (hb.prodMk contDiff_id)).sub (hsG.comp (contDiff_const.prodMk contDiff_id))).add
      heG).add (contDiff_const.mul (hb.sub contDiff_const))).add
      (contDiff_const.mul hprim)).add (contDiff_const.mul hh)
  have hword (v : Word) (hv : v.length ≤ n) {e : Space → ℝ} (he : ContDiff ℝ ∞ e)
      (hjet : ∀ j ≤ n, ‖iteratedFDeriv ℝ j e (J • (y : Space))‖ ≤ E * (ε ^ 2 * δ)) :
      |scaledAngularWord J v (fun z ↦ e (J • z)) y| ≤ T * (ε ^ 2 * δ) := by
    have hv' : (v.length : ℝ) ≤ n := by exact_mod_cast hv
    have hv₀ : (0 : ℝ) ≤ (v.length : ℝ) + 1 := by positivity
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hpw : ((v.length : ℝ) + 1) ^ v.length ≤ ((n : ℝ) + 1) ^ n :=
      (pow_le_pow_left₀ hv₀ (add_le_add hv' le_rfl) _).trans (pow_le_pow_right₀ hn₁ hv)
    calc
      _ ≤ ((v.length : ℝ) + 1) ^ v.length * (E * (ε ^ 2 * δ)) :=
        abs_scaledAngularWord_physical_pullback_le P.radius_ge_one he y v
          (fun j hj ↦ hjet j (hj.trans hv))
      _ ≤ ((n : ℝ) + 1) ^ n * (E * (ε ^ 2 * δ)) :=
        mul_le_mul_of_nonneg_right hpw (mul_nonneg hE (mul_nonneg (sq_nonneg ε)
          (Real.rpow_nonneg hε.le _)))
      _ = T * (ε ^ 2 * δ) := by rw [mul_assoc]
  let Q (z : Space) := (2 * ℓ + 2 * fderiv ℝ H₀.value (1, z) (1, 0)) + ΓStar
  have ha : a < 1 := sub_lt_self _ (Real.rpow_pos_of_pos hε _)
  have hQ : ContDiff ℝ ∞ Q :=
    (contDiff_const.add (contDiff_const.mul (contDiff_background_velocity ha H₀))).add
      contDiff_const
  have hsJ : ContDiff ℝ ∞ (fun x : Space ↦ J • x) := contDiff_id.const_smul J
  have hRi : Ri = (fun x ↦ Rstar + ε ^ 2 * Q x + eR (J • x)) := by
    funext x
    dsimp only [Ri, Rstar, Q, eR, Vlin, ρ]
    rw [hVone]
    ring
  have hGi : Gi = (fun x ↦ (Gstar + (ρ - 1) / 2) + ε ^ 2 * H₀.value (1, x) + eP (J • x)) := by
    funext x
    dsimp only [Gi, eP, Glin]
    rw [hGone]
    ring
  have hout := round_slow_cutoff_word_bounds_of_trace_errors
    (ε := ε) (Rstar := Rstar) (Gstar := Gstar + (ρ - 1) / 2)
    (zero_lt_one.trans_le P.radius_ge_one) y w hw hQ
    (contDiff_background_slice ha H₀) (hsR.comp hsJ) (hsP.comp hsJ)
    hcoeff.1 hcoeff.2
    (hword w (by omega) hsR (fun j hj ↦ (hjets j hj).1))
    (fun v hv ↦ hword v hv hsP (fun j hj ↦ (hjets j hj).2))
  rw [hRi, hGi, ← hε2δ]
  have hεδ : 0 ≤ ε ^ 2 * δ := by positivity
  refine ⟨hout.1.trans ?_, hout.2.trans ?_⟩
  · calc
      _ = (HT m + T) * (ε ^ 2 * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (le_mul_of_one_le_left hT (by norm_num : (1 : ℝ) ≤ 9 / 4))) hεδ
  · exact le_of_eq (by dsimp only [L]; ring)

end NLW
