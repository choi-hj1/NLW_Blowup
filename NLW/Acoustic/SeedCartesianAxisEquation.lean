module

public import NLW.Acoustic.InteriorCartesianLinearization
public import NLW.Acoustic.SeedChirpContractionBounds
import NLW.Acoustic.SeedRadialTrialJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The centered Cartesian seed equation

Affine clock differentiation gives the actual correction jets in a smooth
hyperbolic frame. At the pole the connection vanishes, and the normalized
chirp source is retained in the uncut equation.
-/

public section

open ContinuousLinearMap Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "ProfilePoint" => (ℝ × ℝ) × Space
local notation "dt" => ((1, 0) : ST)

/-- The Hessian of the centered lift is the pullback by the linear part of
the clock map, which rescales time and keeps the spatial direction fixed. -/
theorem fderiv_fderiv_acousticCenteredTorusLift
    {Ω Θ : ℝ × ℝ} {ε a : ℝ} {x : Space} {f : ProfilePoint → ℝ}
    (hf : ContDiffAt ℝ 2 f (Θ, x)) (u v : ST) :
    fderiv ℝ (fderiv ℝ (acousticCenteredTorusLift Ω Θ ε a f)) (a, x) u v =
      fderiv ℝ (fderiv ℝ f) (Θ, x) ((u.1 / ε) • Ω, u.2) ((v.1 / ε) • Ω, v.2) := by
  let A : ST →L[ℝ] ProfilePoint :=
    ((ε⁻¹ • ContinuousLinearMap.fst ℝ ℝ Space).smulRight Ω).prod
      (ContinuousLinearMap.snd ℝ ℝ Space)
  let T : ST → ProfilePoint := fun q ↦ (Θ, (0 : Space)) + A (q - (a, 0))
  have hA (q : ST) : A q = ((q.1 / ε) • Ω, q.2) := by
    simp only [A, ContinuousLinearMap.prod_apply, smulRight_apply, smul_apply, coe_fst',
      coe_snd', smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hT : T (a, x) = (Θ, x) := by
    simp only [T, Prod.mk_sub_mk, hA, sub_self, zero_div, zero_smul, sub_zero,
      Prod.mk_add_mk, add_zero, zero_add]
  have hcomp : acousticCenteredTorusLift Ω Θ ε a f = f ∘ T := by
    funext q
    rcases q with ⟨t, y⟩
    simp only [acousticCenteredTorusLift, Function.comp_apply, T, Prod.mk_sub_mk, hA,
      sub_zero, Prod.mk_add_mk, zero_add]
  have hTd (q : ST) : HasFDerivAt T A q := by
    simpa only [T, ContinuousLinearMap.comp_id, Function.comp_apply, id_eq] using
      ((A.hasFDerivAt (x := q - (a, 0))).comp q
        ((hasFDerivAt_id q).sub_const (a, 0))).const_add (Θ, (0 : Space))
  have hnear : fderiv ℝ (f ∘ T) =ᶠ[𝓝 (a, x)]
      fun q ↦ (fderiv ℝ f (T q)).comp A := by
    rw [← hT] at hf
    filter_upwards [(hTd (a, x)).continuousAt.eventually (hf.eventually (by simp))]
      with q hq
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp q (hTd q)).fderiv
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiableAt_one
  rw [← hT] at hd
  let P := (ContinuousLinearMap.compL ℝ ST ProfilePoint ℝ).flip A
  have h := P.hasFDerivAt.comp (a, x) (hd.hasFDerivAt.comp (a, x) (hTd (a, x)))
  change HasFDerivAt (fun q ↦ (fderiv ℝ f (T q)).comp A) _ (a, x) at h
  rw [hcomp, hnear.fderiv_eq, h.fderiv]
  simp only [P, ContinuousLinearMap.comp_apply, flip_apply, compL_apply, hT, hA]

/-- The covariant second jet of the real correction at the pole, in angle
and space derivatives of the torus profile. The spatial first jet is unrestricted. -/
theorem acousticInteriorCartesianSecond_centeredTorusLift_axis
    (e : OrthonormalBasis (Fin 3) ℝ Space) {Ω Θ : ℝ × ℝ} {ε a : ℝ}
    {f : ProfilePoint → ℝ} (hf : ContDiffAt ℝ 2 f (Θ, 0)) :
    let H := fderiv ℝ (fderiv ℝ f) (Θ, 0)
    acousticInteriorCartesianSecond e (acousticCenteredTorusLift Ω Θ ε a f) (a, 0) =
      (fun i j ↦ H (0, e i) (0, e j),
        fun i ↦ H (ε⁻¹ • Ω, 0) (0, e i), H (ε⁻¹ • Ω, 0) (ε⁻¹ • Ω, 0)) := by
  simp only [acousticInteriorCartesianSecond_axis, fderiv_fderiv_acousticCenteredTorusLift hf,
    zero_div, zero_smul, one_div]

/-- Cartesian first jets of the entire affine profile segment. -/
theorem acousticInteriorCartesianFirst_seed_segment
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g u : ST → ℝ} {z : ST}
    (hg : DifferentiableAt ℝ g z) (hu : DifferentiableAt ℝ u z) (c t : ℝ) :
    acousticInteriorCartesianFirst e (fun q ↦ g q + (t * c) * u q) z =
      seedJetSegment (acousticInteriorCartesianFirst e g z)
        (acousticInteriorCartesianFirst e u z) c t := by
  simp only [acousticInteriorCartesianFirst, seedJetSegment,
    fderiv_fun_add hg (hu.const_mul _), fderiv_const_mul hu, add_apply, smul_apply,
    Prod.mk_add_mk, Prod.smul_mk, smul_smul]
  rfl

private theorem fderiv_fderiv_seed_affine {g u : ST → ℝ} {z : ST}
    (hg : ContDiffAt ℝ 2 g z) (hu : ContDiffAt ℝ 2 u z) (c : ℝ) :
    fderiv ℝ (fderiv ℝ (fun q ↦ g q + c * u q)) z =
      fderiv ℝ (fderiv ℝ g) z + c • fderiv ℝ (fderiv ℝ u) z := by
  have h : fderiv ℝ (fun q ↦ g q + c * u q) =ᶠ[𝓝 z]
      fun q ↦ fderiv ℝ g q + c • fderiv ℝ u q := by
    filter_upwards [hg.eventually (by simp), hu.eventually (by simp)] with q hgq huq
    have hg' := hgq.differentiableAt (by simp)
    have hu' := huq.differentiableAt (by simp)
    rw [fderiv_fun_add hg' (hu'.const_mul c), fderiv_const_mul hu']
  rw [h.fderiv_eq]
  change fderiv ℝ (fun q ↦ fderiv ℝ g q + (c • fderiv ℝ u) q) z = _
  rw [fderiv_fun_add (hg.fderiv_right (m := 1) le_rfl).differentiableAt_one
    ((hu.fderiv_right (m := 1) le_rfl).differentiableAt_one.const_smul c),
    fderiv_const_smul (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one]

/-- Covariant Cartesian second jets add under the affine seed correction. -/
theorem acousticInteriorCartesianSecond_seed_add
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g u : ST → ℝ} {z : ST}
    (hg : ContDiffAt ℝ 2 g z) (hu : ContDiffAt ℝ 2 u z) (c : ℝ) :
    acousticInteriorCartesianSecond e (fun q ↦ g q + c * u q) z =
      acousticInteriorCartesianSecond e g z + c • acousticInteriorCartesianSecond e u z := by
  have hg' := hg.differentiableAt (by simp)
  have hu' := hu.differentiableAt (by simp)
  simp only [acousticInteriorCartesianSecond, fderiv_fderiv_seed_affine hg hu,
    fderiv_fun_add hg' (hu'.const_mul _), fderiv_const_mul hu', add_apply, smul_apply,
    Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  congr 1
  funext i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The temporal and spatial physical first-jet bounds transfer from the
angle derivative and the intrinsic hyperbolic dual gradient of the correction. -/
theorem acousticInteriorCartesianFirst_centeredTorusLift_bounds
    (e : OrthonormalBasis (Fin 3) ℝ Space) {Ω Θ : ℝ × ℝ} {ε a B : ℝ} {x : Space}
    {f : ProfilePoint → ℝ} (hf : ContDiffAt ℝ 1 f (Θ, x))
    (hB : 0 ≤ B) (ht : |fderiv ℝ f (Θ, x) (ε⁻¹ • Ω, 0)| ≤ B)
    (hs : ‖hyperboloidDualVector x (gradient (fun y ↦ f (Θ, y)) x)‖ ≤ B) :
    let v := acousticInteriorCartesianFirst e (acousticCenteredTorusLift Ω Θ ε a f) (a, x)
    |v.1| ≤ B ∧ ∑ i, v.2 i ^ 2 ≤ B ^ 2 := by
  let u := acousticCenteredTorusLift Ω Θ ε a f
  have hu : DifferentiableAt ℝ u (a, x) :=
    (contDiffAt_acousticCenteredTorusLift (n := 1) hf).differentiableAt_one
  have he : (fun y ↦ u (a, y)) = fun y ↦ f (Θ, y) := by
    funext y
    simp only [u, acousticCenteredTorusLift, sub_self, zero_div, zero_smul, add_zero]
  have h := seedSpacelike_acousticInteriorCartesianFirst_eq_dual e hu
  rw [he] at h
  refine ⟨?_, ?_⟩
  · rw [acousticInteriorCartesianFirst_centeredTorusLift e hf.differentiableAt_one]
    exact ht
  · change 1 - (∑ i, (acousticInteriorCartesianFirst e u (a, x)).2 i ^ 2) =
        1 - ‖hyperboloidDualVector x (gradient (fun y ↦ f (Θ, y)) x)‖ ^ 2 at h
    rw [sub_right_inj] at h
    rw [h]
    exact (sq_le_sq₀ (norm_nonneg _) hB).2 hs

/-- Along the seed segment the physical slope and the normalized gap both
stay positive under the Cartesian first-jet budgets. -/
theorem seed_cartesian_segment_positive_denominators
    {p v : SeedFirstJet 3} {α ε B κ w₀ t : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B) (hκ : 0 < κ) (hwpos : 0 < w₀)
    (hw : w₀ ≤ seedSlope p) (hW : κ * α ≤ seedSpacelike p)
    (htime : |v.1| ≤ B) (hspace : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hsmall : ε * B ≤ κ / 3) (hbudget : α * ε * B ≤ min w₀ 2)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let q := seedJetSegment p v (α * ε / 2) t
    0 < seedSlope q ∧ 0 < seedSpacelike q / seedSpacelike p ∧ 0 < seedSpacelike q := by
  obtain ⟨hs, hg⟩ := seed_normalized_gap_lower_bounds hα hε hB hκ hw hW
    htime hspace hsmall hbudget ht
  have hbase := (mul_pos hκ hα).trans_le hW
  have hratio := (show (0 : ℝ) < 1 / 2 by norm_num).trans_le hg
  exact ⟨(half_pos hwpos).trans_le hs, hratio, (div_pos_iff_of_pos_right hbase).1 hratio⟩

private theorem seed_cartesian_chirp_budgets
    {α ε B κ w₀ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B)
    (hsmall : ε * B ≤ κ / 3) (hbudget : α * ε * B ≤ min w₀ 2) :
    |α * ε / 2| * B ≤ w₀ / 2 ∧
      2 * (|α * ε / 2| * B) + (|α * ε / 2| * B) ^ 2 ≤ (κ * α) / 2 := by
  rw [abs_of_pos (half_pos (mul_pos hα hε))]
  have hw : α * ε * B ≤ w₀ := hbudget.trans (min_le_left _ _)
  have h₂ : α * ε * B ≤ 2 := hbudget.trans (min_le_right _ _)
  have hs := mul_le_mul_of_nonneg_left hsmall hα.le
  have h₁ : α * ε / 2 * B ≤ 1 := by linarith only [h₂]
  have hn : 0 ≤ α * ε / 2 * B := mul_nonneg (half_pos (mul_pos hα hε)).le hB
  have hsq : (α * ε / 2 * B) ^ 2 ≤ α * ε / 2 * B := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right h₁ hn
  constructor
  · linarith only [hw]
  · linarith only [hsq, hs]

/-- The actual Cartesian seed correction has the prescribed cutoff source
and cutoff normalized difference in the smooth frame. -/
theorem interior_seed_cartesian_chirp_cutoff_terms
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g u : ST → ℝ} {z : ST}
    {α ε δ B κ w₀ χs χo : ℝ}
    (hg : ContDiffAt ℝ 2 g z) (hu : ContDiffAt ℝ 2 u z)
    (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B) (hκ : 0 < κ) (hwpos : 0 < w₀)
    (hw : w₀ ≤ seedSlope (acousticInteriorCartesianFirst e g z))
    (hW : κ * α ≤ seedSpacelike (acousticInteriorCartesianFirst e g z))
    (htime : |(acousticInteriorCartesianFirst e u z).1| ≤ B)
    (hspace : ∑ i, (acousticInteriorCartesianFirst e u z).2 i ^ 2 ≤ B ^ 2)
    (hsmall : ε * B ≤ κ / 3) (hbudget : α * ε * B ≤ min w₀ 2) :
    let c := α * ε / 2
    let p := acousticInteriorCartesianFirst e g z
    let v := acousticInteriorCartesianFirst e u z
    let H := acousticInteriorCartesianSecond e g z
    let K := acousticInteriorCartesianSecond e u z
    let G := fun q ↦ g q + c * u q
    χs * (-acousticInteriorResidual α δ p H / c) =
        χs * (-seedResidual α p H / c) +
          seedChirpSource (interiorSeedChirp α) δ (χs / c) p ∧
    χo * ((acousticInteriorResidual α δ (acousticInteriorCartesianFirst e G z)
        (acousticInteriorCartesianSecond e G z) - acousticInteriorResidual α δ p H) / c) =
      χo * seedTrialOperator α c p v v H K +
        seedChirpCoefficient (interiorSeedChirp α) c δ χo p v v := by
  intro c p v H K G
  obtain ⟨hbw, hbW⟩ := seed_cartesian_chirp_budgets hα hε hB hsmall hbudget
  obtain ⟨hs, ho⟩ := interior_seed_chirp_cutoff_terms (δ := δ) (χs := χs) (χo := χo)
      H K (half_pos (mul_pos hα hε)).ne' hw hW hwpos (mul_pos hκ hα)
      hB htime hspace hbw hbW
  have hfirst : acousticInteriorCartesianFirst e G z = seedJetSegment p v c 1 := by
    simpa only [one_mul] using acousticInteriorCartesianFirst_seed_segment e
      (hg.differentiableAt (by simp)) (hu.differentiableAt (by simp)) c 1
  exact ⟨hs, by rw [hfirst, acousticInteriorCartesianSecond_seed_add e hg hu c]; exact ho⟩

/-- Even where the undamped radial base residual vanishes at the pole,
the cutoff source contains the normalized first-jet chirp. -/
theorem interior_seed_cartesian_chirp_source_axis_of_residual_zero
    (e : OrthonormalBasis (Fin 3) ℝ Space) (g : ST → ℝ) (α ε δ χs a : ℝ)
    (hzero : seedResidual α (acousticInteriorCartesianFirst e g (a, 0))
      (acousticInteriorCartesianSecond e g (a, 0)) = 0) :
    let p := acousticInteriorCartesianFirst e g (a, 0)
    χs * (-acousticInteriorResidual α δ p (acousticInteriorCartesianSecond e g (a, 0)) /
        (α * ε / 2)) =
      -δ * (χs / (α * ε / 2)) * ((1 + 2 * α) * (seedSpacelike p / seedSlope p)) := by
  intro p
  rw [interior_seed_chirp_source_eq, hzero]
  simp only [neg_zero, zero_div, mul_zero, zero_add, seedChirpSource, interiorSeedChirp,
    smul_eq_mul]
  ring

/-- At the pole, the actual cutoff normalized difference uses the Hessian
of the torus profile in the angle and spatial directions. When the base
undamped residual vanishes, the source is exactly the normalized chirp. -/
theorem interior_seed_centeredTorusLift_chirp_cutoff_terms_axis
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ} {f : ProfilePoint → ℝ}
    {Ω Θ : ℝ × ℝ} {α ε δ a B κ w₀ χs χo : ℝ}
    (hg : ContDiffAt ℝ 2 g (a, 0)) (hf : ContDiffAt ℝ 2 f (Θ, 0))
    (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B) (hκ : 0 < κ) (hwpos : 0 < w₀)
    (hw : w₀ ≤ seedSlope (acousticInteriorCartesianFirst e g (a, 0)))
    (hW : κ * α ≤ seedSpacelike (acousticInteriorCartesianFirst e g (a, 0)))
    (ht : |fderiv ℝ f (Θ, 0) (ε⁻¹ • Ω, 0)| ≤ B)
    (hs : ‖hyperboloidDualVector 0 (gradient (fun x ↦ f (Θ, x)) 0)‖ ≤ B)
    (hsmall : ε * B ≤ κ / 3) (hbudget : α * ε * B ≤ min w₀ 2)
    (hzero : seedResidual α (acousticInteriorCartesianFirst e g (a, 0))
      (acousticInteriorCartesianSecond e g (a, 0)) = 0) :
    let c := α * ε / 2
    let u := acousticCenteredTorusLift Ω Θ ε a f
    let p := acousticInteriorCartesianFirst e g (a, 0)
    let v := acousticInteriorCartesianFirst e u (a, 0)
    let H := acousticInteriorCartesianSecond e g (a, 0)
    let J := fderiv ℝ (fderiv ℝ f) (Θ, 0)
    let K : SeedHessianJet 3 :=
      (fun i j ↦ J (0, e i) (0, e j),
        fun i ↦ J (ε⁻¹ • Ω, 0) (0, e i), J (ε⁻¹ • Ω, 0) (ε⁻¹ • Ω, 0))
    let G := fun q ↦ g q + c * u q
    χs * (-acousticInteriorResidual α δ p H / c) =
        -δ * (χs / c) * ((1 + 2 * α) * (seedSpacelike p / seedSlope p)) ∧
    χo * ((acousticInteriorResidual α δ (acousticInteriorCartesianFirst e G (a, 0))
        (acousticInteriorCartesianSecond e G (a, 0)) - acousticInteriorResidual α δ p H) / c) =
      χo * seedTrialOperator α c p v v H K +
        seedChirpCoefficient (interiorSeedChirp α) c δ χo p v v := by
  intro c u p v H J K G
  have hu : ContDiffAt ℝ 2 u (a, 0) := contDiffAt_acousticCenteredTorusLift hf
  have hv := acousticInteriorCartesianFirst_centeredTorusLift_bounds (a := a) e
    (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)) hB ht hs
  have hcut := (interior_seed_cartesian_chirp_cutoff_terms (δ := δ) (χs := χs)
    (χo := χo) e hg hu hα hε hB hκ hwpos hw hW hv.1 hv.2 hsmall hbudget).2
  refine ⟨interior_seed_cartesian_chirp_source_axis_of_residual_zero e g α ε δ χs a hzero, ?_⟩
  have hK : acousticInteriorCartesianSecond e u (a, 0) = K :=
    acousticInteriorCartesianSecond_centeredTorusLift_axis (Ω := Ω) (ε := ε) (a := a) e hf
  rw [hK] at hcut
  exact hcut

/-- On any centered orbit the uncut fixed-point equation is equivalent to
the physical graph equation. The trial jets and graph operator may use
different orthonormal frames. The equivalence holds at the pole. -/
theorem interior_seed_centeredTorusLift_uncut_iff
    (e b : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ} {f : ProfilePoint → ℝ}
    {Ω Θ : ℝ × ℝ} {y : Space} {α ε δ L a B κ w₀ : ℝ}
    (hr : ‖y‖ < 1) (hα : 0 < α) (hε : 0 < ε) (hL : 0 < L) (hLam : α * L < 1)
    (hB : 0 ≤ B) (hκ : 0 < κ) (hwpos : 0 < w₀)
    (hg : ContDiffAt ℝ 2 g (a, similarityToHyperboloid y))
    (hf : ContDiffAt ℝ 2 f (Θ, similarityToHyperboloid y))
    (hw : w₀ ≤ seedSlope (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y)))
    (hW : κ * α ≤ seedSpacelike
      (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y)))
    (ht : |fderiv ℝ f (Θ, similarityToHyperboloid y) (ε⁻¹ • Ω, 0)| ≤ B)
    (hs : ‖hyperboloidDualVector (similarityToHyperboloid y)
      (gradient (fun x ↦ f (Θ, x)) (similarityToHyperboloid y))‖ ≤ B)
    (hsmall : ε * B ≤ κ / 3) (hbudget : α * ε * B ≤ min w₀ 2) :
    let z := (a, similarityToHyperboloid y)
    let c := α * ε / 2
    let u := acousticCenteredTorusLift Ω Θ ε a f
    let p := acousticInteriorCartesianFirst e g z
    let v := acousticInteriorCartesianFirst e u z
    let H := acousticInteriorCartesianSecond e g z
    let K := acousticInteriorCartesianSecond e u z
    let G := fun q ↦ g q + c * u q
    seedTrialOperator α c p v v H K +
      seedChirpCoefficient (interiorSeedChirp α) c δ 1 p v v =
      -seedResidual α p H / c + seedChirpSource (interiorSeedChirp α) δ (1 / c) p ↔
    graphTrialAcoustic α δ (fun q : ST × ℝ ↦ interiorSimilarityGraph G q.1) ((a, y), 0) = 0 := by
  intro z c u p v H K G
  have hu : ContDiffAt ℝ 2 u z := contDiffAt_acousticCenteredTorusLift hf
  have hG : ContDiffAt ℝ 2 G z := hg.add (contDiffAt_const.mul hu)
  have hv := acousticInteriorCartesianFirst_centeredTorusLift_bounds (a := a) e
    (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)) hB ht hs
  have htime : |v.1| ≤ B := hv.1
  have hspace : ∑ i, v.2 i ^ 2 ≤ B ^ 2 := hv.2
  obtain ⟨hsource, hoperator⟩ := interior_seed_cartesian_chirp_cutoff_terms
    (δ := δ) (χs := 1) (χo := 1) e hg hu hα hε hB hκ hwpos hw hW htime hspace hsmall hbudget
  simp only [one_mul] at hsource hoperator
  rw [← hsource]
  have hiff := seed_chirp_fixedPoint_residual_zero_iff (half_pos (mul_pos hα hε)).ne' hoperator
  refine hiff.trans ?_
  have hfirst : acousticInteriorCartesianFirst e G z = seedJetSegment p v c 1 := by
    simpa only [one_mul] using acousticInteriorCartesianFirst_seed_segment e
      (hg.differentiableAt (by simp)) (hu.differentiableAt (by simp)) c 1
  obtain ⟨hwG, _, hWG⟩ := seed_cartesian_segment_positive_denominators hα hε hB hκ hwpos
    hw hW htime hspace hsmall hbudget (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  rw [← hfirst] at hwG hWG
  have hwb : 0 < seedSlope (acousticInteriorCartesianFirst b G z) := hwG
  have hWb : 0 < seedSpacelike (acousticInteriorCartesianFirst b G z) := by
    have hd := hG.differentiableAt (by simp)
    rw [seedSpacelike_acousticInteriorCartesianFirst_eq_dual b hd,
      ← seedSpacelike_acousticInteriorCartesianFirst_eq_dual e hd]
    exact hWG
  rw [graphTrialAcoustic_eq_interiorCartesianPhaseOperator hα hL hLam b hr hG hwb hWb,
    acousticInteriorCartesianPhaseOperator, mul_eq_zero_iff_left (div_pos hwb hWb).ne',
    acousticInteriorResidual_cartesian_basis_eq α δ e b G z]

end NLW
