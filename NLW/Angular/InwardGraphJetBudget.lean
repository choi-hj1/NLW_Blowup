module

public import NLW.Angular.InwardPhysicalTrace
public import NLW.Angular.InwardPhysicalScale
public import NLW.Angular.NormalExtension
public import NLW.Angular.InwardRadialReplacement
public import NLW.Angular.InwardScaledTransfer

import all NLW.Angular.InwardSpherePatch
import NLW.Angular.JointJetBound
import all NLW.Angular.NormalExtension
import NLW.Angular.TaperSeparation
import NLW.Angular.TaperJets
import NLW.Radial.ScaleLimit

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

/-! # Polynomial jets of the physical inward graph

All spatial directions in the estimates are measured at the physical radius.
The slow term uses its canonical normal extension, which has the same
restriction to the sphere as the slow term in the patch.
-/

public section

open Set Filter
open scoped ContDiff Topology BigOperators

namespace NLW

private theorem ordered_sum_jet_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (I : Finset ι)
    (F : ι → E → ℝ) (c : ι → ℝ) (hc : ∀ j ∈ I, |c j| ≤ 1)
    (hf : ∀ j ∈ I, ContDiffOn ℝ ∞ (F j) s) (k : ℕ) (B : ℝ)
    (hb : ∀ j ∈ I, ‖iteratedFDerivWithin ℝ k (F j) s x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ k (fun z ↦ ∑ j ∈ I, c j * F j z) s x‖ ≤ I.card * B := by
  rw [iteratedFDerivWithin_fun_sum_apply hs hx (fun j hj ↦
    ((contDiffOn_const.mul (hf j hj)) x hx).of_le (by simp))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ B) (fun j hj ↦ ?_)).trans ?_)
  · change ‖iteratedFDerivWithin ℝ k (c j • F j) s x‖ ≤ B
    rw [iteratedFDerivWithin_const_smul_apply ((hf j hj x hx).of_le (by simp)) hs hx,
      norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc j hj)).trans (hb j hj)
  · rw [Finset.sum_const, nsmul_eq_mul]

private theorem cutoff_mul_jet_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    {χ U : E → ℝ} (hχ : ContDiffOn ℝ ∞ χ s) (hU : ContDiffOn ℝ ∞ U s)
    {k : ℕ} {A B : ℝ} (hA : 0 ≤ A)
    (hc : ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j χ s x‖ ≤ A)
    (hb : ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j U s x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ k (fun z ↦ χ z * U z) s x‖ ≤ (2 : ℝ) ^ k * A * B := by
  refine (norm_iteratedFDerivWithin_mul_le hχ hU hs hx (by simp)).trans ?_
  have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [← hsum]
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj ↦ mul_le_mul
    (mul_le_mul_of_nonneg_left (hc j (Finset.mem_range_succ_iff.mp hj)) (Nat.cast_nonneg _))
    (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA)

/-- Convert physical position to the unit label while keeping radial and torus coordinates. -/
@[expose] noncomputable def inwardGraphUnitCoordinates (J : ℝ) (z : InwardSpherePoint) : InwardSpherePoint :=
  (z.1, J⁻¹ • z.2.1, z.2.2)

private theorem contDiff_inwardGraphUnitCoordinates (J : ℝ) :
    ContDiff ℝ ∞ (inwardGraphUnitCoordinates J) := by
  unfold inwardGraphUnitCoordinates
  fun_prop

private noncomputable def physicalCutoff {D : ℝ} (hD : 0 < D) (c : Space)
    (z : InwardSpherePoint) : ℝ :=
  radialCutoff (show 0 < 3 * D by positivity) (show 3 * D < 4 * D by linarith)
    (z.2.1 - c)

private theorem contDiff_physicalCutoff {D : ℝ} (hD : 0 < D) (c : Space) :
    ContDiff ℝ ∞ (physicalCutoff hD c) :=
  (contDiff_radialCutoff _ _).comp (by fun_prop)

private theorem exists_physicalCutoff_jet_bound (n : ℕ) :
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
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_inwardSphereDomain a)
    ((contDiff_physicalCutoff hD₀ c).contDiffAt.of_le (by simp)) hz]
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

private theorem physicalPhaseCost_le {ε μ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    inwardSpherePhaseCost 1 (μ / ε) ε ≤ (1 + |μ|) * ε⁻¹ := by
  have hI : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hI₀ := inv_nonneg.mpr hε.le
  unfold inwardSpherePhaseCost
  simp only [abs_one, mul_one, abs_of_nonneg hI₀, abs_div, abs_of_pos hε]
  rw [add_mul, one_mul, div_eq_mul_inv]
  have h : ε⁻¹ ≤ ε⁻¹ + |μ| * ε⁻¹ := le_add_of_nonneg_right (by positivity)
  exact max_le (max_le (hI.trans h) h)
    (max_le (hI.trans h) (add_le_add_left hI _))

namespace InwardSequenceStage

variable {a aStar J D d : ℝ} {N Λ : ℕ}
  (P : InwardPacketData N Λ aStar J D d)
  (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))

/-- The slow history term extended normally and evaluated at physical positions. -/
@[expose] noncomputable def physicalSlow (r : ℕ) (ε : ℝ) (z : InwardSpherePoint) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
    sphereJointNormalExtension (fun t (y : UnitSphere) ↦ (S.slow () j).value (t, y))
      (z.1, J⁻¹ • z.2.1)

/-- The existing chart patch in physical coordinates, with the canonical
normal extension for its slow part. -/
@[expose] noncomputable def physicalCorrection (A : IncidentLabels N Λ)
    (r : ℕ) (ε : ℝ) (z : InwardSpherePoint) : ℝ :=
  S.physicalSlow P r ε z +
    (S.sphereCorrection P A r ε (inwardGraphUnitCoordinates J z) -
      S.sphereSlow P r ε (inwardGraphUnitCoordinates J z))

/-- On the physical sphere this correction is the original spherical patch. -/
theorem physicalCorrection_smul (A : IncidentLabels N Λ) (r : ℕ) (ε t : ℝ)
    (x : UnitSphere) (θ : ℝ × ℝ) :
    S.physicalCorrection P A r ε (t, J • (x : Space), θ) =
      S.sphereCorrection P A r ε (t, (x : Space), θ) := by
  have hJ : J ≠ 0 := (zero_lt_one.trans_le P.radius_ge_one).ne'
  simp only [physicalCorrection, physicalSlow, inwardGraphUnitCoordinates, smul_smul,
    inv_mul_cancel₀ hJ, one_smul, sphereJointNormalExtension_coe, sphereSlow]
  ring

private theorem contDiffOn_physicalSlow (r : ℕ) (ε : ℝ) :
    ContDiffOn ℝ ∞ (S.physicalSlow P r ε) (inwardSphereDomain a) := by
  apply ContDiffOn.sum
  intro j _
  apply contDiffOn_const.mul
  exact (contDiffOn_sphereJointNormalExtension (S.slow () j).smooth
    (fun _ _ _ ↦ rfl)).comp (by fun_prop) (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)

/-- Smooth history coefficients give a jointly smooth physical correction on the closed slab. -/
theorem contDiffOn_physicalCorrection (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ)
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) :
    ContDiffOn ℝ ∞ (S.physicalCorrection P A r ε) (inwardSphereDomain a) := by
  have hm : MapsTo (inwardGraphUnitCoordinates J) (inwardSphereDomain a) (inwardSphereDomain a) :=
    fun _ hz ↦ ⟨hz.1, mem_univ _⟩
  have hp : ContDiffOn ℝ ∞ (S.sphereCorrection P A r ε) (inwardSphereDomain a) :=
    (S.contDiffOn_sphereSlow P r ε).add (ContDiffOn.sum fun k _ ↦
      S.contDiffOn_sphereTaperedFast P A r ε k (hF k))
  exact (S.contDiffOn_physicalSlow P r ε).add
    ((hp.sub (S.contDiffOn_sphereSlow P r ε)).comp (contDiff_inwardGraphUnitCoordinates J).contDiffOn hm)

private theorem sphereTaperedFast_inwardGraphUnitCoordinates_eq (A : IncidentLabels N Λ)
    (r : ℕ) (ε : ℝ) (k : Fin P.count) (hD : 0 < D) :
    S.sphereTaperedFast P A r ε k ∘ inwardGraphUnitCoordinates J =
      fun z ↦ physicalCutoff hD (J • (P.centers k : Space)) z *
        ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) *
          inwardSphereFastCoefficient (S.fast () k j) A.d (P.centers k) 1
            ((Λ : ℝ) / A.P / ε) ε z := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  funext z
  simp only [Function.comp_apply]
  unfold sphereTaperedFast sphereChartFast inwardGraphUnitCoordinates
    physicalCutoff inwardSphereFastCoefficient
  simp only [one_smul, smul_smul, mul_inv_cancel₀ hJ.ne']
  rw [← radialCutoff_packet_scale hJ hD (by positivity) (by linarith) P.taper_pos P.taper_lt,
    smul_sub, smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]

private theorem contDiff_normalExtension_time_slice {a t : ℝ} (ht : a ≤ t)
    (G : InwardSmoothBackground a) (m : ℕ) :
    ContDiff ℝ ∞ (fun y : Space ↦ iteratedDerivWithin m
      (fun s ↦ sphereJointNormalExtension (fun q (x : UnitSphere) ↦ G.value (q, x))
        (s, y)) (Ici a) t) := by
  let u : ℝ → UnitSphere → ℝ := fun q x ↦ G.value (q, x)
  have hG : ContDiffOn ℝ ∞ (sphereJointNormalExtension u) (Ici a ×ˢ univ) :=
    contDiffOn_sphereJointNormalExtension G.smooth (fun _ _ _ ↦ rfl)
  let f : Space → ℝ × Space := fun y ↦ (t, y)
  have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk contDiff_id
  have hm : ∀ y, f y ∈ Ici a ×ˢ (univ : Set Space) := fun y ↦ ⟨ht, mem_univ y⟩
  have hslice : ContDiff ℝ ∞ (timeJet a (sphereJointNormalExtension u) m ∘ f) :=
    (contDiffOn_timeJet hG m).comp_contDiff hf hm
  have he : (fun y : Space ↦ iteratedDerivWithin m
      (fun s ↦ sphereJointNormalExtension u (s, y)) (Ici a) t) =
      timeJet a (sphereJointNormalExtension u) m ∘ f :=
    funext fun y ↦ (timeJet_eq hG m ht y).symm
  rw [he]
  exact hslice

private theorem exists_physicalSlow_jet_bound (n : ℕ) :
    ∃ T ≥ (0 : ℝ), ∀ {a aStar J D d : ℝ} {N Λ : ℕ}
      (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {B : ℝ} (_hB : 0 ≤ B) (r : ℕ) (ε : ℝ) (_hε : |ε| ≤ 1),
      (∀ j ≤ r, ∀ m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
        ∀ t ≥ a, ∀ y : UnitSphere, |scaledSphereWord J w
          (fun x ↦ iteratedDerivWithin m (fun s ↦ (S.slow () j).value (s, x)) (Ici a) t) y| ≤ B) →
      ∀ k ≤ n, ∀ t ≥ a, ∀ (x : UnitSphere) (θ : ℝ × ℝ),
        ‖iteratedFDerivWithin ℝ k (S.physicalSlow P r ε) (inwardSphereDomain a)
          (t, J • (x : Space), θ)‖ ≤ (r + 1 : ℝ) * T * B := by
  classical
  choose C hC hbound using exists_norm_iteratedFDeriv_iteratedDerivWithin_sphereJointNormalExtension_le
  let T := (2 : ℝ) ^ n * ∑ i ∈ Finset.range (n + 1), C i
  have hT : 0 ≤ T := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hC k)
  refine ⟨T, hT, ?_⟩
  intro a aStar J D d N Λ P S B hB r ε hε hb k hk t ht x θ
  let z : InwardSpherePoint := (t, J • (x : Space), θ)
  have hz : z ∈ inwardSphereDomain a := ⟨ht, mem_univ _⟩
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  let L : (Space × (ℝ × ℝ)) →L[ℝ] Space := J⁻¹ • ContinuousLinearMap.fst ℝ Space _
  have hL : ‖L‖ ≤ J⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le)]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le _ _ _)
  let u (j : ℕ) (s : ℝ) (y : UnitSphere) := (S.slow () j).value (s, y)
  let F (j : ℕ) (p : InwardSpherePoint) := sphereJointNormalExtension (u j) (p.1, L p.2)
  have hF (j : ℕ) : ContDiffOn ℝ ∞ (F j) (inwardSphereDomain a) :=
    (contDiffOn_sphereJointNormalExtension (S.slow () j).smooth (fun _ _ _ ↦ rfl)).comp
      (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)).contDiffOn (fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
  change ‖iteratedFDerivWithin ℝ k (fun p ↦ ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * F j p)
    (inwardSphereDomain a) z‖ ≤ _
  refine (ordered_sum_jet_le (uniqueDiffOn_inwardSphereDomain a) hz _ F _
    (fun j _ ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hε)
    (fun j _ ↦ hF j) k (T * B) (fun j hj ↦ ?_)).trans_eq ?_
  · have hsum : 0 ≤ ∑ l ∈ Finset.range (n + 1), C l := Finset.sum_nonneg fun l _ ↦ hC l
    have hv : L z.2 = (x : Space) := by
      change J⁻¹ • (J • (x : Space)) = _
      rw [smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]
    refine (norm_iteratedFDerivWithin_slab_le_of_mixed isOpen_univ ht (mem_univ z.2)
      k (hF j) (B := (∑ i ∈ Finset.range (n + 1), C i) * B)
      (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hC i) hB)
      (fun m l hml ↦ ?_)).trans ?_
    · let g : Space → ℝ := fun y ↦ iteratedDerivWithin m
        (fun s ↦ sphereJointNormalExtension (u j) (s, y)) (Ici a) t
      have hg : ContDiff ℝ ∞ g := contDiff_normalExtension_time_slice ht (S.slow () j) m
      change ‖iteratedFDeriv ℝ l (g ∘ L) z.2‖ ≤ _
      rw [L.iteratedFDeriv_comp_right hg z.2 (by simp), hv]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hnorm : ‖iteratedFDeriv ℝ l g (x : Space)‖ ≤ C l * B * J ^ l :=
        hbound l P.radius_ge_one (u := u j) (S.slow () j).smooth (fun _ _ _ ↦ rfl) m ht x hB
          (fun w hw ↦ by
            rw [← scaledSphereWord_iteratedDerivWithin_comm (u := u j) (S.slow () j).smooth
              (fun _ _ _ ↦ rfl) m w ht x]
            exact hb j (Finset.mem_range_succ_iff.mp hj) m w (by omega) t ht x)
      calc
        _ ≤ (C l * B * J ^ l) * J⁻¹ ^ l :=
          mul_le_mul hnorm (pow_le_pow_left₀ (norm_nonneg _) hL _)
            (pow_nonneg (norm_nonneg _) _) (mul_nonneg (mul_nonneg (hC l) hB) (pow_nonneg hJ.le _))
        _ = C l * B := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hJ.ne', one_pow, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_range_succ_iff.mpr (by omega))) hB
    · unfold T
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hsum hB)
  · simp only [Finset.card_range, Nat.cast_add, Nat.cast_one, T, mul_assoc]

private theorem physicalFast_coefficient_bound {a ε B : ℝ} (F : SlowProfile a)
    (hF : RapidProfile a univ F.representative) (d : ℕ) (x : UnitSphere) (μ : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 ≤ B) {m n : ℕ} (hm : m ≤ n)
    (z : InwardSpherePoint) (hz : z ∈ inwardSphereDomain a)
    (hb : ∀ l ≤ n, ∀ w ≤ n, F.jetSeminorm l w
      ⟨(z.1, frameProjection x z.2.1), hz.1, mem_univ _⟩ ≤ B) :
    ‖iteratedFDerivWithin ℝ m (inwardSphereFastCoefficient F d x 1 (μ / ε) ε)
      (inwardSphereDomain a) z‖ ≤ ((1 + |μ|) ^ n * (2 : ℝ) ^ n * (3 : ℝ) ^ n) * B * ε⁻¹ ^ n := by
  let q : profileDomain a := ⟨(z.1, frameProjection x z.2.1), hz.1, mem_univ _⟩
  let b (l : ℕ) : ℝ := (m.choose l : ℝ) * (3 : ℝ) ^ (m - l)
  have hb₀ (l : ℕ) : 0 ≤ b l := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have hjet := (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
    F hF d x 1 (μ / ε) ε).2 m z hz
  simp only [one_smul] at hjet
  change _ ≤ ‖inwardSpherePhaseLinear x 1 (μ / ε) ε‖ ^ m *
    (∑ l ∈ Finset.range (m + 1), b l * F.jetSeminorm l (m - l) q) at hjet
  have hInv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hp : ‖inwardSpherePhaseLinear x 1 (μ / ε) ε‖ ^ m ≤ ((1 + |μ|) * ε⁻¹) ^ n :=
    (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_inwardSpherePhaseLinear_le _ _ _ _).trans (physicalPhaseCost_le hε hε₁)) _).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
          (le_add_of_nonneg_right (abs_nonneg _)) hInv) hm)
  have hsum : (∑ l ∈ Finset.range (m + 1), b l * F.jetSeminorm l (m - l) q) ≤
      (2 : ℝ) ^ n * ((3 : ℝ) ^ n * B) := by
    calc
      _ ≤ ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) * ((3 : ℝ) ^ n * B) := by
        apply Finset.sum_le_sum
        intro l hl
        dsimp only [b]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans hm))
          (hb l ((Finset.mem_range_succ_iff.mp hl).trans hm) (m - l) ((Nat.sub_le _ _).trans hm))
          (F.jetSeminorm_nonneg l (m - l) q) (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ m * (3 ^ n * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose m
      _ ≤ (2 : ℝ) ^ n * (3 ^ n * B) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm)
          (mul_nonneg (pow_nonneg (by norm_num) _) hB)
  refine (hjet.trans (mul_le_mul hp hsum (Finset.sum_nonneg fun l _ ↦
    mul_nonneg (hb₀ l) (F.jetSeminorm_nonneg _ _ _)) (by positivity))).trans_eq ?_
  rw [mul_pow]
  ring

private theorem exists_physicalFast_jet_bound (n M : ℕ) (A : IncidentLabels N Λ) :
    ∃ T ≥ (0 : ℝ), ∀ {a aStar J D d : ℝ}
      (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {B ε : ℝ}, 0 ≤ B → 0 < ε → ε ≤ 1 → 1 ≤ D →
      ∀ r ≤ M,
      (∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) →
      (∀ k j, j ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ n, ∀ z : profileDomain a,
        (S.fast () k j).jetSeminorm l w z ≤ B) →
      ∀ k ≤ n, ∀ z ∈ inwardSphereDomain a,
        ‖iteratedFDerivWithin ℝ k (fun w ↦
          S.sphereCorrection P A r ε (inwardGraphUnitCoordinates J w) -
          S.sphereSlow P r ε (inwardGraphUnitCoordinates J w)) (inwardSphereDomain a) z‖ ≤
            T * B * ε⁻¹ ^ n := by
  obtain ⟨K, hK, hcut⟩ := exists_physicalCutoff_jet_bound n
  let μ : ℝ := (Λ : ℝ) / A.P
  let H : ℝ := (1 + |μ|) ^ n * (2 : ℝ) ^ n * (3 : ℝ) ^ n
  have hH : 0 ≤ H := by positivity
  let T : ℝ := (2 : ℝ) ^ n * K * ((M + 3 : ℝ) * H)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro a aStar J D d P S B ε hB hε hε₁ hD r hr hF hb k hk z hz
  let s := inwardSphereDomain a
  let f := inwardGraphUnitCoordinates J
  have hf : ContinuousAt f z := (contDiff_inwardGraphUnitCoordinates J).continuous.continuousAt
  have hu := uniqueDiffOn_inwardSphereDomain a
  by_cases hactive : ∃ i : Fin P.count, dist (f z).2.1 (P.centers i : Space) ≤ 4 * D / J
  · obtain ⟨i, hi⟩ := hactive
    have he := (S.sphereCorrection_eventuallyEq_add_taperedFast P A r ε i (f z) hi).comp_tendsto hf
    have hdiff : (fun w ↦ S.sphereCorrection P A r ε (f w) - S.sphereSlow P r ε (f w))
        =ᶠ[𝓝 z] S.sphereTaperedFast P A r ε i ∘ f := by
      filter_upwards [he] with w hw
      simp only [Function.comp_apply] at hw ⊢
      rw [hw, add_sub_cancel_left]
    rw [(hdiff.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hdiff.eq_of_nhds k,
      sphereTaperedFast_inwardGraphUnitCoordinates_eq P S A r ε i (zero_lt_one.trans_le hD)]
    let g j := inwardSphereFastCoefficient (S.fast () i j) A.d (P.centers i) 1 (μ / ε) ε
    let G := fun w ↦ ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) * g j w
    have hg (j : ℕ) (hj : j ∈ Finset.range (r + 3)) :=
      contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
        (S.fast () i j) (hF i j (Finset.mem_range_succ_iff.mp hj))
        A.d (P.centers i) 1 (μ / ε) ε
    have hG : ContDiffOn ℝ ∞ G s := ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul (hg j hj).1
    have hGs (m : ℕ) (hm : m ≤ n) :
        ‖iteratedFDerivWithin ℝ m G s z‖ ≤ ((M + 3 : ℝ) * H) * B * ε⁻¹ ^ n := by
      refine (ordered_sum_jet_le hu hz _ g _
        (fun j _ ↦ by rw [abs_pow, abs_of_pos hε]; exact pow_le_one₀ hε.le hε₁)
        (fun j hj ↦ (hg j hj).1) m (H * B * ε⁻¹ ^ n) (fun j hj ↦ ?_)).trans ?_
      · exact physicalFast_coefficient_bound (S.fast () i j)
          (hF i j (Finset.mem_range_succ_iff.mp hj)) A.d (P.centers i) μ hε hε₁
          hB hm z hz (fun l hl w hw ↦ hb i j (Finset.mem_range_succ_iff.mp hj)
            l hl w hw ⟨_, hz.1, mem_univ _⟩)
      · rw [Finset.card_range, Nat.cast_add, Nat.cast_ofNat]
        calc
          _ ≤ (M + 3 : ℝ) * (H * B * ε⁻¹ ^ n) :=
            mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hr) _) (by positivity)
          _ = _ := by ring
    change ‖iteratedFDerivWithin ℝ k (fun w ↦
      physicalCutoff (zero_lt_one.trans_le hD) (J • ((P.centers i) : Space)) w * G w) s z‖ ≤ _
    refine (cutoff_mul_jet_le hu hz (contDiff_physicalCutoff _ _).contDiffOn hG hK
      (fun j hj ↦ hcut hD _ j (hj.trans hk) z hz) (fun j hj ↦ hGs j (hj.trans hk))).trans ?_
    calc
      _ ≤ (2 : ℝ) ^ n * K * (((M + 3 : ℝ) * H) * B * ε⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hk) hK) (by positivity)
      _ = _ := by dsimp [T]; ring
  · have he := (S.sphereCorrection_eventuallyEq_sphereSlow P A r ε (f z)
      (fun i ↦ lt_of_not_ge fun hi ↦ hactive ⟨i, hi⟩)).comp_tendsto hf
    have hdiff : (fun w ↦ S.sphereCorrection P A r ε (f w) - S.sphereSlow P r ε (f w))
        =ᶠ[𝓝 z] (0 : InwardSpherePoint → ℝ) := by
      filter_upwards [he] with w hw
      exact sub_eq_zero.mpr hw
    rw [(hdiff.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hdiff.eq_of_nhds k,
      iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
    positivity

/-- The physical comparison potential, with the exact radial taper and the
canonical extension of the spherical mean. -/
@[expose] noncomputable def physicalPotential (A : IncidentLabels N Λ)
    (r : ℕ) (ε K : ℝ) (Gb : ℝ → ℝ) : InwardSpherePoint → ℝ :=
  inwardTaperedGraph K Gb (S.physicalCorrection P A r ε)

/-- The velocity obtained by differentiating the tapered potential, including
the derivative of the taper and the total physical axial derivative. -/
@[expose] noncomputable def physicalVelocity (A : IncidentLabels N Λ)
    (r : ℕ) (ε K : ℝ) (Gb : ℝ → ℝ) : InwardSpherePoint → ℝ :=
  inwardGraphRadial a (S.physicalPotential P A r ε K Gb)

/-- The potential on the sphere agrees with the tapered spherical patch. -/
theorem physicalPotential_smul (A : IncidentLabels N Λ) (r : ℕ) (ε K : ℝ)
    (Gb : ℝ → ℝ) (t : ℝ) (x : UnitSphere) (θ : ℝ × ℝ) :
    S.physicalPotential P A r ε K Gb (t, J • (x : Space), θ) =
      inwardTaperedGraph K Gb (S.sphereCorrection P A r ε) (t, (x : Space), θ) := by
  simp only [physicalPotential, inwardTaperedGraph, physicalCorrection_smul]

/-- The physical potential is jointly smooth up to the initial radius. -/
theorem contDiffOn_physicalPotential (A : IncidentLabels N Λ) (r : ℕ) (ε K : ℝ)
    {Gb : ℝ → ℝ} (hb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) :
    ContDiffOn ℝ ∞ (S.physicalPotential P A r ε K Gb) (inwardSphereDomain a) :=
  contDiffOn_inwardTaperedGraph hb (S.contDiffOn_physicalCorrection P A r ε hF)

/-- Differentiating the physical potential preserves smoothness on the closed slab. -/
theorem contDiffOn_physicalVelocity (A : IncidentLabels N Λ) (r : ℕ) (ε K : ℝ)
    {Gb : ℝ → ℝ} (hb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) :
    ContDiffOn ℝ ∞ (S.physicalVelocity P A r ε K Gb) (inwardSphereDomain a) := by
  have h := (S.contDiffOn_physicalPotential P A r ε K hb hF).fderivWithin
    (uniqueDiffOn_inwardSphereDomain a) (m := ∞) (by simp)
  have he := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : InwardSpherePoint)).contDiff.comp_contDiffOn h
  exact contDiffOn_const.mul he

/-- The physical velocity agrees on the sphere with the derivative of the
original tapered patch, also at the initial radius. -/
theorem physicalVelocity_smul (A : IncidentLabels N Λ) (r : ℕ) (ε K : ℝ)
    {Gb : ℝ → ℝ} (hb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    {t : ℝ} (ht : a ≤ t) (x : UnitSphere) (θ : ℝ × ℝ) :
    S.physicalVelocity P A r ε K Gb (t, J • (x : Space), θ) =
      inwardGraphRadial a (inwardTaperedGraph K Gb (S.sphereCorrection P A r ε))
        (t, (x : Space), θ) := by
  have hpatch : ContDiffOn ℝ ∞ (S.sphereCorrection P A r ε) (inwardSphereDomain a) :=
    (S.contDiffOn_sphereSlow P r ε).add (ContDiffOn.sum fun k _ ↦
      S.contDiffOn_sphereTaperedFast P A r ε k (hF k))
  have h₁ := S.contDiffOn_physicalPotential P A r ε K hb hF
  have h₂ := contDiffOn_inwardTaperedGraph (K := K) hb hpatch
  change inwardGraphRadial a (S.physicalPotential P A r ε K Gb) (t, J • (x : Space), θ) = _
  rw [inwardGraphRadial_eq_derivWithin h₁ ht, inwardGraphRadial_eq_derivWithin h₂ ht]
  exact congrArg (2 * ·) (derivWithin_congr
    (fun s _ ↦ S.physicalPotential_smul P A r ε K Gb s x θ)
    (S.physicalPotential_smul P A r ε K Gb t x θ))

private theorem norm_radial_lift_jet_le {Gb : ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ Gb (Ici a)) (k : ℕ)
    {z : InwardSpherePoint} (hz : z ∈ inwardSphereDomain a) :
    ‖iteratedFDerivWithin ℝ k (fun w : InwardSpherePoint ↦ Gb w.1) (inwardSphereDomain a) z‖ ≤
      |iteratedDerivWithin k Gb (Ici a) z.1| := by
  let L : InwardSpherePoint →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  have he : L ⁻¹' Ici a = inwardSphereDomain a := by
    ext w
    change a ≤ w.1 ↔ a ≤ w.1 ∧ w.2 ∈ univ
    simp only [mem_univ, and_true]
  change ‖iteratedFDerivWithin ℝ k (Gb ∘ L) (inwardSphereDomain a) z‖ ≤ _
  rw [← he, L.iteratedFDerivWithin_comp_right hb (uniqueDiffOn_Ici a)
    (he.symm ▸ uniqueDiffOn_inwardSphereDomain a) hz.1 (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le _ _ _))

/-- Uniform physical jet bounds for a family of stages with the history
coefficient budgets. The constants precede all packet and radius data.
The separate scalar input is the ordinary radial background bound. -/
theorem exists_physical_graph_jet_budget {N Λ : ℕ} (A : IncidentLabels N Λ)
    (n M p : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {a aStar J D d ε D₁ K Bf Bs Bb : ℝ}
      (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {r : ℕ} (Gb : ℝ → ℝ),
      r ≤ M → 0 < ε → ε ≤ 1 → 1 ≤ D → 1 ≤ D₁ → D₁ ≤ ε⁻¹ → 1 ≤ K →
      0 ≤ Bf → 0 ≤ Bs → 0 ≤ Bb →
      (∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) →
      (∀ k j, j ≤ r + 2 → ∀ l ≤ n + 1, ∀ w ≤ n + 1, ∀ z : profileDomain a,
        (S.fast () k j).jetSeminorm l w z ≤ Bf * D₁ ^ (8 * j)) →
      (∀ j ≤ r, ∀ m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n + 1 →
        ∀ t ≥ a, ∀ y : UnitSphere, |scaledSphereWord J w
          (fun x ↦ iteratedDerivWithin m (fun s ↦ (S.slow () j).value (s, x)) (Ici a) t) y| ≤
            Bs * D₁ ^ (8 * j + 2)) →
      ContDiffOn ℝ ∞ Gb (Ici a) →
      (∀ t ∈ Icc a (2 * K), ∀ k ≤ n + 1,
        |iteratedDerivWithin k Gb (Ici a) t| ≤ Bb * ε⁻¹ ^ p) →
      ∀ k ≤ n, ∀ t ∈ Icc a (2 * K), ∀ (x : UnitSphere) (θ : ℝ × ℝ),
        let z : InwardSpherePoint := (t, J • (x : Space), θ)
        let bound := C * (Bf + Bs + Bb) * ε⁻¹ ^ (max p (n + 1 + 8 * (M + 2)))
        ‖iteratedFDerivWithin ℝ k (S.physicalPotential P A r ε K Gb) (inwardSphereDomain a) z‖ ≤ bound ∧
        ‖iteratedFDerivWithin ℝ k (S.physicalVelocity P A r ε K Gb) (inwardSphereDomain a) z‖ ≤ bound := by
  obtain ⟨Tf, hTf, hf⟩ := exists_physicalFast_jet_bound (n + 1) M A
  obtain ⟨Ts, hTs, hs⟩ := exists_physicalSlow_jet_bound (n + 1)
  obtain ⟨Ct, hCt, hcut⟩ := exists_bound_inwardTaperedGraph_error (E := Space × (ℝ × ℝ)) (n + 1)
  let C := 2 * (1 + Ct) * (1 + Tf + ((M + 1 : ℝ) * Ts))
  have hC : 1 ≤ C := by
    have h₁ : 1 ≤ 1 + Ct := le_add_of_nonneg_right hCt
    have h₂ : 1 ≤ 1 + Tf + ((M + 1 : ℝ) * Ts) :=
      le_add_of_nonneg_right hTf |>.trans (le_add_of_nonneg_right (by positivity))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h₁) h₂
  refine ⟨C, hC, ?_⟩
  intro a aStar J D d ε D₁ K Bf Bs Bb P S r Gb hr hε hε₁ hD hD₁ hDε hK hBf hBs hBb
    hF hbF hbS hGb hbGb k hk t ht x θ z bound
  let X := ε⁻¹
  let e := max p (n + 1 + 8 * (M + 2))
  have hX : 1 ≤ X := (one_le_inv₀ hε).2 hε₁
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  let U := S.physicalCorrection P A r ε
  have hU : ContDiffOn ℝ ∞ U (inwardSphereDomain a) := S.contDiffOn_physicalCorrection P A r ε hF
  have hpot := contDiffOn_inwardTaperedGraph (K := K) hGb hU
  have hz : z ∈ inwardSphereDomain a := ⟨ht.1, mem_univ _⟩
  have hu := uniqueDiffOn_inwardSphereDomain a
  have hpow (i j : ℕ) (hij : i ≤ j) : D₁ ^ i ≤ X ^ j :=
    (pow_le_pow_left₀ (zero_le_one.trans hD₁) hDε i).trans (pow_le_pow_right₀ hX hij)
  let W := (Tf * Bf + (M + 1 : ℝ) * Ts * Bs) * X ^ e
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hUbound (l : ℕ) (hl : l ≤ n + 1) :
      ‖iteratedFDerivWithin ℝ l U (inwardSphereDomain a) z‖ ≤ W := by
    have hslow := hs P S (B := Bs * X ^ e) (by positivity) r ε (by rwa [abs_of_pos hε])
      (fun j hj m w hw s hs' y ↦ (hbS j hj m w hw s hs' y).trans
        (mul_le_mul_of_nonneg_left (hpow _ _ (by omega)) hBs)) l hl t ht.1 x θ
    have hfast := hf P S (B := Bf * X ^ (8 * (M + 2))) (by positivity) hε hε₁ hD r hr hF
      (fun i j hj u hu' v hv q ↦ (hbF i j hj u hu' v hv q).trans
        (mul_le_mul_of_nonneg_left (hpow _ _ (by omega)) hBf)) l hl z hz
    let F := fun w ↦ S.sphereCorrection P A r ε (inwardGraphUnitCoordinates J w) -
      S.sphereSlow P r ε (inwardGraphUnitCoordinates J w)
    have hS := S.contDiffOn_physicalSlow P r ε
    have hF' : ContDiffOn ℝ ∞ F (inwardSphereDomain a) := by
      have heq : F = fun w ↦ U w - S.physicalSlow P r ε w := by
        funext w
        dsimp [F, U, physicalCorrection]
        ring
      rw [heq]
      exact hU.sub hS
    change ‖iteratedFDerivWithin ℝ l (fun w ↦ S.physicalSlow P r ε w + F w)
      (inwardSphereDomain a) z‖ ≤ _
    rw [fun_iteratedFDerivWithin_add_apply ((hS z hz).of_le (by simp))
      ((hF' z hz).of_le (by simp)) hu hz]
    refine (norm_add_le _ _).trans ((add_le_add hslow hfast).trans ?_)
    have hfast' : Tf * (Bf * X ^ (8 * (M + 2))) * X ^ (n + 1) ≤ Tf * Bf * X ^ e := by
      rw [← mul_assoc Tf Bf, mul_assoc (Tf * Bf), ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) (by positivity)
    have hslow' : (r + 1 : ℝ) * Ts * (Bs * X ^ e) ≤ (M + 1 : ℝ) * Ts * Bs * X ^ e := by
      rw [mul_assoc ((M + 1 : ℝ) * Ts)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr hr) _) hTs) (by positivity)
    exact (add_le_add hslow' hfast').trans_eq (by dsimp [W]; ring)
  let V := Bb * X ^ e + (1 + Ct) * W
  have hpotB (l : ℕ) (hl : l ≤ n + 1) :
      ‖iteratedFDerivWithin ℝ l (S.physicalPotential P A r ε K Gb)
        (inwardSphereDomain a) z‖ ≤ V := by
    let F := fun w : InwardSpherePoint ↦ (inwardRadialCutoff (w.1 / K) - 1) * U w
    have hF' : ContDiffOn ℝ ∞ F (inwardSphereDomain a) :=
      ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const K)).sub
        contDiff_const).contDiffOn.mul hU
    have hR : ContDiffOn ℝ ∞ (fun w : InwardSpherePoint ↦ Gb w.1) (inwardSphereDomain a) :=
      hGb.comp contDiff_fst.contDiffOn (fun _ hw ↦ hw.1)
    have heq : S.physicalPotential P A r ε K Gb = fun w ↦ (Gb w.1 + U w) + F w := by
      funext w
      dsimp [physicalPotential, inwardTaperedGraph, F, U]
      ring
    rw [heq, fun_iteratedFDerivWithin_add_apply (((hR.add hU) z hz).of_le (by simp))
      ((hF' z hz).of_le (by simp)) hu hz,
      fun_iteratedFDerivWithin_add_apply ((hR z hz).of_le (by simp))
        ((hU z hz).of_le (by simp)) hu hz]
    have hR' : ‖iteratedFDerivWithin ℝ l (fun w : InwardSpherePoint ↦ Gb w.1)
        (inwardSphereDomain a) z‖ ≤ Bb * X ^ e :=
      (norm_radial_lift_jet_le hGb l hz).trans ((hbGb t ht l hl).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (show p ≤ e from le_max_left _ _)) hBb))
    have hE := hcut hK hW hU z ht.1 (fun _ ↦ hUbound) l hl
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add hR' (hUbound l hl))) hE).trans_eq
      (by dsimp [V]; ring))
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hfinal : 2 * V ≤ bound := by
    change 2 * V ≤ C * (Bf + Bs + Bb) * X ^ e
    dsimp only [V, W, C]
    have h₁ : 0 ≤ (1 + Ct) * (1 + Tf + ((M + 1 : ℝ) * Ts)) - 1 := by
      have := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hCt)
        ((le_add_of_nonneg_right hTf).trans (le_add_of_nonneg_right
          (show 0 ≤ (M + 1 : ℝ) * Ts by positivity)))
      linarith only [this]
    have h₂ : 0 ≤ 1 + Ct := by positivity
    have h₃ : 0 ≤ (M + 1 : ℝ) * Ts := by positivity
    have hmain : 0 ≤ Bb * ((1 + Ct) * (1 + Tf + ((M + 1 : ℝ) * Ts)) - 1) +
        (1 + Ct) * Bf * (1 + (M + 1 : ℝ) * Ts) + (1 + Ct) * Bs * (1 + Tf) :=
      add_nonneg (add_nonneg (mul_nonneg hBb h₁) (by positivity)) (by positivity)
    nlinarith only [mul_nonneg hmain (pow_nonneg hX₀ e)]
  exact ⟨(hpotB k (by omega)).trans ((le_mul_of_one_le_left hV (by norm_num)).trans hfinal),
    (norm_iteratedFDerivWithin_inwardGraphRadial_le hpot k ht.1).trans
      ((mul_le_mul_of_nonneg_left (hpotB (k + 1) (by omega)) (by norm_num)).trans hfinal)⟩

end InwardSequenceStage

private theorem radialLogDeriv_log_succ (i : ℕ) {t : ℝ} (ht : 0 < t) :
    radialLogDeriv (i + 1) Real.log t = if i = 0 then 1 else 0 := by
  induction i generalizing t with
  | zero =>
    rw [radial_log_deriv_succ, radial_log_deriv_zero, Real.deriv_log, mul_inv_cancel₀ ht.ne']
    rfl
  | succ i ih =>
    rw [radial_log_deriv_succ]
    have he : radialLogDeriv (i + 1) Real.log =ᶠ[𝓝 t]
        (fun _ ↦ if i = 0 then (1 : ℝ) else 0) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ih hs
    rw [he.deriv_eq, deriv_const, mul_zero, ite_eq_right (Nat.succ_ne_zero i)]

private theorem abs_iteratedDeriv_half_log_le (m k : ℕ) (hk : k ≤ m)
    {t X : ℝ} (ht₀ : 1 / 2 ≤ t) (ht : t ≤ 2 * X) (hX : 1 ≤ X) :
    |iteratedDeriv k (fun s ↦ Real.log s / 2) t| ≤ ((2 : ℝ) ^ (m + 1)) ^ m * X := by
  have htpos : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht₀
  have hlog : ContDiffAt ℝ ∞ Real.log t := Real.contDiffAt_log.2 htpos.ne'
  have hlogB : |Real.log t| ≤ 2 * X := abs_le.mpr
    ⟨(by
        have hi : t⁻¹ ≤ 2 := by
          calc
            t⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := (inv_le_inv₀ htpos (by norm_num)).2 ht₀
            _ = 2 := by norm_num
        linarith only [Real.neg_inv_le_log htpos.le, hi, hX]),
      (Real.log_le_self htpos.le).trans ht⟩
  have hlogJet (i : ℕ) (_ : i ≤ m) : |radialLogDeriv i Real.log t| ≤ 2 * X := by
    cases i with
    | zero => exact hlogB
    | succ i =>
      rw [radialLogDeriv_log_succ i htpos]
      split_ifs <;> simp only [abs_one, abs_zero] <;> linarith only [hX]
  have hbase : (2 : ℝ) ^ m / t ≤ (2 : ℝ) ^ (m + 1) := by
    rw [pow_succ]
    apply (div_le_iff₀ htpos).2
    have h : 1 ≤ 2 * t := by linarith only [ht₀]
    simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ) ^ m by positivity)
  have hiter := abs_iteratedDeriv_le_of_radialLogDeriv m k hk htpos hlog hlogJet
  have hbound : |iteratedDeriv k Real.log t| ≤ ((2 : ℝ) ^ (m + 1)) ^ m * (2 * X) :=
    hiter.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) hbase _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hk)) (by positivity))
  have heq : (fun s ↦ Real.log s / 2) = fun s ↦ (1 / 2 : ℝ) * Real.log s := by
    funext s
    ring
  rw [heq, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  exact (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_eq
    (by ring)

private theorem inward_scale_le_inv {ε q : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hq : q ∈ Icc (-1 : ℝ) 0) : 1 ≤ ε ^ q ∧ ε ^ q ≤ ε⁻¹ := by
  constructor
  · rw [← Real.rpow_zero ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ hq.2
  · rw [← Real.rpow_neg_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ hq.1

/-- The exact normalized radial potential has ordinary jets of polynomial
size throughout the physical slab. The radial expansion at Taylor degree
zero supplies a bounded error relative to half the logarithm. -/
theorem exists_eventually_inwardRadialPotential_jet_bound {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t →
            (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ a ≥ 1 / 2, ∀ t ∈ Icc a (2 * radialCut ε), ∀ k ≤ m,
            |iteratedDerivWithin k (inwardRadialPotential α L v) (Ici a) t| ≤ B * ε⁻¹ := by
  obtain ⟨B, hB, hrad⟩ := eventually_inwardRadialReplacement_le hc hrec hℓ
    (b := 1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Ioc 0 1) m 0 (A := 0) (by norm_num)
  let C : ℝ := ((2 : ℝ) ^ (m + 1)) ^ m
  refine ⟨B + C, add_nonneg hB (by positivity), ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [hrad, hsmall, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)]
    with ε hrad hε₁ hε
  intro L α hα hαhalf hr v hv hvEq hvCmp a ha t ht k hk
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hlog := abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL hr
  have ht₀ := ha.trans ht.1
  have htpos : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht₀
  have hK : radialCut ε ≤ ε⁻¹ :=
    (inward_scale_le_inv hε hε₁ (q := -(1 : ℝ) / 32) (by norm_num)).2
  have hX : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hb := (hrad α hα hαhalf hr hlog v hv hvEq hvCmp t ⟨ht₀, ht.2⟩ k hk).1
  let R := inwardRadialPotential α L v
  have hR : ContDiffAt ℝ ∞ R t :=
    (contDiffOn_inwardRadialPotential hα hL hv t htpos).contDiffAt (Ioi_mem_nhds htpos)
  have hT : ContDiffAt ℝ ∞ (inwardRadialTaylorPotential c ℓ ε 0) t :=
    contDiffAt_inwardRadialTaylorPotential c ℓ ε 0 htpos
  rw [iteratedDeriv_fun_sub (hR.of_le (by simp)) (hT.of_le (by simp)),
    Real.rpow_zero, mul_one] at hb
  have heq : inwardRadialTaylorPotential c ℓ ε 0 = fun s ↦ Real.log s / 2 := by
    funext s
    simp only [inwardRadialTaylorPotential, hc, one_mul, Finset.range_zero, Finset.sum_empty, add_zero]
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a)
    (hR.of_le (by simp)) ht.1]
  have hT' := abs_iteratedDeriv_half_log_le m k hk ht₀
    (ht.2.trans (mul_le_mul_of_nonneg_left hK (by norm_num))) hX
  rw [heq] at hb
  calc
    _ = |(iteratedDeriv k R t - iteratedDeriv k (fun s ↦ Real.log s / 2) t) +
        iteratedDeriv k (fun s ↦ Real.log s / 2) t| := by rw [sub_add_cancel]
    _ ≤ B + C * ε⁻¹ := (abs_add_le _ _).trans (add_le_add hb hT')
    _ ≤ (B + C) * ε⁻¹ := by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right hB hX) _

/-- At the physical scales, the history bounds and the exact radial
solution give a common polynomial budget for every stage and every
point of the closed slab. The weighted coefficient inputs are the
order-`n + 1`, zero-weight outputs of the physical history construction. -/
theorem InwardSequenceStage.History.exists_physical_potential_velocity_jet_bound
    {ι : Type*} {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (n M : ℕ)
    {ε a J D α : ι → ℝ} {aStar d : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k))
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ ε u ^ (-1 / 128 : ℝ))
      hN hΛ (fun _ ↦ p u) c ℓ M (S u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1) (ha : ∀ u, 1 / 2 ≤ a u)
    (hD : ∀ u, 1 ≤ D u) (hα : ∀ u, 0 < α u) (hαhalf : ∀ u, α u < 1 / 2)
    (hr : ∀ u, |1 / α u - (ε u ^ 2 * ℓ) * Real.exp (1 / ε u)| ≤ 1 / 2)
    (v : ι → ℝ → ℝ) (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hvEq : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hvCmp : ∀ u t, 0 < t →
      (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t)
    {Bf Bs : ℝ} (hBf : 0 ≤ Bf) (hBs : 0 ≤ Bs)
    (hf : ∀ r ≤ M, ∀ u k j, j ≤ r + 2 → ∀ l ≤ n + 1, ∀ w ≤ n + 1, ∀ z : profileDomain (a u),
      profileSlowWeight (tsupport ((P u).envelope k)) 0 0 z *
        ((S u r).fast () k j).jetSeminorm l w z ≤ Bf * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j))
    (hs : ∀ r ≤ M, ∀ u j, j ≤ r → ∀ m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n + 1 →
      ∀ t ≥ a u, ∀ y : UnitSphere, |scaledSphereWord (J u) w
        (fun x ↦ iteratedDerivWithin m (fun s ↦ ((S u r).slow () j).value (s, x)) (Ici (a u)) t) y| ≤
          Bs * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2)) :
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u, ε u < δ → ∀ r ≤ M,
      ∀ k ≤ n, ∀ t ∈ Icc (a u) (2 * radialCut (ε u)), ∀ (x : UnitSphere) (θ : ℝ × ℝ),
        let z : InwardSpherePoint := (t, J u • (x : Space), θ)
        let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
        let A := incidentLabels hN hΛ
        let bound := C * (ε u)⁻¹ ^ (n + 1 + 8 * (M + 2))
        ‖iteratedFDerivWithin ℝ k ((S u r).physicalPotential (P u) A r
          (ε u) (radialCut (ε u)) Gb) (inwardSphereDomain (a u)) z‖ ≤ bound ∧
        ‖iteratedFDerivWithin ℝ k ((S u r).physicalVelocity (P u) A r
          (ε u) (radialCut (ε u)) Gb) (inwardSphereDomain (a u)) z‖ ≤ bound := by
  obtain ⟨Cb, hCb, hb⟩ := exists_eventually_inwardRadialPotential_jet_bound hc hrec hℓ (n + 1)
  obtain ⟨δ, hδ, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  obtain ⟨C, hC, h⟩ := InwardSequenceStage.exists_physical_graph_jet_budget
    (incidentLabels hN hΛ) n M 1
  refine ⟨C * (Bf + Bs + Cb), by positivity, δ, hδ, ?_⟩
  intro u hu r hru k hk t ht x θ
  have hD₁ := inward_scale_le_inv (hε u) (hε₁ u) (q := -1 / 128) (by norm_num)
  have hK : 1 ≤ radialCut (ε u) :=
    (inward_scale_le_inv (hε u) (hε₁ u) (q := -(1 : ℝ) / 32) (by norm_num)).1
  have ha₀ : 0 ≤ a u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u)
  have hrad := hb (show ε u ∈ Ioo 0 δ from ⟨hε u, hu⟩) (α u) (hα u) (hαhalf u)
    (hr u) (v u) (hv u) (hvEq u) (hvCmp u) (a u) (ha u)
  have hGb : ContDiffOn ℝ ∞ (inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)) (Ici (a u)) :=
    (contDiffOn_inwardRadialPotential (hα u)
    (mul_pos (pow_pos (hε u) _) hℓ) (hv u)).mono
    (fun t ht' ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((ha u).trans ht'))
  have hres := h (P u) (S u r) (inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u))
    hru (hε u) (hε₁ u) (hD u) hD₁.1 hD₁.2 hK hBf hBs hCb
    (fun i j hj ↦ ((hist u).bounds r hru).rapid_sphere_fast (P u) (S u r) ha₀ i hj)
    (fun i j hj l hl w hw z ↦ by
      simpa only [profileSlowWeight, pow_zero, one_mul] using hf r hru u i j hj l hl w hw z)
    (hs r hru u) hGb (fun t ht k hk ↦ by simpa only [pow_one] using hrad t ht k hk)
    k hk t ht x θ
  simpa only [max_eq_right (show 1 ≤ n + 1 + 8 * (M + 2) by omega)] using hres

/-- The rapid time-angle map in the physical-position coordinates of the
scaled transfer. The radial slot of the map is the identity. -/
@[expose] noncomputable def inwardPhysicalPhaseMap (Ω : ℝ × ℝ) (ε : ℝ) :
    (ℝ × ℝ × Space) →L[ℝ] InwardSpherePoint :=
  let L := ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)
  ((ContinuousLinearMap.fst ℝ ℝ Space).comp L).prod
    (((ContinuousLinearMap.snd ℝ ℝ Space).comp L).prod
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ε⁻¹ • Ω)).comp
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × Space))))

/-- The physical phase map evaluates the torus angle at the rapid time. -/
theorem inwardPhysicalPhaseMap_apply (Ω : ℝ × ℝ) (ε : ℝ) (z : ℝ × ℝ × Space) :
    inwardPhysicalPhaseMap Ω ε z = (z.2.1, z.2.2, (z.1 / ε) • Ω) := by
  change (z.2.1, z.2.2, z.1 • (ε⁻¹ • Ω)) = _
  rw [smul_smul, div_eq_mul_inv]

/-- Phase evaluation of the unit-coordinate profile equals phase evaluation
in physical coordinates followed by the radius dilation from scaled transfer. -/
theorem inwardPhaseGraph_eq_physical_dilation (Ω : ℝ × ℝ) (ε J : ℝ)
    (H : InwardSpherePoint → ℝ) :
    inwardPhaseGraph Ω ε (fun p ↦ H (p.2.1, J • p.2.2, p.1)) =
      (H ∘ inwardPhysicalPhaseMap Ω ε) ∘ inwardAngularDirection J⁻¹ := by
  funext z
  simp only [inwardPhaseGraph, Function.comp_apply, inwardPhysicalPhaseMap_apply]
  change H (z.2.1, J • z.2.2, (z.1 / ε) • Ω) =
    H (z.2.1, (J⁻¹)⁻¹ • z.2.2, (z.1 / ε) • Ω)
  rw [inv_inv]

/-- A physical potential or velocity jet loses at most one inverse power
of epsilon per derivative when the rapid time angle is inserted. -/
theorem norm_iteratedFDerivWithin_inwardPhysicalPhaseMap_le
    {a ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (Ω : ℝ × ℝ) {H : InwardSpherePoint → ℝ}
    (hH : ContDiffOn ℝ ∞ H (inwardSphereDomain a))
    {z : ℝ × ℝ × Space} (hz : a ≤ z.2.1) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (H ∘ inwardPhysicalPhaseMap Ω ε)
      (univ ×ˢ (Ici a ×ˢ univ)) z‖ ≤
      ‖iteratedFDerivWithin ℝ k H (inwardSphereDomain a) (inwardPhysicalPhaseMap Ω ε z)‖ *
        ((1 + ‖Ω‖) * ε⁻¹) ^ k := by
  let L := inwardPhysicalPhaseMap Ω ε
  have hu := uniqueDiffOn_inwardSphereDomain a
  have he : L ⁻¹' inwardSphereDomain a = univ ×ˢ (Ici a ×ˢ univ) := by
    ext p
    rw [mem_preimage, show L p = _ from inwardPhysicalPhaseMap_apply Ω ε p]
    change (a ≤ p.2.1 ∧ _ ∈ univ) ↔ p.1 ∈ univ ∧ a ≤ p.2.1 ∧ p.2.2 ∈ univ
    simp only [mem_univ, and_true, true_and]
  have hs : UniqueDiffOn ℝ (L ⁻¹' inwardSphereDomain a) :=
    he.symm ▸ uniqueDiffOn_univ.prod ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
  have hz' : L z ∈ inwardSphereDomain a := by
    rw [show L z = _ from inwardPhysicalPhaseMap_apply Ω ε z]
    exact ⟨hz, mem_univ _⟩
  have hInv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hB : 1 ≤ (1 + ‖Ω‖) * ε⁻¹ :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _)) hInv
  have hL : ‖L‖ ≤ (1 + ‖Ω‖) * ε⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hB)
    intro p
    rw [show L p = _ from inwardPhysicalPhaseMap_apply Ω ε p]
    change max ‖p.2.1‖ (max ‖p.2.2‖ ‖(p.1 / ε) • Ω‖) ≤ _
    refine max_le ?_ (max_le ?_ ?_)
    · exact (norm_fst_le p.2).trans ((norm_snd_le p).trans
        (le_mul_of_one_le_left (norm_nonneg p) hB))
    · exact (norm_snd_le p.2).trans ((norm_snd_le p).trans
        (le_mul_of_one_le_left (norm_nonneg p) hB))
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hε]
      calc
        _ = (‖Ω‖ * ε⁻¹) * ‖p.1‖ := by rw [← Real.norm_eq_abs, div_eq_mul_inv]; ring
        _ ≤ ((1 + ‖Ω‖) * ε⁻¹) * ‖p‖ := by
          apply mul_le_mul _ (norm_fst_le _) (norm_nonneg _) (zero_le_one.trans hB)
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  change ‖iteratedFDerivWithin ℝ k (H ∘ L) (univ ×ˢ (Ici a ×ˢ univ)) z‖ ≤ _
  rw [← he, L.iteratedFDerivWithin_comp_right hH hu hs hz' (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL _) (norm_nonneg _)

/-- The first and second physical graph differentials used in the transfer
have jets controlled by one and two additional potential derivatives,
respectively. This version uses within differentials at the initial slice. -/
theorem norm_iteratedFDerivWithin_inwardPhysicalPhaseDifferentials_le
    {a ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (Ω : ℝ × ℝ) {H : InwardSpherePoint → ℝ}
    (hH : ContDiffOn ℝ ∞ H (inwardSphereDomain a))
    {z : ℝ × ℝ × Space} (hz : a ≤ z.2.1) (k : ℕ) :
    let s : Set (ℝ × ℝ × Space) := univ ×ˢ (Ici a ×ˢ univ)
    let F := H ∘ inwardPhysicalPhaseMap Ω ε
    let b (j : ℕ) := ‖iteratedFDerivWithin ℝ j H (inwardSphereDomain a)
      (inwardPhysicalPhaseMap Ω ε z)‖ * ((1 + ‖Ω‖) * ε⁻¹) ^ j
    ‖iteratedFDerivWithin ℝ k (fderivWithin ℝ F s) s z‖ ≤ b (k + 1) ∧
    ‖iteratedFDerivWithin ℝ k (fderivWithin ℝ (fderivWithin ℝ F s) s) s z‖ ≤ b (k + 2) := by
  intro s F b
  have hs : UniqueDiffOn ℝ s :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
  have hz' : z ∈ s := ⟨mem_univ _, hz, mem_univ _⟩
  constructor
  · rw [norm_iteratedFDerivWithin_fderivWithin hs hz']
    exact norm_iteratedFDerivWithin_inwardPhysicalPhaseMap_le hε hε₁ Ω hH hz (k + 1)
  · rw [norm_iteratedFDerivWithin_fderivWithin hs hz',
      norm_iteratedFDerivWithin_fderivWithin hs hz']
    exact norm_iteratedFDerivWithin_inwardPhysicalPhaseMap_le hε hε₁ Ω hH hz (k + 2)

end NLW
