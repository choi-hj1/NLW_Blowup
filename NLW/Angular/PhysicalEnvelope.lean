module

public import NLW.Angular.EnvelopeTheorem
public import NLW.Angular.PhysicalSphere

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Balanced angular envelopes on the physical sphere -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

private theorem continuous_sphereDilation {J : ℝ} (hJ : 0 < J) :
    Continuous (sphereDilation hJ) :=
  ((continuous_const_smul J).comp continuous_subtypeVal).subtype_mk _

/-- The normalized spherical measure transported to physical radius `J`. -/
@[expose] noncomputable def physicalSphereProb {J : ℝ} (hJ : 0 < J) : Measure (PhysicalSphere J) :=
  Measure.map (sphereDilation hJ) sphereProb

instance instIsProbabilityMeasurePhysicalSphereProb {J : ℝ} (hJ : 0 < J) :
    IsProbabilityMeasure (physicalSphereProb hJ) where
  measure_univ := by
    rw [physicalSphereProb, Measure.map_apply (continuous_sphereDilation hJ).measurable
      MeasurableSet.univ, preimage_univ, measure_univ]

/-- Integration over a physical Voronoi cell is integration over its counterpart
on the unit sphere after dilation. -/
theorem setIntegral_physicalSphereProb_angularCell {J : ℝ} (hJ : 0 < J) {n : ℕ}
    (p : Fin n → UnitSphere) (i : Fin n) {f : Space → ℝ} (hf : Continuous f) :
    (∫ x : PhysicalSphere J in angularCell (fun j => sphereDilation hJ (p j)) i,
      f (x : Space) ∂physicalSphereProb hJ) =
    ∫ w : UnitSphere in angularCell p i, f (J • (w : Space)) ∂sphereProb := by
  unfold physicalSphereProb
  have hcont : Continuous (fun x : PhysicalSphere J => f (x : Space)) :=
    hf.comp continuous_subtypeVal
  rw [setIntegral_map (measurableSet_angularCell (fun j => sphereDilation hJ (p j)) i)
    hcont.aestronglyMeasurable
    (continuous_sphereDilation hJ).measurable.aemeasurable,
    preimage_angularCell_sphereDilation hJ p i]
  rfl

theorem contDiff_physicalPacketProfile (J : ℝ) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (physicalPacketProfile J f) :=
  hf.comp (show ContDiff ℝ ∞ (fun x : Space => J⁻¹ • x) from contDiff_id.const_smul _)

@[simp]
theorem physicalPacketProfile_sphereDilation {J : ℝ} (hJ : 0 < J) (f : Space → ℝ)
    (w : UnitSphere) : physicalPacketProfile J f (sphereDilation hJ w : Space) = f (w : Space) := by
  change f (J⁻¹ • (J • (w : Space))) = _
  rw [smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]

/-- A physical sphere admits smooth packet envelopes and corrections balanced
on physical Voronoi cells. The ambient derivative bounds depend on the
physical packet radius and are uniform in the sphere radius. -/
theorem exists_physical_angular_envelope :
    ∃ (a : ℝ) (B : ℕ → ℝ), 0 < a ∧ a ≤ 1 ∧ (∀ m, 0 ≤ B m) ∧
      ∀ {N : ℕ} {Λ J D d : ℝ}, 1 ≤ N → 4 ≤ Λ → ∀ hJ : 0 < J, 1 ≤ d → d ≤ D →
        let h := a / 16
        let c := 3 * a / 4
        let scale := Λ ^ 2 * (N : ℝ)
        let Astar := a / scale
        let ℓ := h / scale
        0 < ℓ ∧ 2 * ℓ < Astar ∧
        ∃ n : ℕ, 0 < n ∧
          ∃ (p : Fin n → UnitSphere) (S : Fin n → Finset UnitSphere),
            AngularPacketGeometry (D / J) (d / J) p S ∧
            ∃ lam F : Space → ℝ, ContDiff ℝ ∞ lam ∧ ContDiff ℝ ∞ F ∧
              (∀ x, lam x ∈ Icc 0 1) ∧
              (∀ x, (∀ i, ∀ q ∈ S i, d / 10 ≤ dist x (J • (q : Space))) →
                lam x = 0 ∧ F x = -2 * Astar) ∧
              (∀ i, ∀ q ∈ S i, ∀ x, dist x (J • (q : Space)) ≤ d / 20 → lam x = 1) ∧
              (∀ i, (∫ x : PhysicalSphere J in angularCell (fun j => sphereDilation hJ (p j)) i,
                F (x : Space) ∂physicalSphereProb hJ) = 0) ∧
              (∀ x : PhysicalSphere J, 2 * ℓ + angularEnvelopeFunctional N Λ (lam (x : Space)) +
                F (x : Space) / 2 ≤ -c / scale) ∧
              ∀ (m : ℕ) (x : Space), ‖iteratedFDeriv ℝ m lam x‖ ≤ B m * (d⁻¹) ^ m ∧
                ‖iteratedFDeriv ℝ m (fun y => scale * F y) x‖ ≤ B m * (d⁻¹) ^ m := by
  obtain ⟨a, B, ha, ha₁, hB, hunit⟩ := exists_angular_envelope
  refine ⟨a, B, ha, ha₁, hB, ?_⟩
  intro N Λ J D d hN hΛ hJ hd hdD h c scale Astar ℓ
  have hr : 0 < d / J := div_pos (zero_lt_one.trans_le hd) hJ
  have hrD : d / J ≤ D / J := div_le_div_of_nonneg_right hdD hJ.le
  obtain ⟨hℓ, hℓA, n, hn, p, S, hgeom, lam, F, hlam, hF, hrange, hfar,
    hcore, hbalance, hsign, hderiv⟩ := hunit hN hΛ hr hrD
  let lamJ := physicalPacketProfile J lam
  let FJ := physicalPacketProfile J F
  have hFJ : ContDiff ℝ ∞ FJ := contDiff_physicalPacketProfile J hF
  refine ⟨hℓ, hℓA, n, hn, p, S, hgeom, lamJ, FJ,
    contDiff_physicalPacketProfile J hlam, hFJ, fun x => hrange (J⁻¹ • x),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine hfar (J⁻¹ • x) (fun i q hq => ?_)
    rw [dist_inv_smul_unit_center hJ x q]
    calc
      (d / J) / 10 = (d / 10) / J := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hx i q hq) hJ.le
  · intro i q hq x hx
    refine hcore i q hq (J⁻¹ • x) ?_
    rw [dist_inv_smul_unit_center hJ x q]
    calc
      _ ≤ (d / 20) / J := div_le_div_of_nonneg_right hx hJ.le
      _ = (d / J) / 20 := by ring
  · intro i
    rw [setIntegral_physicalSphereProb_angularCell hJ p i hFJ.continuous]
    change (∫ w : UnitSphere in angularCell p i,
      physicalPacketProfile J F (sphereDilation hJ w : Space) ∂sphereProb) = 0
    simp only [physicalPacketProfile_sphereDilation, hbalance]
  · intro x
    obtain ⟨w, rfl⟩ := (sphereDilation hJ).surjective x
    simpa only [lamJ, FJ, physicalPacketProfile_sphereDilation] using hsign w
  · intro m x
    have hdscale : J * (d / J) = d := mul_div_cancel₀ _ hJ.ne'
    constructor
    · simpa only [hdscale] using norm_iteratedFDeriv_physicalPacketProfile_le hJ hlam m
        (fun y => (hderiv m y).1) x
    · change ‖iteratedFDeriv ℝ m (physicalPacketProfile J (fun y => scale * F y)) x‖ ≤ _
      have hscaledF : ContDiff ℝ ∞ (fun y => scale * F y) := contDiff_const.mul hF
      simpa only [hdscale] using norm_iteratedFDeriv_physicalPacketProfile_le hJ hscaledF m
        (fun y => (hderiv m y).2) x

end NLW
