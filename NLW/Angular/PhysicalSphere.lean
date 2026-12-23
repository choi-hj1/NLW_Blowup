module

public import NLW.Angular.Cells
public import NLW.Angular.LocalCutoffs

import NLW.Angular.ScaledBump
import Mathlib.Analysis.Normed.MulAction

/-! # Transferring angular packets to the sphere of physical radius -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- The sphere of physical radius `J`, with the ambient chordal metric. -/
noncomputable abbrev PhysicalSphere (J : ℝ) := Metric.sphere (0 : Space) J

/-- Multiplication by the physical radius identifies the unit and physical spheres. -/
@[expose] noncomputable def sphereDilation {J : ℝ} (hJ : 0 < J) :
    UnitSphere ≃ PhysicalSphere J where
  toFun := fun x => ⟨J • (x : Space), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg hJ.le, mem_sphere_zero_iff_norm.mp x.property, mul_one])⟩
  invFun := fun x => ⟨J⁻¹ • (x : Space), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le),
      mem_sphere_zero_iff_norm.mp x.property, inv_mul_cancel₀ hJ.ne'])⟩
  left_inv := fun x => Subtype.ext (by
    change J⁻¹ • (J • (x : Space)) = (x : Space)
    rw [smul_smul, inv_mul_cancel₀ hJ.ne', one_smul])
  right_inv := fun x => Subtype.ext (by
    change J • (J⁻¹ • (x : Space)) = (x : Space)
    rw [smul_smul, mul_inv_cancel₀ hJ.ne', one_smul])

/-- Physical chord distances are the unit chord distances multiplied by `J`. -/
theorem dist_sphereDilation {J : ℝ} (hJ : 0 < J) (x y : UnitSphere) :
    dist (sphereDilation hJ x) (sphereDilation hJ y) = J * dist x y := by
  change dist (J • (x : Space)) (J • (y : Space)) = J * dist (x : Space) (y : Space)
  rw [dist_smul₀, Real.norm_of_nonneg hJ.le]

/-- Unit spherical balls pull back from physical balls with radii multiplied by `J`. -/
theorem preimage_ball_sphereDilation {J : ℝ} (hJ : 0 < J) (q : UnitSphere) (r : ℝ) :
    sphereDilation hJ ⁻¹' Metric.ball (sphereDilation hJ q) (J * r) = Metric.ball q r := by
  ext x
  simp only [mem_preimage, Metric.mem_ball, dist_sphereDilation, mul_lt_mul_iff_of_pos_left hJ]

/-- Physical spherical balls are exactly the images of the corresponding unit balls. -/
theorem image_ball_sphereDilation {J : ℝ} (hJ : 0 < J) (q : UnitSphere) (r : ℝ) :
    sphereDilation hJ '' Metric.ball q r = Metric.ball (sphereDilation hJ q) (J * r) := by
  rw [← preimage_ball_sphereDilation hJ q r]
  exact image_preimage_eq _ (sphereDilation hJ).surjective

/-- Dilation preserves the comparisons that assign each point to its nearest
center, including the tie convention. -/
theorem preimage_angularCell_sphereDilation {ι : Type*} [LinearOrder ι] {J : ℝ}
    (hJ : 0 < J) (p : ι → UnitSphere) (i : ι) :
    sphereDilation hJ ⁻¹' angularCell (fun j => sphereDilation hJ (p j)) i =
      angularCell p i := by
  ext x
  simp only [mem_preimage, mem_angularCell, dist_sphereDilation, mul_le_mul_iff_of_pos_left hJ,
    mul_lt_mul_iff_of_pos_left hJ]

/-- The physical Voronoi cell is the image of the corresponding unit cell. -/
theorem image_angularCell_sphereDilation {ι : Type*} [LinearOrder ι] {J : ℝ}
    (hJ : 0 < J) (p : ι → UnitSphere) (i : ι) :
    sphereDilation hJ '' angularCell p i = angularCell (fun j => sphereDilation hJ (p j)) i := by
  rw [← preimage_angularCell_sphereDilation hJ p i]
  exact image_preimage_eq _ (sphereDilation hJ).surjective

/-- Ambient distances from a unit center scale by the same factor. -/
theorem dist_inv_smul_unit_center {J : ℝ} (hJ : 0 < J) (x : Space) (q : UnitSphere) :
    dist (J⁻¹ • x) (q : Space) = dist x (J • (q : Space)) / J := by
  have hq : J⁻¹ • (J • (q : Space)) = (q : Space) := by
    rw [smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]
  calc
    _ = dist (J⁻¹ • x) (J⁻¹ • (J • (q : Space))) := by rw [hq]
    _ = _ := by rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le), div_eq_inv_mul]

/-- An ambient function at unit sphere scale, expressed in physical coordinates. -/
@[expose] noncomputable def physicalPacketProfile (J : ℝ) (f : Space → ℝ) (x : Space) : ℝ :=
  f (J⁻¹ • x)

/-- Dilation places a packet centered at `q` at the physical center `J • q`
with physical packet radius `J * r`. -/
theorem physicalPacketProfile_packetAt {J : ℝ} (hJ : 0 < J) (r : ℝ) (q : UnitSphere)
    (f : Space → ℝ) (x : Space) :
    physicalPacketProfile J (packetAt r q f) x = f ((J * r)⁻¹ • (x - J • (q : Space))) := by
  change f (r⁻¹ • (J⁻¹ • x - (q : Space))) = _
  congr 1
  rw [mul_inv_rev, ← smul_smul, smul_sub J⁻¹, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]

/-- Each ambient derivative norm acquires one inverse physical radius per order. -/
theorem norm_iteratedFDeriv_physicalPacketProfile {J : ℝ} (hJ : 0 < J) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ m (physicalPacketProfile J f) x‖ =
      (J⁻¹) ^ m * ‖iteratedFDeriv ℝ m f (J⁻¹ • x)‖ := by
  change ‖iteratedFDeriv ℝ m (fun y => f (J⁻¹ • y)) x‖ = _
  simpa only [sub_zero] using
    norm_iteratedFDeriv_scaled_bump hf hJ (0 : Space) m x

/-- Unit-scale derivative control converts to the identical bound with the
physical packet radius `J * r`. -/
theorem norm_iteratedFDeriv_physicalPacketProfile_le {J r B : ℝ} (hJ : 0 < J)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (hbound : ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ B * (r⁻¹) ^ m) (x : Space) :
    ‖iteratedFDeriv ℝ m (physicalPacketProfile J f) x‖ ≤ B * ((J * r)⁻¹) ^ m := by
  rw [norm_iteratedFDeriv_physicalPacketProfile hJ hf]
  calc
    _ ≤ (J⁻¹) ^ m * (B * (r⁻¹) ^ m) :=
      mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg (inv_nonneg.mpr hJ.le) _)
    _ = _ := by rw [mul_inv_rev, mul_pow, mul_left_comm, mul_comm ((J⁻¹) ^ m)]

end NLW
