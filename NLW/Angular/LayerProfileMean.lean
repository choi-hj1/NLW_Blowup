module

public import NLW.Angular.LayerRecursion
public import NLW.Angular.ProfileDivision
public import NLW.Angular.ProfileSpectralOperators

import NLW.Angular.JointSource

/-! # Angular averaging for departure-layer profiles

The torus mean retains all axial frequencies. The Fourier convolution formula
makes it linear over profiles supported on zero angular labels.
-/

public section

namespace NLW

namespace SlowProfile

noncomputable section

variable {a : ℝ}

private theorem angular_sub_eq_of_angular_eq_zero (q p : WaveLattice) (hp : p.1 = 0) :
    (q - p).1 = q.1 := by
  change q.1 - p.1 = q.1
  rw [hp, sub_zero]

private theorem mul_apply_eq_zero_of_angular_support {u v : SlowProfile a}
    (hu : ∀ (z : profileDomain a) q, q.1 ≠ 0 → u z q = 0)
    (hv : ∀ (z : profileDomain a) q, q.1 ≠ 0 → v z q = 0)
    (z : profileDomain a) (q : WaveLattice) (hq : q.1 ≠ 0) : (u * v) z q = 0 := by
  rw [mul_apply, latticeConv]
  calc
    _ = ∑' _ : WaveLattice, (0 : ℂ) := by
      apply tsum_congr
      intro p
      by_cases hp : p.1 = 0
      · have hqp : (q - p).1 ≠ 0 := by rwa [angular_sub_eq_of_angular_eq_zero q p hp]
        rw [hv z (q - p) hqp, mul_zero]
      · rw [hu z p hp, zero_mul]
    _ = 0 := tsum_zero

/-- Profiles with only zero angular modes, with every axial frequency allowed. -/
def layerConstantAlgebra (a : ℝ) : Subalgebra ℚ (SlowProfile a) where
  carrier := {u | ∀ (z : profileDomain a) q, q.1 ≠ 0 → u z q = 0}
  add_mem' := by
    intro u v hu hv z q hq
    rw [add_apply, hu z q hq, hv z q hq, add_zero]
  mul_mem' hu hv := mul_apply_eq_zero_of_angular_support hu hv
  algebraMap_mem' r := by
    intro z q hq
    have h : q ≠ 0 := fun hq0 ↦ hq (congrArg Prod.fst hq0)
    rw [algebraMap_apply, latticeDelta, ite_eq_right h, mul_zero]

/-- Membership means vanishing on all nonzero angular modes in every slow slice. -/
theorem mem_layerConstantAlgebra_iff (u : SlowProfile a) :
    u ∈ layerConstantAlgebra a ↔ ∀ (z : profileDomain a) q, q.1 ≠ 0 → u z q = 0 :=
  Iff.rfl

/-- The angular mean is supported on the zero angular modes. -/
theorem angularMean_mem_layerConstantAlgebra (u : SlowProfile a) :
    angularMean u ∈ layerConstantAlgebra a :=
  (mem_layerConstantAlgebra_iff _).2 fun z q hq ↦ by
    rw [angularMean_apply, ite_eq_right hq]

/-- Angular averaging fixes every angle-independent profile. -/
theorem angularMean_eq_self_of_mem_layerConstantAlgebra {u : SlowProfile a}
    (hu : u ∈ layerConstantAlgebra a) : angularMean u = u := by
  apply ext
  intro z q
  by_cases hq : q.1 = 0
  · rw [angularMean_apply, ite_eq_left hq]
  · rw [angularMean_apply, ite_eq_right hq, (mem_layerConstantAlgebra_iff u).1 hu z q hq]

/-- An angle-independent factor can be pulled out of the angular mean. -/
theorem angularMean_mul_of_mem_layerConstantAlgebra {u : SlowProfile a}
    (hu : u ∈ layerConstantAlgebra a) (v : SlowProfile a) :
    angularMean (u * v) = u * angularMean v := by
  apply ext
  intro z q
  rw [angularMean_apply]
  by_cases hq : q.1 = 0
  · rw [ite_eq_left hq, mul_apply, mul_apply, latticeConv, latticeConv]
    apply tsum_congr
    intro p
    by_cases hp : p.1 = 0
    · rw [angularMean_apply, ite_eq_left ((angular_sub_eq_of_angular_eq_zero q p hp).trans hq)]
    · rw [(mem_layerConstantAlgebra_iff u).1 hu z p hp, zero_mul, zero_mul]
  · rw [ite_eq_right hq]
    exact (mul_apply_eq_zero_of_angular_support ((mem_layerConstantAlgebra_iff u).1 hu)
      ((mem_layerConstantAlgebra_iff _).1 (angularMean_mem_layerConstantAlgebra v)) z q hq).symm

/-- The Fourier angular mean as a linear map over angle-independent profiles. -/
@[expose] def layerAngularMean (a : ℝ) : SlowProfile a →ₗ[layerConstantAlgebra a] SlowProfile a where
  toFun := angularMean
  map_add' u v := by
    apply ext
    intro z q
    rw [add_apply, angularMean_apply, angularMean_apply, angularMean_apply, add_apply]
    split_ifs <;> simp only [add_zero]
  map_smul' u v := by
    simpa only [Subalgebra.smul_def, smul_eq_mul, RingHom.id_apply] using
      angularMean_mul_of_mem_layerConstantAlgebra u.property v

/-- The layer mean is the existing Fourier projection onto zero angular labels. -/
@[simp] theorem layerAngularMean_apply (u : SlowProfile a) :
    layerAngularMean a u = angularMean u :=
  rfl

/-- Slow radial differentiation preserves angular support, including at the boundary. -/
theorem kappaDerivation_mem_layerConstantAlgebra {u : SlowProfile a}
    (hu : u ∈ layerConstantAlgebra a) : kappaDerivation a u ∈ layerConstantAlgebra a := by
  apply (mem_layerConstantAlgebra_iff _).2
  intro z q hq
  rw [kappaDerivation]
  exact u.directionalDerivation_apply_eq_zero _ q
    (fun w ↦ (mem_layerConstantAlgebra_iff u).1 hu w q hq) z

/-- The temporal Fourier derivation kills angle-independent profiles. -/
theorem fastTemporalDerivation_eq_zero_of_mem_layerConstantAlgebra (P : ℕ)
    {u : SlowProfile a} (hu : u ∈ layerConstantAlgebra a) : fastTemporalDerivation P u = 0 := by
  apply ext
  intro z q
  rw [zero_apply]
  by_cases hq : q.1 = 0
  · exact fastTemporalDerivation_apply_of_angular_eq_zero P u z q hq
  · rw [fastTemporalDerivation_apply, (mem_layerConstantAlgebra_iff u).1 hu z q hq, mul_zero]

/-- The first spatial Fourier derivation kills angle-independent profiles. -/
theorem fastSpatialDerivation₁_eq_zero_of_mem_layerConstantAlgebra (P Λ : ℕ)
    {u : SlowProfile a} (hu : u ∈ layerConstantAlgebra a) : fastSpatialDerivation₁ P Λ u = 0 := by
  apply ext
  intro z q
  rw [zero_apply]
  by_cases hq : q.1 = 0
  · exact fastSpatialDerivation₁_apply_of_fst_eq_zero P Λ u z q (congrArg Prod.fst hq)
  · rw [fastSpatialDerivation₁_apply, (mem_layerConstantAlgebra_iff u).1 hu z q hq, mul_zero]

/-- The second spatial Fourier derivation kills angle-independent profiles. -/
theorem fastSpatialDerivation₂_eq_zero_of_mem_layerConstantAlgebra (P Λ : ℕ)
    {u : SlowProfile a} (hu : u ∈ layerConstantAlgebra a) : fastSpatialDerivation₂ P Λ u = 0 := by
  apply ext
  intro z q
  rw [zero_apply]
  by_cases hq : q.1 = 0
  · exact fastSpatialDerivation₂_apply_of_snd_eq_zero P Λ u z q (congrArg Prod.snd hq)
  · rw [fastSpatialDerivation₂_apply, (mem_layerConstantAlgebra_iff u).1 hu z q hq, mul_zero]

/-- The fast temporal derivative has zero angular mean. -/
theorem angularMean_fastTemporalDerivation (P : ℕ) (u : SlowProfile a) :
    angularMean (fastTemporalDerivation P u) = 0 := by
  apply ext
  intro z q
  rw [angularMean_apply, zero_apply]
  split_ifs with hq
  · exact fastTemporalDerivation_apply_of_angular_eq_zero P u z q hq
  · rfl

/-- The sum of the squared fast spatial derivatives has zero angular mean. -/
theorem angularMean_layer_angularSquare (P Λ : ℕ) (u : SlowProfile a) :
    angularMean (fastSpatialDerivation₁ P Λ (fastSpatialDerivation₁ P Λ u) +
      fastSpatialDerivation₂ P Λ (fastSpatialDerivation₂ P Λ u)) = 0 := by
  apply ext
  intro z q
  rw [angularMean_apply, zero_apply]
  split_ifs with hq
  · rw [add_apply, fastSpatialDerivation₁_apply_of_fst_eq_zero _ _ _ _ _ (congrArg Prod.fst hq),
      fastSpatialDerivation₂_apply_of_snd_eq_zero _ _ _ _ _ (congrArg Prod.snd hq), add_zero]
  · rfl

/-- The leading angular Laplacian kills angle-independent profiles. -/
theorem layer_angularSquare_eq_zero_of_mem_layerConstantAlgebra (P Λ : ℕ)
    {u : SlowProfile a} (hu : u ∈ layerConstantAlgebra a) :
    fastSpatialDerivation₁ P Λ (fastSpatialDerivation₁ P Λ u) +
      fastSpatialDerivation₂ P Λ (fastSpatialDerivation₂ P Λ u) = 0 := by
  rw [fastSpatialDerivation₁_eq_zero_of_mem_layerConstantAlgebra P Λ hu,
    fastSpatialDerivation₂_eq_zero_of_mem_layerConstantAlgebra P Λ hu]
  simp only [map_zero, add_zero]

/-- A coefficient-weighted sum of the three fast derivatives kills every angular mean. -/
theorem layer_angularTransport_eq_zero_of_mem_layerConstantAlgebra (P Λ : ℕ)
    (cTime c₁ c₂ : SlowProfile a) {u : SlowProfile a} (hu : u ∈ layerConstantAlgebra a) :
    cTime * fastTemporalDerivation P u + c₁ * fastSpatialDerivation₁ P Λ u +
      c₂ * fastSpatialDerivation₂ P Λ u = 0 := by
  rw [fastTemporalDerivation_eq_zero_of_mem_layerConstantAlgebra P hu,
    fastSpatialDerivation₁_eq_zero_of_mem_layerConstantAlgebra P Λ hu,
    fastSpatialDerivation₂_eq_zero_of_mem_layerConstantAlgebra P Λ hu]
  simp only [mul_zero, add_zero]

/-- Removing the angular mean leaves an oscillatory profile with zero angular mean. -/
theorem angularMean_sub_angularMean (u : SlowProfile a) :
    angularMean (u - angularMean u) = 0 := by
  change layerAngularMean a (u - angularMean u) = 0
  rw [map_sub, layerAngularMean_apply, layerAngularMean_apply,
    angularMean_eq_self_of_mem_layerConstantAlgebra (angularMean_mem_layerConstantAlgebra u),
    sub_self]

end

end SlowProfile

namespace LayerFormalData

open SlowProfile

/-- The averaging rules for the departure-layer operators on slow Fourier
profiles. The oscillatory input is formed by subtracting its angular mean. -/
@[expose] noncomputable def layerProfileMeanRules {a : ℝ} (L : LayerFormalData (SlowProfile a))
    (P Λ : ℕ) (cTime c₁ c₂ zFull : SlowProfile a)
    (hRadial : L.radial = kappaDerivation a)
    (hFast : L.fast = fastTemporalDerivation P)
    (hTransport : ∀ u, L.angularTransport u =
      cTime * fastTemporalDerivation P u + c₁ * fastSpatialDerivation₁ P Λ u +
        c₂ * fastSpatialDerivation₂ P Λ u)
    (hSquare : ∀ u, L.angularSquare u =
      fastSpatialDerivation₁ P Λ (fastSpatialDerivation₁ P Λ u) +
        fastSpatialDerivation₂ P Λ (fastSpatialDerivation₂ P Λ u))
    (hZ : L.z = zFull - angularMean zFull) :
    LayerMeanRules L (layerConstantAlgebra a) where
  mean := layerAngularMean a
  mean_mem := angularMean_mem_layerConstantAlgebra
  mean_const := angularMean_eq_self_of_mem_layerConstantAlgebra
  radial_mem := by
    intro u hu
    rw [hRadial]
    exact kappaDerivation_mem_layerConstantAlgebra hu
  angular_const := by
    intro u hu
    rw [hTransport]
    exact layer_angularTransport_eq_zero_of_mem_layerConstantAlgebra P Λ cTime c₁ c₂ hu
  fast_const := by
    intro u hu
    rw [hFast]
    exact fastTemporalDerivation_eq_zero_of_mem_layerConstantAlgebra P hu
  mean_fast u := by
    rw [layerAngularMean_apply, hFast]
    exact angularMean_fastTemporalDerivation P u
  mean_square u := by
    rw [layerAngularMean_apply, hSquare]
    exact angularMean_layer_angularSquare P Λ u
  mean_z := by
    rw [layerAngularMean_apply, hZ]
    exact angularMean_sub_angularMean zFull

end LayerFormalData

end NLW
