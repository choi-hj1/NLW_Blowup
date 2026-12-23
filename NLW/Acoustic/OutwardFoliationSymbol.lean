module

public import NLW.Acoustic.TimeLineClosePerturbed

import all NLW.Acoustic.TimeLineClosePerturbed
import all NLW.Acoustic.TimeLineTransference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The principal form of the acoustic operator on a covector

Section 6.5, Theorem 3; Section 6.2, (6.6). This module computes the second-order principal form; it
does not establish positivity of the first-order time matrix. We compute this form for the actual
jet map. With `V` the scale-free velocity and `V₀` its time component, `ζ v = ∑ i, (V v)_i ξ_i`, `m`
the mass square and `P` the wave trace of `V₀ ζ`, it equals `-(tr ζ² + 2 α P² / m) / ((1 + p₀) m)`.
Neither the damping nor the shift enters.

For the radial covector `ξ = ∇ ‖y‖²` the form is explicit. It is negative at
the light cone `‖y‖ = 1` and outside it when `α > 0`, `s > 0` and `N > 0`
(with the notation of the radial theorem); without the signs of `s` and `N`
the form can be positive.
-/

public section

noncomputable section

open Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "State" => ST × ℝ × (Fin 4 → ℝ)
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "UnitJet" => Space × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)

/-- The scale-free velocity of the direction `v`, paired with the covector `ξ`. -/
@[expose] def outwardFoliationPairing (y : Space) (p ξ : Fin 4 → ℝ) (v : ST) : ℝ :=
  (v.1 - ∑ i, boxCoordinates (0, v.2 + v.1 • y) i * p i) / (1 + p 0) * ξ 0 +
    ∑ i : Fin 3, (v.2 + v.1 • y) i * ξ i.succ

/-- The time component of the scale-free velocity of the direction `v`. -/
@[expose] def outwardFoliationTime (y : Space) (p : Fin 4 → ℝ) (v : ST) : ℝ :=
  (v.1 - ∑ i, boxCoordinates (0, v.2 + v.1 • y) i * p i) / (1 + p 0)

/-- The mass square of the graph derivative `p` at the point `y`. -/
@[expose] def outwardFoliationMass (y : Space) (p : Fin 4 → ℝ) : ℝ :=
  graphWaveTrace fun v ↦ outwardFoliationTime y p v ^ 2

private theorem outwardFoliation_pairing_eq (y : Space) (p ξ : Fin 4 → ℝ) (v : ST) :
    ∑ i, boxCoordinates (unitAcousticVelocity v (y, p)) i * ξ i =
      outwardFoliationPairing y p ξ v := by
  rw [Fin.sum_univ_succ]
  rfl

private theorem outwardFoliation_hasDerivAt_velocity (y : Space) {p : Fin 4 → ℝ}
    (ξ : Fin 4 → ℝ) (hs : 1 + p 0 ≠ 0) (v : ST) :
    fderiv ℝ (fun q ↦ (unitAcousticVelocity v q).1) (y, p) (0, ξ) =
      -outwardFoliationPairing y p ξ v / (1 + p 0) := by
  have hd : DifferentiableAt ℝ (fun q ↦ (unitAcousticVelocity v q).1) (y, p) :=
    (analyticAt_fst.comp (analyticAt_unitAcousticVelocity hs v)).differentiableAt
  have hline : HasDerivAt (fun t : ℝ ↦ ((y, p) : Space × (Fin 4 → ℝ)) + t • (0, ξ)) (0, ξ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((0, ξ) : Space × (Fin 4 → ℝ))).const_add (y, p)
  have h₁ := (show HasFDerivAt (fun q ↦ (unitAcousticVelocity v q).1)
    (fderiv ℝ (fun q ↦ (unitAcousticVelocity v q).1) (y, p))
      (((y, p) : Space × (Fin 4 → ℝ)) + (0 : ℝ) • (0, ξ)) by
        simpa using hd.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
  let c : Fin 4 → ℝ := fun i ↦ boxCoordinates (0, v.2 + v.1 • y) i
  have h₂ : HasDerivAt (fun t : ℝ ↦ (v.1 - (∑ i, c i * p i + t * ∑ i, c i * ξ i)) /
      (1 + (p 0 + t * ξ 0)))
      (((-∑ i, c i * ξ i) * (1 + p 0) - (v.1 - ∑ i, c i * p i) * ξ 0) / (1 + p 0) ^ 2) 0 := by
    have hn : HasDerivAt (fun t : ℝ ↦ v.1 - (∑ i, c i * p i + t * ∑ i, c i * ξ i))
        (-∑ i, c i * ξ i) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (∑ i, c i * ξ i)).const_add
        (∑ i, c i * p i)).const_sub v.1
    have hdn : HasDerivAt (fun t : ℝ ↦ 1 + (p 0 + t * ξ 0)) (ξ 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ξ 0)).const_add (p 0)).const_add 1
    convert hn.div hdn (by simpa using hs) using 1
    simp
  have he : ((fun q ↦ (unitAcousticVelocity v q).1) ∘
      fun t : ℝ ↦ ((y, p) : Space × (Fin 4 → ℝ)) + t • (0, ξ)) =
      fun t : ℝ ↦ (v.1 - (∑ i, c i * p i + t * ∑ i, c i * ξ i)) / (1 + (p 0 + t * ξ 0)) := by
    funext t
    simp only [Function.comp_apply, unitAcousticVelocity, Prod.mk_add_mk, Prod.smul_mk,
      smul_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [he] at h₁
  rw [h₁.unique h₂, ← outwardFoliation_pairing_eq,
    Fin.sum_univ_succ (f := fun i ↦ boxCoordinates (unitAcousticVelocity v (y, p)) i * ξ i),
    Fin.sum_univ_succ (f := fun i ↦ c i * ξ i)]
  have hc0 : c 0 = 0 := rfl
  have hu0 : boxCoordinates (unitAcousticVelocity v (y, p)) 0 =
      (v.1 - ∑ i, c i * p i) / (1 + p 0) := rfl
  have huj (j : Fin 3) : boxCoordinates (unitAcousticVelocity v (y, p)) j.succ = c j.succ := rfl
  simp only [hc0, hu0, huj]
  field_simp
  ring

private theorem outwardFoliation_fderiv_mass (y : Space) {p : Fin 4 → ℝ} (ξ : Fin 4 → ℝ)
    (hs : 1 + p 0 ≠ 0) :
    fderiv ℝ unitAcousticMassSq (y, p) (0, ξ) =
      -2 * graphWaveTrace (fun v ↦ outwardFoliationTime y p v * outwardFoliationPairing y p ξ v) /
        (1 + p 0) := by
  have hv (v : ST) : HasFDerivAt (fun q ↦ (unitAcousticVelocity v q).1 ^ 2)
      ((2 * outwardFoliationTime y p v) •
        fderiv ℝ (fun q ↦ (unitAcousticVelocity v q).1) (y, p)) (y, p) := by
    have hd : DifferentiableAt ℝ (fun q ↦ (unitAcousticVelocity v q).1) (y, p) :=
      (analyticAt_fst.comp (analyticAt_unitAcousticVelocity hs v)).differentiableAt
    simpa [outwardFoliationTime, unitAcousticVelocity] using hd.hasFDerivAt.pow 2
  have h : HasFDerivAt unitAcousticMassSq _ (y, p) := (hv (1, 0)).sub
    (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hv (0, EuclideanSpace.basisFun (Fin 3) ℝ i))
  rw [h.fderiv]
  simp only [Fin.sum_univ_three, sub_apply, add_apply, smul_apply, smul_eq_mul,
    outwardFoliation_hasDerivAt_velocity y ξ hs, graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk]
  field_simp
  ring

private theorem outwardFoliation_direction (y : Space) (p ξ : Fin 4 → ℝ)
    (K : Fin 4 → Fin 4 → ℝ) (t : ℝ) (v : ST) :
    unitAcousticJetDirection (y, p) (K + t • fun i j ↦ ξ i * ξ j) v =
      unitAcousticJetDirection (y, p) K v +
        (t * outwardFoliationPairing y p ξ v) • ((0 : ST), (0 : ℝ), ξ) := by
  rw [← outwardFoliation_pairing_eq, Finset.mul_sum, Finset.sum_smul, unitAcousticJetDirection,
    unitAcousticJetDirection, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Prod.ext (by simp) (Prod.ext (by simp) (funext fun j ↦ ?_))
  simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Sections 6.2 and 6.5: the principal form of the acoustic operator on the covector `ξ`, at a
nondegenerate jet of the graph. -/
theorem fderiv_unitAcousticJetMap_covector (α δ : ℝ) (y : Space) {p : Fin 4 → ℝ}
    (K : Fin 4 → Fin 4 → ℝ) (ξ : Fin 4 → ℝ) (hs : 1 + p 0 ≠ 0)
    (hm : outwardFoliationMass y p ≠ 0) :
    fderiv ℝ (unitAcousticJetMap α δ) (y, p, K) (0, 0, fun i j ↦ ξ i * ξ j) =
      -(graphWaveTrace (fun v ↦ outwardFoliationPairing y p ξ v ^ 2) +
          2 * α * graphWaveTrace (fun v ↦
            outwardFoliationTime y p v * outwardFoliationPairing y p ξ v) ^ 2 /
              outwardFoliationMass y p) /
        ((1 + p 0) * outwardFoliationMass y p) := by
  have hm' : unitAcousticMassSq (y, p) = outwardFoliationMass y p := rfl
  let N : Fin 4 → Fin 4 → ℝ := fun i j ↦ ξ i * ξ j
  let ζ := outwardFoliationPairing y p ξ
  let T := outwardFoliationTime y p
  let P := graphWaveTrace fun v ↦ T v * ζ v
  set m := outwardFoliationMass y p with hmdef
  have hd : HasFDerivAt (unitAcousticJetMap α δ) (fderiv ℝ (unitAcousticJetMap α δ) (y, p, K))
      (((y, p, K) : UnitJet) + (0 : ℝ) • (0, 0, N)) := by
    rw [zero_smul, add_zero]
    exact (analyticAt_unitAcousticJetMap (ypK := (y, p, K)) α δ hs
      (hm'.trans_ne hm)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ ((y, p, K) : UnitJet) + t • (0, 0, N)) (0, 0, N) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, N) : UnitJet)).const_add (y, p, K)
  have h₁ := hd.comp_hasDerivAt (0 : ℝ) hline
  have he : (unitAcousticJetMap α δ ∘ fun t : ℝ ↦ ((y, p, K) : UnitJet) + t • (0, 0, N)) =
      fun t : ℝ ↦ unitAcousticJetMap α δ (y, p, K) +
        t * (-(graphWaveTrace (fun v ↦ ζ v ^ 2) + 2 * α * P ^ 2 / m) / ((1 + p 0) * m)) := by
    funext t
    have hpt : ((y, p, K) : UnitJet) + t • (0, 0, N) = (y, p, K + t • N) := by simp
    have hacc (v : ST) :
        ((unitAcousticJetDirection (y, p) (K + t • N) v).1.1 +
            (unitAcousticJetDirection (y, p) (K + t • N) v).2.1) *
              (unitAcousticVelocity v (y, p)).1 +
          fderiv ℝ (fun q ↦ (unitAcousticVelocity v q).1) (y, p)
            ((unitAcousticJetDirection (y, p) (K + t • N) v).1.2,
              (unitAcousticJetDirection (y, p) (K + t • N) v).2.2) =
        (((unitAcousticJetDirection (y, p) K v).1.1 +
            (unitAcousticJetDirection (y, p) K v).2.1) * (unitAcousticVelocity v (y, p)).1 +
          fderiv ℝ (fun q ↦ (unitAcousticVelocity v q).1) (y, p)
            ((unitAcousticJetDirection (y, p) K v).1.2,
              (unitAcousticJetDirection (y, p) K v).2.2)) +
          -t / (1 + p 0) * ζ v ^ 2 := by
      rw [outwardFoliation_direction]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
      rw [show ((unitAcousticJetDirection (y, p) K v).1.2,
          (unitAcousticJetDirection (y, p) K v).2.2 +
            (t * outwardFoliationPairing y p ξ v) • ξ) =
        ((unitAcousticJetDirection (y, p) K v).1.2, (unitAcousticJetDirection (y, p) K v).2.2) +
          (t * outwardFoliationPairing y p ξ v) • ((0 : Space), ξ) by simp, map_add, map_smul,
        outwardFoliation_hasDerivAt_velocity y ξ hs, smul_eq_mul]
      ring
    have hlog (v : ST) :
        (unitAcousticVelocity v (y, p)).1 *
          (2 * ((unitAcousticJetDirection (y, p) (K + t • N) v).1.1 +
            (unitAcousticJetDirection (y, p) (K + t • N) v).2.1) +
          fderiv ℝ unitAcousticMassSq (y, p)
            ((unitAcousticJetDirection (y, p) (K + t • N) v).1.2,
              (unitAcousticJetDirection (y, p) (K + t • N) v).2.2) / m) =
        (unitAcousticVelocity v (y, p)).1 *
          (2 * ((unitAcousticJetDirection (y, p) K v).1.1 +
            (unitAcousticJetDirection (y, p) K v).2.1) +
          fderiv ℝ unitAcousticMassSq (y, p)
            ((unitAcousticJetDirection (y, p) K v).1.2,
              (unitAcousticJetDirection (y, p) K v).2.2) / m) +
          -2 * t * P / ((1 + p 0) * m) * (T v * ζ v) := by
      rw [outwardFoliation_direction]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
      rw [show ((unitAcousticJetDirection (y, p) K v).1.2,
          (unitAcousticJetDirection (y, p) K v).2.2 +
            (t * outwardFoliationPairing y p ξ v) • ξ) =
        ((unitAcousticJetDirection (y, p) K v).1.2, (unitAcousticJetDirection (y, p) K v).2.2) +
          (t * outwardFoliationPairing y p ξ v) • ((0 : Space), ξ) by simp, map_add, map_smul,
        outwardFoliation_fderiv_mass y ξ hs, smul_eq_mul]
      change T v * _ = T v * _ + _
      field_simp
      ring
    have htr (F G : ST → ℝ) (c : ℝ) :
        graphWaveTrace (fun v ↦ F v + c * G v) = graphWaveTrace F + c * graphWaveTrace G := by
      rw [show (fun v ↦ F v + c * G v) = F + c • G from rfl, map_add, map_smul, smul_eq_mul]
    simp only [Function.comp_apply, hpt]
    unfold unitAcousticJetMap
    dsimp only
    simp only [hm']
    simp_rw [hacc, hlog, htr]
    have key (A B Z : ℝ) : (A + -t / (1 + p 0) * Z +
        α * (B + -2 * t * P / ((1 + p 0) * m) * P)) / m + (1 + 2 * α) * δ =
          (A + α * B) / m + (1 + 2 * α) * δ +
            t * (-(Z + 2 * α * P ^ 2 / m) / ((1 + p 0) * m)) := by
      field_simp
      ring
    exact key _ _ _
  rw [he] at h₁
  have h₂ : HasDerivAt (fun t : ℝ ↦ unitAcousticJetMap α δ (y, p, K) +
      t * (-(graphWaveTrace (fun v ↦ ζ v ^ 2) + 2 * α * P ^ 2 / m) / ((1 + p 0) * m)))
      (-(graphWaveTrace (fun v ↦ ζ v ^ 2) + 2 * α * P ^ 2 / m) / ((1 + p 0) * m)) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const
      (-(graphWaveTrace (fun v ↦ ζ v ^ 2) + 2 * α * P ^ 2 / m) / ((1 + p 0) * m))).const_add
        (unitAcousticJetMap α δ (y, p, K))
  exact h₁.unique h₂

/-- The same form for the jet map in graph coordinates. The time coordinate
and the value of the graph cancel. -/
theorem fderiv_graphTrialAcousticJetMap_covector (α δ : ℝ) (z : ST) (J : Jet) (ξ : Fin 4 → ℝ)
    (hs : 1 + J.2.1 0 ≠ 0) (hm : outwardFoliationMass z.2 J.2.1 ≠ 0) :
    fderiv ℝ (graphTrialAcousticJetMap α δ z) J (0, 0, fun i j ↦ ξ i * ξ j) =
      -(graphWaveTrace (fun v ↦ outwardFoliationPairing z.2 J.2.1 ξ v ^ 2) +
          2 * α * graphWaveTrace (fun v ↦
            outwardFoliationTime z.2 J.2.1 v * outwardFoliationPairing z.2 J.2.1 ξ v) ^ 2 /
              outwardFoliationMass z.2 J.2.1) /
        ((1 + J.2.1 0) * outwardFoliationMass z.2 J.2.1) :=
  (fderiv_graphTrialAcousticJetMap_eq_unit α δ z J _ hs hm).trans
    (fderiv_unitAcousticJetMap_covector α δ z.2 J.2.2 ξ hs hm)

/-- The mass square of a graph derivative in closed form. -/
theorem outwardFoliationMass_eq (y : Space) (p : Fin 4 → ℝ) :
    outwardFoliationMass y p =
      ((1 - ∑ j : Fin 3, y j * p j.succ) ^ 2 - ∑ j : Fin 3, p j.succ ^ 2) / (1 + p 0) ^ 2 := by
  unfold outwardFoliationMass outwardFoliationTime
  generalize 1 + p 0 = d
  simp [graphWaveTrace, Fin.sum_univ_succ, div_pow]
  ring

/-- The principal form on the radial covector `∇ ‖y‖²`. With `q = ‖y‖²`,
`s = 1 + ∂ₜψ`, `l = 1 - ⟪∇ψ, y⟫` and `N = l² - |∇ψ|²`, it is
`-(4 s / N) (q (q - 1) + 2 α (1 + (q - 1) l)² / N)`. -/
theorem fderiv_graphTrialAcousticJetMap_radial (α δ : ℝ) (z : ST) (J : Jet) {s l N q : ℝ}
    (hs : s = 1 + J.2.1 0) (hl : l = 1 - ∑ j : Fin 3, z.2 j * J.2.1 j.succ)
    (hN : N = l ^ 2 - ∑ j : Fin 3, J.2.1 j.succ ^ 2) (hq : q = ∑ j : Fin 3, z.2 j ^ 2)
    (hs0 : s ≠ 0) (hN0 : N ≠ 0) :
    fderiv ℝ (graphTrialAcousticJetMap α δ z) J (0, 0, fun i j ↦
        (Fin.cons 0 (fun k ↦ 2 * z.2 k) : Fin 4 → ℝ) i *
          (Fin.cons 0 (fun k ↦ 2 * z.2 k) : Fin 4 → ℝ) j) =
      -(4 * s / N * (q * (q - 1) + 2 * α * (1 + (q - 1) * l) ^ 2 / N)) := by
  have hM : outwardFoliationMass z.2 J.2.1 = N / s ^ 2 := by
    rw [outwardFoliationMass_eq, hN, hl, hs]
  have hM0 : outwardFoliationMass z.2 J.2.1 ≠ 0 := hM ▸ div_ne_zero hN0 (pow_ne_zero 2 hs0)
  rw [fderiv_graphTrialAcousticJetMap_covector α δ z J _ (hs ▸ hs0) hM0, hM, ← hs]
  have h₁ : graphWaveTrace (fun v ↦ outwardFoliationPairing z.2 J.2.1
      (Fin.cons 0 (fun k ↦ 2 * z.2 k)) v ^ 2) = 4 * (q * (q - 1)) := by
    rw [hq]
    simp [graphWaveTrace, outwardFoliationPairing, Fin.sum_univ_succ]
    ring
  have h₂ : graphWaveTrace (fun v ↦ outwardFoliationTime z.2 J.2.1 v *
      outwardFoliationPairing z.2 J.2.1 (Fin.cons 0 (fun k ↦ 2 * z.2 k)) v) =
      2 * (1 + (q - 1) * l) / s := by
    rw [hq, hl]
    unfold outwardFoliationTime outwardFoliationPairing
    rw [← hs]
    simp [graphWaveTrace, Fin.sum_univ_succ]
    field_simp
    ring
  rw [h₁, h₂]
  field_simp
  ring

end NLW
