module

public import NLW.Acoustic.GraphSignedNullTrace

import all NLW.Acoustic.GraphSignedNullArc
import all NLW.Acoustic.GraphSignedNullTrace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Linarith

/-! # The physical chart of a phase graph of finite regularity

Section 7.2: the change to physical coordinates. For a profile `ψ` with `n ≥ 1` continuous
derivatives and positive slope over a ball, the map from the graph coordinates `(a, y)` to physical
time and position is a chart with `n` continuous derivatives in both directions, and its inverse is
given by the global phase `physicalGraphPhase ψ`.
-/

public section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- The logarithmic change of variables is differentiable at negative times. -/
theorem differentiableAt_physicalToSimilarity {p : ST} (hp : p.1 < 0) :
    DifferentiableAt ℝ (physicalToSimilarity : ST → ST) p := by
  have hlog := (Real.differentiableAt_log (neg_pos.mpr hp).ne').comp p
    (differentiableAt_fst (𝕜 := ℝ) (E := ℝ) (F := Space)).neg
  exact hlog.neg.prodMk (((differentiableAt_fst (𝕜 := ℝ) (E := ℝ) (F := Space)).neg.inv
    (neg_pos.mpr hp).ne').smul differentiableAt_snd)

/-- The global phase inverts the graph at a point over which the slope is positive. -/
theorem physicalGraphPhase_physicalGraphMap_of_differentiable {ψ : ST → ℝ}
    (hψ : Differentiable ℝ ψ) (z : ST) (hw : ∀ a, 0 < phaseGraphSlope 1 ψ (a, z.2)) :
    physicalGraphPhase ψ (physicalGraphMap ψ z) = z.1 := by
  have hmono : StrictMono fun a : ℝ ↦ a + ψ (a, z.2) := by
    refine strictMono_of_deriv_pos fun a ↦ ?_
    have hline : HasDerivAt (fun u : ℝ ↦ (u, z.2)) ((1, 0) : ST) a :=
      (hasDerivAt_id' a).prodMk (hasDerivAt_const a z.2)
    have hd := (hψ (a, z.2)).hasFDerivAt.comp_hasDerivAt a hline
    have hadd : HasDerivAt (fun u ↦ u + ψ (u, z.2)) (1 + fderiv ℝ ψ (a, z.2) (1, 0)) a :=
      (hasDerivAt_id' a).add hd
    rw [hadd.deriv]
    simpa only [phaseGraphSlope, one_mul] using hw a
  rw [physicalGraphPhase, physicalGraphMap, physicalToSimilarity_similarityToPhysical]
  exact leftInverse_invFun hmono.injective z.1

/-- The differential of the graph map is invertible where the slope does not vanish. -/
private theorem injective_fderiv_physicalGraphMap {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0) :
    Injective (fderiv ℝ (physicalGraphMap ψ) z) := by
  have hg : HasFDerivAt (fun q : ST ↦ (q.1 + ψ q, q.2))
      ((ContinuousLinearMap.fst ℝ ℝ Space + fderiv ℝ ψ z).prod
        (ContinuousLinearMap.snd ℝ ℝ Space)) z :=
    (hasFDerivAt_fst.add hψ.hasFDerivAt).prodMk hasFDerivAt_snd
  have hP : DifferentiableAt ℝ (physicalGraphMap ψ) z :=
    ((contDiff_similarityToPhysical (E := Space)).differentiable (by simp) _).comp z
      hg.differentiableAt
  have hneg : (physicalGraphMap ψ z).1 < 0 := neg_neg_of_pos (Real.exp_pos _)
  have hS : DifferentiableAt ℝ (physicalToSimilarity : ST → ST) (physicalGraphMap ψ z) :=
    differentiableAt_physicalToSimilarity hneg
  have he : (physicalToSimilarity : ST → ST) ∘ physicalGraphMap ψ =
      fun q : ST ↦ (q.1 + ψ q, q.2) :=
    funext fun q ↦ physicalToSimilarity_similarityToPhysical _
  have hc := hS.hasFDerivAt.comp z hP.hasFDerivAt
  rw [he] at hc
  have hd := hc.unique hg
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  have h := congrArg (fun A : ST →L[ℝ] ST ↦ A v) hd
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h
  have h₂ : v.2 = 0 := (congrArg Prod.snd h).symm
  have h₁ : v.1 + fderiv ℝ ψ z v = 0 := (congrArg Prod.fst h).symm
  have hv' : v = v.1 • ((1, 0) : ST) := by
    refine Prod.ext ?_ ?_
    · change v.1 = v.1 * 1
      rw [mul_one]
    · change v.2 = v.1 • (0 : Space)
      rw [h₂, smul_zero]
  have h₃ : v.1 * phaseGraphSlope 1 ψ z = 0 := by
    rw [hv', map_smul, smul_eq_mul] at h₁
    simp only [phaseGraphSlope, one_mul]
    change v.1 * 1 + v.1 * fderiv ℝ ψ z (1, 0) = 0 at h₁
    rw [mul_add]
    exact h₁
  rw [hv', (mul_eq_zero.mp h₃).resolve_right hw, zero_smul]

/-- The differential of the graph map as a continuous linear equivalence. -/
private theorem exists_equiv_fderiv_physicalGraphMap {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0) :
    ∃ A : ST ≃L[ℝ] ST, (A : ST →L[ℝ] ST) = fderiv ℝ (physicalGraphMap ψ) z := by
  let l : ST →ₗ[ℝ] ST := fderiv ℝ (physicalGraphMap ψ) z
  have hl : Injective l := injective_fderiv_physicalGraphMap hψ hw
  exact ⟨(LinearEquiv.ofInjectiveEndo l hl).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- A profile with `n ≥ 1` derivatives and positive slope over the ball of radius `R` gives a chart
from the graph coordinates over that ball to physical time and position. The inverse is given by
the global phase, and both directions have `n` derivatives. -/
theorem exists_nullChart {ψ : ST → ℝ} {R : ℝ} {n : ℕ∞ω} (hn : 1 ≤ n) (hn' : n ≤ ∞)
    (hψ : ContDiff ℝ n ψ) (hw : ∀ z : ST, z.2 ∈ ball (0 : Space) R → 0 < phaseGraphSlope 1 ψ z) :
    ∃ Φ : OpenPartialHomeomorph ST ST,
      (Φ : ST → ST) = physicalGraphMap ψ ∧
      (Φ.symm : ST → ST) = physicalGraphCoordinates (physicalGraphPhase ψ) ∧
      Φ.source = {z : ST | z.2 ∈ ball (0 : Space) R} ∧
      ContDiffOn ℝ n Φ Φ.source ∧ ContDiffOn ℝ n Φ.symm Φ.target := by
  have hn₀ : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hd : Differentiable ℝ ψ := hψ.differentiable hn₀
  have hP : ContDiff ℝ n (physicalGraphMap ψ) :=
    ((contDiff_similarityToPhysical (E := Space)).of_le hn').comp
      ((contDiff_fst.add hψ).prodMk contDiff_snd)
  let S : Set ST := {z : ST | z.2 ∈ ball (0 : Space) R}
  have hS : IsOpen S := isOpen_ball.preimage continuous_snd
  have hleft (z : ST) (hz : z ∈ S) :
      physicalGraphCoordinates (physicalGraphPhase ψ) (physicalGraphMap ψ z) = z := by
    refine Prod.ext (physicalGraphPhase_physicalGraphMap_of_differentiable hd z
      fun a ↦ hw (a, z.2) hz) ?_
    have h := congrArg Prod.snd (physicalToSimilarity_similarityToPhysical (z.1 + ψ z, z.2))
    exact h
  let e : PartialEquiv ST ST := {
    toFun := physicalGraphMap ψ
    invFun := physicalGraphCoordinates (physicalGraphPhase ψ)
    source := S
    target := physicalGraphMap ψ '' S
    map_source' := fun _ hz ↦ mem_image_of_mem _ hz
    map_target' := by rintro _ ⟨z, hz, rfl⟩; rwa [hleft z hz]
    left_inv' := hleft
    right_inv' := by rintro _ ⟨z, hz, rfl⟩; rw [hleft z hz] }
  have hopen : IsOpenMap (S.domRestrict (physicalGraphMap ψ)) := by
    refine isOpenMap_iff_nhds_le.mpr fun z ↦ ?_
    obtain ⟨A, hA⟩ := exists_equiv_fderiv_physicalGraphMap (hd z.1) (hw z.1 z.2).ne'
    have hs : HasStrictFDerivAt (physicalGraphMap ψ) (A : ST →L[ℝ] ST) z.1 := by
      exact hP.contDiffAt.hasStrictFDerivAt (hA ▸ (hP.differentiable hn₀ _).hasFDerivAt) hn₀
    have h := hs.map_nhds_eq_of_equiv
    change 𝓝 (physicalGraphMap ψ z.1) ≤ map (physicalGraphMap ψ ∘ Subtype.val) (𝓝 z)
    rw [← h, ← map_map, map_nhds_subtypeVal, hS.nhdsWithin_eq z.2]
  let Φ : OpenPartialHomeomorph ST ST :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict e hP.continuous.continuousOn hopen hS
  refine ⟨Φ, rfl, rfl, rfl, hP.contDiffOn, fun p hp ↦ ?_⟩
  have hz : Φ.symm p ∈ S := Φ.map_target hp
  obtain ⟨A, hA⟩ := exists_equiv_fderiv_physicalGraphMap (hd (Φ.symm p)) (hw _ hz).ne'
  refine (Φ.contDiffAt_symm hp (f₀' := A) ?_ hP.contDiffAt).contDiffWithinAt
  rw [hA]
  exact (hP.differentiable hn₀ _).hasFDerivAt

end NLW
