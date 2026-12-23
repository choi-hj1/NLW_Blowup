module

public import NLW.Acoustic.OuterPhaseProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading primitive as a sum of waves

Theorem 2 (Section 6.4). This file defines the wave entries `∂_ϑ Φ`, `∂_ϑ² Φ`, `ε dϑ` of a term `ε²
Φ(q, ϑ(q))` and adds descriptions `OuterPhaseLeading` over a finite family: a sum of single terms
with error `η` each has error the number of terms times `η`. The error of one term is in
`OuterPhaseTerm`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {J ε η η' g₁ g₂ g₁' g₂' κ K : ℝ} {s : Finset ι} {w : ι → OuterPhaseWave}
  {G E : Profile → ℝ} {n : UnitSphere}

/-- The descriptions by disjoint families of waves add up. -/
theorem OuterPhaseLeading.add_disjoint [DecidableEq ι] {s' : Finset ι} (hs : Disjoint s s')
    (h : OuterPhaseLeading J ε η g₁ g₂ s w G κ n) (h' : OuterPhaseLeading J ε η' g₁' g₂' s' w E κ n) :
    OuterPhaseLeading J ε (η + η') (g₁ + g₁') (g₂ + g₂') (s ∪ s') w (fun q ↦ G q + E q) κ n := by
  have hG := h.regular
  have hE := h'.regular
  have hd : fderiv ℝ (fun q ↦ G q + E q) (0, κ, (n : Space)) =
      fderiv ℝ G (0, κ, (n : Space)) + fderiv ℝ E (0, κ, (n : Space)) :=
    fderiv_fun_add (hG.differentiableAt (by norm_num)) (hE.differentiableAt (by norm_num))
  refine ⟨hG.add hE, ?_, fun t v hv ↦ ?_, fun t r t' r' v hv ↦ ?_, fun Y e hY he ↦ ?_⟩
  · rw [hd, add_apply, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h.radial_first h'.radial_first)
  · rw [hd, add_apply, Finset.sum_union hs, mul_add, add_sub_add_comm]
    exact ((abs_add_le _ _).trans (add_le_add (h.slow_first t v hv)
      (h'.slow_first t v hv))).trans_eq (by ring)
  · rw [outerPhaseSecond_add hG hE, Finset.sum_union hs]
    have h₂ := (abs_add_le _ _).trans (add_le_add (h.second t r t' r' v hv) (h'.second t r t' r' v hv))
    refine le_trans (le_of_eq ?_) (h₂.trans_eq (by ring))
    congr 1
    ring
  · have h₂ : ⟪rayGeomHess J (fun q ↦ G q + E q) 0 κ n Y, e⟫_ℝ =
        ⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ + ⟪rayGeomHess J E 0 κ n Y, e⟫_ℝ := by
      rw [inner_outerPhase_hessian (hG.add hE) hY he, inner_outerPhase_hessian hG hY he,
        inner_outerPhase_hessian hE hY he, outerPhaseSecond_add hG hE, hd, add_apply]
      ring
    rw [h₂, Finset.sum_union hs, add_sub_add_comm]
    exact ((abs_add_le _ _).trans (add_le_add (h.hessian Y e hY he)
      (h'.hessian Y e hY he))).trans_eq (by ring)

/-- The zero profile. -/
theorem outerPhaseLeading_zero (J ε κ : ℝ) (w : ι → OuterPhaseWave) (n : UnitSphere) :
    OuterPhaseLeading J ε 0 0 0 ∅ w (fun _ ↦ 0) κ n := by
  have h₁ : fderiv ℝ (fun _ : Profile ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun q ↦ fderiv_const_apply 0
  have h₂ (p v v' : Profile) : outerPhaseSecond (fun _ : Profile ↦ (0 : ℝ)) p v v' = 0 := by
    rw [outerPhaseSecond, h₁, fderiv_fun_const]
    rfl
  refine ⟨contDiffAt_const, by simp, fun t v hv ↦ by simp, fun t r t' r' v hv ↦ by simp [h₂],
    fun Y e hY he ↦ ?_⟩
  rw [inner_outerPhase_hessian contDiffAt_const hY he, h₂]
  simp

/-- The descriptions of the single terms add up over a finite family. -/
theorem outerPhaseLeading_sum {G : ι → Profile → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, OuterPhaseLeading J ε η 0 0 {i} w (G i) κ n) :
    OuterPhaseLeading J ε (s.card * η) 0 0 s w (fun q ↦ ∑ i ∈ s, G i q) κ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using outerPhaseLeading_zero J ε κ w n
  | insert i s hi ih =>
    have h₁ := h i (Finset.mem_insert_self i s)
    have h₂ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    have h₃ := h₁.add_disjoint (Finset.disjoint_singleton_left.mpr hi) h₂
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [Finset.insert_eq, show ((s.card : ℝ) + 1) * η = η + s.card * η by ring]
    simpa only [add_zero] using h₃

/-- The entries of the wave of a term `ε² Φ(q, ϑ(q))` at the point `(0, κ, n)`. -/
@[expose] def outerPhaseWaveAt (J ε : ℝ) (Φ : Profile × ℝ → ℝ) (ϑ : Profile → ℝ) (p : Profile) :
    OuterPhaseWave where
  slope := ε * fderiv ℝ ϑ p (1, 0, 0)
  radial := ε * fderiv ℝ ϑ p (0, 1, 0)
  space := (InnerProductSpace.toDual ℝ Space).symm ((ε * J⁻¹) • (fderiv ℝ ϑ p).comp
    ((0 : Space →L[ℝ] ℝ).prod ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space))))
  first := fderiv ℝ Φ (p, ϑ p) (0, 1)
  second := fderiv ℝ (fderiv ℝ Φ) (p, ϑ p) (0, 1) (0, 1)

/-- The phase of the wave is the scaled differential of the phase function. -/
theorem outerPhaseWaveAt_phase (J ε : ℝ) (Φ : Profile × ℝ → ℝ) (ϑ : Profile → ℝ) (p : Profile)
    (t r : ℝ) (v : Space) :
    (outerPhaseWaveAt J ε Φ ϑ p).phase t r v = ε * fderiv ℝ ϑ p (t, r, J⁻¹ • v) := by
  have h₁ : ⟪(outerPhaseWaveAt J ε Φ ϑ p).space, v⟫_ℝ = ε * J⁻¹ * fderiv ℝ ϑ p (0, 0, v) := by
    rw [outerPhaseWaveAt, InnerProductSpace.toDual_symm_apply]
    rfl
  have h₂ : ((t, r, J⁻¹ • v) : Profile) =
      t • ((1, 0, 0) : Profile) + r • ((0, 1, 0) : Profile) + J⁻¹ • ((0, 0, v) : Profile) := by simp
  rw [OuterPhaseWave.phase, h₁, h₂]
  simp only [map_add, map_smul, smul_eq_mul, outerPhaseWaveAt]
  ring

end NLW
