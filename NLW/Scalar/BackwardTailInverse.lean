module

public import NLW.Scalar.BackwardPhysicalEstimate
public import NLW.Scalar.BackwardPrescribedWeight
public import NLW.Scalar.BackwardPrescribedInverse
public import NLW.Scalar.BackwardGraphEquation

import all NLW.Scalar.BackwardWaveInverse

/-! # The physical backward inverse at the prescribed slope

The fixed baseline 100δ does not have to dominate the unweighted energy rate at
early times. The smooth level terms provide the required slope on a late tail,
after which a common physical estimate constant works at every start.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

section Physical

variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
variable (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K : Set Space}
variable (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
variable (hK : IsCompact K) (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
variable (hd_out : ∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s)
variable {a₀ M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
variable (hβc : ∀ s ∈ Ioi a₀, ∀ i, ‖Bbase s i‖ ≤ M)
variable (hgc : ∀ s ∈ Ioi a₀, ∀ i j, ‖dbase i j s‖ ≤ M ∧ ‖deriv (dbase i j) s‖ ≤ M)
variable (hβjet : ∀ s ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ M)
variable (hgjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ M)
variable (hgdjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (s, y) (1, 0) - deriv (dbase i j) s) x‖ ≤ M)
variable (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
variable (helliptic : ∀ s ∈ Ioi a₀, ∀ x (z : Fin 3 → ℝ),
  ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (z i * z j))
variable {h δ : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)

local notation "Cphy" => backwardPhysicalTestConstant K b M ell
local notation "γ₁" => (100 * δ)
local notation "W" => backwardWaveWeight h δ γ₁ A t
local notation "adjointWave" => backwardTestWave B (backwardHalfDivergenceShift B (-b)) d

include Bbase dbase hBbase hdbase hK hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic in
/-- The prescribed weight at rate 100δ gives a unique backward inverse on every
sufficiently late tail. The inverse extends the compact test graph, satisfies
the four decoded weighted estimates, preserves Hermitian symmetry, and solves
the two weak equations on the open tail. -/
theorem exists_late_backwardWaveSolution_of_physical_bounds :
    ∃ a₁ ≥ a₀, ∃ hlate : Real.log h / δ < a₁, ∀ (a : ℝ) (ha : a₁ ≤ a),
      let μ := backwardSourceMeasure a
      let L := Lp ℂ 2 μ
      let ha' := hlate.trans_le ha
      let Ltest := backwardWaveEncodedRealLinear (γ := γ₁) b hB hd hh hδ ht hA ha'
      let Ztest := backwardWaveEncodedField (γ := γ₁) hh hδ ht hA ha'
      let DtTest := backwardWaveEncodedTimeDerivative (γ := γ₁) hh hδ ht hA ha'
      ∃! G : L →L[ℝ] (L × L),
        (∀ z : backwardWaveTestSpace, G (Ltest z) = (Ztest z, DtTest z)) ∧
        closure (range (fun z : backwardWaveTestSpace ↦ (Ltest z, (Ztest z, DtTest z)))) =
          (fun y ↦ G y).graph ∧
        ‖G‖ ≤ (∑ _ : ↥backwardWavePairs, 2 * Cphy) ∧
        ∀ y : L,
          let F := backwardDecode W 1 y
          let z := backwardDecode W 0 (G y).1
          let v := backwardDecode W 1 (G y).2
          (∀ p : ↥backwardWavePairs,
            MemLp (fun q ↦ backwardCoordinateWeight W 0 p q • z q) 2 μ ∧
            MemLp (fun q ↦ backwardCoordinateWeight W 1 p q • v q) 2 μ ∧
            lpNorm (fun q ↦ backwardCoordinateWeight W 0 p q • z q) 2 μ +
              lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q • v q) 2 μ ≤
              (2 * Cphy) * lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q • F q) 2 μ) ∧
          (joint_hermitian_ae μ F → joint_hermitian_ae μ z ∧ joint_hermitian_ae μ v) ∧
          ∀ ψ : ST → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ Ioi a ×ˢ (univ : Set Space) →
            (∫ q, ⟪backwardWaveSpatialFourier ψ q, v q⟫_ℂ ∂μ) =
              -(∫ q, ⟪backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative ψ) q, z q⟫_ℂ ∂μ) ∧
            (∫ q, ⟪backwardWaveSpatialFourier ψ q, F q⟫_ℂ ∂μ) =
              ∫ q, ⟪backwardWaveSpatialFourier (adjointWave ψ) q, z q⟫_ℂ ∂μ := by
  obtain ⟨a₁, h₁, hslope⟩ := exists_backward_wave_weight_tail (γ := γ₁) hh hδ ht hA
    (fun _ ↦ Cphy) (max a₀ (Real.log h / δ + 1))
  have h₀₁ : a₀ ≤ a₁ := (le_max_left _ _).trans h₁
  have hlate : Real.log h / δ < a₁ := (lt_add_one _).trans_le ((le_max_right _ _).trans h₁)
  refine ⟨a₁, h₀₁, hlate, fun a ha ↦ ?_⟩
  dsimp only
  have ha' : Real.log h / δ < a := hlate.trans_le ha
  have hsub : Ioi a ⊆ Ioi a₀ := Ioi_subset_Ioi (h₀₁.trans ha)
  have hellclosed := backwardPhysical_elliptic_closed_tail hd helliptic
  have hellI : ∀ r ≥ a, ∃ e > 0, ∀ s ∈ Icc a r, ∀ x (u : Fin 3 → ℝ),
      e * (∑ i, u i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (u i * u j) :=
    fun _ _ ↦ ⟨ell, hell, fun s hs ↦ hellclosed s (h₀₁.trans (ha.trans hs.1))⟩
  have hback := backward_physical_unweighted_test_pair_bounds (a := a)
    b hB hd Bbase dbase hBbase hdbase hK hB_out hd_out hM hell
    (fun s hs ↦ hβc s (hsub hs)) (fun s hs ↦ hgc s (hsub hs))
    (fun s hs ↦ hβjet s (hsub hs)) (fun s hs ↦ hgjet s (hsub hs))
    (fun s hs ↦ hgdjet s (hsub hs)) hsymm (fun s hs ↦ helliptic s (hsub hs))
  have hC : ∀ p ∈ backwardWavePairs, 0 ≤ (fun _ : ℤ ↦ Cphy) p.1 :=
    fun _ _ ↦ (backwardPhysicalTestConstant_pos K b ell hM).le
  obtain ⟨G, ⟨hagree, hbound, _, hgraph, hnorm, _⟩, _⟩ :=
    existsUnique_backwardWavePhysicalInverse_of_weighted_bounds
      (γ := γ₁) (C := fun _ ↦ Cphy) hh hδ ht hA ha' b hB hd Bbase dbase hBbase hdbase
      hK hB_out hd_out hsymm hellI hC (by
        intro z p hp
        exact (backward_wave_test_weighted_pair_bounds_of_slope (γ := γ₁) (C := fun _ ↦ Cphy)
          hh hδ ht hA ha' hC (fun q hq s hs ↦ ((hslope q hq).2.2 s (ha.trans_lt hs)).le)
          hB (contDiff_backwardHalfDivergenceShift hB b) hd z (hback z) p hp).2.2)
  refine ⟨G, ⟨hagree, hgraph, hnorm, ?_⟩, ?_⟩
  · exact backwardWaveSolution_of_graph (γ := γ₁) hh hδ ht hA ha' b hB hd hsymm hgraph hbound
  · intro G' hG'
    exact eq_of_backwardWaveGraph_agreement (γ := γ₁) hh hδ ht hA ha' b hB hd hgraph hG'.1

end Physical

end NLW
