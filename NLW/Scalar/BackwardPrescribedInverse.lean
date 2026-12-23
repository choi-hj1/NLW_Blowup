module

public import NLW.Scalar.BackwardPhysicalEstimate

import all NLW.Scalar.BackwardPhysicalInverse
import all NLW.Scalar.BackwardWaveInverse
import NLW.Scalar.BackwardPrescribedWeight

/-! # The physical backward wave inverse at a prescribed baseline

Weighted Fourier estimates on compact physical wave tests extend to a single
closed graph for the field and its physical time derivative.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

section Prescribed

variable {h δ γ a : ℝ} {A t : ℕ → ℝ} {C : ℤ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)

local notation "W" => backwardWaveWeight h δ γ A t
local notation "L²" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "hW" => (fun p (_ : p ∈ backwardWavePairs) ↦
  measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ) ht hA (Prod.snd p))
local notation "hpos" => ae_backwardWaveWeight_pos_backwardSourceMeasure
  (γ := γ) (A := A) (t := t) hh hδ ha

variable {B : ℝ × Space → Space} {d : Fin 3 → Fin 3 → ℝ × Space → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
variable (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K : Set Space}
variable (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
variable (hK : IsCompact K)
variable (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
variable (hd_out : ∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s)
variable (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
variable (hell : ∀ r ≥ a, ∃ ell > 0, ∀ s ∈ Icc a r, ∀ x (η : Fin 3 → ℝ),
  ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (η i * η j))

local notation "wave" => backwardTestWave B (backwardHalfDivergenceShift B b) d
local notation "Ltest" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha
local notation "Ztest" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha
local notation "DtTest" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha

include Bbase dbase hBbase hdbase hK hB_out hd_out hsymm hell in
/-- At any prescribed baseline, the four raw Fourier bounds for compact physical
wave tests give a unique continuous real-linear inverse extending the two test
outputs. Its graph is the closure of the test graph, and Hermitian sources give
Hermitian decoded outputs in both coordinates. -/
theorem existsUnique_backwardWavePhysicalInverse_of_weighted_bounds
    (hC : ∀ p ∈ backwardWavePairs, 0 ≤ C p.1)
    (hweighted : ∀ (z : backwardWaveTestSpace) (p : ℤ × ℤ), p ∈ backwardWavePairs →
      lpNorm (fun q ↦ backwardCoordinateWeight W 0 p q • backwardWaveSpatialFourier z q) 2
          (sourceTailMeasure a) +
        lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q •
          backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z) q) 2
          (sourceTailMeasure a) ≤
        (2 * C p.1) * lpNorm
          (fun q ↦ backwardCoordinateWeight W 1 p q • backwardWaveSpatialFourier (wave z) q)
          2 (sourceTailMeasure a)) :
    ∃! G : L² →L[ℝ] (L² × L²),
      (∀ z : backwardWaveTestSpace, G (Ltest z) = (Ztest z, DtTest z)) ∧
      (∀ (p : ↥backwardWavePairs) (y : L²),
        ‖backwardCoordinate hW hpos (loss := 0) p (G y).1‖ +
          ‖backwardCoordinate hW hpos (loss := 1) p (G y).2‖ ≤
        (2 * C p.val.1) * ‖backwardCoordinate hW hpos (loss := 1) p y‖) ∧
      (∀ R : Set (L² × (L² × L²)), IsClosed R →
        (∀ z : backwardWaveTestSpace, (Ltest z, (Ztest z, DtTest z)) ∈ R) →
        ∀ y, (y, G y) ∈ R) ∧
      closure (range (fun z : backwardWaveTestSpace ↦ (Ltest z, (Ztest z, DtTest z)))) =
        (fun y ↦ G y).graph ∧
      ‖G‖ ≤ (∑ p : ↥backwardWavePairs, 2 * C p.val.1) ∧
      ∀ y : L², joint_hermitian_ae (backwardSourceMeasure a) y →
        joint_hermitian_ae (backwardSourceMeasure a) (backwardDecode W 0 (G y).1) ∧
          joint_hermitian_ae (backwardSourceMeasure a) (backwardDecode W 1 (G y).2) := by
  obtain ⟨G, ⟨hagree, hbound, hclosed, hgraph, hnorm⟩, hunique⟩ :=
    existsUnique_backwardWavePhysicalOutputs (γ := γ) hh hδ ht hA ha b hB hd
      Bbase dbase hBbase hdbase hK hB_out hd_out hsymm hell
      (fun p ↦ 2 * C p.val.1) (fun p ↦ mul_nonneg two_pos.le (hC p p.property)) (by
        intro p z
        rw [backwardSourceMeasure_eq_sourceTailMeasure]
        exact hweighted z p p.property)
  refine ⟨G, ⟨hagree, hbound, hclosed, hgraph, hnorm, ?_⟩, ?_⟩
  · intro y hy
    exact hermitian_backward_wave_graph (backwardSourceMeasure_eq_sourceTailMeasure a)
      W B (backwardHalfDivergenceShift B b) d Ltest Ztest DtTest
      (backwardWaveEncodedRealLinear_ae hh hδ ht hA ha b hB hd)
      (backwardWaveEncodedField_ae hh hδ ht hA ha)
      (backwardWaveEncodedTimeDerivative_ae hh hδ ht hA ha) hgraph hy
  · rintro G' ⟨hagree', hbound', hclosed', hgraph', hnorm', _⟩
    exact hunique G' ⟨hagree', hbound', hclosed', hgraph', hnorm'⟩

end Prescribed

section Physical

variable {B : ℝ × Space → Space} {d : Fin 3 → Fin 3 → ℝ × Space → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i k, ContDiff ℝ ∞ (d i k))
variable (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K : Set Space}
variable (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i k, ContDiff ℝ ∞ (dbase i k))
variable (hK : IsCompact K) (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
variable (hd_out : ∀ i k s x, x ∉ K → d i k (s, x) = dbase i k s)
variable {a M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
variable (hβc : ∀ t ∈ Ioi a, ∀ i, ‖Bbase t i‖ ≤ M)
variable (hgc : ∀ t ∈ Ioi a, ∀ i k, ‖dbase i k t‖ ≤ M ∧ ‖deriv (dbase i k) t‖ ≤ M)
variable (hβjet : ∀ t ∈ Ioi a, ∀ i n, n ≤ 7 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤ M)
variable (hgjet : ∀ t ∈ Ioi a, ∀ i k n, n ≤ 6 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ d i k (t, y) - dbase i k t) x‖ ≤ M)
variable (hgdjet : ∀ t ∈ Ioi a, ∀ i k n, n ≤ 2 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i k) (t, y) (1, 0) - deriv (dbase i k) t) x‖ ≤ M)
variable (hsymm : ∀ s x i k, d i k (s, x) = d k i (s, x))
variable (helliptic : ∀ t ∈ Ioi a, ∀ x (z : Fin 3 → ℝ),
  ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ k, d i k (t, x) * (z i * z k))

variable {h δ γ : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)

local notation "Cphy" => backwardPhysicalTestConstant K b M ell
local notation "W" => backwardWaveWeight h δ γ A t
local notation "L²" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "hW" => (fun p (_ : p ∈ backwardWavePairs) ↦
  measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ) ht hA (Prod.snd p))
local notation "hpos" => ae_backwardWaveWeight_pos_backwardSourceMeasure
  (γ := γ) (A := A) (t := t) hh hδ ha
local notation "Ltest" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha
local notation "Ztest" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha
local notation "DtTest" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha

include Bbase dbase hBbase hdbase hK hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic in
/-- The physical derivative bounds and ellipticity give the joint backward inverse
at a prescribed baseline on any tail where each logarithmic weight slope is at
least one greater than the physical slice growth rate. -/
theorem existsUnique_backwardWaveInverse_of_physical_bounds_of_slope
    (hslope : ∀ p ∈ backwardWavePairs, ∀ s ∈ Ioi a,
      Cphy + 1 ≤ deriv (fun u ↦ Real.log (W p.2 u)) s) :
    ∃! G : L² →L[ℝ] (L² × L²),
      (∀ z : backwardWaveTestSpace, G (Ltest z) = (Ztest z, DtTest z)) ∧
      (∀ (p : ↥backwardWavePairs) (y : L²),
        ‖backwardCoordinate hW hpos (loss := 0) p (G y).1‖ +
          ‖backwardCoordinate hW hpos (loss := 1) p (G y).2‖ ≤
        (2 * Cphy) * ‖backwardCoordinate hW hpos (loss := 1) p y‖) ∧
      (∀ R : Set (L² × (L² × L²)), IsClosed R →
        (∀ z : backwardWaveTestSpace, (Ltest z, (Ztest z, DtTest z)) ∈ R) →
        ∀ y, (y, G y) ∈ R) ∧
      closure (range (fun z : backwardWaveTestSpace ↦ (Ltest z, (Ztest z, DtTest z)))) =
        (fun y ↦ G y).graph ∧
      ‖G‖ ≤ (∑ _ : ↥backwardWavePairs, 2 * Cphy) ∧
      ∀ y : L², joint_hermitian_ae (backwardSourceMeasure a) y →
        joint_hermitian_ae (backwardSourceMeasure a) (backwardDecode W 0 (G y).1) ∧
          joint_hermitian_ae (backwardSourceMeasure a) (backwardDecode W 1 (G y).2) := by
  have hclosed := backwardPhysical_elliptic_closed_tail hd helliptic
  have hC := (backwardPhysicalTestConstant_pos K b ell hM).le
  apply existsUnique_backwardWavePhysicalInverse_of_weighted_bounds (C := fun _ ↦ Cphy)
    hh hδ ht hA ha b hB hd Bbase dbase hBbase hdbase hK hB_out hd_out hsymm
    (fun _ _ ↦ ⟨ell, hell, fun s hs ↦ hclosed s hs.1⟩) (fun _ _ ↦ hC)
  intro z p hp
  have hback := backward_physical_unweighted_test_pair_bounds b hB hd Bbase dbase
    hBbase hdbase hK hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic z
  exact (backward_wave_test_weighted_pair_bounds_of_slope (γ := γ) (C := fun _ ↦ Cphy)
    hh hδ ht hA ha (fun _ _ ↦ hC) hslope hB (contDiff_backwardHalfDivergenceShift hB b) hd
    z hback p hp).2.2

end Physical

end NLW
