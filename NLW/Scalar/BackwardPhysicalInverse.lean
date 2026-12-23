module

public import NLW.Scalar.BackwardWaveOutput
public import NLW.Scalar.BackwardWeightedTests

/-! # Completion of the physical backward wave inverse

The unweighted terminal estimate on compact tests implies the four estimates
for the same closed graph of the encoded field and physical time derivative.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal

namespace NLW

private noncomputable def conjugateWaveTest (z : backwardWaveTestSpace) : backwardWaveTestSpace := by
  obtain ⟨hsmooth, hsupport⟩ := conj_backward_test z.property.1
  refine ⟨fun q ↦ conj (z.val q), hsmooth, ?_⟩
  change IsCompact (closure (Function.support (fun q ↦ conj (z.val q))))
  rw [hsupport]
  exact z.property.2

private theorem hermitian_backward_wave_graph
    {a : ℝ} {μ : Measure (ℝ × Space)} (hμ : μ = sourceTailMeasure a)
    (U : ℤ → ℝ → ℝ) (B : ℝ × Space → Space) (c : ℝ × Space → ℝ)
    (d : Fin 3 → Fin 3 → ℝ × Space → ℝ)
    (L z dz : backwardWaveTestSpace → Lp ℂ 2 μ)
    {G : Lp ℂ 2 μ →L[ℝ] (Lp ℂ 2 μ × Lp ℂ 2 μ)}
    (hL : ∀ x, L x =ᵐ[μ] backwardEncode U 1
      (backwardWaveSpatialFourier (backwardTestWave B c d x)))
    (hz : ∀ x, z x =ᵐ[μ] backwardEncode U 0 (backwardWaveSpatialFourier x))
    (hdz : ∀ x, dz x =ᵐ[μ] backwardEncode U 1
      (backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative x)))
    (hgraph : closure (range (fun x ↦ (L x, (z x, dz x)))) = (fun y ↦ G y).graph)
    {y : Lp ℂ 2 μ} (hy : joint_hermitian_ae μ y) :
    joint_hermitian_ae μ (backwardDecode U 0 (G y).1) ∧
      joint_hermitian_ae μ (backwardDecode U 1 (G y).2) := by
  subst μ
  let ν := (volume : Measure ℝ).restrict (Ioi a)
  have hcomm := backward_joint_commutes_of_conjugated_tests (μ := ν) U B c d
    (fun x : backwardWaveTestSpace ↦ (x : ℝ × Space → ℂ)) conjugateWaveTest
    (fun _ _ ↦ rfl) L z dz hL hz hdz hgraph y
  rw [(jointConjReflection_eq_self_iff y).2 hy] at hcomm
  exact ⟨((jointConjReflection_eq_self_iff (G y).1).1 (congrArg Prod.fst hcomm.symm))
      |>.backwardDecode U 0,
    ((jointConjReflection_eq_self_iff (G y).2).1 (congrArg Prod.snd hcomm.symm))
      |>.backwardDecode U 1⟩

section Baseline

variable {h δ a : ℝ} {A t : ℕ → ℝ} {C : ℤ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)

local notation "γ₀" => backwardTestBaseline δ C
local notation "W" => backwardWaveWeight h δ γ₀ A t
local notation "L²" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "hW" => (fun p (_ : p ∈ backwardWavePairs) ↦
  measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ₀) ht hA (Prod.snd p))
local notation "hpos" => ae_backwardWaveWeight_pos_backwardSourceMeasure
  (γ := γ₀) (A := A) (t := t) hh hδ ha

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
local notation "Ltest" => backwardWaveEncodedRealLinear (γ := γ₀) b hB hd hh hδ ht hA ha
local notation "Ztest" => backwardWaveEncodedField (γ := γ₀) hh hδ ht hA ha
local notation "DtTest" => backwardWaveEncodedTimeDerivative (γ := γ₀) hh hδ ht hA ha

include Bbase dbase hBbase hdbase hK hB_out hd_out hsymm hell in
/-- At the test baseline, the unweighted physical Sobolev estimate gives a unique
continuous real-linear inverse on the tail. Its two coordinates extend the
actual physical field and time-derivative encodings on compact wave tests.
The test baseline gives logarithmic weight slope strictly above `C j + 1`
for every pair and every time on the tail. Hermitian sources give Hermitian
decoded outputs in both coordinates. -/
theorem existsUnique_backwardWavePhysicalInverse_of_unweighted_bound
    (hC : ∀ p ∈ backwardWavePairs, 0 ≤ C p.1)
    (hback : ∀ (z : backwardWaveTestSpace) (p : ℤ × ℤ), p ∈ backwardWavePairs →
      ∀ r ∈ Ioi a,
        backwardSobolevSliceNorm p.1 (backwardWaveSpatialFourier z) r +
          backwardSobolevSliceNorm (p.1 - 1)
            (backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z)) r ≤
        C p.1 * ∫ s in Ioi r, Real.exp (C p.1 * (s - r)) *
          backwardSobolevSliceNorm (p.1 - 1) (backwardWaveSpatialFourier (wave z)) s) :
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
  have houtputs := existsUnique_backwardWavePhysicalOutputs (γ := γ₀) hh hδ ht hA ha b hB hd
    Bbase dbase hBbase hdbase hK hB_out hd_out hsymm hell
    (fun p ↦ 2 * C p.val.1) (fun p ↦ mul_nonneg two_pos.le (hC p p.property)) (by
      intro p z
      rw [backwardSourceMeasure_eq_sourceTailMeasure]
      exact (backward_wave_test_weighted_pair_bounds hh hδ ht hA ha hC hB
        (contDiff_backwardHalfDivergenceShift hB b) hd z (hback z) p p.property).2.2)
  obtain ⟨G, ⟨hagree, hbound, hclosed, hgraph, hnorm⟩, hunique⟩ := houtputs
  refine ⟨G, ⟨hagree, hbound, hclosed, hgraph, hnorm, ?_⟩, ?_⟩
  · intro y hy
    exact hermitian_backward_wave_graph (backwardSourceMeasure_eq_sourceTailMeasure a)
      W B (backwardHalfDivergenceShift B b) d Ltest Ztest DtTest
      (backwardWaveEncodedRealLinear_ae hh hδ ht hA ha b hB hd)
      (backwardWaveEncodedField_ae hh hδ ht hA ha)
      (backwardWaveEncodedTimeDerivative_ae hh hδ ht hA ha) hgraph hy
  · rintro G' ⟨hagree', hbound', hclosed', hgraph', hnorm', _⟩
    exact hunique G' ⟨hagree', hbound', hclosed', hgraph', hnorm'⟩

end Baseline

end NLW
