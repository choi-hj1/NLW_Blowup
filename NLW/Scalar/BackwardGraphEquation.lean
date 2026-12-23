module

public import NLW.Scalar.BackwardWaveDistribution
public import NLW.Scalar.HermitianSubspace

import NLW.Scalar.BackwardWeightedTests

/-! # Decoding the backward wave test graph

The exact closure of the compact test graph gives the two weak equations
and preserves Hermitian symmetry for any initial weight slope. The four
encoded estimates give the corresponding estimates on the decoded profiles.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

private noncomputable def conjugateWaveGraphTest (z : backwardWaveTestSpace) :
    backwardWaveTestSpace := by
  obtain ⟨hsmooth, hsupport⟩ := conj_backward_test z.property.1
  refine ⟨fun q ↦ conj (z.val q), hsmooth, ?_⟩
  change IsCompact (closure (Function.support (fun q ↦ conj (z.val q))))
  rw [hsupport]
  exact z.property.2

private theorem decoded_hermitian_of_wave_graph
    {a : ℝ} {μ : Measure ST} (hμ : μ = sourceTailMeasure a)
    (U : ℤ → ℝ → ℝ) (B : ST → Space) (c : ST → ℝ)
    (d : Fin 3 → Fin 3 → ST → ℝ)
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
  have hcomm := backward_joint_commutes_of_conjugated_tests
    (μ := (volume : Measure ℝ).restrict (Ioi a)) U B c d
    (fun x : backwardWaveTestSpace ↦ (x : ST → ℂ)) conjugateWaveGraphTest
    (fun _ _ ↦ rfl) L z dz hL hz hdz hgraph y
  rw [(jointConjReflection_eq_self_iff y).2 hy] at hcomm
  exact ⟨((jointConjReflection_eq_self_iff (G y).1).1 (congrArg Prod.fst hcomm.symm))
      |>.backwardDecode U 0,
    ((jointConjReflection_eq_self_iff (G y).2).1 (congrArg Prod.snd hcomm.symm))
      |>.backwardDecode U 1⟩

variable {h δ γ a : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))

local notation "μ" => backwardSourceMeasure a
local notation "L²" => Lp ℂ 2 μ
local notation "W" => backwardWaveWeight h δ γ A t
local notation "hW" => (fun p (_ : p ∈ backwardWavePairs) ↦
  measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ) ht hA (Prod.snd p))
local notation "hpos" => ae_backwardWaveWeight_pos_backwardSourceMeasure
  (γ := γ) (A := A) (t := t) hh hδ ha
local notation "Ltest" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha
local notation "Ztest" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha
local notation "DtTest" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha
local notation "adjointWave" => backwardTestWave B (backwardHalfDivergenceShift B (-b)) d

/-- The exact compact test graph yields Hermitian decoded outputs for an encoded Hermitian input. -/
theorem backwardWaveGraph_hermitian {G : L² →L[ℝ] (L² × L²)}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (Ltest z, (Ztest z, DtTest z)))) = (fun y ↦ G y).graph)
    {y : L²} (hy : joint_hermitian_ae μ y) :
    joint_hermitian_ae μ (backwardDecode W 0 (G y).1) ∧
      joint_hermitian_ae μ (backwardDecode W 1 (G y).2) :=
  decoded_hermitian_of_wave_graph (backwardSourceMeasure_eq_sourceTailMeasure a)
    W B (backwardHalfDivergenceShift B b) d Ltest Ztest DtTest
    (backwardWaveEncodedRealLinear_ae hh hδ ht hA ha b hB hd)
    (backwardWaveEncodedField_ae hh hδ ht hA ha)
    (backwardWaveEncodedTimeDerivative_ae hh hδ ht hA ha) hgraph hy

/-- A continuous real-linear map agreeing with the compact tests equals the map
whose graph is their exact closure. -/
theorem eq_of_backwardWaveGraph_agreement {G G' : L² →L[ℝ] (L² × L²)}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (Ltest z, (Ztest z, DtTest z)))) = (fun y ↦ G y).graph)
    (hagree : ∀ z : backwardWaveTestSpace, G' (Ltest z) = (Ztest z, DtTest z)) :
    G' = G := by
  have hsubset : closure (range (fun z : backwardWaveTestSpace ↦
      (Ltest z, (Ztest z, DtTest z)))) ⊆ (fun y ↦ G' y).graph := by
    apply closure_minimal _ G'.continuous.isClosed_graph
    rintro _ ⟨z, rfl⟩
    exact hagree z
  rw [hgraph] at hsubset
  exact ContinuousLinearMap.ext fun y ↦ hsubset (show (y, G y) ∈ (fun y ↦ G y).graph from rfl)

/-- For any baseline slope, the exact compact test graph and the four encoded
coordinate estimates give the weighted decoded estimates, Hermitian symmetry,
and both weak equations on the open tail. The test graph uses shift `b` and the
weak testing operator uses shift `-b`. -/
theorem backwardWaveSolution_of_graph
    (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
    {G : L² →L[ℝ] (L² × L²)} {C : ↥backwardWavePairs → ℝ}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (Ltest z, (Ztest z, DtTest z)))) = (fun y ↦ G y).graph)
    (hbound : ∀ (p : ↥backwardWavePairs) (y : L²),
      ‖backwardCoordinate hW hpos (loss := 0) p (G y).1‖ +
        ‖backwardCoordinate hW hpos (loss := 1) p (G y).2‖ ≤
        C p * ‖backwardCoordinate hW hpos (loss := 1) p y‖)
    (y : L²) :
    let F := backwardDecode W 1 y
    let z := backwardDecode W 0 (G y).1
    let v := backwardDecode W 1 (G y).2
    (∀ p : ↥backwardWavePairs,
      MemLp (fun q ↦ backwardCoordinateWeight W 0 p q • z q) 2 μ ∧
      MemLp (fun q ↦ backwardCoordinateWeight W 1 p q • v q) 2 μ ∧
      lpNorm (fun q ↦ backwardCoordinateWeight W 0 p q • z q) 2 μ +
        lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q • v q) 2 μ ≤
        C p * lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q • F q) 2 μ) ∧
    (joint_hermitian_ae μ F → joint_hermitian_ae μ z ∧ joint_hermitian_ae μ v) ∧
    ∀ ψ : ST → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi a ×ˢ (univ : Set Space) →
      (∫ q, ⟪backwardWaveSpatialFourier ψ q, v q⟫_ℂ ∂μ) =
        -(∫ q, ⟪backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative ψ) q, z q⟫_ℂ ∂μ) ∧
      (∫ q, ⟪backwardWaveSpatialFourier ψ q, F q⟫_ℂ ∂μ) =
        ∫ q, ⟪backwardWaveSpatialFourier (adjointWave ψ) q, z q⟫_ℂ ∂μ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨(backwardDecode_lp_rep hW hpos (loss := 0) (G y).1).1 p p.property,
      (backwardDecode_lp_rep hW hpos (loss := 1) (G y).2).1 p p.property, ?_⟩
    simpa only [norm_backwardCoordinate_eq_lpNorm] using hbound p y
  · intro hf
    apply backwardWaveGraph_hermitian hh hδ ht hA ha b hB hd hgraph
    have hcongr {f g : ST → ℂ} (hf' : joint_hermitian_ae μ f) (hfg : f =ᵐ[μ] g) :
        joint_hermitian_ae μ g := by
      rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure] at hf' hfg ⊢
      exact hf'.congr hfg
    exact hcongr (hf.backwardEncode W 1) (backwardEncode_decode_ae hpos)
  · intro ψ hψ hψc hsupp
    have hdψ : ContDiff ℝ ∞ (backwardWavePhysicalTimeDerivative ψ) :=
      (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    have hdψc : HasCompactSupport (backwardWavePhysicalTimeDerivative ψ) :=
      hψc.fderiv_apply ℝ (1, 0)
    have hwψ : ContDiff ℝ ∞ (adjointWave ψ) :=
      contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB (-b)) hd hψ
    have hwψc : HasCompactSupport (adjointWave ψ) :=
      hasCompactSupport_backwardTestWave _ _ _ hψc
    have hmoment (u : L²) (l : ℤ) (hl : l ≤ 1) (χ : ST → ℂ)
        (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :=
      (backwardWaveMoment_eq_integral_decode (γ := γ) hh hδ ht hA ha hχ hχc hl u).2
    have ht' := backwardWaveMoment_time_of_graph hh hδ ht hA ha b hB hd hgraph y hψ hψc hsupp
    have hw' := backwardWaveMoment_wave_of_graph hh hδ ht hA ha b hB hd hsymm hgraph y hψ hψc hsupp
    exact ⟨(hmoment (G y).2 1 le_rfl ψ hψ hψc).symm.trans
        (ht'.trans (congrArg Neg.neg (hmoment (G y).1 0 zero_le_one _ hdψ hdψc))),
      (hmoment y 1 le_rfl ψ hψ hψc).symm.trans
        (hw'.trans (hmoment (G y).1 0 zero_le_one _ hwψ hwψc))⟩

end NLW
