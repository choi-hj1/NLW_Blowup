module

public import NLW.Scalar.BackwardRange
public import NLW.Scalar.HermitianSubspace
public import NLW.Scalar.JoinBackwardInputs
public import NLW.Scalar.JoinErrorReal

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Reality of the backward branch of the join

The same conjugated test reflects the source, field, and time derivative.
Continuity then preserves this symmetry on the closure of the test graph.
The complementary multiplier of the localized join supplies Hermitian data
to that graph when the original Fourier source is Hermitian.
-/

public section

open Filter FourierTransform MeasureTheory
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" μ "]" => Lp ℂ 2 (Measure.prod μ (volume : Measure Space))
local notation "J[" μ "]" => jointConjReflection μ

/-- A smooth compact physical test stays smooth under conjugation and keeps
the same support, including any terminal support restriction. -/
theorem conj_backward_test {v : ST → ℂ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p ↦ conj (v p)) ∧
      Function.support (fun p ↦ conj (v p)) = Function.support v := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.comp hv, ?_⟩
  ext p
  simp only [Function.mem_support, map_ne_zero]

/-- Spatial Fourier transformation sends physical conjugation to conjugate
frequency reflection. -/
theorem fourier_conj_eq_conj_fourier_neg (v : Space → ℂ) (ξ : Space) :
    𝓕 (fun y ↦ conj (v y)) ξ = conj (𝓕 v (-ξ)) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_right, mul_neg, Complex.ofReal_neg, neg_mul, neg_neg]

private theorem fderiv_conj_apply (v : ST → ℂ) (q e : ST) :
    fderiv ℝ (fun p ↦ conj (v p)) q e = conj (fderiv ℝ v q e) := by
  exact congrArg (fun D : ST →L[ℝ] ℂ ↦ D e) (Complex.conjCLE.comp_fderiv (f := v) (x := q))

/-- The shifted transport `D - bδ` in Section 9.3, where `bδ` is the constant `c_δ` of the paper.
The real zeroth-order field `c` is half the spatial divergence of the drift minus `bδ`. -/
@[expose] noncomputable def backwardShiftedTransport (B : ST → Space) (c : ST → ℝ)
    (v : ST → ℂ) (q : ST) : ℂ :=
  fderiv ℝ v q (1, B q) + c q • v q

/-- The real backward wave operator `(D - bδ)² - ∂ᵢ(bⁱᵏ ∂ₖ)` in physical coordinates. -/
@[expose] noncomputable def backwardTestWave (B : ST → Space) (c : ST → ℝ)
    (b : Fin 3 → Fin 3 → ST → ℝ) (v : ST → ℂ) (q : ST) : ℂ :=
  backwardShiftedTransport B c (backwardShiftedTransport B c v) q -
    ∑ i : Fin 3, fderiv ℝ (fun p ↦ ∑ k : Fin 3,
      b i k p • fderiv ℝ v p (0, EuclideanSpace.single k 1)) q (0, EuclideanSpace.single i 1)

private theorem backwardShiftedTransport_conj (B : ST → Space) (c : ST → ℝ) (v : ST → ℂ) :
    backwardShiftedTransport B c (fun p ↦ conj (v p)) =
      fun q ↦ conj (backwardShiftedTransport B c v q) := by
  funext q
  simp only [backwardShiftedTransport, fderiv_conj_apply, Complex.real_smul,
    map_add, map_mul, Complex.conj_ofReal]

/-- Conjugating a physical test conjugates its real-coefficient wave image. -/
theorem backwardTestWave_conj (B : ST → Space) (c : ST → ℝ)
    (b : Fin 3 → Fin 3 → ST → ℝ) (v : ST → ℂ) (q : ST) :
    backwardTestWave B c b (fun p ↦ conj (v p)) q =
      conj (backwardTestWave B c b v q) := by
  have hflux (i : Fin 3) : (fun p ↦ ∑ k : Fin 3,
      b i k p • fderiv ℝ (fun r ↦ conj (v r)) p (0, EuclideanSpace.single k 1)) =
      fun p ↦ conj (∑ k : Fin 3, b i k p • fderiv ℝ v p (0, EuclideanSpace.single k 1)) := by
    funext p
    simp only [fderiv_conj_apply, map_sum, Complex.real_smul, map_mul, Complex.conj_ofReal]
  simp only [backwardTestWave, backwardShiftedTransport_conj, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hflux i, fderiv_conj_apply]

/-- The physical conjugated test gives reflected Fourier profiles for the wave
image, the field, and its time derivative, all from the same test. -/
theorem backward_fourier_conjugated_test (B : ST → Space) (c : ST → ℝ)
    (b : Fin 3 → Fin 3 → ST → ℝ) (v : ST → ℂ) (q : ST) :
    let w : ST → ℂ := fun p ↦ conj (v p)
    𝓕 (fun y ↦ backwardTestWave B c b w (q.1, y)) q.2 =
      conj (𝓕 (fun y ↦ backwardTestWave B c b v (q.1, y)) (-q.2)) ∧
    𝓕 (fun y ↦ w (q.1, y)) q.2 = conj (𝓕 (fun y ↦ v (q.1, y)) (-q.2)) ∧
    𝓕 (fun y ↦ fderiv ℝ w (q.1, y) (1, 0)) q.2 =
      conj (𝓕 (fun y ↦ fderiv ℝ v (q.1, y) (1, 0)) (-q.2)) := by
  dsimp only
  simp only [backwardTestWave_conj, fderiv_conj_apply, fourier_conj_eq_conj_fourier_neg,
    and_self]

/-- The sum of the four backward weights is even in frequency at every time. -/
theorem backwardTotalWeight_frequency_neg (U : ℤ → ℝ → ℝ) (loss : ℤ) (q : ST) :
    backwardTotalWeight U loss (q.1, -q.2) = backwardTotalWeight U loss q := by
  simp only [backwardTotalWeight, backwardCoordinateWeight, japaneseBracket_neg]

/-- Dividing by the real, even backward weight preserves joint Hermitian symmetry. -/
theorem joint_hermitian_ae.backwardDecode {μ : Measure ST} {u : ST → ℂ}
    (hu : joint_hermitian_ae μ u) (U : ℤ → ℝ → ℝ) (loss : ℤ) :
    joint_hermitian_ae μ (backwardDecode U loss u) :=
  hu.smul_even (Eventually.of_forall fun q ↦
    congrArg Inv.inv (backwardTotalWeight_frequency_neg U loss q))

/-- Multiplying by the real, even backward weight preserves joint Hermitian symmetry. -/
theorem joint_hermitian_ae.backwardEncode {μ : Measure ST} {u : ST → ℂ}
    (hu : joint_hermitian_ae μ u) (U : ℤ → ℝ → ℝ) (loss : ℤ) :
    joint_hermitian_ae μ (backwardEncode U loss u) :=
  hu.smul_even (Eventually.of_forall (backwardTotalWeight_frequency_neg U loss))

/-- If two raw test profiles are conjugate reflections, their backward encodings
are related by the concrete real-linear reflection on joint L². -/
theorem backwardEncode_eq_jointConjReflection {μ : Measure ℝ} {U : ℤ → ℝ → ℝ}
    {loss : ℤ} {f g : ST → ℂ} {u v : E[μ]}
    (hu : u =ᵐ[μ.prod volume] backwardEncode U loss f)
    (hv : v =ᵐ[μ.prod volume] backwardEncode U loss g)
    (hg : ∀ᵐ q ∂(μ.prod volume), g q = conj (f (q.1, -q.2))) :
    v = J[μ] u := by
  have huneg := (measurePreserving_joint_frequency_neg μ).quasiMeasurePreserving.ae hu
  apply Lp.ext
  filter_upwards [hv, hg, huneg, coeFn_jointConjReflection_ae u]
    with q hvq hgq huq hJq
  change u (q.1, -q.2) = backwardEncode U loss f (q.1, -q.2) at huq
  rw [hvq, hJq, huq, backwardEncode, backwardEncode,
    backwardTotalWeight_frequency_neg, hgq]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- A continuous reflection of both graph coordinates carries the closed graph
into itself if each reflected test graph point has a test representative. -/
theorem backward_joint_commutes_of_graph_closure
    {X : Type*} {μ : Measure ℝ}
    (L z dz : X → E[μ]) (τ : X → X) (G : E[μ] →L[ℝ] (E[μ] × E[μ]))
    (hL : ∀ x, L (τ x) = J[μ] (L x))
    (hz : ∀ x, z (τ x) = J[μ] (z x))
    (hdz : ∀ x, dz (τ x) = J[μ] (dz x))
    (hgraph : closure (Set.range (fun x ↦ (L x, (z x, dz x)))) = (fun y ↦ G y).graph)
    (y : E[μ]) :
    G (J[μ] y) = (J[μ] (G y).1, J[μ] (G y).2) := by
  let reflect : E[μ] × (E[μ] × E[μ]) → E[μ] × (E[μ] × E[μ]) :=
    fun p ↦ (J[μ] p.1, (J[μ] p.2.1, J[μ] p.2.2))
  have hcontinuous : Continuous reflect :=
    ((J[μ]).continuous.comp continuous_fst).prodMk
      (((J[μ]).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        ((J[μ]).continuous.comp (continuous_snd.comp continuous_snd)))
  have hcore : Set.MapsTo reflect
      (Set.range fun x ↦ (L x, (z x, dz x)))
      (Set.range fun x ↦ (L x, (z x, dz x))) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨τ x, Prod.ext (hL x) (Prod.ext (hz x) (hdz x))⟩
  have hy : (y, G y) ∈ closure (Set.range fun x ↦ (L x, (z x, dz x))) := by
    rw [hgraph]
    rfl
  have hreflected := hcore.closure hcontinuous hy
  rw [hgraph] at hreflected
  exact hreflected

/-- If the test domain contains the physical conjugate of every test, the
closed graph of the real-coefficient backward wave operator commutes with
joint conjugate reflection in both output coordinates. -/
theorem backward_joint_commutes_of_conjugated_tests
    {X : Type*} {μ : Measure ℝ} (U : ℤ → ℝ → ℝ)
    (B : ST → Space) (c : ST → ℝ) (b : Fin 3 → Fin 3 → ST → ℝ)
    (v : X → ST → ℂ) (τ : X → X) (hτ : ∀ x q, v (τ x) q = conj (v x q))
    (L z dz : X → E[μ]) {G : E[μ] →L[ℝ] (E[μ] × E[μ])}
    (hL : ∀ x, L x =ᵐ[μ.prod volume] backwardEncode U 1
      (fun q ↦ 𝓕 (fun y ↦ backwardTestWave B c b (v x) (q.1, y)) q.2))
    (hz : ∀ x, z x =ᵐ[μ.prod volume] backwardEncode U 0
      (fun q ↦ 𝓕 (fun y ↦ v x (q.1, y)) q.2))
    (hdz : ∀ x, dz x =ᵐ[μ.prod volume] backwardEncode U 1
      (fun q ↦ 𝓕 (fun y ↦ fderiv ℝ (v x) (q.1, y) (1, 0)) q.2))
    (hgraph : closure (Set.range (fun x ↦ (L x, (z x, dz x)))) = (fun y ↦ G y).graph)
    (y : E[μ]) : G (J[μ] y) = (J[μ] (G y).1, J[μ] (G y).2) := by
  have htest (x : X) : v (τ x) = fun q ↦ conj (v x q) := funext (hτ x)
  refine backward_joint_commutes_of_graph_closure L z dz τ G ?_ ?_ ?_ hgraph y
  · intro x
    apply backwardEncode_eq_jointConjReflection (hL x) (hL (τ x))
    rw [htest x]
    exact Eventually.of_forall fun q ↦ (backward_fourier_conjugated_test B c b (v x) q).1
  · intro x
    apply backwardEncode_eq_jointConjReflection (hz x) (hz (τ x))
    rw [htest x]
    exact Eventually.of_forall fun q ↦ (backward_fourier_conjugated_test B c b (v x) q).2.1
  · intro x
    apply backwardEncode_eq_jointConjReflection (hdz x) (hdz (τ x))
    rw [htest x]
    exact Eventually.of_forall fun q ↦ (backward_fourier_conjugated_test B c b (v x) q).2.2

/-- Weak adjoint uniqueness and the four estimates yield a bounded real-linear
backward operator. When the source, field, and time derivative of the same
conjugated test are the reflected raw profiles, the operator commutes with
joint conjugate reflection in both output coordinates. -/
theorem existsUnique_backward_joint_commuting_of_weak_adjoint
    {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : Measure ℝ} {U : ℤ → ℝ → ℝ}
    (hU : ∀ p ∈ backwardWavePairs, Measurable (U p.2))
    (hpos : ∀ᵐ q ∂(Measure.prod μ (volume : Measure Space)),
      ∀ p ∈ backwardWavePairs, 0 < U p.2 q.1)
    (L z dz : X →ₗ[ℝ] E[μ]) (τ : X → X) (C : ↥backwardWavePairs → ℝ)
    (P u du : X → ST → ℂ)
    (hL : ∀ x, L x =ᵐ[μ.prod volume] backwardEncode U 1 (P x))
    (hz : ∀ x, z x =ᵐ[μ.prod volume] backwardEncode U 0 (u x))
    (hdz : ∀ x, dz x =ᵐ[μ.prod volume] backwardEncode U 1 (du x))
    (hP : ∀ x, ∀ᵐ q ∂(μ.prod volume), P (τ x) q = conj (P x (q.1, -q.2)))
    (hu : ∀ x, ∀ᵐ q ∂(μ.prod volume), u (τ x) q = conj (u x (q.1, -q.2)))
    (hdu : ∀ x, ∀ᵐ q ∂(μ.prod volume), du (τ x) q = conj (du x (q.1, -q.2)))
    (hC : ∀ p, 0 ≤ C p)
    (hbound : ∀ (p : ↥backwardWavePairs) (x : X),
      ‖backwardCoordinate hU hpos (loss := 0) p (z x)‖ +
        ‖backwardCoordinate hU hpos (loss := 1) p (dz x)‖ ≤
      C p * ‖backwardCoordinate hU hpos (loss := 1) p (L x)‖)
    (hadj : ∀ w : E[μ], (∀ x : X, (⟪L x, w⟫_ℂ).re = 0) → w = 0) :
    ∃! G : E[μ] →L[ℝ] (E[μ] × E[μ]),
      (∀ x, G (L x) = (z x, dz x)) ∧
      (∀ (p : ↥backwardWavePairs) (y : E[μ]),
        ‖backwardCoordinate hU hpos (loss := 0) p (G y).1‖ +
          ‖backwardCoordinate hU hpos (loss := 1) p (G y).2‖ ≤
        C p * ‖backwardCoordinate hU hpos (loss := 1) p y‖) ∧
      closure (Set.range (fun x ↦ (L x, (z x, dz x)))) = (fun y ↦ G y).graph ∧
      ‖G‖ ≤ ∑ p, C p ∧
      ∀ y, G (J[μ] y) = (J[μ] (G y).1, J[μ] (G y).2) := by
  obtain ⟨G, ⟨hagree, hest, _, hgraph, hnorm⟩, _⟩ :=
    existsUnique_backward_joint_of_weak_adjoint hU hpos L z dz C hC hbound hadj
  refine ⟨G, ⟨hagree, hest, hgraph, hnorm, ?_⟩, ?_⟩
  · exact backward_joint_commutes_of_graph_closure L z dz τ G
      (fun x ↦ backwardEncode_eq_jointConjReflection (hL x) (hL (τ x)) (hP x))
      (fun x ↦ backwardEncode_eq_jointConjReflection (hz x) (hz (τ x)) (hu x))
      (fun x ↦ backwardEncode_eq_jointConjReflection (hdz x) (hdz (τ x)) (hdu x))
      hgraph
  · intro G' hG'
    have hd : DenseRange L := by
      let _ : InnerProductSpace ℝ E[μ] := InnerProductSpace.rclikeToReal ℂ _
      exact denseRange_of_real_inner_eq_zero L hadj
    apply ContinuousLinearMap.ext
    exact congr_fun (hd.equalizer G'.continuous G.continuous
      (funext fun x ↦ (hG'.1 x).trans (hagree x).symm))

/-- The actual complementary joining multiplier preserves joint Hermitian symmetry
for a real, even physical cutoff. -/
theorem joint_hermitian_ae.joinBackwardSource {μ : Measure ST} {F : ST → ℂ}
    (hF : joint_hermitian_ae μ F) {χ : 𝓢(Space, ℂ)} (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (h δ : ℝ) :
    joint_hermitian_ae μ (joinBackwardSource χ h δ F) := by
  have hP := hF.localizedJoinSymbol_jet_mul he hr (h := h) (δ := δ) 0
  have hQ := hF.sub hP
  have hprofile : NLW.joinBackwardSource χ h δ F =
      F - fun q ↦ iteratedDeriv 0 (fun b ↦ localizedJoinSymbol χ h δ b q.2) q.1 * F q := by
    funext q
    simp only [Pi.sub_apply, iteratedDeriv_zero, localizedJoinSymbol, NLW.joinBackwardSource,
      sub_mul, one_mul, add_mul, sub_add_eq_sub_sub]
  rw [hprofile]
  exact hQ

/-- A Hermitian source remains Hermitian after the complementary join and
backward encoding. The output and its time derivative are Hermitian after
decoding for the reflection-equivariant backward map. -/
private theorem backward_join_hermitian_of_commutes
    {μ : Measure ℝ} (U : ℤ → ℝ → ℝ) {F : ST → ℂ} {χ : 𝓢(Space, ℂ)} {h δ : ℝ}
    (he : Function.Even χ) (hr : ∀ y, (χ y).im = 0)
    (hF : joint_hermitian_ae (μ.prod volume) F)
    {y : E[μ]} (hy : y =ᵐ[μ.prod volume] backwardEncode U 1 (joinBackwardSource χ h δ F))
    {G : E[μ] →L[ℝ] (E[μ] × E[μ])}
    (hG : ∀ x, G (J[μ] x) = (J[μ] (G x).1, J[μ] (G x).2)) :
    joint_hermitian_ae (μ.prod volume) (backwardDecode U 0 (G y).1) ∧
    joint_hermitian_ae (μ.prod volume) (backwardDecode U 1 (G y).2) := by
  have hyH := joint_hermitian_ae.congr
    ((hF.joinBackwardSource he hr h δ).backwardEncode U 1) hy.symm
  have hyFix := (jointConjReflection_eq_self_iff y).2 hyH
  have hfix := hG y
  rw [hyFix] at hfix
  exact ⟨((jointConjReflection_eq_self_iff (G y).1).1 (congrArg Prod.fst hfix.symm))
      |>.backwardDecode U 0,
    ((jointConjReflection_eq_self_iff (G y).2).1 (congrArg Prod.snd hfix.symm))
      |>.backwardDecode U 1⟩

/-- The backward operator of the closed test graph preserves reality on the
actual joined source `Qₛ F`, for both the solution and its time derivative. -/
theorem backward_join_hermitian
    {X : Type*} {μ : Measure ℝ} (U : ℤ → ℝ → ℝ)
    (B : ST → Space) (c : ST → ℝ) (b : Fin 3 → Fin 3 → ST → ℝ)
    (v : X → ST → ℂ) (τ : X → X) (hτ : ∀ x q, v (τ x) q = conj (v x q))
    (L z dz : X → E[μ]) {G : E[μ] →L[ℝ] (E[μ] × E[μ])}
    (hL : ∀ x, L x =ᵐ[μ.prod volume] backwardEncode U 1
      (fun q ↦ 𝓕 (fun y ↦ backwardTestWave B c b (v x) (q.1, y)) q.2))
    (hz : ∀ x, z x =ᵐ[μ.prod volume] backwardEncode U 0
      (fun q ↦ 𝓕 (fun y ↦ v x (q.1, y)) q.2))
    (hdz : ∀ x, dz x =ᵐ[μ.prod volume] backwardEncode U 1
      (fun q ↦ 𝓕 (fun y ↦ fderiv ℝ (v x) (q.1, y) (1, 0)) q.2))
    (hgraph : closure (Set.range (fun x ↦ (L x, (z x, dz x)))) = (fun y ↦ G y).graph)
    {F : ST → ℂ} {χ : 𝓢(Space, ℂ)} {h δ : ℝ}
    (he : Function.Even χ) (hr : ∀ y, (χ y).im = 0)
    (hF : joint_hermitian_ae (μ.prod volume) F)
    {y : E[μ]} (hy : y =ᵐ[μ.prod volume] backwardEncode U 1 (joinBackwardSource χ h δ F)) :
    joint_hermitian_ae (μ.prod volume) (backwardDecode U 0 (G y).1) ∧
    joint_hermitian_ae (μ.prod volume) (backwardDecode U 1 (G y).2) :=
  backward_join_hermitian_of_commutes U he hr hF hy
    (backward_joint_commutes_of_conjugated_tests U B c b v τ hτ L z dz hL hz hdz hgraph)

end NLW
