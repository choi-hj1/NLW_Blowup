module

public import NLW.Scalar.JoinWaveNeumann
public import NLW.Scalar.JoinedSelection
public import NLW.Scalar.JoinErrorReal

/-! # Weak equation for the corrected joined wave field -/

public section

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "L[" a "]" => Lp ℂ 2 (μ[a])

/-- The actual low and complementary multipliers sum to the identity on
Fourier sources. The spatial cutoff used to truncate the joining kernel is
already inside both symbols. -/
theorem joinLowSource_add_joinBackwardSource (ρ : 𝓢(Space, ℂ)) (h δ : ℝ) (F : ST → ℂ) :
    (fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * F q) + joinBackwardSource ρ h δ F = F := by
  funext q
  simp only [Pi.add_apply, localizedJoinSymbol, joinBackwardSource]
  ring

private theorem fourier_paired_with_inverse {f g : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, inner ℂ (𝓕 f ξ) (g ξ)) = ∫ x, inner ℂ (f x) (𝓕⁻ g x) := by
  have he := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (μ := volume) (ν := volume) (L := innerₗ Space) (innerSL ℂ)
    Real.continuous_fourierChar continuous_inner hf hg
  rw [flip_innerₗ] at he
  exact he

/-- Moving a real physical multiplier to the test in the Fourier pairing.
The inverse-transform identity comes from the actual localized product
formula. -/
theorem joinWaveSelection_slice_pairing_mul {k : Space → ℝ} {ψ z E : Space → ℂ}
    (hψ : Integrable ψ) (hkψ : Integrable (fun x ↦ (k x : ℂ) * ψ x))
    (hz : Integrable z) (hE : Integrable E)
    (hprod : ∀ x, 𝓕⁻ E x = (k x : ℂ) * 𝓕⁻ z x) :
    (∫ ξ, inner ℂ (𝓕 ψ ξ) (E ξ)) =
      ∫ ξ, inner ℂ (𝓕 (fun x ↦ (k x : ℂ) * ψ x) ξ) (z ξ) := by
  rw [fourier_paired_with_inverse hψ hE, fourier_paired_with_inverse hkψ hz]
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by
    change inner ℂ (ψ x) (𝓕⁻ E x) = inner ℂ ((k x : ℂ) * ψ x) (𝓕⁻ z x)
    rw [hprod]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring

private theorem joinWaveSelection_tail_measure (a : ℝ) :
    μ[a] = ((volume : Measure ℝ).restrict (Ioi a)).prod (volume : Measure Space) := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]

/-- The integrated adjoint identity for the real localized potential. The
joint integrability hypotheses are the two pairings to which Fubini applies. -/
theorem joinWaveSelection_potential_pairing
    {a : ℝ} {H U : ℝ → ℝ} {χ : Space → ℝ} (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hcoeff : JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    (hU : Measurable U)
    (hH : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a), 0 < H s ∧ H s ≤ 1)
    (hUpos : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a), 0 < U s)
    {z ψ : ST → ℂ} (hz : Measurable z)
    (hz₃ : MemLp (fun q : ST ↦ U q.1 • (japaneseBracket q.2 ^ (3 : ℤ) • z q)) 2 μ[a]) :
    let E := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ)) z
    let Kψ := fun q : ST ↦ joinWavePhysicalCoefficient H χ V₀ W₀ q.1 q.2 * ψ q
    (∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a),
      Integrable (fun x ↦ ψ (s, x)) ∧ Integrable (fun x ↦ Kψ (s, x))) →
    Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) (E q)) μ[a] →
    Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier Kψ q) (z q)) μ[a] →
    (∫ q, inner ℂ (backwardWaveSpatialFourier ψ q) (E q) ∂μ[a]) =
      ∫ q, inner ℂ (backwardWaveSpatialFourier Kψ q) (z q) ∂μ[a] := by
  intro E Kψ hψ hleft hright
  obtain ⟨_, _, hslice⟩ := exists_joinWavePhysicalPotential_fourier hχc hD₀ hD₁ hcoeff hU hH hUpos hz hz₃
  rw [joinWaveSelection_tail_measure] at hleft hright ⊢
  rw [integral_prod _ hleft, integral_prod _ hright]
  apply integral_congr_ae
  filter_upwards [hψ, hslice] with s hs hzE
  exact joinWaveSelection_slice_pairing_mul hs.1 hs.2 hzE.2.2.1 hzE.2.2.2.1 hzE.2.2.2.2.2.2

private theorem shiftedTransport_eventuallyEq {B : ST → Space} {c : ST → ℝ}
    {f g : ST → ℂ} {q : ST} (h : f =ᶠ[𝓝 q] g) :
    backwardShiftedTransport B c f =ᶠ[𝓝 q] backwardShiftedTransport B c g := by
  filter_upwards [h, h.fderiv (𝕜 := ℝ)] with p hp hdp
  simp only [backwardShiftedTransport, hp, hdp]

/-- The backward principal operator cannot enlarge the support of a test.
Thus an outer cutoff equal to one near the local tests is also one wherever
the differentiated test is nonzero. -/
theorem tsupport_backwardTestWave_subset (B : ST → Space) (c : ST → ℝ)
    (d : Fin 3 → Fin 3 → ST → ℝ) (ψ : ST → ℂ) :
    tsupport (backwardTestWave B c d ψ) ⊆ tsupport ψ := by
  apply closure_minimal _ isClosed_closure
  intro q hq
  by_contra h
  have hneigh : ∀ᶠ p in 𝓝 q, p ∉ tsupport ψ := isClosed_closure.isOpen_compl.mem_nhds h
  have hψ : ψ =ᶠ[𝓝 q] 0 :=
    hneigh.mono fun p hp ↦ by
      by_contra hn
      exact hp (subset_tsupport ψ hn)
  have hshift := (shiftedTransport_eventuallyEq (B := B) (c := c)
    (shiftedTransport_eventuallyEq (B := B) (c := c) hψ)).eq_of_nhds
  have hsp (i : Fin 3) : fderiv ℝ (fun p ↦ ∑ k : Fin 3,
      d i k p • fderiv ℝ ψ p (0, EuclideanSpace.single k 1)) q = 0 := by
    have he : (fun p ↦ ∑ k : Fin 3, d i k p • fderiv ℝ ψ p (0, EuclideanSpace.single k 1)) =ᶠ[𝓝 q] 0 := by
      filter_upwards [hψ.fderiv (𝕜 := ℝ)] with p hp
      simp [hp]
    exact (he.fderiv_eq (𝕜 := ℝ)).trans (by simp)
  have hzero : backwardShiftedTransport B c (0 : ST → ℂ) = 0 := by
    funext p
    simp [backwardShiftedTransport]
  apply hq
  rw [backwardTestWave, hshift, hzero, hzero]
  simp only [hsp]
  simp

/-- The full adjoint test for the principal wave and the real physical
potential before exterior localization. -/
@[expose] noncomputable def joinWaveSelectionAdjoint
    (B : ST → Space) (b : ℝ) (d : Fin 3 → Fin 3 → ST → ℝ)
    (H : ℝ → ℝ) (V₀ : ℝ → ℝ) (W₀ : ST → ℝ) (ψ : ST → ℂ) (q : ST) : ℂ :=
  backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ q +
    ((H q.1 ^ (-2 : ℤ) * V₀ q.1 + W₀ q : ℝ) : ℂ) * ψ q

/-- The exterior cutoff acts on the test in the weak formulation for the
localized field. On local tests it leaves the principal test unchanged and
puts exactly one copy of the cutoff on the potential contribution. -/
theorem joinWaveSelectionAdjoint_local
    (B : ST → Space) (b : ℝ) (d : Fin 3 → Fin 3 → ST → ℝ)
    (H : ℝ → ℝ) (χ : Space → ℝ) (V₀ : ℝ → ℝ) (W₀ : ST → ℝ)
    {ψ : ST → ℂ} (hχψ : ∀ q ∈ tsupport ψ, χ q.2 = 1) :
    (fun q ↦ (χ q.2 : ℂ) * joinWaveSelectionAdjoint B b d H V₀ W₀ ψ q) =
      backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ +
      (fun q ↦ joinWavePhysicalCoefficient H χ V₀ W₀ q.1 q.2 * ψ q) := by
  funext q
  have hprin : (χ q.2 : ℂ) * backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ q =
      backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ q := by
    by_cases hq : q ∈ tsupport ψ
    · simp [hχψ q hq]
    · have hz : backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ q = 0 := by
        by_contra hn
        exact hq (tsupport_backwardTestWave_subset _ _ _ _ (subset_tsupport _ hn))
      rw [hz, mul_zero]
  simp only [joinWaveSelectionAdjoint, mul_add, hprin, Pi.add_apply,
    joinWavePhysicalCoefficient]
  push_cast
  ring

/-- The spacetime Fourier pairing with a physical test. -/
@[expose] noncomputable def joinWaveSelectionPairing (a : ℝ) (ψ v : ST → ℂ) : ℂ :=
  ∫ q, inner ℂ (backwardWaveSpatialFourier ψ q) (v q) ∂μ[a]

private theorem joinWaveSelectionPairing_add_right {a : ℝ} {ψ u v : ST → ℂ}
    (hu : Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) (u q)) μ[a])
    (hv : Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) (v q)) μ[a]) :
    joinWaveSelectionPairing a ψ (u + v) = joinWaveSelectionPairing a ψ u + joinWaveSelectionPairing a ψ v := by
  simp only [joinWaveSelectionPairing, Pi.add_apply, inner_add_right, integral_add hu hv]

private theorem joinWaveSelection_inner_add_left_ae {a : ℝ} {ψ φ z : ST → ℂ}
    (hψφ : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a),
      Integrable (fun x ↦ ψ (s, x)) ∧ Integrable (fun x ↦ φ (s, x))) :
    (fun q ↦ inner ℂ (backwardWaveSpatialFourier (ψ + φ) q) (z q)) =ᵐ[μ[a]]
      (fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) (z q)) +
      (fun q ↦ inner ℂ (backwardWaveSpatialFourier φ q) (z q)) := by
  have hs : QuasiMeasurePreserving Prod.fst μ[a] ((volume : Measure ℝ).restrict (Ioi a)) := by
    rw [joinWaveSelection_tail_measure]
    exact Measure.quasiMeasurePreserving_fst
  filter_upwards [hs.ae hψφ] with q hq
  have hFourier : 𝓕 ((fun x ↦ ψ (q.1, x)) + (fun x ↦ φ (q.1, x))) =
      𝓕 (fun x ↦ ψ (q.1, x)) + 𝓕 (fun x ↦ φ (q.1, x)) :=
    VectorFourier.fourierIntegral_add (L := innerₗ Space)
      Real.continuous_fourierChar continuous_inner hq.1 hq.2
  change inner ℂ (𝓕 ((fun x ↦ ψ (q.1, x)) + (fun x ↦ φ (q.1, x))) q.2) (z q) = _
  rw [hFourier, Pi.add_apply, inner_add_left]
  rfl

private theorem joinWaveSelectionPairing_add_left {a : ℝ} {ψ φ z : ST → ℂ}
    (hψφ : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a),
      Integrable (fun x ↦ ψ (s, x)) ∧ Integrable (fun x ↦ φ (s, x)))
    (hψ : Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) (z q)) μ[a])
    (hφ : Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier φ q) (z q)) μ[a]) :
    joinWaveSelectionPairing a (ψ + φ) z = joinWaveSelectionPairing a ψ z + joinWaveSelectionPairing a φ z := by
  simp only [joinWaveSelectionPairing, ← integral_add hψ hφ]
  exact integral_congr_ae (joinWaveSelection_inner_add_left_ae hψφ)

/-- Weak equation for the actual sum of the two branches, with the physical
cutoff moved to the test. The low branch compatibility is the weak equation
for the projected larger-region solution, with its localized commutator.
The high branch uses the actual complementary source and the physical
potential pairing. -/
theorem joinWaveSelection_weak_eq
    {a h δ : ℝ} (ρ : 𝓢(Space, ℂ))
    (B : ST → Space) (b : ℝ) (d : Fin 3 → Fin 3 → ST → ℝ)
    (χ : Space → ℝ) (V₀ : ℝ → ℝ) (W₀ : ST → ℝ)
    {ψ : ST → ℂ} (hχψ : ∀ q ∈ tsupport ψ, χ q.2 = 1)
    (F F' E₁ w z : ST → ℂ) :
    let H := sourceScheduleScale h δ
    let Pψ := backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ
    let Kψ := fun q : ST ↦ joinWavePhysicalCoefficient H χ V₀ W₀ q.1 q.2 * ψ q
    let adj := fun q : ST ↦ (χ q.2 : ℂ) * joinWaveSelectionAdjoint B b d H V₀ W₀ ψ q
    let pF' := fun q : ST ↦ localizedJoinSymbol ρ h δ q.1 q.2 * F' q
    let qF' := joinBackwardSource ρ h δ F'
    let E₂ := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ)) z
    F' =ᵐ[μ[a]] F - (E₁ + E₂) →
    (∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a),
      Integrable (fun x ↦ Pψ (s, x)) ∧ Integrable (fun x ↦ Kψ (s, x))) →
    (∀ v ∈ ({pF', qF', E₁, E₂} : Set (ST → ℂ)),
      Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) (v q)) μ[a]) →
    Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier adj q) (w q)) μ[a] →
    Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier Pψ q) (z q)) μ[a] →
    Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier Kψ q) (z q)) μ[a] →
    joinWaveSelectionPairing a adj w = joinWaveSelectionPairing a ψ pF' + joinWaveSelectionPairing a ψ E₁ →
    joinWaveSelectionPairing a Pψ z = joinWaveSelectionPairing a ψ qF' →
    joinWaveSelectionPairing a Kψ z = joinWaveSelectionPairing a ψ E₂ →
    joinWaveSelectionPairing a adj (w + z) = joinWaveSelectionPairing a ψ F := by
  intro H Pψ Kψ adj pF' qF' E₂ hcorrect hs hI hw hP hK hlow hhigh hpot
  have hadj : adj = Pψ + Kψ := joinWaveSelectionAdjoint_local B b d H χ V₀ W₀ hχψ
  have hz : Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier adj q) (z q)) μ[a] := by
    rw [hadj]
    exact (hP.add hK).congr (joinWaveSelection_inner_add_left_ae hs).symm
  have hp := hI pF' (by simp)
  have hq := hI qF' (by simp)
  have h₁ := hI E₁ (by simp)
  have h₂ := hI E₂ (by simp)
  have hpq : Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) ((pF' + qF') q)) μ[a] := by
    exact (hp.add hq).congr (.of_forall (fun q ↦ by simp only [Pi.add_apply, inner_add_right]))
  have h₁₂ : Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) ((E₁ + E₂) q)) μ[a] := by
    exact (h₁.add h₂).congr (.of_forall (fun q ↦ by simp only [Pi.add_apply, inner_add_right]))
  have hjoin : pF' + qF' = F' := joinLowSource_add_joinBackwardSource ρ h δ F'
  have heq : (pF' + qF') + (E₁ + E₂) =ᵐ[μ[a]] F := by
    filter_upwards [hcorrect] with q hq
    rw [hjoin]
    simp only [Pi.add_apply, Pi.sub_apply] at hq ⊢
    rw [hq, sub_add_cancel]
  calc
    joinWaveSelectionPairing a adj (w + z) =
        joinWaveSelectionPairing a adj w + joinWaveSelectionPairing a adj z :=
      joinWaveSelectionPairing_add_right hw hz
    _ = (joinWaveSelectionPairing a ψ pF' + joinWaveSelectionPairing a ψ E₁) +
        (joinWaveSelectionPairing a ψ qF' + joinWaveSelectionPairing a ψ E₂) := by
      rw [hlow, hadj, joinWaveSelectionPairing_add_left hs hP hK, hhigh, hpot]
    _ = joinWaveSelectionPairing a ψ ((pF' + qF') + (E₁ + E₂)) := by
      rw [joinWaveSelectionPairing_add_right hpq h₁₂,
        joinWaveSelectionPairing_add_right hp hq, joinWaveSelectionPairing_add_right h₁ h₂,
        add_add_add_comm]
    _ = joinWaveSelectionPairing a ψ F :=
      integral_congr_ae (heq.mono fun q hq ↦ congrArg (inner ℂ (backwardWaveSpatialFourier ψ q)) hq)

/-- Assemble the two localized regular-coordinate maps at the corrected
source. The restriction of the high branch to the range of its complementary
input is only a coordinate factorization. The physical source split is
`joinLowSource_add_joinBackwardSource`. -/
theorem exists_joinWaveSelection_regularOperator
    {a : ℝ} {H expo : ℝ → ℝ} {W : ST → ℝ}
    (hH : Measurable H) (he : Measurable expo) (hW : Measurable W)
    (hpos : ∀ᵐ q ∂μ[a], 0 < H q.1 ∧ H q.1 < 1 ∧ 0 < W q)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q R : L[a] →L[ℝ] L[a]) (Low High : L[a] →ₗ[ℝ] Y)
    (hR : ∀ F, sourceXNorm μ[a] H expo W (R F) ≤ 2 * sourceXNorm μ[a] H expo W F)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLow : ∀ u, ‖Low u‖ ≤ C₁ * sourceXNorm μ[a] H expo W u)
    (hHigh : ∀ u, ‖High (Q u)‖ ≤ C₂ * sourceXNorm μ[a] H expo W u)
    (Yreal : Submodule ℝ Y)
    (hRreal : ∀ F : L[a], joint_hermitian_ae μ[a] F → joint_hermitian_ae μ[a] (R F))
    (hLowReal : ∀ u : L[a], joint_hermitian_ae μ[a] u → Low u ∈ Yreal)
    (hHighReal : ∀ u : L[a], joint_hermitian_ae μ[a] u → High (Q u) ∈ Yreal) :
    ∃ J : L[a] →L[ℝ] Y,
      (∀ F, J F = Low (R F) + High (Q (R F))) ∧
      (∀ F, ‖J F‖ ≤ 2 * (C₁ + C₂) * sourceXNorm μ[a] H expo W F) ∧
      ‖J‖ ≤ 4 * (C₁ + C₂) ∧
      (∀ F : L[a], joint_hermitian_ae μ[a] F → J F ∈ Yreal) := by
  let Psrc : L[a] →ₗ[ℝ] L[a] := LinearMap.id - Q.toLinearMap
  let Qrange := (LinearMap.id - Psrc).range
  let J₀ : L[a] →ₗ[ℝ] Y :=
    (joinedField LinearMap.id LinearMap.id Low Psrc (High.comp Qrange.subtype)).comp R.toLinearMap
  have hJ₀ (F : L[a]) : J₀ F = Low (R F) + High (Q (R F)) := by
    change joinedField LinearMap.id LinearMap.id Low Psrc (High.comp Qrange.subtype) (R F) = _
    rw [joinedField_apply]
    have hQeq : LinearMap.id - Psrc = Q.toLinearMap := sub_sub_cancel _ _
    change Low (R F) + High ((LinearMap.id - Psrc : L[a] →ₗ[ℝ] L[a]) (R F)) = _
    rw [hQeq]
    rfl
  have hb (F : L[a]) : ‖J₀ F‖ ≤ 2 * (C₁ + C₂) * sourceXNorm μ[a] H expo W F := by
    rw [hJ₀]
    calc
      _ ≤ ‖Low (R F)‖ + ‖High (Q (R F))‖ := norm_add_le _ _
      _ ≤ (C₁ + C₂) * sourceXNorm μ[a] H expo W (R F) := by
        rw [add_mul]
        exact add_le_add (hLow _) (hHigh _)
      _ ≤ (C₁ + C₂) * (2 * sourceXNorm μ[a] H expo W F) :=
        mul_le_mul_of_nonneg_left (hR F) (add_nonneg hC₁ hC₂)
      _ = _ := by ring
  have hnorm (F : L[a]) : ‖J₀ F‖ ≤ (4 * (C₁ + C₂)) * ‖F‖ := by
    refine (hb F).trans ?_
    calc
      _ ≤ 2 * (C₁ + C₂) * (2 * ‖F‖) :=
        mul_le_mul_of_nonneg_left (sourceXNorm_bounds hH he hW hpos F).2
          (mul_nonneg zero_le_two (add_nonneg hC₁ hC₂))
      _ = _ := by ring
  exact ⟨J₀.mkContinuous _ hnorm, hJ₀, hb,
    J₀.mkContinuous_norm_le (mul_nonneg (by norm_num) (add_nonneg hC₁ hC₂)) hnorm,
    fun F hF ↦ by
      change J₀ F ∈ Yreal
      rw [hJ₀]
      exact Yreal.add_mem (hLowReal _ (hRreal F hF)) (hHighReal _ (hRreal F hF))⟩


/-- Apply the corrected source to the two regular-coordinate branches and
their physical weak realization. The low input is the projected large-region
compatibility. The high input is the weak principal equation for the actual
backward inverse, together with its regular slice bound. The real potential
pairing is then a consequence of the physical product formula. -/
theorem exists_joinWaveSelection_of_correction
    {a h δ : ℝ} {expo : ℝ → ℝ} {W : ST → ℝ} (ρ : 𝓢(Space, ℂ))
    (B : ST → Space) (b : ℝ) (d : Fin 3 → Fin 3 → ST → ℝ)
    {Ω : Set Space} {χ : Space → ℝ} (hχc : HasCompactSupport χ) (hχΩ : ∀ x ∈ Ω, χ x = 1)
    (V₀ : ℝ → ℝ) (W₀ : ST → ℝ)
    {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hcoeff : JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    {U : ℝ → ℝ} (hU : Measurable U)
    (hscale : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a),
      0 < sourceScheduleScale h δ s ∧ sourceScheduleScale h δ s ≤ 1)
    (hUpos : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a), 0 < U s)
    (hH : Measurable (sourceScheduleScale h δ)) (he : Measurable expo) (hW : Measurable W)
    (hpos : ∀ᵐ q ∂μ[a], 0 < sourceScheduleScale h δ q.1 ∧ sourceScheduleScale h δ q.1 < 1 ∧ 0 < W q)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q R : L[a] →L[ℝ] L[a]) (Low High : L[a] →ₗ[ℝ] Y) (Yreal : Submodule ℝ Y)
    (test : (ST → ℂ) → Y →ₗ[ℝ] ℂ)
    (w z E₁ : L[a] → ST → ℂ) :
    let H := sourceScheduleScale h δ
    let decode := fun u : L[a] ↦ sourceDecode H expo W u
    let E₂ := fun u ↦ joinWavePotential H (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) (z u)
    let Pψ := fun ψ ↦ backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ
    let Kψ := fun ψ (q : ST) ↦ joinWavePhysicalCoefficient H χ V₀ W₀ q.1 q.2 * ψ q
    let adj := joinWaveSelectionAdjoint B b d H V₀ W₀
    let cut := fun φ (q : ST) ↦ (χ q.2 : ℂ) * φ q
    (∀ F, decode (R F) =ᵐ[μ[a]] decode F - (E₁ (R F) + E₂ (R F))) →
    (∀ F, sourceXNorm μ[a] H expo W (R F) ≤ 2 * sourceXNorm μ[a] H expo W F) →
    (∀ F : L[a], joint_hermitian_ae μ[a] F → joint_hermitian_ae μ[a] (R F)) →
    ∀ C₁ C₂ : ℝ, 0 ≤ C₁ → 0 ≤ C₂ →
    (∀ u, ‖Low u‖ ≤ C₁ * sourceXNorm μ[a] H expo W u) →
    (∀ u, ‖High (Q u)‖ ≤ C₂ * sourceXNorm μ[a] H expo W u) →
    (∀ u : L[a], joint_hermitian_ae μ[a] u → Low u ∈ Yreal) →
    (∀ u : L[a], joint_hermitian_ae μ[a] u → High (Q u) ∈ Yreal) →
    (∀ u, Measurable (z u) ∧ MemLp (fun q : ST ↦ U q.1 • (japaneseBracket q.2 ^ (3 : ℤ) • z u q))
      2 μ[a]) →
    (∀ u ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi a ×ˢ Ω →
      (test (adj ψ) (Low u) = joinWaveSelectionPairing a (cut (adj ψ)) (w u)) ∧
      (test (adj ψ) (High (Q u)) = joinWaveSelectionPairing a (cut (adj ψ)) (z u))) →
    (∀ u ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi a ×ˢ Ω →
      joinWaveSelectionPairing a (cut (adj ψ)) (w u) =
        joinWaveSelectionPairing a ψ (fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * decode u q) +
          joinWaveSelectionPairing a ψ (E₁ u)) →
    (∀ u ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi a ×ˢ Ω →
      joinWaveSelectionPairing a (Pψ ψ) (z u) =
        joinWaveSelectionPairing a ψ (joinBackwardSource ρ h δ (decode u))) →
    (∀ u ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi a ×ˢ Ω →
      (∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a),
        Integrable (fun x ↦ ψ (s, x)) ∧ Integrable (fun x ↦ Pψ ψ (s, x)) ∧
          Integrable (fun x ↦ Kψ ψ (s, x))) ∧
      (∀ v ∈ ({(fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * decode u q),
          joinBackwardSource ρ h δ (decode u), E₁ u, E₂ u} : Set (ST → ℂ)),
        Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) (v q)) μ[a]) ∧
      Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier (cut (adj ψ)) q) (w u q)) μ[a] ∧
      Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier (Pψ ψ) q) (z u q)) μ[a] ∧
      Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier (Kψ ψ) q) (z u q)) μ[a]) →
    ∃ J : L[a] →L[ℝ] Y,
      (∀ F, J F = Low (R F) + High (Q (R F))) ∧
      (∀ F, ‖J F‖ ≤ 2 * (C₁ + C₂) * sourceXNorm μ[a] H expo W F) ∧
      ‖J‖ ≤ 4 * (C₁ + C₂) ∧
      (∀ F : L[a], joint_hermitian_ae μ[a] F → J F ∈ Yreal) ∧
      ∀ F ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi a ×ˢ Ω →
        test (adj ψ) (J F) = joinWaveSelectionPairing a ψ (decode F) := by
  intro H decode E₂ Pψ Kψ adj cut hcorrect hR hRreal C₁ C₂ hC₁ hC₂ hLow hHigh hLowReal hHighReal
    hz hrep hlow hhigh hint
  obtain ⟨J, hJ, hJnorm, hop, hJreal⟩ := exists_joinWaveSelection_regularOperator hH he hW hpos
    Q R Low High hR hC₁ hC₂ hLow hHigh Yreal hRreal hLowReal hHighReal
  refine ⟨J, hJ, hJnorm, hop, hJreal, ?_⟩
  intro F ψ hψ hψc hψsupp
  let u := R F
  obtain ⟨hWrep, hZrep⟩ := hrep u ψ hψ hψc hψsupp
  obtain ⟨hs, hI, hw, hP, hK⟩ := hint u ψ hψ hψc hψsupp
  have hE := joinWaveSelection_potential_pairing hχc hD₀ hD₁ hcoeff hU hscale hUpos
    (hz u).1 (hz u).2 (ψ := ψ) (hs.mono fun _ h ↦ ⟨h.1, h.2.2⟩)
    (hI (E₂ u) (by simp)) hK
  rw [hJ, map_add, hWrep, hZrep, ← joinWaveSelectionPairing_add_right hw]
  · exact joinWaveSelection_weak_eq ρ B b d χ V₀ W₀ (fun q hq ↦ hχΩ q.2 (hψsupp hq).2)
      (decode F) (decode u) (E₁ u) (w u) (z u) (hcorrect F) (hs.mono fun _ h ↦ h.2) hI hw hP hK
      (hlow u ψ hψ hψc hψsupp) (hhigh u ψ hψ hψc hψsupp) hE.symm
  · have hcut : cut (adj ψ) = Pψ ψ + Kψ ψ :=
      joinWaveSelectionAdjoint_local B b d H χ V₀ W₀ (fun q hq ↦ hχΩ q.2 (hψsupp hq).2)
    rw [hcut]
    exact (hP.add hK).congr (joinWaveSelection_inner_add_left_ae (hs.mono fun _ h ↦ h.2)).symm

/-- A uniform positive lower bound on the time and source multipliers makes
each smooth compact physical test integrable against an X₀ source profile. -/
theorem joinWaveSelection_integrable_sourcePairing
    {a : ℝ} {H : ℝ → ℝ} {W : ST → ℝ} {F ψ : ST → ℂ}
    (hH : Measurable H) (hW : Measurable W) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ᵐ q ∂μ[a], c ≤ sourceTimeWeight H q.1 * W q)
    (hF : MemLp (sourceX0Profile H W F) 2 μ[a])
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) (F q)) μ[a] := by
  let w := fun q : ST ↦ sourceTimeWeight H q.1 * W q
  let v := fun q : ST ↦ (japaneseBracket q.2)⁻¹ • F q
  let g := fun q : ST ↦ japaneseBracket q.2 • backwardWaveSpatialFourier ψ q
  have htime : Measurable (fun q : ST ↦ sourceTimeWeight H q.1) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
      (Real.measurable_log.comp (hH.comp measurable_fst).inv)
  have hw := htime.mul hW
  have hdec : (fun q ↦ (w q)⁻¹ • sourceX0Profile H W F q) =ᵐ[μ[a]] v := by
    filter_upwards [hlo] with q hq
    have hne : w q ≠ 0 := (hc.trans_le hq).ne'
    simp only [sourceX0Profile, v, smul_smul]
    rw [← mul_assoc (sourceTimeWeight H q.1) (W q)]
    change ((w q)⁻¹ * (w q * (japaneseBracket q.2)⁻¹)) • F q = _
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hv : MemLp v 2 μ[a] := by
    refine (hF.norm.const_smul c⁻¹).mono' ((hw.inv.aestronglyMeasurable.smul hF.aestronglyMeasurable).congr hdec) ?_
    filter_upwards [hlo, hdec] with q hq hEq
    rw [← hEq]
    change ‖(w q)⁻¹ • sourceX0Profile H W F q‖ ≤ c⁻¹ * ‖sourceX0Profile H W F q‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc.le.trans hq))]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hq) (norm_nonneg _)
  have hg : MemLp g 2 μ[a] := by
    simpa only [g, backwardWaveSpatialFourier, one_mul, zpow_one] using
      memLp_weighted_spatial_fourier_wave hψ hψc a (w := fun _ ↦ 1) measurable_const
        continuousOn_const (j := 1) (by decide)
  refine (L2.integrable_inner (hg.toLp g) (hv.toLp v)).congr ?_
  filter_upwards [hg.coeFn_toLp, hv.coeFn_toLp] with q hgq hvq
  rw [hgq, hvq]
  let l := japaneseBracket q.2
  have hcancel : ((l⁻¹ : ℝ) : ℂ) * (l : ℂ) = 1 := by
    exact_mod_cast inv_mul_cancel₀ (japaneseBracket_pos q.2).ne'
  change inner ℂ (l • backwardWaveSpatialFourier ψ q) (l⁻¹ • F q) = _
  simp only [Complex.real_smul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  calc
    _ = (((l⁻¹ : ℝ) : ℂ) * (l : ℂ)) *
        (F q * (starRingEnd ℂ) (backwardWaveSpatialFourier ψ q)) := by ring
    _ = _ := by rw [hcancel, one_mul]

end NLW
