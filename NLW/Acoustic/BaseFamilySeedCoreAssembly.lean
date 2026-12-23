module

public import NLW.Acoustic.BaseFamilySeedCoreRealization

/-! # Localized estimates on the smooth core

The contraction in the proof of Proposition 6.1. The structure `SeedCoreEstimates` collects the
estimates on the smooth core which are assumed for the solver of Section 6.1. The pointwise bounds
of the first derivatives use the norm of one localized weight, adapted to the point, and with the
radius of the trial ball they give the budgets `B` and `Bo`. The Sobolev bound uses the intermediate
slots, and its constant is arbitrary. The two theorems pass pointwise bounds of first derivatives to
limits of fields. The estimates of `SeedCoreEstimates` are hypotheses here; they are not proved in
this module.
-/

public section

noncomputable section

open Filter Function Metric MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

/-- Section 6.1: let the torus lifts of `h k` and of `h₀` be differentiable at one point, with
derivatives converging there, and let `c k` converge to `B`. If the hyperbolic gradient and the time
derivative of the orbit of `h k` are bounded by `c k` at the point, those of `h₀` are bounded by
`B`. -/
theorem seedCore_first_le_of_tendsto {L₁ L₂ ε B : ℝ} (Ω θ : Angles) {x : Space}
    {h : ℕ → Torus[L₁,L₂] × Space → ℝ} {h₀ : Torus[L₁,L₂] × Space → ℝ} {c : ℕ → ℝ}
    (hd : ∀ k, DifferentiableAt ℝ (graphTrialSeedLift (h k)) (θ, x))
    (hd₀ : DifferentiableAt ℝ (graphTrialSeedLift h₀) (θ, x))
    (hD : Tendsto (fun k ↦ fderiv ℝ (graphTrialSeedLift (h k)) (θ, x)) atTop
      (𝓝 (fderiv ℝ (graphTrialSeedLift h₀) (θ, x)))) (hc : Tendsto c atTop (𝓝 B))
    (hk : ∀ k, let corr := fun q : ST ↦ graphTrialSeedLift (h k) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ c k ∧
        |fderiv ℝ corr (0, x) (1, 0)| ≤ c k) :
    let corr := fun q : ST ↦ graphTrialSeedLift h₀ (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ B ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ B := by
  let N₁ : (Slow →L[ℝ] ℝ) → ℝ := fun D ↦ ‖hyperboloidDualVector x
    ((InnerProductSpace.toDual ℝ Space).symm (D.comp (ContinuousLinearMap.inr ℝ Angles Space)))‖
  let N₂ : (Slow →L[ℝ] ℝ) → ℝ := fun D ↦ |D (ε⁻¹ • Ω, 0)|
  have hinr : Continuous fun D : Slow →L[ℝ] ℝ ↦ (InnerProductSpace.toDual ℝ Space).symm
      (D.comp (ContinuousLinearMap.inr ℝ Angles Space)) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ Space Slow ℝ).flip
        (ContinuousLinearMap.inr ℝ Angles Space)).continuous
  have hN₁ : Continuous N₁ := by
    have hv : Continuous fun f : Space ↦ hyperboloidDualVector x f := by
      unfold hyperboloidDualVector
      exact (WithLp.prod_continuous_toLp 2 Space ℝ).comp
        (continuous_id.prodMk (continuous_id.inner continuous_const))
    exact (hv.comp hinr).norm
  have hN₂ : Continuous N₂ := (ContinuousLinearMap.apply ℝ ℝ (ε⁻¹ • Ω, (0 : Space))).continuous.abs
  have hk' (k : ℕ) : N₁ (fderiv ℝ (graphTrialSeedLift (h k)) (θ, x)) ≤ c k ∧
      N₂ (fderiv ℝ (graphTrialSeedLift (h k)) (θ, x)) ≤ c k := by
    obtain ⟨h1, h2⟩ := hk k
    obtain ⟨e1, e2⟩ := seedInputs_first_eq ε Ω θ (hd k)
    dsimp only at e1 e2
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨h1, h2⟩
  intro corr
  obtain ⟨e1, e2⟩ := seedInputs_first_eq ε Ω θ hd₀
  dsimp only at e1 e2
  rw [e1, e2]
  exact ⟨le_of_tendsto_of_tendsto' ((hN₁.tendsto _).comp hD) hc fun k ↦ (hk' k).1,
    le_of_tendsto_of_tendsto' ((hN₂.tendsto _).comp hD) hc fun k ↦ (hk' k).2⟩

/-- Section 6.1: let `h k` and `h₀` be of class `C²`, with first and second derivatives converging
at one point of null height `κ > 0`, and let `c k` converge to `B`. If the first jet in the null
chart of `h k` is bounded by `c k` there, that of `h₀` is bounded by `B`. -/
theorem seedCore_outerFirst_le_of_tendsto {α L ε κ B : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ)
    (Ω θ : Angles) (y : UnitSphere) {h : ℕ → Slow → ℝ} {h₀ : Slow → ℝ} {c : ℕ → ℝ}
    (hs : ∀ k, ContDiff ℝ 2 (h k)) (hs₀ : ContDiff ℝ 2 h₀)
    (h₁ : Tendsto (fun k ↦ fderiv ℝ (h k) (θ, Real.sinh (radialXi α L κ) • (y : Space))) atTop
      (𝓝 (fderiv ℝ h₀ (θ, Real.sinh (radialXi α L κ) • (y : Space)))))
    (h₂ : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (h k))
      (θ, Real.sinh (radialXi α L κ) • (y : Space))) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ h₀) (θ, Real.sinh (radialXi α L κ) • (y : Space)))))
    (e : OrthonormalBasis (Fin 3) ℝ Space) (hc : Tendsto c atTop (𝓝 B))
    (hk : ∀ k, ‖acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
      (seedInputsNullField α L ε Ω (h k) θ) 0 κ y e)‖ ≤ c k) :
    ‖acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
      (seedInputsNullField α L ε Ω h₀ θ) 0 κ y e)‖ ≤ B := by
  let q₀ : Chart := (0, κ, (y : Space))
  let Φ : Chart → Slow := fun q ↦
    (q.1 • (ε⁻¹ • Ω) + θ, Real.sinh (radialXi α L q.2.1) • q.2.2)
  have hΦ : ContDiffAt ℝ 2 Φ q₀ := by
    have hξ : ContDiffAt ℝ 2 (fun q : Chart ↦ radialXi α L q.2.1) q₀ :=
      ContDiffAt.comp (g := radialXi α L) q₀
        ((contDiffAt_radial_xi hα hL hκ).of_le (by simp)) contDiffAt_snd.fst
    exact ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk
      (hξ.sinh.smul contDiffAt_snd.snd)
  have hΦ0 : Φ q₀ = (θ, Real.sinh (radialXi α L κ) • (y : Space)) := by
    simp only [Φ, q₀, zero_smul, zero_add]
  rw [← hΦ0] at h₁ h₂
  obtain ⟨o1, o2⟩ := seedInputs_tendsto_comp_jet (Φ := Φ) (q := q₀) (h := h) (h₀ := h₀)
    (fun k ↦ (hs k).contDiffAt) hs₀.contDiffAt hΦ h₁ h₂
  have hj := (seedInputs_tendsto_outer_jet (J := nullSphereRadius (α * L)) (a := 0) (κ := κ)
    (y := y) e o1 o2).1
  exact le_of_tendsto_of_tendsto' hj.norm hc hk

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- Section 6.1, the estimates on the smooth core which are assumed for the solver. The core
consists of fields `v` with slots `jet v` and physical correction `val v`, whose lift is of class
`C^N` with `N = trialWaveBallOrder 2 + 3`. Its derivatives through order `N` are bounded on the ball
of radius `ρ` by the intermediate slots, with any constant. The first derivatives at each point with
`κ ≥ K`, and the first jet in the null chart at each point with `low < κ < 3K/2`, are bounded by the
localized norm of a weight chosen for the point (Lemma 5.2). The products of these two constants
with the radius of the trial ball are at most the budgets `B` and `Bo`. The approximation `P` is of
class `C²` at the points of the sphere with `low < κ < K`. -/
structure SeedCoreEstimates (jet : V →ₗ[ℝ] SeedJoinedSlots E μ)
    (f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q) {L₁ L₂ : ℝ}
    (α L K ε low ρ B Bo : ℝ) (Ω : Angles) (P : Cover → ℝ)
    (val : V →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) : Prop where
  field_smooth : ∀ v, ContDiff ℝ (trialWaveBallOrder 2 + 3 : ℕ) (graphTrialSeedLift (val v))
  sobolev : ∃ C₀ ≥ (0 : ℝ), ∀ v, ∀ i ≤ trialWaveBallOrder 2 + 3, ∀ z : Slow, ‖z.2‖ ≤ ρ →
    ‖iteratedFDeriv ℝ i (graphTrialSeedLift (val v)) z‖ ≤ C₀ * ‖f.mid (jet v)‖
  interior_first : ∃ C ≥ (0 : ℝ), C * f.radius ≤ B ∧ ∀ θ : Angles, ∀ x : Space,
    ‖x‖ ≤ Real.sinh (radialXi α L K) → ∃ i, ∀ v,
      let corr := fun q : ST ↦ graphTrialSeedLift (val v) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤
          C * seedJoinedCenterNorm f.weight i (jet v) ∧
        |fderiv ℝ corr (0, x) (1, 0)| ≤ C * seedJoinedCenterNorm f.weight i (jet v)
  shell_first : ∃ C ≥ (0 : ℝ), C * f.radius ≤ Bo ∧ ∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * K),
    ∀ (y : UnitSphere) (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) → ∃ i, ∀ v,
      ‖acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
        (seedInputsNullField α L ε Ω (graphTrialSeedLift (val v)) θ) 0 κ y e)‖ ≤
          C * seedJoinedCenterNorm f.weight i (jet v)
  base_regular : ∀ θ : Angles, ∀ κ ∈ Ioo low K, ∀ y : UnitSphere,
    ContDiffAt ℝ 2 P (θ, κ, (y : Space))

end NLW
