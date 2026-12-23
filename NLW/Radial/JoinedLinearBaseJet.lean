module

public import NLW.Radial.JoinedLinearBaseClosure
public import NLW.Radial.JoinedLinearBaseShoot
import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The jets of the sources and the convergence of all derivatives

Proposition 5.3, step 1 of the proof (density of the sources). At fixed parameters the norm of the
jet of order `j` of a source is bounded by the derivatives of its two components on compact sets.
The jet depends only on the values near the ball `ξ ≤ ξ(x_c)` and, on the outer interval, on the
values on the unit sphere, since all the letters are tangential to it.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Bounded

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The class in `L²` is bounded by the values on a compact set which carries the measure. -/
theorem joinedLinearBaseBounded_toLp [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ) {K : Set E} (hK : IsCompact K)
    (h : ∀ᵐ x ∂μ, x ∈ K) : JoinedLinearBaseBounded (joinedSmoothToLp hμ) := by
  refine ⟨K, hK, 0, (μ univ).toReal ^ ((2 : ℝ≥0∞).toReal)⁻¹, by positivity, fun f Λ hΛ hf => ?_⟩
  refine Lp.norm_le_of_ae_bound hΛ ?_
  filter_upwards [(hμ f).coeFn_toLp, h] with x hx hxK
  change ‖((hμ f).toLp (f : E → ℝ) : E → ℝ) x‖ ≤ Λ
  rw [hx, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := (f : E → ℝ))]
  exact hf x hxK 0 le_rfl

/-- A map is bounded if its norm is bounded by a finite sum of bounded quantities. -/
theorem JoinedLinearBaseBounded.of_sum {I : Type*} (s : Finset I)
    {N : I → joinedSmoothAlgebra E → ℝ} (hN : ∀ i, ∃ K : Set E, IsCompact K ∧ ∃ (m : ℕ) (C : ℝ),
      0 ≤ C ∧ ∀ (f : joinedSmoothAlgebra E) (Λ : ℝ), 0 ≤ Λ →
        (∀ x ∈ K, BallPointJetLe m (f : E → ℝ) x Λ) → N i f ≤ C * Λ)
    {U : joinedSmoothAlgebra E →ₗ[ℝ] W} (hU : ∀ f, ‖U f‖ ≤ ∑ i ∈ s, N i f) :
    JoinedLinearBaseBounded U := by
  classical
  suffices h : ∃ K : Set E, IsCompact K ∧ ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (f : joinedSmoothAlgebra E) (Λ : ℝ), 0 ≤ Λ →
        (∀ x ∈ K, BallPointJetLe m (f : E → ℝ) x Λ) → ∑ i ∈ s, N i f ≤ C * Λ by
    obtain ⟨K, hK, m, C, hC, h⟩ := h
    exact ⟨K, hK, m, C, hC, fun f Λ hΛ hf => (hU f).trans (h f Λ hΛ hf)⟩
  clear hU
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, isCompact_empty, 0, 0, le_rfl, fun f Λ _ _ => ?_⟩
    rw [Finset.sum_empty, zero_mul]
  | insert i s hi ih =>
    obtain ⟨K₁, hK₁, m₁, C₁, hC₁, h₁⟩ := ih
    obtain ⟨K₂, hK₂, m₂, C₂, hC₂, h₂⟩ := hN i
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, max m₁ m₂, C₂ + C₁, add_nonneg hC₂ hC₁, fun f Λ hΛ hf => ?_⟩
    rw [Finset.sum_insert hi, add_mul]
    exact add_le_add
      (h₂ f Λ hΛ fun x hx => (hf x (Or.inr hx)).mono (le_max_right _ _) le_rfl)
      (h₁ f Λ hΛ fun x hx => (hf x (Or.inl hx)).mono (le_max_left _ _) le_rfl)

private theorem norm_slots_le {A B : Type*} [Fintype A] [Fintype B] {μ : Measure Cell}
    {ν : Measure Outer} (u : JoinedLinearSlots A B μ ν) : ‖u‖ ≤ ∑ s, ‖u s‖ := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

/-- The slots of a pair with components given by bounded maps are bounded. -/
theorem joinedLinearBaseBounded_jet {A B : Type*} [Fintype A] [Fintype B] {μ : Measure Cell}
    {ν : Measure Outer} (hμ : ∀ f : Ball, MemLp (f : Cell → ℝ) 2 μ)
    (hν : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 ν) (D : A → Ball →ₗ[ℝ] Ball)
    (D' : B → Smooth →ₗ[ℝ] Smooth) {T₁ : joinedSmoothAlgebra E →ₗ[ℝ] Ball}
    {T₂ : joinedSmoothAlgebra E →ₗ[ℝ] Smooth}
    (h₁ : ∀ a, JoinedLinearBaseBounded (joinedSmoothToLp hμ ∘ₗ (D a ∘ₗ T₁)))
    (h₂ : ∀ b, JoinedLinearBaseBounded (joinedSmoothToLp hν ∘ₗ (D' b ∘ₗ T₂))) :
    JoinedLinearBaseBounded (joinedLinearJet hμ hν D D' ∘ₗ T₁.prod T₂) := by
  refine JoinedLinearBaseBounded.of_sum Finset.univ
    (N := fun s f => ‖joinedLinearJet hμ hν D D' (T₁ f, T₂ f) s‖) (fun s => ?_) fun f =>
      norm_slots_le _
  match s with
  | Sum.inl a => exact h₁ a
  | Sum.inr b => exact h₂ b

end Bounded

section Letters

theorem joinedLinearBaseContinuous_ballLetter (i : Fin 2 ⊕ Fin 3) :
    JoinedLinearBaseContinuous (joinedLinearBallLetter i).toLinearMap := by
  cases i with
  | inl i => exact JoinedLinearBaseContinuous.affineDerivation _ _
  | inr i =>
    exact (JoinedLinearBaseContinuous.affineDerivation _ _).add
      ((JoinedLinearBaseContinuous.mulLeft (joinedLinearFrameCoefficient i)).comp
        (JoinedLinearBaseContinuous.affineDerivation _ _))

theorem joinedLinearBaseContinuous_outerLetter (q : JoinedParams) (i : Option (Fin 2 ⊕ Fin 3)) :
    JoinedLinearBaseContinuous (q.outerLetter i).toLinearMap := by
  match i with
  | none => exact JoinedLinearBaseContinuous.affineDerivation _ _
  | some (Sum.inl i) => exact JoinedLinearBaseContinuous.affineDerivation _ _
  | some (Sum.inr i) => exact JoinedLinearBaseContinuous.affineDerivation _ _

end Letters

namespace JoinedParams

variable (q : JoinedParams)

/-- The jet of order `j` of a source with components given by bounded maps is bounded. -/
theorem joinedLinearBaseBounded_sourceJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T₁ : joinedSmoothAlgebra E →ₗ[ℝ] Ball} {T₂ : joinedSmoothAlgebra E →ₗ[ℝ] Smooth}
    (h₁ : JoinedLinearBaseContinuous T₁) (h₂ : JoinedLinearBaseContinuous T₂) (j : ℕ)
    (i₀ : Option UnitSphere) :
    JoinedLinearBaseBounded (q.sourceJet j i₀ ∘ₗ T₁.prod T₂) := by
  have hν : IsFiniteMeasure (q.outerMeasure i₀) :=
    isFiniteMeasure_joinedOuterMeasure isCompact_smallCellSet (ae_smallCellMeasure q.S)
      ((q.continuous_outerWeight i₀).comp continuous_snd)
  have hball := joinedLinearBaseBounded_toLp (q.ballMeasure_memLp i₀)
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_hyperbolicChartClosedBall 0 q.xiCut))
      ((withDensity_absolutelyContinuous _ _).ae_le q.ballBaseMeasure_ae_mem)
  have houter := joinedLinearBaseBounded_toLp (q.outerMeasure_memLp i₀)
    (isCompact_Icc.prod isCompact_smallCellSet) (joinedOuterMeasure_ae_mem (ae_smallCellMeasure
        q.S))
  exact joinedLinearBaseBounded_jet (q.ballMeasure_memLp i₀) (q.outerMeasure_memLp i₀)
    (fun a : JoinedLinearWord (Fin 2 ⊕ Fin 3) j => a.map joinedLinearBallLetter)
    (fun b : JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) j => b.map q.outerLetter)
    (fun a => hball.comp ((JoinedLinearBaseContinuous.word
      joinedLinearBaseContinuous_ballLetter _).comp h₁))
    fun b => houter.comp ((JoinedLinearBaseContinuous.word
      (joinedLinearBaseContinuous_outerLetter q) _).comp h₂)

section Congruence

private theorem ball_word_eq_zero {U : Set Cell} (hU : IsOpen U) {f : Ball}
    (hf : ∀ y ∈ U, (f : Cell → ℝ) y = 0) (b : List (Fin 2 ⊕ Fin 3)) :
    ∀ y ∈ U, (derivationWord joinedLinearBallLetter b f : Cell → ℝ) y = 0 := by
  induction b with
  | nil => exact hf
  | cons i b ih =>
    intro y hy
    have h : (derivationWord joinedLinearBallLetter b f : Cell → ℝ) =ᶠ[𝓝 y] ((0 : Ball) : Cell → ℝ)
        :=
      Filter.Eventually.mono (hU.mem_nhds hy) fun z hz => ih z hz
    have h₁ := (joinedLinearDerivation_congr (joinedLinearBallLetter i) h).self_of_nhds
    rw [map_zero] at h₁
    exact h₁

private theorem outer_word_eq_zero {I : Set ℝ} (hI : IsOpen I) {F : Smooth}
    (hF : ∀ (Θ : ℝ × ℝ) (y : Space), ‖y‖ = 1 → ∀ x ∈ I, (F : Outer → ℝ) (x, Θ, y) = 0)
    (b : List (Option (Fin 2 ⊕ Fin 3))) : ∀ (Θ : ℝ × ℝ) (y : Space), ‖y‖ = 1 → ∀ x ∈ I,
      (derivationWord q.outerLetter b F : Outer → ℝ) (x, Θ, y) = 0 := by
  induction b with
  | nil => exact hF
  | cons i b ih =>
    intro Θ y hy x hx
    have h : IsJoinedLinearBaseOuterMode 0 (fun _ => 0) I (fun _ => 0)
        (derivationWord q.outerLetter b F : Outer → ℝ) := fun Θ y hy x hx => by
      rw [ih Θ y hy x hx, mul_zero]
    match i with
    | none =>
      have h₁ := h.radial hI (X' := fun _ => 0) (fun x _ => hasDerivAt_const x 0) Θ y hy x hx
      rwa [mul_zero] at h₁
    | some (Sum.inl i) =>
      have h₁ := h.torus q.S i Θ y hy x hx
      rwa [mul_zero] at h₁
    | some (Sum.inr i) =>
      have h₁ := h.rotation contDiff_const q.S i Θ y hy x hx
      rwa [zero_mul, Complex.zero_re, zero_mul] at h₁

/-- The jet of a source depends only on the values near the ball and, near the outer interval, on
the values on the unit sphere. -/
theorem sourceJet_congr {h h' : Ball × Smooth} {T : ℝ} (hT : q.xiCut < T)
    (hb : ∀ y : Cell, Real.arsinh ‖y.2‖ < T → (h.1 : Cell → ℝ) y = (h'.1 : Cell → ℝ) y) {I : Set ℝ}
    (hI : IsOpen I) (hsub : Icc q.left q.right ⊆ I)
    (ho : ∀ (Θ : ℝ × ℝ) (y : Space), ‖y‖ = 1 → ∀ x ∈ I,
      (h.2 : Outer → ℝ) (x, Θ, y) = (h'.2 : Outer → ℝ) (x, Θ, y)) (j : ℕ) (i₀ : Option UnitSphere) :
    q.sourceJet j i₀ h = q.sourceJet j i₀ h' := by
  rw [← sub_eq_zero, ← map_sub]
  have hU : IsOpen {y : Cell | Real.arsinh ‖y.2‖ < T} :=
    isOpen_lt (Real.continuous_arsinh.comp (continuous_norm.comp continuous_snd)) continuous_const
  refine PiLp.ext fun s => ?_
  match s with
  | Sum.inl a =>
    refine Lp.ext (((q.ballMeasure_memLp i₀ _).coeFn_toLp).trans (EventuallyEq.trans ?_
      (Lp.coeFn_zero _ _ _).symm))
    filter_upwards [q.ae_ballMeasure_arsinh i₀] with y hy
    exact ball_word_eq_zero hU (f := h.1 - h'.1) (fun y hy => sub_eq_zero.2 (hb y hy)) _ y
      (lt_of_le_of_lt hy hT)
  | Sum.inr b =>
    refine Lp.ext (((q.outerMeasure_memLp i₀ _).coeFn_toLp).trans (EventuallyEq.trans ?_
      (Lp.coeFn_zero _ _ _).symm))
    filter_upwards [q.ae_outerMeasure_mem i₀] with z hz
    exact q.outer_word_eq_zero hI (F := h.2 - h'.2)
      (fun Θ y hy x hx => sub_eq_zero.2 (ho Θ y hy x hx)) _ z.2.1 z.2.2 hz.2 z.1 (hsub hz.1)

end Congruence

end JoinedParams

end NLW
