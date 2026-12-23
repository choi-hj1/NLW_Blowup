module

public import NLW.Radial.JoinedEnergyClosure
public import NLW.Radial.ShellForcingDensity
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Completion of the joined order-zero inverse

The classical domain carries the source and the energy data of finite
matched solutions. The estimate on that domain controls differences, and
the common-chart weak equation and the shell trace survive completion.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section Completion

variable {V S E H T Q : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E]
  [NormedAddCommGroup H]

variable [NormedSpace ℝ E] in

/-- The classical energy estimate, applied to the difference of two
classical solutions, sends Cauchy source sequences to Cauchy energy sequences. -/
theorem cauchySeq_joinedEnergy_of_source
    (source : V →ₗ[ℝ] S) (energy : V →ₗ[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v, ‖energy v‖ ≤ C * ‖source v‖) {v : ℕ → V}
    (hv : CauchySeq fun n ↦ source (v n)) :
    CauchySeq fun n ↦ energy (v n) := by
  rw [Metric.cauchySeq_iff] at hv ⊢
  intro δ hδ
  have hpos : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  obtain ⟨N, hN⟩ := hv (δ / (C + 1)) (div_pos hδ hpos)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hdiff : dist (energy (v m)) (energy (v n)) ≤ C * dist (source (v m)) (source (v n)) := by
    simpa only [dist_eq_norm, map_sub] using hbound (v m - v n)
  calc
    _ ≤ C * dist (source (v m)) (source (v n)) := hdiff
    _ ≤ (C + 1) * dist (source (v m)) (source (v n)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < (C + 1) * (δ / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) hpos
    _ = δ := mul_div_cancel₀ _ hpos.ne'

variable [InnerProductSpace ℝ E] [CompleteSpace E] [InnerProductSpace ℝ H]

/-- Complete the classical joined solution map in the source norm. The
limit belongs to the zero-trace derivative graph, satisfies all equation
tests, and retains the classical estimate with the same constant. -/
theorem exists_joinedEnergyInverse_of_denseRange
    (source : V →ₗ[ℝ] S) (energy : V →ₗ[ℝ] E)
    (test : T → E →L[ℝ] ℝ) (trace : E →L[ℝ] H)
    (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → S →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v, ‖energy v‖ ≤ C * ‖source v‖)
    (hdense : DenseRange source)
    (hdirichlet : ∀ v, energy v ∈ joinedDirichletEnergy test trace)
    (heq : ∀ v q, lhs q (energy v) = rhs q (source v)) :
    ∃ G : S →L[ℝ] joinedDirichletEnergy test trace,
      ‖G‖ ≤ C ∧ (∀ v, (G (source v) : E) = energy v) ∧
      ∀ f q, lhs q (G f : E) = rhs q f := by
  let F : S →L[ℝ] E := energy.extendOfNorm source
  have hF (v : V) : F (source v) = energy v :=
    LinearMap.extendOfNorm_eq hdense ⟨C, hbound⟩ v
  have happ (f : S) :
      ∃ v : ℕ → V, Tendsto (fun n ↦ source (v n)) atTop (𝓝 f) := by
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense f)
    choose v hv using hs
    exact ⟨v, hlim.congr fun n ↦ (hv n).symm⟩
  have hlim (f : S) :
      ∃ v : ℕ → V, Tendsto (fun n ↦ source (v n)) atTop (𝓝 f) ∧
        Tendsto (fun n ↦ energy (v n)) atTop (𝓝 (F f)) := by
    obtain ⟨v, hv⟩ := happ f
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_joinedEnergy_of_source source energy hC hbound hv.cauchySeq)
    have hFu : Tendsto (fun n ↦ energy (v n)) atTop (𝓝 (F f)) :=
      (F.continuous.continuousAt.tendsto.comp hv).congr fun n ↦ hF (v n)
    exact ⟨v, hv, tendsto_nhds_unique hu hFu ▸ hu⟩
  have hmem (f : S) : F f ∈ joinedDirichletEnergy test trace := by
    obtain ⟨v, _, hv⟩ := hlim f
    exact (isClosed_joinedDirichletEnergy test trace).mem_of_tendsto hv
      (Eventually.of_forall fun n ↦ hdirichlet (v n))
  let G : S →L[ℝ] joinedDirichletEnergy test trace :=
    F.codRestrict (joinedDirichletEnergy test trace) hmem
  refine ⟨G, G.opNorm_le_bound hC ?_, hF, ?_⟩
  · intro f
    exact LinearMap.norm_extendOfNorm_apply_le hdense C hbound f
  · intro f q
    obtain ⟨v, hs, hu⟩ := hlim f
    exact tendsto_nhds_unique
      (((lhs q).continuous.continuousAt.tendsto.comp hu).congr fun n ↦ heq (v n) q)
      ((rhs q).continuous.continuousAt.tendsto.comp hs)

end Completion

/-- The native joined source space, with the sum of the physical ball
and shell (L^2) norms. -/
abbrev JoinedL2Source (R a xc S : ℝ) (ρb : C(BallForcingDomain R, ℝ))
    (ρx : C(UnitSphere, ℝ)) :=
  WithLp 1 (Lp ℝ 2 (ballForcingMeasure R ρb) × Lp ℝ 2 (shellForcingMeasure a xc S ρx))

/-- The source of a finite real separated sum, in the completed physical source space. -/
noncomputable def joinedSeparatedSource {R a xc S : ℝ}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 R))
    (cb : BallForcingMode R →₀ ℂ) (cx : ShellForcingMode a xc →₀ ℂ) :
    JoinedL2Source R a xc S ρb ρx :=
  WithLp.toLp 1
    (ContinuousMap.toLp 2 (ballForcingMeasure R ρb) ℝ (ballForcingSum hA cb),
      ContinuousMap.toLp 2 (shellForcingMeasure a xc S ρx) ℝ (shellForcingSum cx))

/-- A classical source map whose image contains the finite separated
ball and shell sums has dense image in the joined physical source norm. -/
theorem denseRange_joinedSource_of_separated {V : Type*} [AddCommGroup V] [Module ℝ V]
    {R a xc S : ℝ} (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    {A : ℝ → ℂ} (hA : ContDiffOn ℝ ∞ A (Icc 0 R))
    (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0)
    {x : ℝ → ℝ} (hx : ContinuousAt x R) (hxc : x R = xc)
    (κ d H : ℝ → ℝ) (Ωflow : ℝ × ℝ) (ε : ℝ)
    (source : V →ₗ[ℝ] JoinedL2Source R a xc S ρb ρx)
    (hsolves : ∀ (cb : BallForcingMode R →₀ ℂ) (cx : ShellForcingMode a xc →₀ ℂ),
      (∀ᶠ r in 𝓝 R, ∀ θ y,
        cx.sum (fun m u ↦ m.realSource u (x r) θ y) =
          (d r * ε ^ 2 / (4 * κ r)) *
            cb.sum (fun m u ↦ m.realSource A u r (θ - outerPhaseShift Ωflow (H r / ε)) y)) →
      ∃ v, source v = joinedSeparatedSource ρb ρx hA.continuousOn cb cx) :
    DenseRange source := by
  rw [Metric.denseRange_iff]
  intro f η hη
  obtain ⟨cb, cx, herr, hmatch⟩ := exists_joinedForcingSum_approx ρb ρx hA hA₀ f.fst f.snd
    hx hxc κ d H Ωflow ε hη
  obtain ⟨v, hv⟩ := hsolves cb cx hmatch
  refine ⟨v, ?_⟩
  rw [dist_comm, dist_eq_norm, hv, WithLp.prod_norm_eq_of_L1]
  exact herr

section Physical

variable {V B H J K X I : Type*} [AddCommGroup V] [Module ℝ V]
  [Fintype J] [Fintype K] [Fintype I]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {ball Ω : Set X}

/-- Extend the radial solution map from the matched finite real sums to
every physical joined (L^2) source. The inputs are the classical source
and energy realizations, classical solvability for the separated sums,
the classical estimate, and the classical test identities. The output
solves the weak equation for tests throughout the common chart, including
ones supported across the seam. Its codomain imposes zero shell trace. -/
theorem exists_joinedL2EnergyInverse
    {R a xc S : ℝ} (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    {A : ℝ → ℂ} (hA : ContDiffOn ℝ ∞ A (Icc 0 R))
    (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0)
    {x : ℝ → ℝ} (hx : ContinuousAt x R) (hxc : x R = xc)
    (κ d h : ℝ → ℝ) (Ωflow : ℝ × ℝ) (ε : ℝ)
    (hab : a < xc) (radial : K)
    (source : V →ₗ[ℝ] JoinedL2Source R a xc S ρb ρx)
    (energy : V →ₗ[ℝ] JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a xc)) J K)
    (chart : JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a xc)) J K →L[ℝ]
      JoinedPhysicalEnergyData μ ball I)
    (sourceChart : JoinedL2Source R a xc S ρb ρx →L[ℝ] Lp ℝ 2 μ)
    (direction : I → X) (P : I → I → X → ℝ) (c : Option I → X → ℝ)
    (hP : ∀ i j, Continuous (P i j)) (hc : ∀ j, Continuous (c j))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v, ‖energy v‖ ≤ C * ‖source v‖)
    (hsolves : ∀ (cb : BallForcingMode R →₀ ℂ) (cx : ShellForcingMode a xc →₀ ℂ),
      (∀ᶠ r in 𝓝 R, ∀ θ y,
        cx.sum (fun m u ↦ m.realSource u (x r) θ y) =
          (d r * ε ^ 2 / (4 * κ r)) *
            cb.sum (fun m u ↦ m.realSource A u r (θ - outerPhaseShift Ωflow (h r / ε)) y)) →
      ∃ v, source v = joinedSeparatedSource ρb ρx hA.continuousOn cb cx)
    (hdirichlet : ∀ v, energy v ∈ joinedChartDirichletEnergy (Ω := Ω) hab radial chart direction)
    (heq : ∀ v (φ : JoinedPhysicalTest Ω),
      joinedPhysicalOperatorTest direction P c hP hc φ (chart (energy v)) =
        ⟪(memLp_joinedPhysicalTest φ).toLp φ.val, sourceChart (source v)⟫_ℝ) :
    ∃ G : JoinedL2Source R a xc S ρb ρx →L[ℝ]
        joinedChartDirichletEnergy (Ω := Ω) hab radial chart direction,
      ‖G‖ ≤ C ∧ (∀ v, (G (source v) :
        JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a xc)) J K) = energy v) ∧
      ∀ f (φ : JoinedPhysicalTest Ω), joinedPhysicalOperatorTest direction P c hP hc φ
        (chart (G f)) = ⟪(memLp_joinedPhysicalTest φ).toLp φ.val, sourceChart f⟫_ℝ := by
  have hgraph : joinedChartDirichletEnergy (Ω := Ω) hab radial chart direction =
      joinedDirichletEnergy
        (fun p : I × JoinedPhysicalTest Ω ↦
          (joinedPhysicalDerivativeTest direction p.1 p.2).comp chart)
        (joinedShellTrace hab radial) := by
    ext u
    rw [mem_joinedChartDirichletEnergy hab radial Ω chart direction u, mem_joinedDirichletEnergy]
    constructor
    · rintro ⟨htest, htrace⟩
      exact ⟨fun p ↦ htest p.1 p.2, htrace⟩
    · rintro ⟨htest, htrace⟩
      exact ⟨fun j φ ↦ htest (j, φ), htrace⟩
  rw [hgraph] at hdirichlet ⊢
  exact exists_joinedEnergyInverse_of_denseRange source energy
    (fun p : I × JoinedPhysicalTest Ω ↦ (joinedPhysicalDerivativeTest direction p.1 p.2).comp chart)
    (joinedShellTrace hab radial)
    (fun φ : JoinedPhysicalTest Ω ↦ (joinedPhysicalOperatorTest direction P c hP hc φ).comp chart)
    (fun φ : JoinedPhysicalTest Ω ↦
      (innerSL ℝ ((memLp_joinedPhysicalTest φ).toLp φ.val)).comp sourceChart)
    hC hbound (denseRange_joinedSource_of_separated ρb ρx hA hA₀ hx hxc κ d h Ωflow ε source hsolves)
    hdirichlet heq

end Physical

end NLW
