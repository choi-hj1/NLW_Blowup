module

public import NLW.Acoustic.GraphJoinCutoff
public import NLW.Scalar.JoinTestExpansion

import NLW.Acoustic.GraphSourceCutoffs
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-! # Spatial cutoffs and test supports for the terminal graph join -/

public section

namespace NLW

open Filter Metric Set
open scoped ContDiff Pointwise SchwartzMap Topology

local notation "ST" => ℝ × Space
local notation "Tests" => spacetimeTests Space
local notation "J[" k "]" => CompactTimeKernel.convolveTest MeasureTheory.volume
  (CompactTimeKernel.reflectSpace k)
local notation "D" => spacetimeTestDt (E := Space)

/-- Spatial data for the join on the graph ball of radius `R`. All cutoffs
are fixed in space before selecting a time tail. -/
structure GraphJoinCutoffGeometry (R : ℝ) where
  r₀ : ℝ
  r₁ : ℝ
  r : ℝ
  one_lt_r₀ : 1 < r₀
  r₀_lt_r₁ : r₀ < r₁
  r₁_lt_R : r₁ < R
  r_pos : 0 < r
  ψ : 𝓢(Space, ℂ)
  ρ : 𝓢(Space, ℂ)
  χ₁ : 𝓢(Space, ℂ)
  χ₀ : Space → ℝ
  outer_compact : HasCompactSupport (ψ : Space → ℂ)
  outer_real : ∀ x, (ψ x).im = 0
  outer_support : tsupport (ψ : Space → ℂ) ⊆ ball 0 R
  outer_plateau : closedBall 0 r₁ ⊆ interior {x | ψ x = 1}
  kernel_compact : HasCompactSupport (ρ : Space → ℂ)
  kernel_support : tsupport (ρ : Space → ℂ) ⊆ ball 0 r
  kernel_even : Function.Even ρ
  kernel_real : ∀ x, (ρ x).im = 0
  kernel_plateau : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ => 1
  kernel_margin : ∀ x ∈ tsupport (ψ : Space → ℂ), ∀ y ∉ ball (0 : Space) R,
    20 * r ≤ dist x y
  input_compact : HasCompactSupport (χ₁ : Space → ℂ)
  input_real : ∀ x, (χ₁ x).im = 0
  input_support : tsupport (χ₁ : Space → ℂ) ⊆ ball 0 R
  input_plateau : ∀ x ∈ tsupport (ψ : Space → ℂ),
    closedBall x (2 * r) ⊆ interior {y | χ₁ y = 1}
  source_smooth : ContDiff ℝ ∞ χ₀
  source_compact : HasCompactSupport χ₀
  source_support : tsupport χ₀ ⊆ ball 0 r₁
  source_plateau : closedBall 0 r₀ ⊆ interior {x | χ₀ x = 1}

private theorem closedBall_subset_interior_eq_one {F : Type*} [One F]
    {f : Space → F} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ closedBall (0 : Space) b, f x = 1) :
    closedBall 0 a ⊆ interior {x | f x = 1} :=
  (closedBall_subset_ball hab).trans
    (interior_maximal (fun _ hx => hf _ (ball_subset_closedBall hx)) isOpen_ball)

private theorem exists_real_schwartz_graph_bump {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    ∃ f : 𝓢(Space, ℂ), HasCompactSupport (f : Space → ℂ) ∧
      tsupport (f : Space → ℂ) ⊆ ball 0 q ∧ (∀ x, (f x).im = 0) ∧
      (∀ x ∈ closedBall 0 p, f x = 1) := by
  obtain ⟨hsmooth, hcompact, hsupport, _, hone⟩ := graph_source_cutoff_spec hp hpq
  let b := graphSourceCutoff hp hpq
  have hb : HasCompactSupport (Complex.ofRealCLM ∘ b) := hcompact.comp_left rfl
  let f := hb.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsmooth)
  have hf (x : Space) : f x = (b x : ℂ) := rfl
  refine ⟨f, hb, ?_, ?_, ?_⟩
  · apply Subset.trans _ hsupport
    apply closure_minimal _ (isClosed_tsupport b)
    intro x hx
    apply subset_closure
    exact fun hz => hx (by rw [hf, hz, Complex.ofReal_zero])
  · intro x
    rw [hf, Complex.ofReal_im]
  · intro x hx
    rw [hf]
    change (↑(graphSourceCutoff hp hpq x) : ℂ) = 1
    rw [hone x hx, Complex.ofReal_one]

/-- A graph ball of radius greater than one supplies all spatial cutoffs
simultaneously. The kernel scale leaves a uniform margin to the graph
boundary even after the outer cutoff and input enlargement are fixed. -/
theorem exists_graphJoinCutoffGeometry {R : ℝ} (hR : 1 < R) :
    Nonempty (GraphJoinCutoffGeometry R) := by
  let d := (R - 1) / 7
  have hd : 0 < d := by dsimp [d]; linarith
  have hR' : R = 1 + 7 * d := by dsimp [d]; ring
  obtain ⟨ψ, hψc, hψs, hψr, hψp⟩ :=
    exists_real_schwartz_graph_bump (p := 1 + 3 * d) (q := 1 + 4 * d)
      (by linarith) (by linarith)
  obtain ⟨χ₁, hχ₁c, hχ₁s, hχ₁r, hχ₁p⟩ :=
    exists_real_schwartz_graph_bump (p := 1 + 5 * d) (q := 1 + 6 * d)
      (by linarith) (by linarith)
  obtain ⟨ρ, hρp, hρs, hρe, hρr⟩ := exists_join_cutoff (r := d / 20) (by positivity)
  have h₀ : 0 < 1 + 3 * d / 2 := by linarith
  have h₀₁ : 1 + 3 * d / 2 < 1 + 2 * d := by linarith
  obtain ⟨h₀d, h₀c, h₀s, _, h₀p⟩ := graph_source_cutoff_spec h₀ h₀₁
  refine ⟨{
    r₀ := 1 + d
    r₁ := 1 + 2 * d
    r := d / 20
    one_lt_r₀ := by linarith
    r₀_lt_r₁ := by linarith
    r₁_lt_R := by linarith
    r_pos := by positivity
    ψ := ψ
    ρ := ρ
    χ₁ := χ₁
    χ₀ := graphSourceCutoff h₀ h₀₁
    outer_compact := hψc
    outer_real := hψr
    outer_support := hψs.trans (ball_subset_ball (by linarith))
    outer_plateau := closedBall_subset_interior_eq_one (by linarith) hψp
    kernel_compact := (isCompact_closedBall (x := (0 : Space)) (r := d / 20)).of_isClosed_subset
      (isClosed_tsupport _) (hρs.trans ball_subset_closedBall)
    kernel_support := hρs
    kernel_even := hρe
    kernel_real := hρr
    kernel_plateau := hρp
    kernel_margin := ?_
    input_compact := hχ₁c
    input_real := hχ₁r
    input_support := hχ₁s.trans (ball_subset_ball (by linarith))
    input_plateau := ?_
    source_smooth := h₀d
    source_compact := h₀c
    source_support := h₀s
    source_plateau := closedBall_subset_interior_eq_one (by linarith) h₀p }⟩
  · intro x hx y hy
    have hx' := mem_ball.mp (hψs hx)
    have hy' : R ≤ dist y 0 := le_of_not_gt (fun h => hy (mem_ball.mpr h))
    have htri := dist_triangle y x (0 : Space)
    rw [dist_comm y x] at htri
    linarith
  · intro x hx y hy
    apply interior_maximal (fun z hz => hχ₁p z (ball_subset_closedBall hz)) isOpen_ball
    apply mem_ball.mpr
    have hx' := mem_ball.mp (hψs hx)
    have hy' := mem_closedBall.mp hy
    have htri := dist_triangle y x (0 : Space)
    linarith

namespace GraphJoinCutoffGeometry

variable {R : ℝ} (g : GraphJoinCutoffGeometry R)

/-- The concentric balls with radii `r₀`, `r₁`, and `R` contain the
origin, and each of the first two closures lies inside the next ball. -/
theorem nested_balls :
    (0 : Space) ∈ ball 0 g.r₀ ∧
      closure (ball (0 : Space) g.r₀) ⊆ ball 0 g.r₁ ∧
      closure (ball (0 : Space) g.r₁) ⊆ ball 0 R := by
  have hp : 0 < g.r₀ := zero_lt_one.trans g.one_lt_r₀
  exact ⟨mem_ball_self hp,
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      (closedBall_subset_ball g.r₀_lt_r₁),
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      (closedBall_subset_ball g.r₁_lt_R)⟩

/-- The kernel radius is strictly less than one tenth of the distance from
any point in the outer support to the complement of the graph ball. -/
theorem ten_mul_kernelRadius_lt_infDist {x : Space} (hx : x ∈ tsupport (g.ψ : Space → ℂ)) :
    10 * g.r < infDist x (ball (0 : Space) R)ᶜ := by
  have hR : 0 < R := zero_lt_one.trans
    ((g.one_lt_r₀.trans g.r₀_lt_r₁).trans g.r₁_lt_R)
  obtain ⟨y, hy⟩ := exists_norm_eq Space hR.le
  have hcomp : ((ball (0 : Space) R)ᶜ).Nonempty := by
    refine ⟨y, ?_⟩
    rw [mem_compl_iff, mem_ball, dist_zero_right, hy]
    exact lt_irrefl _
  have hmargin := (le_infDist hcomp).mpr (g.kernel_margin x hx)
  exact (show 10 * g.r < 20 * g.r by linarith [g.r_pos]).trans_le hmargin

/-- The twice-radius neighborhood fits inside the graph ball and lies in the
input plateau. -/
theorem input_neighborhood {x : Space} (hx : x ∈ tsupport (g.ψ : Space → ℂ)) :
    closedBall x (2 * g.r) ⊆ ball 0 R ∩ interior {y | g.χ₁ y = 1} := by
  intro y hy
  refine ⟨?_, g.input_plateau x hx hy⟩
  by_contra hy'
  have hm := g.kernel_margin x hx y hy'
  have hd := mem_closedBall.mp hy
  rw [dist_comm y x] at hd
  linarith [g.r_pos]

/-- One kernel-radius enlargement of the outer support lies inside the graph
ball and in the interior of the input cutoff plateau. -/
theorem expanded_support :
    closedBall (0 : Space) g.r + tsupport (g.ψ : Space → ℂ) ⊆
      ball 0 R ∩ interior {y | g.χ₁ y = 1} := by
  rintro _ ⟨u, hu, x, hx, rfl⟩
  apply g.input_neighborhood hx
  have hu' := mem_closedBall.mp hu
  rw [dist_zero_right] at hu'
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
  linarith [g.r_pos]

/-- Multiplying a compact spacetime test by the outer cutoff restricts its
spatial support while preserving its time support bound. -/
theorem tsupport_outerTest_subset {T : Set ℝ} (hT : IsClosed T) (f : Tests)
    (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) :
    tsupport (joinTestMul (g.ψ.smooth'.comp contDiff_snd) f : ST → ℂ) ⊆
      T ×ˢ tsupport (g.ψ : Space → ℂ) := by
  apply closure_minimal _ (hT.prod (isClosed_tsupport _))
  intro z hz
  change g.ψ z.2 * f.val z ≠ 0 at hz
  exact ⟨hf ⟨z, subset_closure (fun h => hz (mul_eq_zero_of_right _ h)), rfl⟩,
    subset_closure (fun h => hz (mul_eq_zero_of_left h _))⟩

/-- All five expanded tests of the temporally localized physical join stay
on the original time set, inside the graph ball and the input plateau. The
time localization can be chosen separately for each compact time support. -/
theorem fiveTests_tsupport_subset {h δ : ℝ} (hh : 0 < h)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ joinAdmissibleTimes h δ)
    (T₁ T₂ : JoinDifferentialOperator) {T : Set ℝ} (hT : IsClosed T) (f : Tests)
    (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) :
    let k := localizedJoinKernel g.ρ g.kernel_compact hh hη hηs
    let fψ := joinTestMul (g.ψ.smooth'.comp contDiff_snd) f
    let K := T ×ˢ (ball (0 : Space) R ∩ interior {y | g.χ₁ y = 1})
    tsupport (D (J[k.dt] fψ) : ST → ℂ) ⊆ K ∧
    tsupport (J[k.dt.dt] fψ : ST → ℂ) ⊆ K ∧
    tsupport (J[k.dt] (T₁.transpose.onTests fψ) : ST → ℂ) ⊆ K ∧
    tsupport (D (T₁.bracketOnTests k fψ) : ST → ℂ) ⊆ K ∧
    tsupport (T₂.bracketOnTests k fψ : ST → ℂ) ⊆ K := by
  intro k fψ K
  have hk (a : ℝ) : tsupport (fun x => k.toFun (a, x)) ⊆ closedBall 0 g.r :=
    (tsupport_localizedJoinKernel_slice_subset g.ρ g.kernel_compact hh hη hηs a).trans
      (g.kernel_support.trans ball_subset_closedBall)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := joinScalarOperator_fiveTests_tsupport_subset T₁ T₂ k fψ
    hT g.outer_compact hk (g.tsupport_outerTest_subset hT f hf)
  have hK : T ×ˢ (closedBall (0 : Space) g.r + tsupport (g.ψ : Space → ℂ)) ⊆ K :=
    prod_mono_right g.expanded_support
  exact ⟨h₁.trans hK, h₂.trans hK, h₃.trans hK, h₄.trans hK, h₅.trans hK⟩

/-- On compact admissible test times one can choose the temporal cutoff so
the five expanded tests sum to the actual physical commutator test after
outer localization. -/
theorem exists_physical_bracketTest_expansion {h δ : ℝ} (hh : 0 < h)
    (T₁ T₂ : JoinDifferentialOperator) {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U)
    {T : Set ℝ} (hT : IsCompact T) (hTA : T ⊆ joinAdmissibleTimes h δ)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) :
    ∃ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ joinAdmissibleTimes h δ),
      let k := localizedJoinKernel g.ρ g.kernel_compact hh hη hηs
      let fψ := joinTestMul (g.ψ.smooth'.comp contDiff_snd) f
      T ⊆ interior {a | η a = 1} ∧
      (joinScalarOperator T₁ T₂ hU).joinCommutatorTest
          (fun a x => joinPhysicalKernelFamily g.ρ h δ (a, x)) fψ =
        ((-(2 • D (J[k.dt] fψ)) + J[k.dt.dt] fψ + J[k.dt] (T₁.transpose.onTests fψ) -
          D (T₁.bracketOnTests k fψ) + T₂.bracketOnTests k fψ : Tests) : ST → ℂ) := by
  obtain ⟨η, hη, _, _, hηs, hηp⟩ := exists_join_time_cutoff hT hTA
  refine ⟨η, hη, hηs, hηp, ?_⟩
  apply joinScalarOperator_physical_bracketTest T₁ T₂ hU g.ρ g.kernel_compact hh hη hηs _
    _ hηp
  rintro _ ⟨z, hz, rfl⟩
  exact (g.tsupport_outerTest_subset hT.isClosed f hf hz).1

/-- The physical commutator test for the same outer cutoff has spatial
support inside the graph ball and the input plateau. -/
theorem physical_bracketTest_tsupport_subset (T₁ T₂ : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (h δ : ℝ) {T : Set ℝ} (hT : IsClosed T)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) :
    tsupport ((joinScalarOperator T₁ T₂ hU).joinCommutatorTest
        (fun a x => joinPhysicalKernelFamily g.ρ h δ (a, x))
        (joinTestMul (g.ψ.smooth'.comp contDiff_snd) f)) ⊆
      T ×ˢ (ball (0 : Space) R ∩ interior {y | g.χ₁ y = 1}) := by
  apply Subset.trans _ (prod_mono_right g.expanded_support)
  exact (joinScalarOperator T₁ T₂ hU).tsupport_joinCommutatorTest_subset hT g.outer_compact
    (fun a => (tsupport_joinPhysicalKernelFamily_slice_subset g.ρ h δ a).trans
      (g.kernel_support.trans ball_subset_closedBall))
    (g.tsupport_outerTest_subset hT f hf)

/-- Once the test is multiplied by the outer cutoff, the physical scalar
commutator may use the input field multiplied by the input cutoff. -/
theorem weakJoinScalarOperator_inputCutoff_eq (T₁ T₂ : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (h δ : ℝ) {w φ : ST → ℂ} {T : Set ℝ}
    (hT : IsClosed T) (hφ : tsupport φ ⊆ T ×ˢ (univ : Set Space)) :
    (joinScalarOperator T₁ T₂ hU).weakJoinCommutator
        (fun a x => joinPhysicalKernelFamily g.ρ h δ (a, x))
        (fun z => g.χ₁ z.2 * w z) (fun z => g.ψ z.2 * φ z) =
      (joinScalarOperator T₁ T₂ hU).weakJoinCommutator
        (fun a x => joinPhysicalKernelFamily g.ρ h δ (a, x))
        w (fun z => g.ψ z.2 * φ z) :=
  weakJoinScalarOperator_physical_outerCutoff_eq T₁ T₂ hU g.ρ h δ
    g.r_pos.le hT g.outer_compact (g.kernel_support.trans ball_subset_closedBall) hφ
    (fun x hx _ hy => interior_subset (g.input_plateau x hx hy))

/-- On each sufficiently late tail the chosen outer cutoff and the same
compact kernel give the terminal graph cutoff with the actual join symbols. -/
theorem exists_late_terminalGraphCutoff {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (a₀ : ℝ) :
    ∃ aStar ≥ a₀, ∀ a ≥ aStar, ∃ symbols : JoinWaveTailSymbolBounds g.ρ h δ a,
      let cutoff := terminalGraphCutoff_of_joinWaveSymbols g.ψ hh symbols
      cutoff.χ = g.ψ ∧ ∀ x : ST, x.1 ∈ Ioi a →
        cutoff.ps x = joinSymbol h δ x ∧ cutoff.es x = (joinError g.ρ h δ x.1 x.2).re ∧
        cutoff.dps x = joinSymbolDt h δ x ∧
        cutoff.des x = (deriv (fun s => joinError g.ρ h δ s x.2) x.1).re := by
  obtain ⟨aStar, haStar, hsymbols⟩ := exists_joinWaveTailSymbolBounds g.ρ g.kernel_plateau hh hδ a₀
  refine ⟨aStar, haStar, fun a ha => ?_⟩
  obtain ⟨symbols⟩ := hsymbols a ha
  exact ⟨symbols, terminalGraphCutoff_of_joinWaveSymbols_tail g.ψ hh symbols⟩

end GraphJoinCutoffGeometry

end NLW
