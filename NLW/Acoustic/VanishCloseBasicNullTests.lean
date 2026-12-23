module

public import NLW.Acoustic.VanishCloseBasicNullTransport
public import NLW.Acoustic.GraphRebasedTestCoercivity
public import NLW.Scalar.LevelStartBounds
public import NLW.Scalar.WeightedLevelInverse

import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The cut of a real test

Section 8.5: the cutoff `P` applied to the real tests of the basic sequence. The result is again a
real test, at the same times and in a slightly larger ball. This gives the hypotheses of the
estimates of the cut test.

* `basicNullPair_of_test`: the pair of a test and its cut.
* `basicNullCut_mem_tests`: the cut is a test in the larger ball.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier

private theorem contDiff_carrierScale (h δ : ℝ) : ContDiff ℝ ∞ (carrierScale h δ) := by
  unfold carrierScale
  fun_prop

private theorem fourier_levelCoordinateTest (u : ST → ℝ) (t : ℝ) (ξ : Space) :
    Fo (levelCoordinateTest u) (t, ξ) = 𝓕 (fun y : Space ↦ ((u (t, y) : ℝ) : ℂ)) ξ := rfl

theorem contDiff_levelCoordinateTest {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (levelCoordinateTest u) :=
  Complex.ofRealCLM.contDiff.comp (hu.comp levelPhysicalCoordinates.contDiff)

theorem hasCompactSupport_levelCoordinateTest {u : ST → ℝ} (hc : HasCompactSupport u) :
    HasCompactSupport (levelCoordinateTest u) := by
  have h : HasCompactSupport (u ∘ levelPhysicalCoordinates) :=
    hc.comp_homeomorph levelPhysicalCoordinates.toHomeomorph
  exact h.mono fun x hx hz ↦ hx (by
    change ((u (levelPhysicalCoordinates x) : ℝ) : ℂ) = 0
    rw [show u (levelPhysicalCoordinates x) = 0 from hz, Complex.ofReal_zero])

variable {k : Space → ℝ} {C : ℝ}

/-- The cut of a real test at positive times satisfies the hypotheses of the estimates. -/
theorem basicNullPair_of_test (hk : ContDiff ℝ ∞ k) (hkb : ∀ z ∉ closedBall (0 : Space) 1, k z = 0) {N : ℕ} {ε : ℝ}
    (hs : BasicNullSymbol (fun x ↦ 1 - basicNullAverage (𝓕 fun z : Space ↦ ((k z : ℝ) : ℂ)) N x) ε)
    {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (ht : ∀ p ∈ tsupport u, 0 < p.1) :
    BasicNullPair (fun x ↦ 1 - basicNullAverage (𝓕 fun z : Space ↦ ((k z : ℝ) : ℂ)) N x) ε h δ
      (levelCoordinateTest u) (levelCoordinateTest (basicNullCut k N (carrierScale h δ) u)) := by
  have hH := contDiff_carrierScale h δ
  have hv := contDiff_levelCoordinateTest hu
  have hcut := contDiff_basicNullCut hk hkb hH hu N
  have hcutc := hasCompactSupport_basicNullCut (u := u) hkb hH.continuous hc N
  refine ⟨hs, hv, hasCompactSupport_levelCoordinateTest hc, contDiff_levelCoordinateTest hcut,
    hasCompactSupport_levelCoordinateTest hcutc, hh, hh₁, hδ, fun t ht₀ ξ ↦ ?_, fun t ξ ↦ ?_⟩
  · have hz (y : Space) : (t, y) ∉ tsupport u := fun hy ↦ not_lt.mpr ht₀ (ht _ hy)
    have hz' (x : CT) (hx : x.1 = t) : x ∉ tsupport (levelCoordinateTest u) := by
      intro hm
      have h₁ : levelPhysicalCoordinates x ∈ tsupport u := by
        refine closure_minimal ?_ ((isClosed_tsupport u).preimage levelPhysicalCoordinates.continuous) hm
        intro y hy
        refine subset_tsupport u fun hy₀ ↦ hy ?_
        change ((u (levelPhysicalCoordinates y) : ℝ) : ℂ) = 0
        rw [hy₀, Complex.ofReal_zero]
      exact hz (WithLp.toLp 2 x.2) (by rw [← hx]; exact h₁)
    constructor
    · rw [fourier_levelCoordinateTest]
      simp only [image_eq_zero_of_notMem_tsupport (hz _), Complex.ofReal_zero, Real.fourier_eq, smul_zero,
        integral_zero]
    · have h₀ (y : Space) : scalarTimeDeriv (levelCoordinateTest u) (scalarSliceMap t y) = 0 := by
        have he : levelCoordinateTest u =ᶠ[nhds (scalarSliceMap t y)] fun _ ↦ 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (hz' _ rfl)
        rw [scalarTimeDeriv, he.fderiv_eq]
        simp
      simp only [scalarSpatialFourier, Real.fourier_eq, comp_apply, h₀, smul_zero, integral_zero]
  · rw [fourier_levelCoordinateTest, fourier_levelCoordinateTest]
    exact fourier_basicNullCut hk hkb hH hu hc N t ξ

/-- The cut of a test supported in the ball of radius `outer` is a test in the ball of radius `outer'`, at small
scales. -/
theorem basicNullCut_mem_tests (hk : ContDiff ℝ ∞ k) (hkb : ∀ z ∉ closedBall (0 : Space) 1, k z = 0) (N : ℕ)
    {h δ a outer outer' : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hho : outer + h ≤ outer') {u : ST → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ioi a ×ˢ ball (0 : Space) outer) :
    basicNullCut k N (carrierScale h δ) u ∈ weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) outer') := by
  have hH := contDiff_carrierScale h δ
  refine ⟨contDiff_basicNullCut hk hkb hH hu N, hasCompactSupport_basicNullCut hkb hH.continuous hc N, ?_⟩
  let S : Set ST := (fun q : ST × Space ↦ (q.1.1, q.1.2 + carrierScale h δ q.1.1 • q.2)) ''
    (tsupport u ×ˢ closedBall (0 : Space) 1)
  have hHc := hH.continuous
  have hS : IsCompact S := (hc.isCompact.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have h₁ : tsupport (basicNullCut k N (carrierScale h δ) u) ⊆ S := by
    refine closure_minimal (fun p hp ↦ ?_) hS.isClosed
    obtain ⟨z, hz, huz⟩ := exists_of_basicNullCut_ne_zero hkb hp
    exact ⟨((p.1, p.2 - carrierScale h δ p.1 • z), z), ⟨subset_tsupport u huz, hz⟩, by simp⟩
  intro p hp
  obtain ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩ := h₁ hp
  obtain ⟨hy₁, hy₂⟩ := hs hy
  refine ⟨hy₁, mem_ball_zero_iff.mpr ?_⟩
  have hy₁' : a < y.1 := hy₁
  have hle := (carrierScale_mem_Icc hh.le hδ (ha.trans hy₁'.le)).2
  have hpos : 0 < carrierScale h δ y.1 := mul_pos hh (Real.exp_pos _)
  calc ‖y.2 + carrierScale h δ y.1 • z‖ ≤ ‖y.2‖ + carrierScale h δ y.1 * ‖z‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg hpos.le]
    _ ≤ ‖y.2‖ + h * 1 := by
        have := mem_closedBall_zero_iff.mp hz
        gcongr
    _ < outer' := by linarith only [mem_ball_zero_iff.mp hy₂, hho]

end NLW
