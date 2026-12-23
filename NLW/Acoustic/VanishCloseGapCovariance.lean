module

public import NLW.Acoustic.VanishCloseGapWindows
public import NLW.Acoustic.VanishCloseSignGaps
public import NLW.Scalar.CircleFrozen

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Zero mass of the face measures on the gap bands

Step 3 of the proof of Lemma 8.10: the covariance argument at face level.

The paper includes the fast angle `θ` among the variables of the matrix measure, which satisfies
(8.24), the weak form of `∂_θ Σ = A Σ + Σ A^*`. Pairing with the periodic form of (2.21) gives `Σ =
0` on each band. The slow marginal of the trace of `Σ` dominates the face measure of the two signs.

* `VanishCloseGapCovariance`: a positive matrix functional on the fast circle
  times a compact slow space satisfying the weak frozen equation, whose trace
  marginal dominates a given measure.
* `VanishCloseGapCovariance.measure_preimage_eq_zero`: that measure vanishes on
  frequency preimages of open sets where the centered Hill multiplier is
  uniformly coercive.
* `VanishCloseGapFaceCovariance`: the same representation for the two sign
  measures on a compact magnitude slab of the finite logarithmic face.
* `exists_vanishCloseGap_face_windows`: the windows of (2.20) and, from the face representation on
  each band, the zero-mass condition of `GraphJoinPlateauSignGapFaceData`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set WithLp
open scoped ComplexOrder ContDiff ENNReal Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

local instance instVanishCloseGapFactTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section General

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [MeasurableSpace S]

/-- (8.24): a representation of the measure `σ` on a compact slow space by a positive matrix
functional `Λ` over the fast circle and the slow space which satisfies the weak frozen equation at
frequency `κ`, with trace marginal at least `σ`. -/
@[expose] def VanishCloseGapCovariance (κ : C(S, ℝ)) (hκ : ∀ s, 0 < κ s) (V : C(ℝ, ℝ))
    (hV : Periodic V (2 * Real.pi)) (σ : Measure S) : Prop :=
  ∃ Λ : C(AddCircle (2 * Real.pi) × S, CMat) →L[ℝ] ℝ,
    (∀ A, Λ (star A) = Λ A) ∧
    (∀ w : C(AddCircle (2 * Real.pi) × S, ℝ), (∀ x, 0 ≤ w x) → ∀ z : Fin 2 → ℂ,
      0 ≤ Λ (weightedConst w (Matrix.vecMulVec z (star z)))) ∧
    IsCircleFrozenCovariance Λ.toLinearMap ⟨Prod.fst, continuous_fst⟩
      ⟨Prod.snd, continuous_snd⟩ κ V hκ hV ∧
    ∀ f : C(S, ℝ), (∀ s, 0 ≤ f s) →
      (∫ s, f s ∂σ) ≤ Λ (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ 1 f)

variable [BorelSpace S]

/-- Step 3 of the proof of Lemma 8.10: testing the weak equation with the periodic form of (2.21)
shows that a represented measure vanishes on the frequency preimage of every open set on which the
centered multiplier is uniformly coercive. -/
theorem VanishCloseGapCovariance.measure_preimage_eq_zero {κ : C(S, ℝ)} {hκ : ∀ s, 0 < κ s}
    {V : C(ℝ, ℝ)} {hV : Periodic V (2 * Real.pi)} {σ : Measure S} [IsFiniteMeasure σ]
    [σ.Regular] (hcov : VanishCloseGapCovariance κ hκ V hV σ)
    (hVs : ContDiff ℝ ∞ V) (hper : Periodic V Real.pi)
    {s h c : ℝ} (hs : s ^ 2 = 1) (hh : 0 ≤ h) (hsmall : h ≤ 1 / 10) (hc : 0 < c)
    {J : Set ℝ} (hJ : IsOpen J)
    (hcoercive : ∀ q ∈ J, ∀ (t : ℝ) (z : Fin 2 → ℝ),
      c * ‖toLp 2 z‖ ^ 2 ≤
        z ⬝ᵥ (centeredHillCovarianceMultiplier V.continuous q s h t *ᵥ z)) :
    σ (κ ⁻¹' J) = 0 := by
  obtain ⟨Λ, hstar, hpos, hweak, hdom⟩ := hcov
  obtain ⟨G, hG, _, hGpos, hGweak⟩ := hweak.exists_intervalLift hstar hpos
  have hGpsd := nonneg_apply_of_nonneg_weighted_outer_products G hGpos
  obtain ⟨μ, τ, νpos, νneg, ⟨hμfin, hμreg⟩, ⟨hτfin, hτreg⟩, _, _,
    hμ, hτ, _, hsum, _⟩ := exists_slow_covariance_measures G hGpsd
      ((⟨Prod.snd, continuous_snd⟩ : C(AddCircle (2 * Real.pi) × S, S)).comp
        (CircleIntervalLift.proj ⟨Prod.fst, continuous_fst⟩))
  have hnull := hGweak.measures_eq_zero_of_coercive_centered_form hGpsd hμ hτ hsum
    hVs hper hs hh hsmall hc hJ hcoercive
  have hU : IsOpen (κ ⁻¹' J) := hJ.preimage κ.continuous
  refine measure_open_eq_zero_of_integral_eq_zero σ hU fun f hf hz ↦ ?_
  have htrace : (∫ y, f y ∂τ) = 0 :=
    integral_eq_zero_of_ae <| (measure_eq_zero_iff_ae_notMem.mp hnull.2.1).mono
      fun y hy ↦ hz hy
  have heq : (∫ y, f y ∂τ) = Λ (slowCovarianceTest ⟨Prod.snd, continuous_snd⟩ 1 f) := by
    rw [hτ f, ← hG]
    congr 1
  exact le_antisymm ((hdom f hf).trans (heq.symm.trans htrace).le) (integral_nonneg hf)

end General

section Face

/-- The compact slab of the finite logarithmic face with magnitude in `[a, b]`,
written in the compactified magnitude `u = k / (1 + k)`. -/
@[expose] def vanishCloseGapSlab (outer a b : ℝ) : Set (Carrier outer) :=
  {x | x.val.2.2.2.2 = 0 ∧ x.val.2.2.2.1 ∈ Icc (a / (1 + a)) (b / (1 + b))}

theorem isClosed_vanishCloseGapSlab (outer a b : ℝ) : IsClosed (vanishCloseGapSlab outer a b) := by
  have hu : Continuous fun x : Carrier outer ↦ x.val.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtypeVal)))
  have hl : Continuous fun x : Carrier outer ↦ x.val.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtypeVal)))
  exact (isClosed_eq hl continuous_const).inter (isClosed_Icc.preimage hu)

instance instVanishCloseGapCompactSlab (outer a b : ℝ) :
    CompactSpace (vanishCloseGapSlab outer a b) :=
  isCompact_iff_compactSpace.mp (isClosed_vanishCloseGapSlab outer a b).isCompact

private theorem vanishCloseGap_slab_lt_one {outer a b : ℝ} (hb : 0 ≤ b)
    (x : vanishCloseGapSlab outer a b) : x.val.val.2.2.2.1 < 1 :=
  x.property.2.2.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))

/-- The magnitude `k = u / (1 - u)` on the slab. -/
@[expose] def vanishCloseGapMagnitude (outer a b : ℝ) (hb : 0 ≤ b) :
    C(vanishCloseGapSlab outer a b, ℝ) :=
  ⟨fun x ↦ graphJoinCompactMagnitude x.val.val, by
    have hu : Continuous fun x : vanishCloseGapSlab outer a b ↦ x.val.val.2.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal))))
    exact hu.div (continuous_const.sub hu) fun x ↦
      (sub_pos.mpr (vanishCloseGap_slab_lt_one hb x)).ne'⟩

theorem vanishCloseGapMagnitude_pos {outer a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (x : vanishCloseGapSlab outer a b) : 0 < vanishCloseGapMagnitude outer a b hb x :=
  div_pos ((div_pos ha (by linarith)).trans_le x.property.2.1)
    (sub_pos.mpr (vanishCloseGap_slab_lt_one hb x))

/-- A finite face point with magnitude in `[a, b]` lies in the slab. -/
theorem mem_vanishCloseGapSlab {outer a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x : Carrier outer}
    (hx : x ∈ graphJoinFiniteLogFace outer) (hk : graphJoinCompactMagnitude x.val ∈ Icc a b) :
    x ∈ vanishCloseGapSlab outer a b := by
  have hu : (0 : ℝ) < 1 - x.val.2.2.2.1 := sub_pos.mpr hx.2
  have h₁ := (le_div_iff₀ hu).mp hk.1
  have h₂ := (div_le_iff₀ hu).mp hk.2
  refine ⟨hx.1, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [le_div_iff₀ (by linarith)]
    linarith

/-- (8.24) on the finite face: the sum of the two sign measures, restricted to the slab of
magnitudes `[a, b]`, is represented by a frozen covariance. -/
@[expose] def VanishCloseGapFaceCovariance (V : C(ℝ, ℝ)) (hV : Periodic V (2 * Real.pi))
    {outer : ℝ} (p m : Measure (Carrier outer)) (a b : ℝ) : Prop :=
  ∃ (ha : 0 < a) (hb : 0 ≤ b),
    VanishCloseGapCovariance (vanishCloseGapMagnitude outer a b hb)
      (vanishCloseGapMagnitude_pos ha hb) V hV ((p + m).comap Subtype.val)

/-- Step 3 of the proof of Lemma 8.10: on a band of radius `2 w` about `n` on which the centered
multiplier is coercive, the face covariance gives zero mass to the two sign measures.
-/
theorem vanishCloseGap_ae_of_faceCovariance {V : C(ℝ, ℝ)} {hV : Periodic V (2 * Real.pi)}
    (hVs : ContDiff ℝ ∞ V) (hper : Periodic V Real.pi) {outer : ℝ}
    {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    {n w s h c : ℝ} (hs : s ^ 2 = 1) (hh : 0 ≤ h) (hsmall : h ≤ 1 / 10) (hc : 0 < c)
    (hcoercive : ∀ q ∈ Ioo (n - 2 * w) (n + 2 * w), ∀ (t : ℝ) (z : Fin 2 → ℝ),
      c * ‖toLp 2 z‖ ^ 2 ≤
        z ⬝ᵥ (centeredHillCovarianceMultiplier V.continuous q s h t *ᵥ z))
    (hcov : VanishCloseGapFaceCovariance V hV p m (n - 2 * w) (n + 2 * w)) :
    ∀ᵐ x ∂(p + m), x ∈ graphJoinFiniteLogFace outer →
      2 * w ≤ |graphJoinCompactMagnitude x.val - n| := by
  obtain ⟨ha, hb, hcov⟩ := hcov
  have hA : MeasurableSet (vanishCloseGapSlab outer (n - 2 * w) (n + 2 * w)) :=
    (isClosed_vanishCloseGapSlab _ _ _).measurableSet
  have hemb := MeasurableEmbedding.subtypeVal hA
  let σ : Measure (vanishCloseGapSlab outer (n - 2 * w) (n + 2 * w)) :=
    (p + m).comap Subtype.val
  have hσfin : IsFiniteMeasure σ :=
    ⟨by
      change (p + m).comap Subtype.val univ < ⊤
      rw [hemb.comap_apply]
      exact measure_lt_top _ _⟩
  have hnull : σ (vanishCloseGapMagnitude outer _ _ hb ⁻¹' Ioo (n - 2 * w) (n + 2 * w)) = 0 :=
    VanishCloseGapCovariance.measure_preimage_eq_zero hcov hVs hper hs hh hsmall hc
      isOpen_Ioo hcoercive
  rw [show σ = (p + m).comap Subtype.val from rfl, hemb.comap_apply] at hnull
  refine (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun x hx hface ↦ ?_
  by_contra hlt
  have habs := abs_lt.mp (not_le.mp hlt)
  have hk : graphJoinCompactMagnitude x.val ∈ Ioo (n - 2 * w) (n + 2 * w) :=
    ⟨by linarith [habs.1], by linarith [habs.2]⟩
  exact hx ⟨⟨x, mem_vanishCloseGapSlab ha.le hb hface (Ioo_subset_Icc_self hk)⟩, hk, rfl⟩

/-- (2.20) and step 3 of the proof of Lemma 8.10: for every sufficiently large odd exponent there
are windows satisfying all the numerical conditions of `GraphJoinPlateauSignGapFaceData`, with a
threshold `M` chosen before the exponent, and such that a face covariance on every band gives its
zero-mass condition. -/
theorem exists_vanishCloseGap_face_windows :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ t, HasDerivAt P (v t) t) →
        (∀ t, HasDerivAt v (-(P t ^ p)) t) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ (hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1)),
        let V : C(ℝ, ℝ) := ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩
        ∃ (hV : Periodic V (2 * Real.pi)) (n w : ℕ → ℝ),
          (∀ j, 0 < w j) ∧ (∀ j, w j < n j) ∧ Monotone n ∧ (∀ t, ∃ j, t < n j) ∧
          n 0 ∈ Icc (2 / 3) 2 ∧ (∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)) ∧
          ∀ {outer : ℝ} (μP μM : Measure (Carrier outer)) [IsFiniteMeasure μP]
            [IsFiniteMeasure μM],
            (∀ j, VanishCloseGapFaceCovariance V hV μP μM (n j - 2 * w j) (n j + 2 * w j)) →
            ∀ j, ∀ᵐ x ∂(μP + μM), x ∈ graphJoinFiniteLogFace outer →
              2 * w j ≤ |graphJoinCompactMagnitude x.val - n j| := by
  obtain ⟨M, hM, p₀, hp₀, hwin⟩ := exists_vanishCloseGap_windows
  refine ⟨M, hM, p₀, hp₀, ?_⟩
  intro p P v hp hpp hP hv hP₀ hv₀ hleast hVc V
  obtain ⟨hper, hVs, n, w, hw, _, hwn, hmono, hunb, hn₀, hratio, hco⟩ :=
    hwin hp hpp hP hv hP₀ hv₀ hleast hVc
  have hper' : Periodic V Real.pi := hper
  have hV : Periodic V (2 * Real.pi) := by
    have h2 := hper'.nat_mul 2
    rwa [Nat.cast_ofNat] at h2
  refine ⟨hV, n, w, hw, hwn, hmono, hunb, hn₀, hratio, ?_⟩
  intro outer μP μM _ _ hcov j
  obtain ⟨s, h, c, hs, hh, hsmall, hc, hcoercive⟩ := hco j
  exact vanishCloseGap_ae_of_faceCovariance (V := V) hVs hper' hs hh hsmall hc hcoercive (hcov j)

end Face

end NLW
