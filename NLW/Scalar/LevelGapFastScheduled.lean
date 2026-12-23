module

public import NLW.Scalar.LevelGapFastClock
public import NLW.Scalar.LevelGapSignedSpacetime

import all NLW.Scalar.LevelGapFastClock
import Mathlib.Tactic.Ring

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private theorem fastScheduled_rpow_sq {H : ℝ} (hH : 0 < H) :
    (H ^ (-(1 / 4) : ℝ)) ^ 2 = H ^ (1 / 2 : ℝ) * H⁻¹ := by
  have hexp : (-(1 / 4) : ℝ) * 2 = (1 / 2 : ℝ) + (-1) := by ring
  calc
    (H ^ (-(1 / 4) : ℝ)) ^ 2 =
        (H ^ (-(1 / 4) : ℝ)) ^ (2 : ℝ) :=
      (Real.rpow_natCast (H ^ (-(1 / 4) : ℝ)) 2).symm
    _ = H ^ ((-(1 / 4) : ℝ) * 2) := (Real.rpow_mul hH.le _ _).symm
    _ = H ^ (1 / 2 : ℝ) * H⁻¹ := by
      rw [hexp, Real.rpow_add hH, Real.rpow_neg hH.le, Real.rpow_one]

private theorem fastScheduled_square_bound
    {a b : ℝ} {H r F G e : ℝ → ℝ} {z : ℝ → GapL²}
    {c : ℝ → GapL² →L[ℝ] GapL²}
    (hH : ∀ t, 0 < H t)
    (hbound : ∀ J ∈ ({F, G} : Set (ℝ → ℝ)),
      (∫ t in a..b, (r t * Real.exp (-J t) * H t ^ (-(1 / 4) : ℝ)) ^ 2 *
        ‖c t (z t)‖ ^ 2) ≤ -(∫ t in a..b, e t)) :
    ∀ J ∈ ({F, G} : Set (ℝ → ℝ)),
      (∫ t in a..b, r t ^ 2 * Real.exp (-J t) ^ 2 *
        H t ^ (1 / 2 : ℝ) * (H t)⁻¹ * ‖c t (z t)‖ ^ 2) ≤
        -(∫ t in a..b, e t) := by
  intro J hJ
  calc
    (∫ t in a..b, r t ^ 2 * Real.exp (-J t) ^ 2 *
        H t ^ (1 / 2 : ℝ) * (H t)⁻¹ * ‖c t (z t)‖ ^ 2) =
        ∫ t in a..b, (r t * Real.exp (-J t) * H t ^ (-(1 / 4) : ℝ)) ^ 2 *
          ‖c t (z t)‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      simp only [mul_pow, fastScheduled_rpow_sq (hH t), mul_assoc]
    _ ≤ -(∫ t in a..b, e t) := hbound J hJ

private theorem continuous_fastScheduled_cutoff
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {V₀ : ℝ → ℝ} {P : ℝ → Mat} {χ : ℝ → ℝ}
    {l u₀ ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    (hprofile : ContDiff ℝ ∞ (levelGapProfiles V₀ P χ 1))
    (hχs : ∀ k ∉ Icc l u₀, χ k = 0)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {m : ST → LevelMetric} (hm : ContDiff ℝ ∞ m)
    (hell : ∀ t y ξ, ε * ‖ξ‖ ^ 2 ≤ levelMetricSq (m (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → m (t, y) = m (t, y₀))
    {C : ℝ → Blocks}
    (hC : ∀ t i j (v : L²), C t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 1 m (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ i j t) v) :
    Continuous (fun t ↦ levelGapWeylBlock (C t)) := by
  have hHpos (t : ℝ) : 0 < sourceScheduleScale h δ t :=
    mul_pos hh (Real.exp_pos _)
  have hz (k : ℝ) (hk : k ∉ Icc l u₀) (ϑ : ℝ) :
      levelGapProfiles V₀ P χ 1 (k, ϑ) = 0 :=
    levelGapProfiles_eq_zero_of_cutoff_zero (hχs k hk) 1 ϑ
  have hCdiff (i j : Fin 2) : Differentiable ℝ (fun t ↦ C t i j) :=
    (differentiable_levelGapPhysicalWeylCurve hl hε hprofile hz hK y₀
      hm (contDiff_gap_schedule h δ) (contDiff_levelGapFastPhase hh hδ)
      hHpos hell hExt i j (fun t ↦ hC t i j)).1
  exact continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_levelGapWeylBlock (fun i j ↦ (hCdiff i j t).hasDerivAt)).continuousAt

/-- The signed scheduled estimate on both neighboring tails from the five pointwise costs. -/
@[expose] def fastScheduledSignedAnnularConclusion
    {A : ℕ → ℝ} (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (widths Kseq : ℕ → ℝ) (h δ γ a Cweight bphys : ℝ)
    (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (V : ST → ℝ)
    {Ω : Set ST} (w : weightedLevelCompactTests Ω)
    (z Az AstarQz Bz BQz uz : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²)
    (q qs c s : ℝ → GapL² →L[ℝ] GapL²)
    (kernels : ℕ → ST × Space → ℝ) (i : ℕ) (D : Fin 5 → ℕ → ℕ → ℝ) : Prop :=
  let H := sourceScheduleScale h δ
  let N := delayedLevelCount A hs
  let r := levelRamp (A i) (Real.sqrt (A i))
  let F := smoothLevel γ (δ / 32) A widths i
  let G := smoothLevel γ (δ / 32) A widths (i + 1)
  let W (t : ℝ) := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
  let W' (t : ℝ) := (2 * r t * deriv r t - r t ^ 2 * (2 * deriv F t + δ / 2)) *
    (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ))
  let parts (t : ℝ) : Fin 5 → ℝ := ![
    W t * (H t)⁻¹ * (inner ℝ (z t) (AstarQz t - p 0 t) +
      inner ℝ (z t) (q t (Az t) - p 1 t) -
      inner ℝ (z t) ((c t).adjoint (c t (z t)) - p 2 t) -
      inner ℝ (z t) ((s t).adjoint (s t (z t)) - p 3 t)),
    W t * inner ℝ (z t) (BQz t - q t (Bz t)),
    W t * inner ℝ (z t) (qs t (z t)),
    W t * (inner ℝ (uz t) (q t (z t)) + inner ℝ (z t) (q t (uz t))),
    W' t * inner ℝ (z t) (q t (z t))]
  let pairs := physicalLevelTestPairs H A kernels w
  let Wplus := weightedLevelFrequencyWeight hs widths Kseq γ h δ Cweight⁻¹
  let Wminus := weightedLevelFrequencyWeight hs widths Kseq γ h δ Cweight
  let X := fun x : ST ↦ levelWeightedOutput (levelDelayLog h δ x.1)
    (fun ξ ↦ Real.log (Wplus (x.1, ξ))) (pairs 0 x.1) x.2
  let Y := fun x : ST ↦ (Wminus x)⁻¹ •
    weightedLevelTestFourier (physicalLevelOperator B g V bphys w) x
  let density (t : ℝ) := H t ^ (1 / 4 : ℝ) *
    (lpNorm (fun ξ ↦ X (t, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (t, ξ)) 2 volume ^ 2)
  let μ := (volume : Measure ℝ).restrict (Ioi a)
  let square (J : ℝ → ℝ) (t : ℝ) := r t ^ 2 * Real.exp (-J t) ^ 2 *
    H t ^ (1 / 2 : ℝ) * (H t)⁻¹ * ‖c t (z t)‖ ^ 2
  (∀ t > a, i < N t → ∀ k, |parts t k| ≤ D k i (N t) * density t) →
  ∀ (j : ℕ), (j = i ∨ j = i + 1) →
    let tail := {t | max j 1 ≤ N t}
    ∀ J ∈ ({F, G} : Set (ℝ → ℝ)), Integrable (square J) (μ.restrict tail) ∧
      (∫ t in tail, square J t ∂μ) ≤
        ∫ t in tail, levelGapSignedStageBudget D (N t - 1) * density t ∂μ

private theorem fastScheduled_signed_of_energy
    {A widths Kseq : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hApos : ∀ i, 0 < A i)
    (ht : ∀ i, 0 < widths i)
    {h δ γ a b Cweight bphys : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 ≤ δ)
    {B : Fin 3 → ST → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    {V : ST → ℝ} (hV : ContDiff ℝ ∞ V)
    {Ω : Set ST} (w : weightedLevelCompactTests Ω)
    (hb : ∀ t > b, ∀ y, (t, y) ∉ tsupport (w : ST → ℝ))
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * (w : ST → ℝ) (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      ((w : ST → ℝ) ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (Az AstarQz Bz BQz uz : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²)
    (q qs c s : ℝ → GapL² →L[ℝ] GapL²)
    (kernels : ℕ → ST × Space → ℝ) (i : ℕ)
    (D : Fin 5 → ℕ → ℕ → ℝ) (hDnonneg : ∀ k i n, 0 ≤ D k i n)
    (hc : Continuous c) :
    let H := sourceScheduleScale h δ
    let z (t : ℝ) : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
    let r := levelRamp (A i) (Real.sqrt (A i))
    let F := smoothLevel γ (δ / 32) A widths i
    let G := smoothLevel γ (δ / 32) A widths (i + 1)
    let e := physicalGapSignedError H r F δ z Az AstarQz Bz BQz uz p q qs c s
    IntervalIntegrable e volume a b →
    (∀ J ∈ ({F, G} : Set (ℝ → ℝ)),
      (∫ t in a..b, (r t * Real.exp (-J t) * H t ^ (-(1 / 4) : ℝ)) ^ 2 *
        ‖c t (z t)‖ ^ 2) ≤ -(∫ t in a..b, e t)) →
    fastScheduledSignedAnnularConclusion hs widths Kseq h δ γ a Cweight bphys
      B g V w z Az AstarQz Bz BQz uz p q qs c s kernels i D := by
  intro H z r F G e he hbound
  have hH (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hsquare := fastScheduled_square_bound hH hbound
  unfold fastScheduledSignedAnnularConclusion
  intro H' N r' F' G' W W' parts pairs Wplus Wminus X Y density μ square hcost j hnear
  exact integral_scheduled_gap_signed_annular_squares_le
    (K := Kseq) (γ := γ) (C := Cweight) (bphys := bphys)
    hs hmono hApos ht hab ha hh hh₁ hδ hB hg hV w hb p₁ p₂ hp₁ hp₂
    Az AstarQz Bz BQz uz p q qs c s kernels i j hnear D hDnonneg
    he hc hsquare hcost

/-- The fast-clock energy gives the signed estimate for the concrete compact-test slices. -/
theorem integral_compact_test_physical_gap_fast_scheduled_signed_annular_squares_le
    {A widths Kseq : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i)))
    (hApos : ∀ i, 0 < A i) (ht : ∀ i, 0 < widths i) (i : ℕ)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {Ω : Set ST} (w : weightedLevelCompactTests Ω) {a h δ γ bphys Cweight : ℝ}
    (ha : 0 ≤ a) (hstart : ∀ x ∈ tsupport (w : ST → ℝ), a < x.1)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hsym : ∀ i j, g j i = g i j)
    {V₀ : ℝ → ℝ} {P : ℝ → Mat} {χ : ℝ → ℝ}
    {l u₀ ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    (hP : ContDiff ℝ ∞ P) (hχ : ContDiff ℝ ∞ χ)
    (hprofiles : ∀ n, ContDiff ℝ ∞ (levelGapProfiles V₀ P χ n))
    (hχs : ∀ k ∉ Icc l u₀, χ k = 0)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {m : ST → LevelMetric} (hm : ContDiff ℝ ∞ m)
    (hmetric : ∀ i j x, g i j x = m x (EuclideanSpace.single j 1) i)
    (hell : ∀ t y ξ, ε * ‖ξ‖ ^ 2 ≤ levelMetricSq (m (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → m (t, y) = m (t, y₀))
    (Q Qfast Qslow C Sroot : ℝ → Blocks)
    (hQ : ∀ t i j (v : L²), Q t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 0 m (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ i j t) v)
    (hC : ∀ t i j (v : L²), C t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 1 m (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ i j t) v)
    (hS : ∀ t i j (v : L²), Sroot t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 2 m (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ i j t) v)
    (hQfast : ∀ t i j (v : L²), Qfast t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ (deriv P) χ 0 m (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ i j t) v)
    (hQslow : ∀ t i j (v : L²), Qslow t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapShiftAmplitude
        (fun y ξ ↦
          let k := fun a ↦ levelGapAngularRadius (m (a, y)) (sourceScheduleScale h δ a) ξ
          (2 * χ (k t) * deriv χ (k t) * deriv k t) • (P (levelGapFastPhase h δ t) i j : ℂ))
        (fun ξ ↦
          let k := fun a ↦ levelGapAngularRadius (m (a, y₀)) (sourceScheduleScale h δ a) ξ
          (2 * χ (k t) * deriv χ (k t) * deriv k t) • (P (levelGapFastPhase h δ t) i j : ℂ))) v)
    (kernels : ℕ → ST × Space → ℝ)
    (D : Fin 5 → ℕ → ℕ → ℝ) (hDnonneg : ∀ k i n, 0 ≤ D k i n) :
    ∃ (b : ℝ) (p₁ p₂ : 𝓢(ST, ℂ)) (g₁ : ℝ → Fin 3 → Fin 3 → S)
      (d u : ℝ → L² × L²),
      a < b ∧ (∀ x ∈ tsupport (w : ST → ℝ), x.1 < b) ∧
      (∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * (w : ST → ℝ) (t, y) : ℝ)) ∧
      (∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) ∧
      (∀ t i j, g₁ t j i = g₁ t i j) ∧
      (∀ t i j y, (g i j (t, y) : ℂ) = (g i j (t, y₀) : ℂ) + g₁ t i j y) ∧
      let H := sourceScheduleScale h δ
      let z (t : ℝ) : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
      let M (t : ℝ) := annularPhysicalHillAction (H t) (V₀ (levelGapFastPhase h δ t))
        (fun i j ↦ (g i j (t, y₀) : ℂ)) (g₁ t)
        (physicalGapSchwartzSlice p₁ t, physicalGapSchwartzSlice p₂ t)
      let Az (t : ℝ) : GapL² := WithLp.toLp 2 ((annularRealSchwartzPart (M t).1).toLp 2,
        (annularRealSchwartzPart (M t).2).toLp 2)
      let B' := fun j ↦ B j ∘ levelPhysicalCoordinates
      let Z₁ := fun x : CT ↦ (H x.1)⁻¹ * (w : ST → ℝ) (levelPhysicalCoordinates x)
      let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
      let res (t : ℝ) (y : Space) :=
        let x := scalarSliceMap t y
        annularPhysicalRemainder δ bphys (H t)
          (V (t, y) - (H t)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ t))
          (annularPhysicalMetricCorrection (g₁ t) y).re (Z₁ x, Z₂ x) +
          (0, physicalLevelOperator B g V bphys w (t, y))
      (∀ t, ((d t).1 : Space → ℂ) =ᵐ[volume] (fun y ↦
        (annularPhysicalDrift B' Z₁ (scalarSliceMap t y) : ℝ))) ∧
      (∀ t, ((d t).2 : Space → ℂ) =ᵐ[volume] (fun y ↦
        (annularPhysicalDrift B' Z₂ (scalarSliceMap t y) : ℝ))) ∧
      (∀ t, ((u t).1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((res t y).1 : ℂ))) ∧
      (∀ t, ((u t).2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((res t y).2 : ℂ))) ∧
      (∀ t, HasDerivAt z ((H t)⁻¹ • Az t + WithLp.toLp 2 (u t) - WithLp.toLp 2 (d t)) t) ∧
      z a = 0 ∧ z b = 0 ∧
      let q := fun t ↦ levelGapWeylBlock (Q t)
      let qf := fun t ↦ levelGapWeylBlock (Qfast t)
      let qs := fun t ↦ levelGapWeylBlock (Qslow t)
      let c := fun t ↦ levelGapWeylBlock (C t)
      let s := fun t ↦ levelGapWeylBlock (Sroot t)
      let Bz := fun t ↦ WithLp.toLp 2 (d t)
      let uz := fun t ↦ WithLp.toLp 2 (u t)
      ∀ (AstarQz BQz : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²),
        (∀ t ∈ uIcc a b, inner ℝ (Az t) (q t (z t)) = inner ℝ (z t) (AstarQz t)) →
        (∀ t ∈ uIcc a b, inner ℝ (Bz t) (q t (z t)) = -inner ℝ (z t) (BQz t)) →
        (∀ t ∈ uIcc a b, inner ℝ (z t) (qf t (z t) + p 0 t + p 1 t) =
          inner ℝ (z t) (p 2 t + p 3 t)) →
        fastScheduledSignedAnnularConclusion hs widths Kseq h δ γ a Cweight bphys
          B g V w z Az AstarQz Bz BQz uz p q qs c s kernels i D := by
  obtain ⟨b, p₁, p₂, g₁, d, u, hab, hb, hp₁, hp₂, hg₁, hsplit, hrest⟩ :=
    integral_compact_test_physical_gap_fast_clock_neighboring_squares_le
      (V := V) (A := A) (γ := γ) (R := Real.sqrt (A i)) (b₀ := bphys)
      w hstart hh hδ hB hg hsym ht i hl hε hP hχ hprofiles hχs
      hK y₀ hm hmetric hell hExt Q Qfast Qslow C Sroot hQ hC hS hQfast hQslow
  have hb' : ∀ t > b, ∀ y, (t, y) ∉ tsupport (w : ST → ℝ) := by
    intro t ht' y hy
    exact (not_lt_of_ge ht'.le) (hb (t, y) hy)
  have hChi := continuous_fastScheduled_cutoff (C := C) hh hδ hl hε (hprofiles 1)
    hχs hK y₀ hm hell hExt hC
  refine ⟨b, p₁, p₂, g₁, d, u, hab, hb, hp₁, hp₂, hg₁, hsplit, ?_⟩
  intro H z M Az B' Z₁ Z₂ res
  rcases hrest with ⟨hd₁, hd₂, hu₁, hu₂, hzderiv, hza, hzb, henergy⟩
  refine ⟨hd₁, hd₂, hu₁, hu₂, hzderiv, hza, hzb, ?_⟩
  intro q qf qs c s Bz uz AstarQz BQz p hA hD hp
  have hfast := henergy AstarQz BQz p hA hD hp
  exact fastScheduled_signed_of_energy
    (Kseq := Kseq) (γ := γ) (Cweight := Cweight) (bphys := bphys)
    hs hmono hApos ht hab.le ha hh hh₁ hδ.le hB hg hV w hb' p₁ p₂ hp₁ hp₂
    Az AstarQz Bz BQz uz p q qs c s kernels i D hDnonneg hChi hfast.1 hfast.2.2.2

end NLW
