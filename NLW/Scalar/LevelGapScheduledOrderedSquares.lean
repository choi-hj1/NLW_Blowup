module

public import NLW.Scalar.LevelGapFastScheduled
public import NLW.Scalar.LevelGapScheduledPhysicalPairings
import all NLW.Scalar.LevelGapPhysicalEvolution

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Matrix
  Matrix.Norms.Elementwise SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

private theorem orderedSquares_test_contDiff
    {Ω : Set ST} (w : weightedLevelCompactTests Ω) :
    ContDiff ℝ ∞ (w : ST → ℝ) := by
  rcases w with ⟨w, hw⟩
  change ContDiff ℝ ∞ w
  exact hw.1

theorem integral_compact_test_physical_gap_fast_scheduled_ordered_squares_le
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
    ∃ (b : ℝ) (p₁ p₂ : 𝓢(ST, ℂ)) (g₁ : ℝ → Fin 3 → Fin 3 → Sc)
      (d u : ℝ → L² × L²),
      a < b ∧ (∀ x ∈ tsupport (w : ST → ℝ), x.1 < b) ∧
      (∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * (w : ST → ℝ) (t, y) : ℝ)) ∧
      (∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) ∧
      (∀ t i j, g₁ t j i = g₁ t i j) ∧
      (∀ t i j y, (g i j (t, y) : ℂ) = (g i j (t, y₀) : ℂ) + g₁ t i j y) ∧
      let H := sourceScheduleScale h δ
      let z (t : ℝ) : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
        spacetimeSchwartzSliceL2 p₂ t)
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
      ∀ (qK : ℝ → GapMatrixShiftKernel) (E Eq : ℝ → Fin 2 → Fin 2 → Space → ℝ)
        (bs : ℝ → Fin 3 → Sc) (v0 : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²),
        let f : ℝ → Fin 2 → Sc := fun t ↦ ![𝓕 (physicalGapSchwartzSlice p₁ t),
          𝓕 (physicalGapSchwartzSlice p₂ t)]
        let g₀ := fun t i j ↦ (g i j (t, y₀) : ℂ)
        let Kₐ := fun t ↦ annularHillMatrixKernel (H t) (V₀ (levelGapFastPhase h δ t))
          (g₀ t) (g₁ t)
        (∀ t i j (x : L²), Q t i j x =ᵐ[volume]
          weylFourierOp (qK t).measure (fun z ξ ↦ (qK t).amplitude z ξ i j) x) →
        (∀ t i j, Measurable (Function.uncurry fun z ξ ↦ (qK t).amplitude z ξ i j)) →
        (∀ t i j, Measurable (E t i j)) →
        (∀ t i j z, 0 ≤ E t i j z) →
        (∀ t i j, Integrable (fun z ↦ E t i j z * (1 + ‖z‖) ^ 2) (Kₐ t).measure) →
        (∀ t i j z ξ, ‖(Kₐ t).amplitude z ξ i j‖ ≤ E t i j z * (1 + H t * ‖ξ‖) ^ 2) →
        (∀ t i y, bs t i y = (B i (t, y) : ℂ)) →
        (∀ t, Integrable (fun z ↦ levelGapDriftDensity B t z * (1 + ‖z‖) ^ 2)) →
        (∀ t i, (T (physicalGapRow (v0 t) i) : L²) =ᵐ[volume]
          (Kₐ t).adjoint.action ((qK t).action (fun j ↦ f t j)) i) →
        (∀ t i j, Integrable (fun z ↦ Eq t i j z * japaneseBracket z ^ (2 : ℝ))
          (qK t).measure) →
        (∀ t i j z ξ, ‖(qK t).amplitude z ξ i j‖ ≤ Eq t i j z) →
        (∀ t ∈ uIcc a b, inner ℝ (z t) (qf t (z t) + p 0 t + p 1 t) =
          inner ℝ (z t) (p 2 t + p 3 t)) →
        ∃ BQz : ℝ → GapL²,
          (∀ t i, (T (physicalGapRow (BQz t) i) : L²) =ᵐ[volume]
            (levelGapTransportKernel B t).action ((qK t).action (fun j ↦ f t j)) i) ∧
          (∀ t i, MemLp ((levelGapTransportKernel B t).action
            ((qK t).action (fun j ↦ f t j)) i) 2 volume) ∧
          fastScheduledSignedAnnularConclusion hs widths Kseq h δ γ a Cweight bphys
            B g V w z Az v0 Bz BQz uz p q qs c s kernels i D := by
  have hw := orderedSquares_test_contDiff w
  obtain ⟨b, p₁, p₂, g₁, d, u, hab, hb, hp₁, hp₂, hg₁, hsplit, hrest⟩ :=
    integral_compact_test_physical_gap_fast_scheduled_signed_annular_squares_le
      (A := A) (Kseq := Kseq) (γ := γ) (bphys := bphys) (Cweight := Cweight)
      hs hmono hApos ht i w ha hstart hh hh₁ hδ hB hg hV hsym hl hε hP hχ hprofiles hχs
      hK y₀ hm hmetric hell hExt Q Qfast Qslow C Sroot hQ hC hS hQfast hQslow
      kernels D hDnonneg
  refine ⟨b, p₁, p₂, g₁, d, u, hab, hb, hp₁, hp₂, hg₁, hsplit, ?_⟩
  intro H z M Az B' Z₁ Z₂ res
  rcases hrest with ⟨hd₁, hd₂, hu₁, hu₂, hzderiv, hza, hzb, hordered⟩
  refine ⟨hd₁, hd₂, hu₁, hu₂, hzderiv, hza, hzb, ?_⟩
  intro q qf qs c s Bz uz qK E Eq bs v0 p f g₀ Kₐ hQK hq hEm hEn hEi hEa hbs hDi hv0 hEqi hEqa hp
  have hp₁' : ∀ t y, p₁ (t, y) = (Z₁ (scalarSliceMap t y) : ℂ) := by
    intro t y
    simpa only [Z₁, levelPhysicalCoordinates_scalarSliceMap] using! hp₁ t y
  have hpairings :=
    exists_physical_gap_scheduled_pairings_of_dynamics
      (w := (w : ST → ℝ)) (h := h) (δ := δ)
      ha hab.le hh hh₁ hδ hB hg hw p₁ p₂ V₀ y₀ g₁ qK E bs Q d v0 Eq hg₁ hsplit
  obtain ⟨BQz, hrow, hmem, hA, hD⟩ :=
    hpairings hp₁' hp₂ hd₁ hd₂ hQK hq hEm hEn hEi hEa hbs hDi hv0 hEqi hEqa
  exact ⟨BQz, hrow, hmem, hordered v0 BQz p hA hD hp⟩

end NLW
