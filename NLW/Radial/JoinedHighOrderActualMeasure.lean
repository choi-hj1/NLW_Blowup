module

public import NLW.Radial.JoinedHighOrderActualAverage
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted measure on the outer interval

Sections 5.4 and 5.5. The weighted norms on the outer interval are the `L²` norms for a continuous
positive weight times Lebesgue measure in the radial variable and a finite measure carried by a
compact set in the torus and spatial variables. For small widths the weight is comparable at the
points of the averages, and the translation bound follows. The norm is also split over a radial
region and its complement, as in (5.44).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The unit vector in the radial direction. -/
@[expose] noncomputable def joinedRadialUnit : Outer := (1, 0, 0)

/-- The weighted measure on the outer interval `[a, b]`, with the weight `w`
and the measure `ν` in the torus and spatial variables. -/
@[expose] noncomputable def joinedOuterMeasure (a b : ℝ) (ν : Measure Cell) (w : Outer → ℝ) :
    Measure Outer :=
  (((volume : Measure ℝ).prod ν).restrict (Icc a b ×ˢ univ)).withDensity
    fun z => ENNReal.ofReal (w z)

section Measure

variable {a b : ℝ} {ν : Measure Cell} {w : Outer → ℝ} {T : Set Cell}

private theorem ae_mem [IsFiniteMeasure ν] (hν : ∀ᵐ y ∂ν, y ∈ T) :
    ∀ᵐ z ∂((volume : Measure ℝ).prod ν).restrict (Icc a b ×ˢ univ), z ∈ Icc a b ×ˢ T := by
  have hm : MeasurableSet (Icc a b ×ˢ (univ : Set Cell)) := measurableSet_Icc.prod .univ
  have h₁ : ∀ᵐ z ∂(volume : Measure ℝ).prod ν, z.2 ∈ T :=
    Measure.quasiMeasurePreserving_snd.ae hν
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae h₁] with z hz hz'
  exact ⟨hz.1, hz'⟩

/-- The weighted measure is carried by the outer interval and the support of
the measure in the other variables. -/
theorem joinedOuterMeasure_ae_mem [IsFiniteMeasure ν] (hν : ∀ᵐ y ∂ν, y ∈ T) :
    ∀ᵐ z ∂joinedOuterMeasure a b ν w, z ∈ Icc a b ×ˢ T :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_mem hν)

theorem isFiniteMeasure_joinedOuterMeasure [IsFiniteMeasure ν] (hT : IsCompact T)
    (hν : ∀ᵐ y ∂ν, y ∈ T) (hw : Continuous w) : IsFiniteMeasure (joinedOuterMeasure a b ν w) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hT).exists_bound_of_continuousOn (s := Icc a b ×ˢ T)
    hw.continuousOn
  constructor
  rw [joinedOuterMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hbase : ((volume : Measure ℝ).prod ν) (Icc a b ×ˢ univ) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top (measure_lt_top ν _)
  calc
    _ ≤ ∫⁻ _z : Outer in Icc a b ×ˢ univ, ENNReal.ofReal C ∂(volume : Measure ℝ).prod ν :=
      lintegral_mono_ae ((ae_mem hν).mono fun z hz =>
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC z hz)))
    _ < ∞ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbase

/-- Smooth functions are square integrable for the weighted measure. -/
theorem joinedOuterMeasure_memLp [IsFiniteMeasure ν] (hT : IsCompact T) (hν : ∀ᵐ y ∂ν, y ∈ T)
    (hw : Continuous w) (f : Smooth) : MemLp (f : Outer → ℝ) 2 (joinedOuterMeasure a b ν w) := by
  have := isFiniteMeasure_joinedOuterMeasure (a := a) (b := b) hT hν hw
  exact joinedSmoothAlgebra_memLp (isCompact_Icc.prod hT) (joinedOuterMeasure_ae_mem hν) f

/-- Section 5.4: for all sufficiently small widths the weight is comparable at the points of the
averages. -/
theorem exists_weight_shift_le (hT : IsCompact T) (hw : Continuous w) (hw₀ : ∀ z, 0 < w z) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → ∀ z ∈ Icc a b ×ˢ T, w z ≤ 4 * w (z + t • joinedRadialUnit) := by
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ (Icc a b ×ˢ T)) :=
    isCompact_Icc.prod (isCompact_Icc.prod hT)
  have hK₁ : IsCompact (Icc a b ×ˢ T) := isCompact_Icc.prod hT
  rcases (Icc a b ×ˢ T).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun t _ z hz => by simp [he] at hz⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK₁.exists_isMinOn hne hw.continuousOn
  have hc : Continuous fun p : ℝ × Outer => w (p.2 + p.1 • joinedRadialUnit) :=
    hw.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hu := hK.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hu (w z₀ / 2) (half_pos (hw₀ z₀))
  refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ), fun t ht z hz => ?_⟩
  have ht₁ : |t| ≤ 1 := ht.trans (min_le_left _ _)
  have ht₂ : |t| < δ := (ht.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have h := hd (t, z) ⟨abs_le.1 ht₁, hz⟩ (0, z) ⟨by simp, hz⟩ (by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_lt ht₂ hδ)
  simp only [zero_smul, add_zero, Real.dist_eq] at h
  have h₁ := (abs_lt.1 h).1
  have h₂ : w z₀ ≤ w z := hmin hz
  have h₃ := hw₀ z₀
  linarith

/-- The translation bound for the weighted measure. -/
theorem exists_joinedOuterMeasure_translationBound [IsFiniteMeasure ν] (hT : IsCompact T)
    (hν : ∀ᵐ y ∂ν, y ∈ T) (hw : Continuous w) (hw₀ : ∀ z, 0 < w z) :
    ∃ δ > 0, ∀ X ⊆ Icc a b ×ˢ (univ : Set Cell),
      JoinedTranslationBound (joinedOuterMeasure a b ν w) joinedRadialUnit δ X
        (ENNReal.ofReal 2 ^ (2 : ℝ)) := by
  obtain ⟨δ, hδ, hcomp⟩ := exists_weight_shift_le (a := a) (b := b) hT hw hw₀
  refine ⟨δ, hδ, fun X hX t ht φ hφ hφX => ?_⟩
  set B : Measure Outer := (volume : Measure ℝ).prod ν with hB
  set I : Set Outer := Icc a b ×ˢ univ with hI
  have hIm : MeasurableSet I := measurableSet_Icc.prod .univ
  have hwm : Measurable fun z => ENNReal.ofReal (w z) := hw.measurable.ennreal_ofReal
  have hshift : Measurable fun z : Outer => z + t • joinedRadialUnit :=
    (continuous_id.add continuous_const).measurable
  have hpres : MeasurePreserving (fun z : Outer => z + t • joinedRadialUnit) B B := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) t).prod (MeasurePreserving.id ν)
    convert h using 1
    funext z
    simp [joinedRadialUnit, Prod.ext_iff]
  have h4 : ENNReal.ofReal 2 ^ (2 : ℝ) = ENNReal.ofReal 4 := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
    norm_num
  have hψ : Measurable fun z => ENNReal.ofReal (w z) * φ z := hwm.mul hφ
  rw [joinedOuterMeasure, lintegral_withDensity_eq_lintegral_mul _ hwm
      (g := fun z => φ (z + t • joinedRadialUnit)) (hφ.comp hshift),
    lintegral_withDensity_eq_lintegral_mul _ hwm hφ, h4]
  calc
    _ ≤ ∫⁻ z in I, ENNReal.ofReal 4 * (ENNReal.ofReal (w (z + t • joinedRadialUnit)) *
        φ (z + t • joinedRadialUnit)) ∂B := by
      refine lintegral_mono_ae ((ae_mem hν).mono fun z hz => ?_)
      change ENNReal.ofReal (w z) * φ (z + t • joinedRadialUnit) ≤ _
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hcomp t ht z hz)) _
    _ ≤ ∫⁻ z, ENNReal.ofReal 4 * (ENNReal.ofReal (w (z + t • joinedRadialUnit)) *
        φ (z + t • joinedRadialUnit)) ∂B := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal 4 * ∫⁻ z, ENNReal.ofReal (w z) * φ z ∂B := by
      exact (lintegral_const_mul _ (hψ.comp hshift)).trans (by rw [← hpres.lintegral_comp hψ]; rfl)
    _ = _ := by
      congr 1
      rw [← lintegral_indicator hIm]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ I
      · rw [indicator_of_mem hz]
        rfl
      · rw [indicator_of_notMem hz, hφX z fun h => hz (hX h), mul_zero]

end Measure

section Region

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {M : Measure E}

private theorem seminorm_eq (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M)
    (f : joinedSmoothAlgebra E) :
    joinedWeightedSeminorm hμ f = (eLpNorm (f : E → ℝ) 2 M).toReal := by
  rw [joinedWeightedSeminorm_apply, Lp.norm_toLp]

/-- The restriction of the seminorm to a region. -/
theorem joinedWeightedSeminorm_restrict_le (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M)
    (R : Set E) (f : joinedSmoothAlgebra E) :
    joinedWeightedSeminorm (fun f => (hμ f).restrict R) f ≤ joinedWeightedSeminorm hμ f := by
  rw [seminorm_eq, seminorm_eq]
  exact ENNReal.toReal_mono (hμ f).eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- The seminorm is at most the sum of its parts on a region and on the
complement. -/
theorem joinedWeightedSeminorm_le_add_compl
    (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M) {R : Set E} (hR : MeasurableSet R)
    (f : joinedSmoothAlgebra E) :
    joinedWeightedSeminorm hμ f ≤ joinedWeightedSeminorm (fun f => (hμ f).restrict R) f +
      joinedWeightedSeminorm (fun f => (hμ f).restrict Rᶜ) f := by
  rw [seminorm_eq, seminorm_eq, seminorm_eq, ← ENNReal.toReal_add
    ((hμ f).restrict R).eLpNorm_ne_top ((hμ f).restrict Rᶜ).eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨((hμ f).restrict R).eLpNorm_ne_top, ((hμ f).restrict Rᶜ).eLpNorm_ne_top⟩) ?_
  have hs : (f : E → ℝ) = R.indicator (f : E → ℝ) + Rᶜ.indicator (f : E → ℝ) :=
    (indicator_self_add_compl R _).symm
  have hm := (hμ f).aestronglyMeasurable
  calc
    _ = eLpNorm (R.indicator (f : E → ℝ) + Rᶜ.indicator (f : E → ℝ)) 2 M := by rw [← hs]
    _ ≤ eLpNorm (R.indicator (f : E → ℝ)) 2 M + eLpNorm (Rᶜ.indicator (f : E → ℝ)) 2 M :=
      eLpNorm_add_le (by norm_num)
    _ = _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hR.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict hR.compl.nullMeasurableSet]

/-- On a region where two functions agree the restricted seminorms agree, so
the restricted seminorm of one is at most the full seminorm of the other. -/
theorem joinedWeightedSeminorm_restrict_le_of_eqOn
    (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M) {R : Set E} (hR : MeasurableSet R)
    {f g : joinedSmoothAlgebra E} (h : ∀ z ∈ R, (f : E → ℝ) z = (g : E → ℝ) z) :
    joinedWeightedSeminorm (fun f => (hμ f).restrict R) f ≤ joinedWeightedSeminorm hμ g := by
  have h₁ := joinedWeightedSeminorm_le (fun f => (hμ f).restrict R) (c := 1) f g
    ((ae_restrict_mem hR).mono fun z hz => by rw [h z hz, one_mul])
  rw [one_mul] at h₁
  exact h₁.trans (joinedWeightedSeminorm_restrict_le hμ R g)

/-- The seminorm vanishes on a function which is zero almost everywhere. -/
theorem joinedWeightedSeminorm_eq_zero (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M)
    {f : joinedSmoothAlgebra E} (h : ∀ᵐ z ∂M, (f : E → ℝ) z = 0) :
    joinedWeightedSeminorm hμ f = 0 := by
  have h₁ := joinedWeightedSeminorm_le hμ (c := 0) f 0 (h.mono fun z hz => by
    rw [hz, abs_zero, zero_mul])
  rw [zero_mul] at h₁
  exact le_antisymm h₁ (apply_nonneg _ _)

end Region

section Support

/-- A smooth function vanishes when the radial variable is outside `C`. -/
@[expose] def JoinedRadialSupport (C : Set ℝ) (f : Smooth) : Prop :=
  ∀ z : Outer, z.1 ∉ C → (f : Outer → ℝ) z = 0

/-- The derivations do not enlarge a closed radial support. -/
theorem JoinedRadialSupport.affineDerivation {C : Set ℝ} (hC : IsClosed C) {f : Smooth}
    (hf : JoinedRadialSupport C f) (v : Outer) (L : Outer →L[ℝ] Outer) :
    JoinedRadialSupport C (joinedAffineDerivation v L f) := by
  intro z hz
  have h₁ : (f : Outer → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually (hC.isOpen_compl.mem_nhds hz)] with y hy
    exact hf y hy
  rw [joinedAffineDerivation_apply, h₁.fderiv_eq, fderiv_fun_const]
  rfl

theorem JoinedRadialSupport.radial {C : Set ℝ} (hC : IsClosed C) {f : Smooth}
    (hf : JoinedRadialSupport C f) : JoinedRadialSupport C (joinedSmoothRadial f) :=
  hf.affineDerivation hC _ _

theorem JoinedRadialSupport.letter {C : Set ℝ} (hC : IsClosed C) {f : Smooth}
    (hf : JoinedRadialSupport C f) (S : ℝ) (j : Fin 2 ⊕ Fin 3) :
    JoinedRadialSupport C (joinedSmoothLetter S j f) := by
  cases j with
  | inl i => exact hf.affineDerivation hC _ _
  | inr i => exact hf.affineDerivation hC _ _

theorem JoinedRadialSupport.power {C : Set ℝ} (hC : IsClosed C) {f : Smooth}
    (hf : JoinedRadialSupport C f) (n : ℕ) :
    JoinedRadialSupport C (derivationPower joinedSmoothRadial n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.radial hC

theorem JoinedRadialSupport.word {C : Set ℝ} (hC : IsClosed C) {f : Smooth}
    (hf : JoinedRadialSupport C f) (S : ℝ) (b : List (Fin 2 ⊕ Fin 3)) :
    JoinedRadialSupport C (derivationWord (joinedSmoothLetter S) b f) := by
  induction b with
  | nil => exact hf
  | cons j b ih => exact ih.letter hC S j

/-- The radial coordinate of a translated point. -/
theorem joinedRadialUnit_shift (z : Outer) (t : ℝ) : (z + t • joinedRadialUnit).1 = z.1 + t := by
  simp [joinedRadialUnit]

theorem joinedSmoothRadial_average (τ : ℝ) (f : Smooth) :
    joinedSmoothRadial (joinedSmoothAverage joinedRadialUnit τ f) =
      joinedSmoothAverage joinedRadialUnit τ (joinedSmoothRadial f) :=
  joinedAffineDerivation_average _ rfl τ f

theorem joinedSmoothLetter_average (S τ : ℝ) (j : Fin 2 ⊕ Fin 3) (f : Smooth) :
    joinedSmoothLetter S j (joinedSmoothAverage joinedRadialUnit τ f) =
      joinedSmoothAverage joinedRadialUnit τ (joinedSmoothLetter S j f) := by
  cases j with
  | inl i => exact joinedAffineDerivation_average _ rfl τ f
  | inr i => exact joinedAffineDerivation_average _ (joinedOuterRotation_eq_zero S i rfl) τ f

end Support

end NLW
