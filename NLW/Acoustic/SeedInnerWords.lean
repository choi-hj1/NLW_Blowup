module

public import NLW.Acoustic.SeedInnerMap
public import NLW.Acoustic.OuterChartRefWords
import all NLW.Acoustic.OuterChartRefWords
import all NLW.Acoustic.OuterChartRefMass
import all NLW.Acoustic.OuterChartRefReact
import all NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import all NLW.Acoustic.FiniteClock
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the coefficients over a general graph, with general weights

Section 4.2 and Section 6.3, (6.9). The weighted words of the coefficients of the outgoing system at
`α = 0` are bounded by those of the scalar functions of the graph and of the comparison function,
for all weights `0 < lam ≤ 1` of the spatial letters and `tau` of the evolution parameter with `0 <
tau` and `ε³ ≤ tau`. The transition uses `lam = 1` and `tau = ε`. -/

public section

open Filter Set Matrix
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Coef" => Mat × (Letter → Mat) × Mat × Vec
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- Section 6.3, (6.9), at a point `e` over a general graph at `α = 0`, for the outgoing system: the
weighted words of the time matrix, the fluxes and the reaction, for all weights `0 < lam ≤ 1` and
`tau > 0` with `ε³ ≤ tau`. The background `F` is smooth with `OuterChartRefGeometry` near `e`, and
the coefficients are smooth at `(F z, 0)` for `z` near `e`. The scalar functions satisfy the bounds
`OuterChartRefScalars` and `OuterChartRefTame` of the statement with the constant `C₁`; the constant
`C` depends on `Ω`, `M` and `C₁`. The entry of the velocity in the time matrix is the time
coefficient. -/
theorem exists_seedInner_words (Ω : ℝ × ℝ) (M : ℕ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C ≥ (0 : ℝ), ∀ {ε L J lam tau : ℝ} {F : ℝ × E → Bg} {e : ℝ × E} {d₁ : ℝ × E → ℝ} {g₁ : Fin 3 → ℝ × E → ℝ},
      0 < ε → ε ≤ 1 → 0 < lam → lam ≤ 1 → 0 < tau → ε ^ 3 ≤ tau → ContDiff ℝ ∞ F →
      (∀ᶠ z in 𝓝 e, OuterChartRefGeometry (F z)) →
      (∀ᶠ z in 𝓝 e, ContDiffAt ℝ ∞ (outerExactCoefficients .outgoing ε 0 L 0 0 Ω) (F z, 0)) →
      let V := outerExactPointWord .outgoing ε 0 L Ω fun p ↦ dampingAmbientWord J F p e
      OuterChartRefScalars J lam tau lam M ε C₁ (fun z ↦ outerChartRefTimeOf ε (F z))
        (fun z ↦ (F z).1.1.1.1) (fun z ↦ outerChartRefSlopeOf (F z)) (fun z ↦ (F z).1.2.1.1) d₁ g₁ e →
      OuterChartRefTame J lam tau tau M C₁ (fun z ↦ outerChartRefTimeOf ε (F z)) e →
      OuterChartRefTame J lam tau 1 M C₁ (fun z ↦ outerChartRefReactionOf ε (F z)) e →
      (∀ w, (V w).1 1 1 = dampingAmbientWord J (fun z ↦ outerChartRefTimeOf ε (F z)) w e) ∧
      (∀ w, 0 < w.length → w.length ≤ M → ω lam tau w * ‖(V w).1‖ ≤ C * tau) ∧
      (∀ j w, 0 < w.length → w.length ≤ M → ω lam tau w * ‖(V w).2.1 j‖ ≤ C * lam) ∧
      (∀ j, ‖(V []).2.1 (.inr j)‖ ≤ 2 * ε⁻¹ + C) ∧
      (∀ w, w.length ≤ M → ω lam tau w * ‖outgoingScaleMat ε (V w).2.2.1‖ ≤ C) ∧
      ∀ w, w.length ≤ M → ‖(V w).2.2.2‖ ≤ |dampingAmbientWord J
        (fun z ↦ -(F z).1.1.1.1 * outerChartRefResidualOf L (F z)) w e| := by
  let K₂ := C₁ + 2 ^ M * (2 ^ M * ((1 + C₁) * C₁)) + 2 ^ M * ((1 + C₁) * C₁)
  let K₃ := 1 + C₁ + (C₁ + 2 ^ M * (C₁ * C₁)) + 4 * (2 * C₁ + 2 ^ M * (C₁ * C₁))
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  refine ⟨C₁ + (1 + ‖Ω‖) * K₂ + K₃, by positivity, ?_⟩
  intro ε L J lam tau F e d₁ g₁ hε hε₁ hl hl₁ ht hετ hF hgeo hΦ V hS hA hc
  have hω (w : List MixedLetter) : 0 < ω lam tau w := mixedWordWeight_pos hl ht w
  let Φ : ℝ × E → Coef := fun z ↦ outerExactCoefficients .outgoing ε 0 L 0 0 Ω (F z, 0)
  have hΦs : ∀ᶠ z in 𝓝 e, ContDiffAt ℝ ∞ Φ z :=
    hΦ.mono fun z hz ↦ ContDiffAt.comp (f := fun z ↦ ((F z, (0 : Vec)) : FiniteAcousticPoint)) z hz
      (hF.prodMk contDiff_const).contDiffAt
  have hV (w : List MixedLetter) : V w = dampingAmbientWord J Φ w e := pointWord_eq hF hΦ w
  -- The entries as functions near the point.
  let A : ℝ × E → ℝ := fun z ↦ outerChartRefTimeOf ε (F z)
  let d : ℝ × E → ℝ := fun z ↦ (F z).1.1.1.1
  let g : ℝ × E → Fin 3 → ℝ := fun z ↦ outerChartRefSlopeOf (F z)
  let Yb : ℝ × E → Fin 4 → ℝ := fun z ↦ (F z).1.2.1.1
  let c : ℝ × E → ℝ := fun z ↦ outerChartRefReactionOf ε (F z)
  let S : Fin 4 → ℝ × E → Mat := fun k z ↦ finiteGraphPotentialPrincipal ε (ε ^ 4) (A z)
    (d z / (2 * ε)) (outerChartRefTransport ε (d z) (g z)) (outerChartRefModified ε (A z) (g z)) k
  have hcoef : ∀ᶠ z in 𝓝 e, (Φ z).1 = outerChartRefMass ε (A z) (g z) ∧
      (Φ z).2.1 = finiteAcousticGeneratorFlux Ω (fun k ↦ S k z) ∧
      (Φ z).2.2.1 = finiteGraphLowerMatrix ε (ε ^ 4) (A z) (d z / (2 * ε)) (c z) 0 0 (Yb z)
        (outerChartRefModified ε (A z) (g z)) ∧
      (Φ z).2.2.2 = Pi.single 1 (-(F z).1.1.1.1 * outerChartRefResidualOf L (F z)) := by
    filter_upwards [hgeo] with z hz
    obtain ⟨h₁, h₂, h₃, h₄⟩ := outerChartRef_coefficients hε.ne' L Ω hz
    exact ⟨h₁.trans (outerChartRefMass_eq _ _ _), h₂, h₃, h₄⟩
  -- Entries of words.
  have hentry (T : Coef →L[ℝ] ℝ) (w : List MixedLetter) :
      T (V w) = dampingAmbientWord J (fun z ↦ T (Φ z)) w e := by
    rw [hV, outerChartRefWord_clm T hΦs w]
  let p₁ := ContinuousLinearMap.fst ℝ Mat ((Letter → Mat) × Mat × Vec)
  let r₁ := ContinuousLinearMap.snd ℝ Mat ((Letter → Mat) × Mat × Vec)
  let p₂ := (ContinuousLinearMap.fst ℝ (Letter → Mat) (Mat × Vec)).comp r₁
  let r₂ := (ContinuousLinearMap.snd ℝ (Letter → Mat) (Mat × Vec)).comp r₁
  let p₃ := (ContinuousLinearMap.fst ℝ Mat Vec).comp r₂
  let p₄ := (ContinuousLinearMap.snd ℝ Mat Vec).comp r₂
  let en (i j : Fin 6) : Mat →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ Fin 6 → ℝ) i)
  let pj (j : Letter) : (Letter → Mat) →L[ℝ] Mat :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Letter ↦ Mat) j
  have hword (T : Coef →L[ℝ] ℝ) {f : ℝ × E → ℝ} (hf : ∀ᶠ z in 𝓝 e, T (Φ z) = f z) (w : List MixedLetter) :
      T (V w) = dampingAmbientWord J f w e := by
    rw [hentry]
    exact (outerExactWord_congr hf w).eq_of_nhds
  -- The fluxes.
  have hflux (k : Fin 4) (i j : Fin 6) := hS.flux hε hε₁ hl.le hl₁ hl ht k i j
  have hΩ : 0 ≤ ‖Ω‖ := norm_nonneg Ω
  have hK₂' : K₂ ≤ (1 + ‖Ω‖) * K₂ := le_mul_of_one_le_left hK₂ (by linarith only [hΩ])
  have hfluxw (l : Letter) (i j : Fin 6) (w : List MixedLetter) (hw₀ : 0 < w.length) (hw : w.length ≤ M) :
      ω lam tau w * |(V w).2.1 l i j| ≤ (1 + ‖Ω‖) * K₂ * lam := by
    have hread (l : Letter) {f : ℝ × E → ℝ} (hf : ∀ᶠ z in 𝓝 e, (Φ z).2.1 l i j = f z) :
        (V w).2.1 l i j = dampingAmbientWord J f w e := hword ((en i j).comp ((pj l).comp p₂)) hf w
    have hclock (l : Letter) (a : ℝ) (ha : |a| ≤ ‖Ω‖)
        (hT : ∀ᶠ z in 𝓝 e, (Φ z).2.1 l i j = a * S 0 z i j) :
        ω lam tau w * |(V w).2.1 l i j| ≤ (1 + ‖Ω‖) * K₂ * lam := by
      have h₂ := outerSlowWord_affine (J := J) (hflux 0 i j).smooth (0 : ℝ) a w
      have h₃ : dampingAmbientWord J (fun z ↦ a * S 0 z i j) w e =
          a * dampingAmbientWord J (fun z ↦ S 0 z i j) w e := by
        have h₄ : (fun z ↦ a * S 0 z i j) = fun z ↦ (0 : ℝ) + S 0 z i j • a := funext fun z ↦ by
          rw [zero_add, smul_eq_mul, mul_comm]
        rw [h₄]
        refine h₂.trans ?_
        rw [ite_self, zero_add, smul_eq_mul, mul_comm]
      rw [hread l hT, h₃, abs_mul, mul_left_comm]
      have h₅ := mul_le_mul ha ((hflux 0 i j).bounds.2 w hw₀ hw)
        (mul_nonneg (hω w).le (abs_nonneg _)) hΩ
      have h₆ : 0 ≤ K₂ * lam := mul_nonneg hK₂ hl.le
      change _ ≤ ‖Ω‖ * (K₂ * lam) at h₅
      linarith only [h₅, h₆]
    rcases l with l | l
    · refine Fin.cases (motive := fun l ↦ ω lam tau w * |(V w).2.1 (Sum.inl l) i j| ≤ _) ?_
        (fun l ↦ ?_) l
      · exact hclock _ Ω.1 (norm_fst_le Ω) (hcoef.mono fun z hz ↦
          congrFun (congrFun (congrFun hz.2.1 (Sum.inl 0)) i) j)
      · exact hclock _ Ω.2 (norm_snd_le Ω) (hcoef.mono fun z hz ↦
          congrFun (congrFun (congrFun hz.2.1 (Sum.inl l.succ)) i) j)
    · rw [hread (Sum.inr l) (f := fun z ↦ S l.succ z i j) (hcoef.mono fun z hz ↦
        congrFun (congrFun (congrFun hz.2.1 (Sum.inr l)) i) j)]
      exact ((hflux l.succ i j).bounds.2 w hw₀ hw).trans (mul_le_mul_of_nonneg_right hK₂' hl.le)
  refine ⟨fun w ↦ hword ((en 1 1).comp p₁) (hcoef.mono fun z hz ↦ by
      change (Φ z).1 1 1 = _
      rw [hz.1]
      rfl) w, fun w hw₀ hw ↦ ?_, fun l w hw₀ hw ↦ ?_, fun l ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · refine (mat_norm_le (hω w) (mul_nonneg hC₁ ht.le) fun i j ↦ ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hK₂', hK₂, hK₃]) ht.le)
    have h₁ : (V w).1 i j = dampingAmbientWord J (fun z ↦ outerChartRefMass ε (A z) (g z) i j) w e :=
      hword ((en i j).comp p₁) (hcoef.mono fun z hz ↦ by
        change (Φ z).1 i j = _
        rw [hz.1]) w
    rw [h₁]
    exact (hS.mass hA hε hε₁ hl.le hl₁ ht hετ i j).bounds.2 w hw₀ hw
  · exact (mat_norm_le (hω w) (by positivity) fun i j ↦ hfluxw l i j w hw₀ hw).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hC₁, hK₃]) hl.le)
  · have h₀ : 0 ≤ 2 * ε⁻¹ + (C₁ + (1 + ‖Ω‖) * K₂ + K₃) := by positivity
    refine (pi_norm_le_iff_of_nonneg h₀).mpr fun i ↦ (pi_norm_le_iff_of_nonneg h₀).mpr fun j ↦ ?_
    have h₁ : (V []).2.1 (Sum.inr l) i j = S l.succ e i j :=
      hword ((en i j).comp ((pj (Sum.inr l)).comp p₂)) (f := fun z ↦ S l.succ z i j) (hcoef.mono fun z hz ↦
        congrFun (congrFun (congrFun hz.2.1 (Sum.inr l)) i) j) []
    rw [Real.norm_eq_abs, h₁]
    exact (hflux l.succ i j).bounds.1.trans (by linarith only [hC₁, hK₃, hK₂'])
  · refine (mat_norm_le (hω w) hK₃ fun i j ↦ ?_).trans (by linarith only [hC₁, hK₂', hK₂])
    have h₁ : outgoingScaleMat ε (V w).2.2.1 i j = dampingAmbientWord J (fun z ↦
        outgoingPotentialWeight ε i * (outgoingPotentialWeight ε j)⁻¹ *
          finiteGraphLowerMatrix ε (ε ^ 4) (A z) (d z / (2 * ε)) (c z) 0 0 (Yb z)
            (outerChartRefModified ε (A z) (g z)) i j) w e :=
      hword ((en i j).comp ((outgoingScaleMat ε).comp p₃)) (hcoef.mono fun z hz ↦ by
        change outgoingScaleMat ε (Φ z).2.2.1 i j = _
        rw [outgoingScaleMat_apply]
        exact congrArg (_ * ·) (congrFun (congrFun hz.2.2.1 i) j)) w
    rw [h₁]
    exact (hS.reaction hc hε hε₁ hl.le hl₁ hl ht i j).all le_rfl w hw
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_
    let T : Coef →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).comp p₄
    by_cases hi : i = 1
    · subst hi
      have h₁ : (V w).2.2.2 1 = dampingAmbientWord J
          (fun z ↦ -(F z).1.1.1.1 * outerChartRefResidualOf L (F z)) w e :=
        hword T (hcoef.mono fun z hz ↦ by
          change (Φ z).2.2.2 1 = _
          rw [hz.2.2.2, Pi.single_eq_same]) w
      rw [h₁, Real.norm_eq_abs]
    · have h₁ : (V w).2.2.2 i = dampingAmbientWord J (fun _ ↦ (0 : ℝ)) w e :=
        hword T (hcoef.mono fun z hz ↦ by
          change (Φ z).2.2.2 i = _
          rw [hz.2.2.2, Pi.single_eq_of_ne hi]) w
      have h₂ := outerSlowWord_affine (J := J) (A := fun _ ↦ (0 : ℝ)) (q := e)
        (Eventually.of_forall fun _ ↦ contDiffAt_const) (0 : ℝ) (0 : ℝ) w
      have h₃ : dampingAmbientWord J (fun _ ↦ (0 : ℝ)) w e = 0 := by simpa using h₂
      rw [h₁, h₃, norm_zero]
      exact abs_nonneg _

end NLW
