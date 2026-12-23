module

public import NLW.Radial.JoinedNativeBaseBounds
public import NLW.Radial.PhysicalJoinedCore

import all NLW.Radial.JoinedNativeBasic
import all NLW.Radial.BallTestNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical comparisons for the localized joined estimate

The ball energy and source use the same pullback of physical volume.
The shell readback retains the physical angular area and the localized density.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval

namespace NLW

local notation "Tr" => OuterTorus × UnitSphere
local notation "Rot" => EuclideanSpace ℝ (Fin 3 × Fin 3)
local notation "area" R => (joinedAngularArea R • outerTransverseMeasure)
local notation "strip[" a ", " b ", " R "]" =>
  Measure.prod (shellIntervalMeasure a b) (joinedAngularArea R • outerTransverseMeasure)

local instance instSFiniteJoinedPhysicalComparisons (a b : ℝ) :
    SFinite (shellIntervalMeasure a b) := by
  change SFinite (volume.restrict (Ioc a b))
  infer_instance

private theorem ae_mem_joinedComparisonStrip (a b R : ℝ) :
    ∀ᵐ z : ℝ × Tr ∂strip[a, b, R], z.1 ∈ Ioc a b := by
  change ∀ᵐ z : ℝ × Tr ∂((volume.restrict (Ioc a b)).prod (area R)), z.1 ∈ Ioc a b
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono
    fun _ hz => hz.1

private theorem integrable_joinedComparisonStrip {a b R : ℝ}
    {E : Type*} [NormedAddCommGroup E] {g : ℝ × Tr → E}
    (hg : ContinuousOn g (Icc a b ×ˢ univ)) :
    Integrable g strip[a, b, R] := by
  let instCompactSphereJoinedPhysicalComparisons : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  change Integrable g ((volume.restrict (Ioc a b)).prod (area R))
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    (prod_mono Ioc_subset_Icc_self Subset.rfl)

private theorem joinedComparison_cutoff_nonneg {ε r : ℝ} {N : ℕ}
    {ξ ψ : ℝ → ℝ} (he : 0 ≤ ε) (hψ : 0 ≤ ψ (ξ r)) (y ystar : Space) :
    0 ≤ radialWeightCutoff (ε ^ (2 * N) * ‖y - ystar‖ ^ 2) ε ψ ξ r := by
  unfold radialWeightCutoff
  exact mul_nonneg (mul_nonneg (pow_nonneg he _) (sq_nonneg _))
    (mul_nonneg hψ (Real.exp_nonneg _))

private theorem exp_div_sinh_bounds_joinedComparison {x : ℝ}
    (hx : 1 / 2 ≤ x) :
    1 ≤ Real.exp x / Real.sinh x ∧ Real.exp x / Real.sinh x ≤ 4 := by
  have hs := Real.sinh_pos_iff.mpr (show 0 < x by linarith only [hx])
  have he := Real.exp_pos x
  have htwo : 2 ≤ Real.exp (2 * x) :=
    (show 2 ≤ 2 * x + 1 by linarith only [hx]).trans (Real.add_one_le_exp _)
  have hinv : Real.exp (-x) ≤ Real.exp x / 2 := by
    rw [Real.exp_neg, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      (Real.exp x)⁻¹ * 2 = 2 / Real.exp x := by ring
      _ ≤ Real.exp x := (div_le_iff₀ he).2 (by
        rw [← Real.exp_add, ← two_mul]
        exact htwo)
  constructor
  · apply (le_div_iff₀ hs).2
    rw [one_mul, Real.sinh_eq]
    linarith only [he, Real.exp_pos (-x)]
  · apply (div_le_iff₀ hs).2
    rw [Real.sinh_eq]
    linarith only [hinv]

/-- Proposition 5.4, (5.26): the actual ball density is comparable to the localized weight times `λ
K`. The comparison constant depends only on the bound for the regular amplitude primitive.
-/
theorem joinedActual_ball_density_comparison (B : ℝ) :
    ∃ Cρ : ℝ, 0 < Cρ ∧
    ∀ {ε ℓ α rc : ℝ} {ξ ψ q : ℝ → ℝ} {N : ℕ} (ystar : UnitSphere),
      ε ∈ Ioc (0 : ℝ) 1 → 0 < ℓ → 0 < α → α ≤ 1 / 4 →
      α * (ε ^ 2 * ℓ) ≤ 1 / 2 →
      ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε) →
      1 / 2 ≤ ξ rc → ε ^ 3 * ξ rc + ε ^ 5 * rc ≤ 1 →
      Monotone ξ → ξ 0 = 0 → (∀ r ∈ Ioc 0 rc, 0 < ξ r) →
      (∀ x, 0 ≤ ψ x) →
      ∀ (v : ℝ → ℝ),
        let A := fun r => radialA α (v (ξ r))
        let γ := joinedClockRate ε (radialConjugationB α) ξ A
        let w := localizedBallWeight ε rc N ψ ξ γ ystar
        let d := radialConjugationAmplitude α rc ξ
        Continuous A → (∀ r, HasDerivAt ξ (A r) r) →
        (∀ r ∈ Icc 0 rc, A r ∈ Icc 0 1) →
        (∀ r ∈ Icc 0 rc, ξ r ≤ 1 / 2 → 1 / 2 ≤ A r) →
        (∀ r ∈ Ioc 0 rc, q r =
          (1 - A r) * Real.coth (ξ r) + A r - radialConjugationB α) →
        (∀ r ∈ Ioc 0 rc, |∫ x in r..rc, q x| ≤ B) →
        ∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere,
          let z := radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ ξ
          let ρ := radialWeightRho z r
          let T := radialOuterRadius ε ℓ α ^ 2 * w r y * d r ^ 2 / Real.sinh (ξ r) ^ 2
          ρ ≤ Cρ / ε ^ (1 / 64 : ℝ) * T ∧ T ≤ Cρ * ε ^ (1 / 64 : ℝ) * ρ := by
  let lo := (1 / 32 : ℝ) * Real.exp (-B) ^ 2 * Real.exp (-5)
  let hi := (2 : ℝ) * Real.exp B ^ 2 * Real.exp 5
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  refine ⟨max lo⁻¹ hi, (inv_pos.mpr hlo).trans_le (le_max_left _ _), ?_⟩
  intro ε ℓ α rc ξ ψ q N ystar he hℓ hα hα₁ hαL hmatch hξc htail
    hmono hξ₀ hpos hψ v A γ w d hA hclock hAr hcenter hq hamp r hr y z ρ T
  have hlam : 0 < ε ^ (3 / 64 : ℝ) := Real.rpow_pos_of_pos he.1 _
  have ht : 0 < ε ^ (1 / 64 : ℝ) := Real.rpow_pos_of_pos he.1 _
  have hL : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos he.1 2) hℓ
  have hK : 0 < radialCut ε := by
    unfold radialCut
    exact Real.rpow_pos_of_pos he.1 _
  have hκ : radialKappa α (ε ^ 2 * ℓ) (ξ rc) = radialCut ε := by
    rw [hmatch]
    exact radialKappa_radialXi hα hL hK
  have hBl := three_div_four_le_radialConjugationB hα.le hα₁
  have hBu := radialConjugationB_le_one hα.le hα₁
  have hB : radialConjugationB α ∈ Icc (0 : ℝ) 2 :=
    ⟨by linarith only [hBl], by linarith only [hBu]⟩
  have hz : 0 ≤ z r := joinedComparison_cutoff_nonneg he.1.le (hψ (ξ r)) y ystar
  have hρ : 0 ≤ ρ := inv_nonneg.mpr (by linarith only [hz])
  have hh := physical_joined_weight_density (z := z) (q := q) (B := B)
    he hℓ hα hlam.le hB (Ioc_subset_Icc_self hr) (hpos r hr) hz hκ
    hmono hξ₀ hξc hA hclock hAr hcenter
    (fun x hx => hq x ⟨hr.1.trans_le hx.1, hx.2⟩) (hamp r hr)
  let P := (1 - α * (ε ^ 2 * ℓ)) ^ 2 / 8
  let M := Real.exp (ξ rc) / Real.sinh (ξ rc)
  let E := 4 + ε ^ 3 * ξ rc + ε ^ 5 * rc
  change (1 - α * (ε ^ 2 * ℓ)) ^ 2 / 4 * (ε ^ (3 / 64 : ℝ) * radialCut ε) / 2 *
      (M * Real.exp (-B)) ^ 2 * Real.exp (-E) * ρ ≤ T ∧
    T ≤ (1 - α * (ε ^ 2 * ℓ)) ^ 2 / 4 * (ε ^ (3 / 64 : ℝ) * radialCut ε) / 2 *
      (M * Real.exp B) ^ 2 * Real.exp E * ρ at hh
  have hscale : ε ^ (3 / 64 : ℝ) * radialCut ε = ε ^ (1 / 64 : ℝ) :=
    joined_lam_mul_K ε he.1
  rw [hscale] at hh
  have hb : P * (M * Real.exp (-B)) ^ 2 * Real.exp (-E) *
      (ε ^ (1 / 64 : ℝ) * ρ) ≤ T ∧
      T ≤ P * (M * Real.exp B) ^ 2 * Real.exp E * (ε ^ (1 / 64 : ℝ) * ρ) := by
    constructor
    · convert hh.1 using 1 <;> dsimp only [P] <;> ring
    · convert hh.2 using 1 <;> dsimp only [P] <;> ring
  have hαL₀ : 0 ≤ α * (ε ^ 2 * ℓ) := mul_nonneg hα.le hL.le
  have hP : (1 / 32 : ℝ) ≤ P ∧ P ≤ 1 / 8 := by
    have hlo' : (1 / 2 : ℝ) ≤ 1 - α * (ε ^ 2 * ℓ) := by linarith only [hαL]
    have hhi' : 1 - α * (ε ^ 2 * ℓ) ≤ 1 := by linarith only [hαL₀]
    have hp₀ : 0 ≤ 1 - α * (ε ^ 2 * ℓ) := by linarith only [hlo']
    constructor
    · calc
        (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ 2 / 8 := by norm_num
        _ ≤ P := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hlo' 2) (by norm_num)
    · calc
        P ≤ (1 : ℝ) ^ 2 / 8 := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hp₀ hhi' 2) (by norm_num)
        _ = 1 / 8 := by norm_num
  have hM : 1 ≤ M ∧ M ≤ 4 := exp_div_sinh_bounds_joinedComparison hξc
  have hE : E ≤ 5 := by dsimp only [E]; linarith only [htail]
  have hl : lo ≤ P * (M * Real.exp (-B)) ^ 2 * Real.exp (-E) := by
    have hmul : Real.exp (-B) ≤ M * Real.exp (-B) :=
      le_mul_of_one_le_left (Real.exp_nonneg _) hM.1
    have hsq := pow_le_pow_left₀ (Real.exp_nonneg (-B)) hmul 2
    exact mul_le_mul (mul_le_mul hP.1 hsq (sq_nonneg _) (by linarith only [hP.1]))
      (Real.exp_le_exp.mpr (neg_le_neg hE)) (Real.exp_nonneg _)
      (mul_nonneg (by linarith only [hP.1]) (sq_nonneg _))
  have hu : P * (M * Real.exp B) ^ 2 * Real.exp E ≤ hi := by
    have hsq := pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hM.1) (Real.exp_nonneg B))
      (mul_le_mul_of_nonneg_right hM.2 (Real.exp_nonneg B)) 2
    calc
      _ ≤ (1 / 8 : ℝ) * (4 * Real.exp B) ^ 2 * Real.exp 5 :=
        mul_le_mul (mul_le_mul hP.2 hsq (sq_nonneg _) (by norm_num))
          (Real.exp_le_exp.mpr hE) (Real.exp_nonneg _) (by positivity)
      _ = hi := by dsimp only [hi]; ring
  have hlow := (mul_le_mul_of_nonneg_right hl (mul_nonneg ht.le hρ)).trans hb.1
  have hupp := hb.2.trans (mul_le_mul_of_nonneg_right hu (mul_nonneg ht.le hρ))
  have hT : 0 ≤ T := (mul_nonneg hlo.le (mul_nonneg ht.le hρ)).trans hlow
  constructor
  · calc
      ρ = (lo⁻¹ / ε ^ (1 / 64 : ℝ)) * (lo * (ε ^ (1 / 64 : ℝ) * ρ)) := by
        field_simp [hlo.ne', ht.ne'] <;> ring
      _ ≤ (lo⁻¹ / ε ^ (1 / 64 : ℝ)) * T :=
        mul_le_mul_of_nonneg_left hlow (div_nonneg (inv_nonneg.mpr hlo.le) ht.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left _ _) ht.le) hT
  · exact hupp.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg ht.le hρ)).trans_eq (by ring))

private theorem joinedComparison_ball_drift {α v : ℝ}
    (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 4) (hv : |v| ≤ 1) :
    |Real.sqrt (1 + 2 * α) - Real.sqrt (1 + 2 * α) ^ 2 * v| ≤ 3 := by
  let s := Real.sqrt (1 + 2 * α)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 1 + 2 * α := Real.sq_sqrt (by linarith only [hα])
  have hs₁ : s ≤ 3 / 2 := (sq_le_sq₀ hs (by norm_num)).1 (by linarith only [hsq, hα₁])
  change |s - s ^ 2 * v| ≤ 3
  calc
    _ ≤ |s| + |s ^ 2 * v| := abs_sub _ _
    _ = s + s ^ 2 * |v| := by rw [abs_of_nonneg hs, abs_mul, abs_of_nonneg (sq_nonneg s)]
    _ ≤ 3 := by
      have h := mul_le_of_le_one_right (sq_nonneg s) hv
      linarith only [h, hs₁, hsq, hα₁]

/-- Proposition 5.7, (5.40): the two ball multipliers at the actual matching coefficient obey the
pointwise source-test bounds. -/
theorem joinedActual_ball_cutoff_bounds {ε ℓ α rc c₀ : ℝ}
    {v ξ ψ γ : ℝ → ℝ} {N : ℕ} (ystar : UnitSphere)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 4)
    (hc₀ : 0 < c₀) (hξ : Monotone ξ) (hψ : Monotone ψ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψc : ψ (ξ rc) = 1)
    (hγ : Continuous γ) (hγmono : Antitone γ) (hγ₀ : γ 0 = 2 * radialConjugationB α)
    (hlog : 0 < Real.log ε⁻¹ ^ 2)
    (hcollar : ∀ r ∈ Ioc 0 rc, -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc → 1 / 2 ≤ ξ r) :
    let c := radialOuterCoefficients ε ℓ α v
    let w := localizedBallWeight ε rc N ψ ξ γ ystar
    let a₁ := localizedBallRadialWeight ε (c.P c.xc) rc (ξ rc) N ystar
    c₀ * ε ^ 2 ≤ c.P c.xc →
    ∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere,
      0 < w r y ∧ |a₁ r y| ≤ ((2 * c₀)⁻¹ * ε ^ (-131 / 64 : ℝ)) * w r y ∧
        (a₁ r y ≠ 0 → |Real.coth (ξ r) - radialConjugationB α| ≤ 5) := by
  intro c w a₁ hP r hr y
  let z := radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ ξ
  have hz : 0 ≤ z r := joinedComparison_cutoff_nonneg he.le (hψ₀ (ξ r)) y ystar
  have hzc : z r ≤ z rc := monotone_radialWeightCutoff
    (by positivity) he₁ he.le hψ₀ hψ hξ hr.2
  have hlam : 0 < ε ^ (3 / 64 : ℝ) := Real.rpow_pos_of_pos he _
  have hPc := (mul_pos hc₀ (pow_pos he 2)).trans_le hP
  have hB := radialConjugationB_le_one hα hα₁
  have hw : 0 < w r y :=
    radial_weight_pos (div_pos (mul_pos hlam (pow_pos he 2)) (by norm_num)) hz
  have hρc : 0 ≤ radialWeightRho z rc := inv_nonneg.mpr (by linarith only [hz, hzc])
  have ha : a₁ r y =
      ballRadialMultiplier ε (c.P c.xc) (radialWeightRho z rc) rc r := by
    change ballRadialMultiplier ε (c.P c.xc)
      (ballInterfaceRho ε N (ξ rc) (y : Space) ystar) rc r = _
    rw [ballInterfaceRho_eq_radialWeightRho ε rc N (y : Space) ystar hψc]
  refine ⟨hw, ?_, ?_⟩
  · rw [ha, abs_of_nonneg (ballRadialMultiplier_nonneg hPc.le hρc)]
    apply (div_le_iff₀ hw).1
    exact (ball_radial_multiplier_div_weight_le he hPc hlam hr.2 hB hz hzc hγ
      (fun x hx => (hγmono (hr.1.le.trans hx.1)).trans_eq hγ₀)).trans
        (joined_ball_prefactor_le he hc₀ hP)
  · intro hne
    have hr' : -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc := by
      by_contra! h
      exact hne (by
        simp only [a₁, localizedBallRadialWeight, ballRadialMultiplier,
          ballRadialCutoff_eq_zero hlog h.le, mul_zero])
    have hB₀ := three_div_four_le_radialConjugationB hα hα₁
    exact (ball_far_log_rate_le (B := radialConjugationB α) (hcollar r hr hr')).trans (by
      rw [abs_of_nonneg (by linarith only [hB₀])]
      linarith only [hB])

/-- Proposition 5.4, (5.20): the localized ball bulk controls the physical first-order energy with
the matching angular area and the center Hardy estimate. -/
theorem integral_joinedActual_ball_energy_le {ε ℓ α rc δ Cρ a₀ : ℝ}
    {v ξ ψ : ℝ → ℝ} {N : ℕ} (ystar : UnitSphere)
    (f : Tr → BallFields Rot) {u fξ Df G : ℝ × Tr → ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 4)
    (hR : radialOuterRadius ε ℓ α ≠ 0) (ha₀ : 0 < a₀) (hCρ : 0 < Cρ)
    (hδ : 0 < δ) (hδc : δ ≤ rc) (hδ₁ : δ ≤ 1)
    (hξ₀ : ξ 0 = 0) (hξδ : ξ δ = 1 / 2) (hψ : ∀ x, 0 ≤ ψ x) :
    let c := radialOuterCoefficients ε ℓ α v
    let R := radialOuterRadius ε ℓ α
    let A := fun r => radialA α (v (ξ r))
    let β := localizedBallCoefficients α ξ A
    let γ := joinedClockRate ε (radialConjugationB α) ξ A
    let w := localizedBallWeight ε rc N ψ ξ γ ystar
    let a₁ := localizedBallRadialWeight ε (c.P c.xc) rc (ξ rc) N ystar
    let p := fun y : Tr => ballAngularWeights w a₁ y.2
    let ρ := fun (r : ℝ) (y : UnitSphere) => radialWeightRho
      (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ ξ) r
    let d := radialConjugationAmplitude α rc ξ
    let M₀ := (32 + Real.exp 2) / ε ^ 8
    let M := (32 + Real.exp 2 + a₀⁻¹ + Cρ) / ε ^ 8
    let ν := strip[0, rc, R]
    let density := fun z : ℝ × Tr => ballPhysicalDensity R (ρ z.1 z.2.2) (ξ z.1) (A z.1)
    let energy := fun z => density z * (fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2)
    let bulk := fun r y => β.multiplierBulk (f y) (p y) r 0
    let Ib := ∫ r in 0..rc, ∫ y, bulk r y ∂area R
    (∀ r, HasDerivAt ξ (A r) r) → (∀ r, 0 < A r) →
    (∀ r ∈ Ioc 0 rc, A r ≤ 1 ∧ a₀ * ε ^ 2 ≤ A r ∧ |v (ξ r)| ≤ 1) →
    (∀ r ∈ Ioc 0 rc, ξ r ≤ 1 / 2 → 1 / 2 ≤ A r) →
    (∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere,
      ρ r y ≤ Cρ / ε ^ (1 / 64 : ℝ) *
        (R ^ 2 * w r y * d r ^ 2 / Real.sinh (ξ r) ^ 2)) →
    (∀ y, ContDiffOn ℝ 1 (fun r => (f y).F r 0) (Icc 0 δ)) →
    (∀ y, (f y).F 0 0 = 0) →
    (∀ r ∈ Ioo 0 δ, ∀ y, HasDerivAt (fun x => (f y).F x 0) ((f y).U r 0) r) →
    (∀ y : UnitSphere, ContinuousOn (fun r => w r y) (Icc 0 δ)) →
    (∀ y : UnitSphere, 0 < w 0 y) →
    (∀ r ∈ Icc 0 δ, ∀ y : UnitSphere, w 0 y ≤ w r y ∧ w r y ≤ M₀ * w 0 y) →
    (∀ r ∈ Ioc 0 rc, ∀ y : Tr,
      let t := (p y).w
      let a := (p y).a
      let g := deriv t r / t r
      let pot := β.ballPotential (p y) r
      let W := (Real.sqrt (β.C r) / t r) • (p y).Gw r
      let Z := (Real.sqrt (β.C r) / t r) • (p y).Ga r
      0 < t r ∧ 0 ≤ β.C r ∧ 1 ≤ M₀ * g ∧ g ≤ 2 * β.B ∧
      (β.B - β.s) ^ 2 ≤ g / 1000 ∧ 40 * ‖W‖ ^ 2 ≤ g ∧
      4 * ‖W‖ ^ 2 ≤ pot ∧ ‖Z‖ ^ 2 ≤ 1 / 20 ∧
      -(t r / 20) ≤ 2 * β.B * a r - deriv a r / 2 ∧
      0 ≤ deriv (fun x => a x * β.C x) r ∧
      0 ≤ deriv (fun x => a x * β.Q x) r ∧ (δ < r → 1 ≤ M₀ * pot)) →
    (∀ᵐ z ∂ν, (f z.2).U z.1 0 = d z.1 * (A z.1 * fξ z +
      (β.s - β.s ^ 2 * v (ξ z.1)) * Df z + (Real.coth (ξ z.1) - β.B) * u z) ∧
      (f z.2).V z.1 0 = d z.1 * Df z ∧ (f z.2).F z.1 0 = d z.1 * u z ∧
      ‖(f z.2).G z.1 0‖ = |d z.1| * Real.sinh (ξ z.1) * G z) →
    Integrable energy ν → Integrable (Function.uncurry bulk) ν →
    AEMeasurable (fun z => (p z.2).w z.1 * (f z.2).U z.1 0 ^ 2) ν →
    AEMeasurable (fun z => ballCenterHardyDensity δ z.1 ((p z.2).w z.1)
      ((f z.2).F z.1 0)) ν →
    0 ≤ Ib ∧ (∫ z, energy z ∂ν) ≤ (32 * M ^ 3) ^ 2 * Ib := by
  intro c R A β γ w a₁ p ρ d M₀ M ν density energy bulk Ib hξ hA₀ hA hAc hden
    hF hF₀ hFr hw hm hnear hbudget hfields henergy hbulk hDm hHm
  have hξmono : StrictMono ξ := strictMono_of_deriv_pos fun r => by
    rw [(hξ r).deriv]
    exact hA₀ r
  have hξcont : Continuous ξ := continuous_iff_continuousAt.mpr fun r => (hξ r).continuousAt
  have hM₀M : M₀ ≤ M := by
    dsimp only [M₀, M]
    exact div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right (inv_nonneg.mpr ha₀.le)).trans
        (le_add_of_nonneg_right hCρ.le)) (pow_nonneg he.le _)
  have hlarge : 32 ≤ M := by
    dsimp only [M]
    apply (le_div_iff₀ (pow_pos he 8)).2
    have h := mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 32)
      (pow_le_one₀ he.le he₁ (n := 8))
    linarith only [h, Real.exp_nonneg 2, inv_nonneg.mpr ha₀.le, hCρ.le]
  have hmeasure : Cρ / ε ^ (1 / 64 : ℝ) ≤ M := by
    have hp : ε ^ (8 : ℕ) ≤ ε ^ (1 / 64 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
    apply (div_le_div_of_nonneg_left hCρ.le (pow_pos he _) hp).trans
    dsimp only [M]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (pow_nonneg he.le _)
  have hMA (r : ℝ) (hr : r ∈ Ioc 0 rc) : 1 ≤ M * A r := by
    have hC : a₀⁻¹ ≤ 32 + Real.exp 2 + a₀⁻¹ + Cρ :=
      by linarith only [Real.exp_nonneg 2, hCρ.le]
    have hh := mul_le_mul hC (hA r hr).2.1 (by positivity) (by positivity)
    rw [← mul_assoc, inv_mul_cancel₀ ha₀.ne', one_mul] at hh
    dsimp only [M]
    rw [div_mul_eq_mul_div₀, le_div_iff₀ (pow_pos he _), one_mul]
    exact (pow_le_pow_of_le_one he.le he₁ (by norm_num : (2 : ℕ) ≤ 8)).trans hh
  have hB₀ := three_div_four_le_radialConjugationB hα hα₁
  have hB₁ := radialConjugationB_le_one hα hα₁
  have hBabs : |β.B| ≤ 1 := by
    change |radialConjugationB α| ≤ 1
    rw [abs_of_nonneg (by linarith only [hB₀])]
    exact hB₁
  have hs : 9 / 10 ≤ β.s := by
    change 9 / 10 ≤ Real.sqrt (1 + 2 * α)
    calc
      (9 / 10 : ℝ) ≤ 1 := by norm_num
      _ = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith only [hα])
  have hgeometry : ∀ᵐ z : ℝ × Tr ∂ν,
      0 < ξ z.1 ∧ 0 < A z.1 ∧ A z.1 ≤ 1 ∧ 1 ≤ M * A z.1 ∧
      ρ z.1 z.2.2 ≤ M * (R ^ 2 * (p z.2).w z.1 * d z.1 ^ 2 / Real.sinh (ξ z.1) ^ 2) ∧
      |β.s - β.s ^ 2 * v (ξ z.1)| ≤ M ∧
      (z.1 ≤ δ → |z.1 * (Real.coth (ξ z.1) - β.B)| ≤ M) ∧
      (δ < z.1 → |Real.coth (ξ z.1) - β.B| ≤ M) ∧
      β.C z.1 = A z.1 / Real.sinh (ξ z.1) ^ 2 := by
    filter_upwards [ae_mem_joinedComparisonStrip 0 rc R] with z hr
    have hwz : 0 < w z.1 z.2.2 := (hbudget z.1 hr z.2).1
    have hT : 0 ≤ R ^ 2 * w z.1 z.2.2 * d z.1 ^ 2 / Real.sinh (ξ z.1) ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hwz.le) (sq_nonneg _)) (sq_nonneg _)
    have hξp : 0 < ξ z.1 := by
      rw [← hξ₀]
      exact hξmono hr.1
    refine ⟨hξp, hA₀ _, (hA _ hr).1, hMA _ hr,
      (hden _ hr _).trans (mul_le_mul_of_nonneg_right hmeasure hT),
      (joinedComparison_ball_drift hα hα₁ (hA _ hr).2.2).trans
        (by linarith only [hlarge]), ?_, ?_, rfl⟩
    · intro hle
      have hb := ball_center_log_rate_le (B := β.B) hr.1 (by norm_num : (0 : ℝ) < 2)
        hξ₀ hξcont.continuousOn (fun x _ => hξ x) (fun x hx => by
          have hxδ := hx.2.le.trans hle
          have hxξ := (hξmono.monotone hxδ).trans_eq hξδ
          have hh := hAc x ⟨hx.1, hxδ.trans hδc⟩ hxξ
          linarith only [hh])
      have hterm := mul_le_mul_of_nonneg_left (add_le_add_left hBabs 1) hr.1.le
      exact hb.trans (by linarith only [hterm, hle.trans hδ₁, hlarge])
    · intro hlt
      exact (ball_far_log_rate_le (B := β.B)
        (hξδ.symm.trans_le (hξmono.monotone hlt.le))).trans (by linarith only [hBabs, hlarge])
  have hM₀ : 0 < M₀ := by dsimp only [M₀]; positivity
  have hB : β.B ≤ 11 / 10 := hB₁.trans (by norm_num)
  have hh := integral_ball_physical_energy_le (μ := area R) (m := fun y : Tr => w 0 y.2)
    β f p (d := fun z => d z.1) (A := fun z => A z.1)
    (ξ := fun z => ξ z.1) (ρ := fun z => ρ z.1 z.2.2)
    (v := fun z => v (ξ z.1)) (fξ := fξ) (Df := Df) (u := u) (G := G)
    (M := M) hR hδ hδc (by linarith only [hδ₁, hlarge])
    (by linarith only [hlarge]) hB hs hF hF₀ hFr (fun y => hw y.2) (fun y => hm y.2)
    (fun r hr y => ⟨(hnear r hr y.2).1, (hnear r hr y.2).2.trans
      (mul_le_mul_of_nonneg_right hM₀M (hm y.2).le)⟩)
    (fun r hr y => by
      obtain ⟨ht, hC, hg, hgB, hgap, hW, hpot, hZ, ha, haC, haQ, hfar⟩ := hbudget r hr y
      have hg₀ := (pos_of_mul_pos_right (zero_lt_one.trans_le hg) hM₀.le).le
      have hp₀ : 0 ≤ β.ballPotential (p y) r := by
        calc
          0 ≤ 4 * ‖(Real.sqrt (β.C r) / (p y).w r) • (p y).Gw r‖ ^ 2 := by positivity
          _ ≤ _ := hpot
      exact ⟨ht, hC, hg.trans (mul_le_mul_of_nonneg_right hM₀M hg₀), hgB, hgap, hW,
        hpot, hZ, ha, haC, haQ, fun hr' => (hfar hr').trans
          (mul_le_mul_of_nonneg_right hM₀M hp₀)⟩)
    hgeometry hfields henergy hbulk hDm hHm
  have hDensity : ∀ᵐ z : ℝ × Tr ∂ν, 0 ≤ density z := by
    filter_upwards [ae_mem_joinedComparisonStrip 0 rc R] with z hr
    have hz : 0 ≤ radialWeightCutoff
        (ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2) ε ψ ξ z.1 :=
      joinedComparison_cutoff_nonneg he.le (hψ (ξ z.1)) z.2.2 ystar
    have hρ : 0 ≤ ρ z.1 z.2.2 := inv_nonneg.mpr (by linarith only [hz])
    dsimp only [density, ballPhysicalDensity]
    exact div_nonneg (mul_nonneg (mul_nonneg hρ (sq_nonneg _)) (hA₀ _).le) (sq_nonneg _)
  have hE : 0 ≤ ∫ z, energy z ∂ν :=
    integral_nonneg_of_ae (hDensity.mono fun z hz =>
      mul_nonneg hz (by positivity : 0 ≤ fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2))
  change (∫ z, energy z ∂ν) ≤ (32 * M ^ 3) ^ 2 * Ib at hh
  have hP : 0 < (32 * M ^ 3) ^ 2 := by
    have hMp : 0 < M := by linarith only [hlarge]
    positivity
  exact ⟨nonneg_of_mul_nonneg_right (hE.trans hh) hP, hh⟩

/-- Proposition 5.7, (5.40): the physical ball load paired against the ball multiplier has the
source normalization of the split-ball estimate. The bound also applies to a physical source
difference. -/
theorem abs_integral_joinedActual_physical_ball_load_le
    {ε ℓ α rc Cρ c₀ a₀ Ib Ix : ℝ} {N : ℕ}
    {v ξ ψ : ℝ → ℝ} (ystar : UnitSphere) (f : Tr → BallFields Rot)
    {u fξ Df G source : ℝ × Tr → ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 4)
    (hR : radialOuterRadius ε ℓ α ≠ 0) (hCρ : 0 < Cρ) (hc₀ : 0 < c₀) (ha₀ : 0 < a₀)
    (hIx : 0 ≤ Ix) (hψ : ∀ x, 0 ≤ ψ x) :
    let c := radialOuterCoefficients ε ℓ α v
    let R := radialOuterRadius ε ℓ α
    let A := fun r => radialA α (v (ξ r))
    let β := localizedBallCoefficients α ξ A
    let γ := joinedClockRate ε (radialConjugationB α) ξ A
    let w := localizedBallWeight ε rc N ψ ξ γ ystar
    let a₁ := localizedBallRadialWeight ε (c.P c.xc) rc (ξ rc) N ystar
    let p := fun y : Tr => ballAngularWeights w a₁ y.2
    let ρ := fun (r : ℝ) (y : UnitSphere) => radialWeightRho
      (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ ξ) r
    let d := radialConjugationAmplitude α rc ξ
    let ν := strip[0, rc, R]
    let density := fun z : ℝ × Tr => ballPhysicalDensity R (ρ z.1 z.2.2) (ξ z.1) (A z.1)
    let energy := fun z => density z * (fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2)
    let m := fun z : ℝ × Tr => ballMultiplier (f z.2) (p z.2) z.1 0
    let L := (2 * c₀)⁻¹ * ε ^ (-131 / 64 : ℝ)
    let J := Cρ * ε ^ (1 / 64 : ℝ)
    let C := 32 + Real.exp 2 + a₀⁻¹ + Cρ
    let P := 32 * (C / ε ^ 8) ^ 3
    let Cb := (32 * Cρ * Real.sqrt 3 * (9 * (2 * c₀)⁻¹ + 1) * C ^ 3) *
      ε ^ (-817 / 32 : ℝ)
    (∀ r ∈ Ioc 0 rc, 0 < ξ r ∧ 0 < A r ∧ A r ≤ 1 ∧ |v (ξ r)| ≤ 1) →
    (∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere,
      R ^ 2 * w r y * d r ^ 2 / Real.sinh (ξ r) ^ 2 ≤ J * ρ r y) →
    (∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere,
      0 < w r y ∧ |a₁ r y| ≤ L * w r y ∧
        (a₁ r y ≠ 0 → |Real.coth (ξ r) - β.B| ≤ 5)) →
    (∀ᵐ z ∂ν, (f z.2).U z.1 0 = d z.1 * (A z.1 * fξ z +
      (β.s - β.s ^ 2 * v (ξ z.1)) * Df z + (Real.coth (ξ z.1) - β.B) * u z) ∧
      (f z.2).V z.1 0 = d z.1 * Df z ∧ (f z.2).F z.1 0 = d z.1 * u z) →
    AEMeasurable density ν → AEMeasurable (d ∘ Prod.fst) ν → AEMeasurable (A ∘ Prod.fst) ν →
    AEMeasurable m ν → AEMeasurable source ν →
    Integrable (fun z => density z * source z ^ 2) ν →
    Integrable energy ν → (∫ z, energy z ∂ν) ≤ P ^ 2 * Ib →
    let pair := fun z => d z.1 * A z.1 * m z * source z
    let Sb := Real.sqrt (∫ z, density z * source z ^ 2 ∂ν)
    Integrable pair ν ∧
      |∫ z, pair z ∂ν| ≤ Cb * Sb * ((Real.sqrt ε)⁻¹ * Real.sqrt (Ib + Ix)) := by
  intro c R A β γ w a₁ p ρ d ν density energy m L J C P Cb hgeom hden hcut hfields
    hDensity hd hA hm hsource hsrc henergy hphys pair Sb
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hP : 0 ≤ P := by dsimp only [P, C]; positivity
  let D := (3 : ℝ) * (L * (1 + 3 + 5) + 1) ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hbudget : ∀ᵐ z : ℝ × Tr ∂ν, 0 < density z ∧ 0 ≤ A z.1 ∧ A z.1 ≤ 1 ∧
      0 ≤ w z.1 z.2.2 ∧ |a₁ z.1 z.2.2| ≤ L * w z.1 z.2.2 ∧
      |β.s - β.s ^ 2 * v (ξ z.1)| ≤ 3 ∧
      (a₁ z.1 z.2.2 ≠ 0 → |Real.coth (ξ z.1) - β.B| ≤ 5) ∧
      d z.1 ^ 2 * A z.1 * w z.1 z.2.2 ≤ J * density z := by
    filter_upwards [ae_mem_joinedComparisonStrip 0 rc R] with z hr
    obtain ⟨hx, hAp, hA₁, hv⟩ := hgeom z.1 hr
    obtain ⟨ht, ha, hpot⟩ := hcut z.1 hr z.2.2
    have hs := Real.sinh_pos_iff.mpr hx
    have hz : 0 ≤ radialWeightCutoff
        (ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2) ε ψ ξ z.1 :=
      joinedComparison_cutoff_nonneg he.le (hψ (ξ z.1)) z.2.2 ystar
    have hρ : 0 < ρ z.1 z.2.2 := inv_pos.mpr (by linarith only [hz])
    have hDensityPos : 0 < density z :=
      div_pos (mul_pos (mul_pos hρ (pow_pos hs 2)) hAp) (sq_pos_of_ne_zero hR)
    exact ⟨hDensityPos, hAp.le, hA₁, ht.le, ha, joinedComparison_ball_drift hα hα₁ hv, hpot,
      ballPhysicalDensity_mul_bound hR hs.ne' hAp.le (hden z.1 hr z.2.2)⟩
  let t := fun z : ℝ × Tr => d z.1 * A z.1 * m z / Real.sqrt (density z)
  let s := fun z : ℝ × Tr => Real.sqrt (density z) * source z
  have htsq : ∀ᵐ z ∂ν, t z ^ 2 ≤ (J ^ 2 * D) * energy z := by
    filter_upwards [hbudget, hfields] with z hz hf
    obtain ⟨hDensityPos, hA₀, hA₁, hw, ha, hdr, hpot, hbound⟩ := hz
    let W := w z.1 z.2.2
    let Q := fξ z ^ 2 + Df z ^ 2 + u z ^ 2
    have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
    have hmsq : m z ^ 2 ≤ (d z.1 * W) ^ 2 * D * Q :=
      ballMultiplier_sq_le (f := f z.2) (p := p z.2) (r := z.1) (τ := 0)
        (by rwa [abs_of_nonneg hA₀]) hL (by norm_num) (by norm_num)
        hw ha hdr hpot hf.1 hf.2.1 hf.2.2
    have hsq := (sq_le_sq₀ (mul_nonneg (mul_nonneg (sq_nonneg (d z.1)) hA₀) hw)
      (mul_nonneg hJ hDensityPos.le)).2 hbound
    change (d z.1 * A z.1 * m z / Real.sqrt (density z)) ^ 2 ≤ _
    rw [div_pow, Real.sq_sqrt hDensityPos.le]
    apply (div_le_iff₀ hDensityPos).2
    calc
      _ ≤ (d z.1 * A z.1) ^ 2 * ((d z.1 * W) ^ 2 * D * Q) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hmsq (sq_nonneg _)
      _ = (d z.1 ^ 2 * A z.1 * W) ^ 2 * (D * Q) := by ring
      _ ≤ (J * density z) ^ 2 * (D * Q) := mul_le_mul_of_nonneg_right hsq (mul_nonneg hD hQ)
      _ = (J ^ 2 * D) * (density z * Q) * density z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (G z))) hDensityPos.le)
          (mul_nonneg (sq_nonneg J) hD)) hDensityPos.le
  have htm : AEMeasurable t ν := ((hd.mul hA).mul hm).div hDensity.sqrt
  have hti : Integrable (fun z => t z ^ 2) ν := by
    apply (henergy.const_mul (J ^ 2 * D)).mono' (htm.pow_const 2).aestronglyMeasurable
    filter_upwards [htsq] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg (t z))]
    exact hz
  have hssq : (fun z => s z ^ 2) =ᵐ[ν] fun z => density z * source z ^ 2 := by
    filter_upwards [hbudget] with z hz
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt hz.1.le]
  have htLp : MemLp t 2 ν := (memLp_two_iff_integrable_sq htm.aestronglyMeasurable).2 hti
  have hsLp : MemLp s 2 ν :=
    (memLp_two_iff_integrable_sq (hDensity.sqrt.mul hsource).aestronglyMeasurable).2
      (hsrc.congr hssq.symm)
  have hpair : (fun z => t z * s z) =ᵐ[ν] pair := by
    filter_upwards [hbudget] with z hz
    dsimp only [t, s, pair]
    field_simp [(Real.sqrt_pos.2 hz.1).ne'] <;> ring
  refine ⟨(memLp_one_iff_integrable.mp (htLp.fun_mul hsLp)).congr hpair, ?_⟩
  have hsq := integral_mono_ae hti (henergy.const_mul (J ^ 2 * D)) htsq
  rw [integral_const_mul] at hsq
  have hnorm := Real.sqrt_le_sqrt
    (hsq.trans (mul_le_mul_of_nonneg_left hphys (mul_nonneg (sq_nonneg J) hD)))
  rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (mul_nonneg (sq_nonneg J) hD) (sq_nonneg P)),
    Real.sqrt_mul (mul_nonneg (sq_nonneg J) hD), Real.sqrt_mul (sq_nonneg J),
    Real.sqrt_sq hJ, Real.sqrt_sq hP] at hnorm
  let B := J * Real.sqrt D * P
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcoef : Real.sqrt ε * B ≤ Cb :=
    joined_ball_source_coefficient_le he he₁ hc₀ hCρ.le (by dsimp only [C]; positivity)
  calc
    _ = |∫ z, t z * s z ∂ν| := by rw [integral_congr_ae hpair]
    _ ≤ Real.sqrt (∫ z, t z ^ 2 ∂ν) * Sb := by
      have hh := ball_integral_cauchy_schwarz htLp hsLp
      rw [integral_congr_ae hssq] at hh
      exact hh
    _ ≤ B * Real.sqrt Ib * Sb := mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _)
    _ ≤ B * Real.sqrt (Ib + Ix) * Sb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right hIx)) hB)
      (Real.sqrt_nonneg _)
    _ = (Real.sqrt ε * B) * Sb * ((Real.sqrt ε)⁻¹ * Real.sqrt (Ib + Ix)) := by
      field_simp [(Real.sqrt_pos.2 he).ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

section Shell

variable {ε ℓ α : ℝ} {v₀ : ℝ → ℝ}

private theorem continuous_joinedComparisonRho (N : ℕ) (ystar : UnitSphere) :
    Continuous (fun z : ℝ × Tr => radialOuterRho ε ℓ α N ystar z.2.2) :=
  ((contDiff_radialOuterRho ε ℓ α N ystar).continuous.comp continuous_subtypeVal).comp
    (continuous_snd.comp continuous_snd)

/-- Proposition 5.7, (5.40): a continuous physical shell slot, including a source slot, has an
iterated `L²` representative with precisely its physical weighted norm. -/
theorem exists_joinedActual_shell_weighted_slot
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (N : ℕ) (ystar : UnitSphere) {k : ℝ × Tr → E} :
    let c := radialOuterCoefficients ε ℓ α v₀
    let a := -3 * radialCut ε / ε
    let R := radialOuterRadius ε ℓ α
    let ρ := fun y : UnitSphere => radialOuterRho ε ℓ α N ystar y
    a ≤ c.xc → ContinuousOn k (Icc a c.xc ×ˢ univ) →
    ∃ K : Lp (Lp E 2 (area R)) 2 (shellIntervalMeasure a c.xc),
      (∀ᵐ r ∂shellIntervalMeasure a c.xc,
        K r =ᵐ[area R] fun y => Real.sqrt (ρ y.2) • k (r, y)) ∧
      ‖K‖ ^ 2 = ∫ z, ρ z.2.2 * ‖k z‖ ^ 2 ∂strip[a, c.xc, R] := by
  intro c a R ρ hab hk
  let instCompactShellSphereJoinedPhysicalComparisons : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let instSecondCountableShellLpJoinedPhysicalComparisons :
      SecondCountableTopology (Lp E 2 (area R)) := secondCountableLp_compact _
  have hρ : Continuous (fun z : ℝ × Tr => ρ z.2.2) :=
    continuous_joinedComparisonRho N ystar
  have hρ₀ (y : UnitSphere) : 0 ≤ ρ y := (radialOuterRho_pos ε ℓ α N ystar y).le
  let W := fun z : ℝ × Tr => Real.sqrt (ρ z.2.2) • k z
  have hW : ContinuousOn W (Icc a c.xc ×ˢ univ) :=
    (Real.continuous_sqrt.comp hρ).continuousOn.smul hk
  have hm := (integrable_joinedComparisonStrip (R := R) hW).aestronglyMeasurable
  have hLp : MemLp W 2 strip[a, c.xc, R] :=
    (memLp_two_iff_integrable_sq_norm hm).2
      (integrable_joinedComparisonStrip (R := R) (hW.norm.pow 2))
  let K := joinedLpCurry (shellIntervalMeasure a c.xc) (area R) (hLp.toLp W)
  have hK : ∀ᵐ r ∂shellIntervalMeasure a c.xc,
      K r =ᵐ[area R] fun y => Real.sqrt (ρ y.2) • k (r, y) :=
    joinedLpCurry_ae _ _ _ hLp.coeFn_toLp
  have hki : Integrable (fun z : ℝ × Tr => ρ z.2.2 * ‖k z‖ ^ 2) strip[a, c.xc, R] :=
    integrable_joinedComparisonStrip (hρ.continuousOn.mul (hk.norm.pow 2))
  refine ⟨K, hK, ?_⟩
  calc
    ‖K‖ ^ 2 = ∫ r in a..c.xc, ∫ z : Tr, ρ z.2 * ‖k (r, z)‖ ^ 2 ∂area R :=
      norm_sq_joinedShell_weighted_readback hab ρ hρ₀ hK
    _ = _ := by
      rw [intervalIntegral.integral_of_le hab]
      exact (integral_prod _ hki).symm

/-- Proposition 5.7, (5.40): the physical Green estimate for the actual shell operator supplies the
native local pairing bound with all three energy coefficients. The rotation-gradient slot enters
through its length, represented in a fixed unit direction. -/
theorem joinedActual_shell_hbase_of_physical_pairing (N : ℕ) (ystar : UnitSphere)
    (Ω : ℝ × ℝ) (F U V : ℝ → OuterTorus → Space → ℝ) :
    let c := radialOuterCoefficients ε ℓ α v₀
    let a := -3 * radialCut ε / ε
    let R := radialOuterRadius ε ℓ α
    let ρ := fun y : UnitSphere => radialOuterRho ε ℓ α N ystar y
    let j := fun z : Tr => outerOrbitFields R Ω F U V z.1 z.2
    let x := fun r z => c.operator (j z) r 0
    let u := fun r z => (j z).U r 0
    let v := fun r z => (j z).V r 0
    let f := fun r z => (j z).F r 0
    let G := fun r z => (j z).G r 0
    let e : Space := EuclideanSpace.single 0 1
    let g := fun r z => ‖G r z‖ • e
    a ≤ c.xc →
    ContinuousOn (Function.uncurry x) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (Function.uncurry u) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (Function.uncurry v) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (Function.uncurry f) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (Function.uncurry G) (Icc a c.xc ×ˢ univ) →
    ∀ {X U₁ V₁ F₁ : JoinedPhysicalShellScalarL2 a c.xc R}
      {G₁ : Lp (Lp Space 2 (area R)) 2 (shellIntervalMeasure a c.xc)}
      {Ib pb₀ : ℝ},
      (∀ᵐ r ∂shellIntervalMeasure a c.xc, X r =ᵐ[area R] fun z => Real.sqrt (ρ z.2) * x r z) →
      (∀ᵐ r ∂shellIntervalMeasure a c.xc, U₁ r =ᵐ[area R] fun z => Real.sqrt (ρ z.2) * u r z) →
      (∀ᵐ r ∂shellIntervalMeasure a c.xc, V₁ r =ᵐ[area R] fun z => Real.sqrt (ρ z.2) * v r z) →
      (∀ᵐ r ∂shellIntervalMeasure a c.xc, F₁ r =ᵐ[area R] fun z => Real.sqrt (ρ z.2) * f r z) →
      (∀ᵐ r ∂shellIntervalMeasure a c.xc, G₁ r =ᵐ[area R] fun z => Real.sqrt (ρ z.2) • g r z) →
      ((∫ z, (∫ r in a..c.xc, ρ z.2 * c.multiplier (j z) r 0 * x r z) ∂area R) - pb₀ ≤
        -Ib - c.eps * (∫ z, (∫ r in a..c.xc, ρ z.2 *
          (7 / 30 * (u r z) ^ 2 + (c.lam / c.K / 5) * (v r z) ^ 2 +
            (c.lam / 8) * ‖G r z‖ ^ 2)) ∂area R)) →
      ⟪X, U₁ + (joinedShellEta a c.xc R c V₁ + (c.eps * c.lam) • F₁)⟫_ℝ - pb₀ ≤
        -Ib - c.eps * (7 / 30 * ‖U₁‖ ^ 2 + (c.lam / c.K / 5) * ‖V₁‖ ^ 2 +
          (c.lam / 8) * ‖G₁‖ ^ 2) := by
  intro c a R ρ j x u v f G e g hab hx hu hv hf hG X U₁ V₁ F₁ G₁ Ib pb₀ hX hU hV hF hgrad hgreen
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  have hg (r : ℝ) (z : Tr) : ‖g r z‖ = ‖G r z‖ := by
    dsimp only [g]
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  have hρ : Continuous (fun z : ℝ × Tr => ρ z.2.2) := continuous_joinedComparisonRho N ystar
  have hρ₀ (y : UnitSphere) : 0 ≤ ρ y := (radialOuterRho_pos ε ℓ α N ystar y).le
  have hη : Continuous (fun z : ℝ × Tr => c.eta z.1) := by
    unfold OuterCoefficients.eta
    fun_prop
  have hq : Integrable (Function.uncurry fun r z =>
      ρ z.2 * (u r z + c.eta r * v r z + c.eps * c.lam * f r z) * x r z)
      strip[a, c.xc, R] :=
    integrable_joinedComparisonStrip ((hρ.continuousOn.mul
      ((hu.add (hη.continuousOn.mul hv)).add (hf.const_mul (c.eps * c.lam)))).mul hx)
  have hqu : Integrable (Function.uncurry fun r z => ρ z.2 * (u r z) ^ 2)
      strip[a, c.xc, R] := integrable_joinedComparisonStrip (hρ.continuousOn.mul (hu.pow 2))
  have hqv : Integrable (Function.uncurry fun r z => ρ z.2 * (v r z) ^ 2)
      strip[a, c.xc, R] := integrable_joinedComparisonStrip (hρ.continuousOn.mul (hv.pow 2))
  have hqg : Integrable (Function.uncurry fun r z => ρ z.2 * ‖g r z‖ ^ 2)
      strip[a, c.xc, R] := by
    apply integrable_joinedComparisonStrip
    exact (hρ.continuousOn.mul (hG.norm.pow 2)).congr (fun z _ =>
      congrArg (fun t : ℝ => ρ z.2.2 * t ^ 2) (hg z.1 z.2))
  have hr (r : ℝ) (z : Tr) :
      7 / 30 * (ρ z.2 * u r z ^ 2) + (c.lam / c.K / 5) * (ρ z.2 * v r z ^ 2) +
        (c.lam / 8) * (ρ z.2 * ‖G r z‖ ^ 2) =
      ρ z.2 * (7 / 30 * u r z ^ 2 + (c.lam / c.K / 5) * v r z ^ 2 +
        (c.lam / 8) * ‖G r z‖ ^ 2) := by ring
  refine joinedNative_hbase_of_physical_pairing c hab ρ hρ₀ hX hU hV hF hgrad hq hqu hqv hqg ?_
  dsimp only
  simp_rw [hg, hr]
  exact hgreen

end Shell

end NLW
