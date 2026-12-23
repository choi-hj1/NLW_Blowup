module

public import NLW.Radial.JoinedLinearBasicCoefficient
public import NLW.Radial.JoinedLinearBridgeEnergy
public import NLW.Radial.JoinedLinearBridgeMeasure
public import NLW.Radial.PrincipalSmallRepresent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth outer fields as elements of `L²` of the extended outer interval

Proposition 5.7, step 1 of the proof. A smooth function `g` of the outer variables, periodic in the
angles and zero for large `|x|`, defines the element `√ρ g` of `L²` of the line times the torus and
the sphere, where `ρ` is the weight of a center. For functions supported in the outer interval the
scalar products and norms are those of the weighted norms of the joined problem. The derivatives
`∂ₓ` and `∂_Ω`, the multiplication by smooth coefficients and the average `Π_τ` act on these
elements as on the functions.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Z" => OuterTorus × UnitSphere

namespace JoinedParams

/-- The weight of a center on the outer interval, as a function on the space. The center `none` is
the weight one. -/
@[expose] noncomputable def basicRho (q : JoinedParams) : Option UnitSphere → Space → ℝ
  | none => fun _ => 1
  | some y => radialOuterRho q.ε q.ℓ q.α q.N₀ y

variable (q : JoinedParams) (i : Option UnitSphere)

theorem contDiff_basicRho : ContDiff ℝ ∞ (q.basicRho i) := by
  cases i with
  | none => exact contDiff_const
  | some y => exact contDiff_radialOuterRho _ _ _ _ _

theorem basicRho_pos (y : Space) : 0 < q.basicRho i y := by
  cases i with
  | none => exact one_pos
  | some _ => exact radialOuterRho_pos _ _ _ _ _ _

theorem outerWeight_eq_basicRho (z : (ℝ × ℝ) × Space) : q.outerWeight i z = q.basicRho i z.2 := by
  cases i <;> rfl

theorem continuous_basicDensity :
    Continuous fun z : SmallLine => Real.sqrt (q.basicRho i z.2.2) :=
  Real.continuous_sqrt.comp ((q.contDiff_basicRho i).continuous.comp
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))

/-- The element `√ρ g` of `L²` of the extended outer interval. -/
@[expose] noncomputable def lineVec {g : Smooth} (hg : SmallInside g) : Lp ℝ 2 (smallLineMeasure q.S) :=
  (hg.memLp (S := q.S) (q.continuous_basicDensity i)).toLp _

variable {q i} {g h : Smooth}

theorem lineVec_ae (hg : SmallInside g) : q.lineVec i hg =ᵐ[smallLineMeasure q.S]
    fun z => Real.sqrt (q.basicRho i z.2.2) * smallLineFun g z := MemLp.coeFn_toLp _

theorem lineVec_congr (hg : SmallInside g) (hh : SmallInside h) (e : g = h) :
    q.lineVec i hg = q.lineVec i hh := by
  subst e
  rfl

theorem lineVec_add (hg : SmallInside g) (hh : SmallInside h) :
    q.lineVec i (hg.add hh) = q.lineVec i hg + q.lineVec i hh := by
  apply Lp.ext
  filter_upwards [lineVec_ae (q := q) (i := i) (hg.add hh), lineVec_ae (q := q) (i := i) hg,
    lineVec_ae (q := q) (i := i) hh, Lp.coeFn_add (q.lineVec i hg) (q.lineVec i hh)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.add_apply, h₂, h₃]
  exact mul_add _ _ _

theorem smallInside_smul (c : ℝ) (hg : SmallInside g) : SmallInside (c • g) := by
  obtain ⟨R, hR⟩ := hg.2
  refine ⟨smallPeriodic.smul_mem hg.1 c, R, fun z hz => ?_⟩
  change c * (g : Outer → ℝ) z = 0
  rw [hR z hz, mul_zero]

theorem lineVec_smul (c : ℝ) (hg : SmallInside g) :
    q.lineVec i (smallInside_smul c hg) = c • q.lineVec i hg := by
  apply Lp.ext
  filter_upwards [lineVec_ae (q := q) (i := i) (smallInside_smul c hg), lineVec_ae (q := q) (i := i) hg,
    Lp.coeFn_smul c (q.lineVec i hg)] with z h₁ h₂ h₃
  rw [h₁, h₃, Pi.smul_apply, h₂, smul_eq_mul]
  change _ * (c * smallLineFun g z) = _
  ring

/-- A smooth function which vanishes off the open outer interval. -/
@[expose] def OuterInside (q : JoinedParams) (g : Smooth) : Prop :=
  g ∈ smallPeriodic ∧ ∀ z : Outer, z.1 ∉ Ioo q.left q.right → (g : Outer → ℝ) z = 0

theorem OuterInside.small (hg : q.OuterInside g) : SmallInside g := by
  refine ⟨hg.1, max |q.left| |q.right|, fun z hz => hg.2 z fun h => ?_⟩
  exact (not_lt.2 (abs_le_max_abs_abs h.1.le h.2.le)) hz

theorem OuterInside.mul_left {a : Smooth} (ha : a ∈ smallPeriodic) (hg : q.OuterInside g) :
    q.OuterInside (a * g) := ⟨mul_mem ha hg.1, fun z hz => by
  change (a : Outer → ℝ) z * (g : Outer → ℝ) z = 0
  rw [hg.2 z hz, mul_zero]⟩

/-- The weighted integral over the outer interval as an integral over the extended interval. -/
theorem integral_outerMeasure_eq_line (hg : q.OuterInside g) :
    ∫ w, (g : Outer → ℝ) w ∂q.outerMeasure i =
      ∫ z, q.basicRho i z.2.2 * smallLineFun g z ∂smallLineMeasure q.S := by
  have hc : Continuous fun z : SmallLine => q.basicRho i z.2.2 * smallLineFun g z :=
    ((q.contDiff_basicRho i).continuous.comp (continuous_subtypeVal.comp
      (continuous_snd.comp continuous_snd))).mul (continuous_smallLineFun hg.1)
  have hi : Integrable (fun z : SmallLine => q.basicRho i z.2.2 * smallLineFun g z)
      ((volume : Measure ℝ).prod (joinedAngularArea q.S • outerTransverseMeasure)) :=
    hc.integrable_of_hasCompactSupport hg.small.hasCompactSupport.mul_left
  rw [← q.integral_outerMeasure i hg.1]
  change _ = ∫ z, q.basicRho i z.2.2 * smallLineFun g z
    ∂(volume : Measure ℝ).prod (joinedAngularArea q.S • outerTransverseMeasure)
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  refine (intervalIntegral.integral_congr fun x _ => ?_).trans
    (intervalIntegral.integral_eq_integral_of_support_subset
      (f := fun x => q.basicRho i z.2 * smallLineFun g (x, z)) fun x hx => ?_)
  · rw [outerWeight_eq_basicRho]
    rfl
  · by_contra h
    refine hx ?_
    change _ * (g : Outer → ℝ) _ = 0
    rw [hg.2 _ fun h' => h (Ioo_subset_Ioc_self h'), mul_zero]

/-- The scalar product of two fields, one of them supported in the outer interval. -/
theorem inner_lineVec (hg : q.OuterInside g) (hh : SmallInside h) :
    ⟪q.lineVec i hg.small, q.lineVec i hh⟫_ℝ =
      ∫ w, (g : Outer → ℝ) w * (h : Outer → ℝ) w ∂q.outerMeasure i := by
  have hgh : q.OuterInside (h * g) := hg.mul_left hh.1
  have h₁ := integral_outerMeasure_eq_line (i := i) hgh
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (h₁.symm.trans (integral_congr_ae
    (Eventually.of_forall fun w => mul_comm _ _)))
  filter_upwards [lineVec_ae (q := q) (i := i) hg.small, lineVec_ae (q := q) (i := i) hh] with z h₂ h₃
  rw [h₂, h₃]
  change (Real.sqrt (q.basicRho i z.2.2) * smallLineFun h z) *
    (Real.sqrt (q.basicRho i z.2.2) * smallLineFun g z) =
      q.basicRho i z.2.2 * (smallLineFun h z * smallLineFun g z)
  have h₄ := Real.mul_self_sqrt (q.basicRho_pos i z.2.2).le
  calc
    _ = (Real.sqrt (q.basicRho i z.2.2) * Real.sqrt (q.basicRho i z.2.2)) *
        (smallLineFun h z * smallLineFun g z) := by ring
    _ = _ := by rw [h₄]

/-- The norm of a field supported in the outer interval is its weighted norm. -/
theorem norm_lineVec (hg : q.OuterInside g) :
    ‖q.lineVec i hg.small‖ = joinedWeightedSeminorm (q.outerMeasure_memLp i) g := by
  have h₁ := inner_lineVec (i := i) hg hg.small
  rw [real_inner_self_eq_norm_sq] at h₁
  have h₂ := joinedWeightedSeminorm_sq (q.outerMeasure_memLp i) g
  refine (pow_left_inj₀ (norm_nonneg _) (apply_nonneg _ _) two_ne_zero).1 (h₁.trans (Eq.trans ?_ h₂.symm))
  exact integral_congr_ae (Eventually.of_forall fun w => (sq _).symm)

/-- The derivatives `∂ₓ` and `∂_Ω` act on the elements as on the functions. -/
theorem flowDeriv_lineVec (hg : SmallInside g) {l : SmallDirection} (hl : l = none ∨ l = some none) :
    flowDeriv (smallOuterFlow q.S q.Ω l).lpFlow 0 (q.lineVec i hg)
      (q.lineVec i (q.small_outerField_inside hg l)) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, ∀ y : UnitSphere,
      ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ Λ := by
    have : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
    have hc : Continuous fun y : UnitSphere => outerLogWeightGradient q.S (q.basicRho i) y := by
      unfold outerLogWeightGradient outerRotationGradient
      have hρ : Continuous fun y : UnitSphere => q.basicRho i (y : Space) :=
        (q.contDiff_basicRho i).continuous.comp continuous_subtypeVal
      refine Continuous.smul (hρ.inv₀
        fun y : UnitSphere => (q.basicRho_pos i (y : Space)).ne') ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij =>
          continuous_const.mul ((contDiff_scaledAngularWord q.S [ij]
            (q.contDiff_basicRho i)).continuous.comp continuous_subtypeVal)))
    obtain ⟨Λ, hΛ⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨Λ, fun y => hΛ y (mem_univ y)⟩
  have h₁ := (q.smallField_smooth (q.contDiff_basicRho i) (q.basicRho_pos i) hΛ hg).jet.first l
  have h₂ : (smallOuterGeometry q.S q.Ω (q.contDiff_basicRho i) (q.basicRho_pos i) hΛ).frame.weight l =
      0 := by
    rcases hl with rfl | rfl
    · exact smallOuterGeometry_central_radial.frame.weight_eq_zero
    · exact smallOuterGeometry_central_phase.frame.weight_eq_zero
  change flowDeriv _ _ _ _ at h₁
  rw [h₂] at h₁
  exact h₁

/-- Multiplication by a smooth coefficient. -/
theorem smallMul_lineVec {c : Smooth} {C : ℝ} (hc : SmallBounded (smallLineFun c) C)
    (hc' : c ∈ smallPeriodic) (hg : SmallInside g) :
    smallMul (smallLineMeasure q.S) hc (q.lineVec i hg) = q.lineVec i (hg.mul_left hc') := by
  apply Lp.ext
  filter_upwards [smallMul_ae hc (q.lineVec i hg), lineVec_ae (q := q) (i := i) hg,
    lineVec_ae (q := q) (i := i) (hg.mul_left hc')] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  change smallLineFun c z * _ = _ * (smallLineFun c z * smallLineFun g z)
  ring

/-- The average of the joined operator is the conjugated average on the elements `√ρ g`. -/
theorem smallUnitWeighted_lineVec {τ : ℝ} (hτ : |τ| ≤ 1) (hg : SmallInside g) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    smallUnitWeighted smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
      (q.contDiff_basicRho i).continuous (q.basicRho_pos i) (q.lineVec i hg) =
        q.lineVec i (hg.outerAverage q.S τ) :=
  smallUnitWeighted_toLp _ _ q.S_pos hτ hg

end JoinedParams

end NLW
