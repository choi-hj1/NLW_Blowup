module

public import NLW.Acoustic.JoinedLinearLineChart
public import NLW.Acoustic.TimeLineOutwardExtTorusJet
public import NLW.Radial.SmallProductPeriod
import all NLW.Acoustic.TimeLineOutwardExtTorusJet
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Periodic functions as functions on the torus

Section 5.1. The smooth functions on the cover have period one in the two angles here; the torus of
the paper has the periods `2 π`. The file identifies the smooth functions on the cover with period
one with the smooth functions on the torus times space: the derivative along `∂_τ = ε⁻¹ Ω · ∂_Θ`
becomes the derivative in the orbit direction `2 π ε⁻¹ Ω`, the spatial derivatives are unchanged,
and the measures agree up to a constant factor.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

local instance joinedLinearLineTorus_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

attribute [local instance] timeLineOutwardExtMeasure_secondCountable

/-- The point of the torus times space with the angles `Θ` of period one. -/
@[expose] noncomputable def lineTorusPoint (y : Cell) : Circle₂ × Space :=
  timeLineOutwardExtCover ((2 * Real.pi) • y.1, y.2)

private theorem two_pi_ne : (2 * Real.pi) ≠ 0 := by positivity

theorem surjective_lineTorusPoint : Surjective lineTorusPoint := fun p => by
  obtain ⟨w, hw⟩ := isOpenQuotientMap_cover.surjective p
  refine ⟨((2 * Real.pi)⁻¹ • w.1, w.2), ?_⟩
  rw [← hw, lineTorusPoint, smul_inv_smul₀ two_pi_ne]

theorem continuous_lineTorusPoint : Continuous lineTorusPoint := by
  have h : Continuous fun y : Cell => ((2 * Real.pi) • y.1, y.2) :=
    (continuous_fst.const_smul (2 * Real.pi)).prodMk continuous_snd
  exact isOpenQuotientMap_cover.continuous.comp h

theorem lineTorusPoint_snd (y : Cell) : (lineTorusPoint y).2 = y.2 := rfl

/-- A representative on the cover of a point of the torus times space. -/
@[expose] noncomputable def lineTorusRep (p : Circle₂ × Space) : Cell :=
  surjInv surjective_lineTorusPoint p

theorem lineTorusPoint_rep (p : Circle₂ × Space) : lineTorusPoint (lineTorusRep p) = p :=
  surjInv_eq surjective_lineTorusPoint p

theorem lineTorusRep_snd (p : Circle₂ × Space) : (lineTorusRep p).2 = p.2 :=
  congrArg Prod.snd (lineTorusPoint_rep p)

private theorem exists_int_of_mk_eq {s t : ℝ}
    (h : ((2 * Real.pi * s : ℝ) : AddCircle (2 * Real.pi)) = ((2 * Real.pi * t : ℝ) :
      AddCircle (2 * Real.pi))) : ∃ n : ℤ, s = t + n := by
  have hz : ((2 * Real.pi * s - 2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  refine ⟨n, mul_left_cancel₀ two_pi_ne ?_⟩
  rw [zsmul_eq_mul] at hn
  linarith

/-- A function of period one in both angles depends only on the point of the torus. -/
theorem line_eq_of_torusPoint_eq {Y : Type*} {g : Cell → Y} (h₀ : Periodic g ((1, 0), 0))
    (h₁ : Periodic g ((0, 1), 0)) {y y' : Cell} (h : lineTorusPoint y = lineTorusPoint y') :
    g y = g y' := by
  obtain ⟨n, hn⟩ := exists_int_of_mk_eq (congrArg (fun p : Circle₂ × Space => p.1.1) h)
  obtain ⟨m, hm⟩ := exists_int_of_mk_eq (congrArg (fun p : Circle₂ × Space => p.1.2) h)
  have h₂ : y.2 = y'.2 := congrArg (fun p : Circle₂ × Space => p.2) h
  have he : y = y' + n • (((1, 0), 0) : Cell) + m • (((0, 1), 0) : Cell) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simpa using hn
    · simpa using hm
    · simpa using h₂
  rw [he, h₁.zsmul m, h₀.zsmul n]

/-- The function on the torus times space of a function on the cover. -/
@[expose] noncomputable def lineTorusFun (g : Ball) (p : Circle₂ × Space) : ℝ :=
  (g : Cell → ℝ) (lineTorusRep p)

theorem line_periodic_fst {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
    Periodic (g : Cell → ℝ) ((1, 0), 0) := fun y => hg 0 y

theorem line_periodic_snd {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
    Periodic (g : Cell → ℝ) ((0, 1), 0) := fun y => hg 1 y

theorem lineTorusFun_point {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) (y : Cell) :
    lineTorusFun g (lineTorusPoint y) = (g : Cell → ℝ) y :=
  line_eq_of_torusPoint_eq (line_periodic_fst hg) (line_periodic_snd hg) (lineTorusPoint_rep _)

theorem lineTorusFun_cover {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) (w : Cell) :
    lineTorusFun g (timeLineOutwardExtCover w) = (g : Cell → ℝ) ((2 * Real.pi)⁻¹ • w.1, w.2) := by
  rw [← lineTorusFun_point hg, lineTorusPoint, smul_inv_smul₀ two_pi_ne]

/-- The function on the torus of a smooth periodic function is smooth. -/
theorem contDiff_lineTorusFun {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
    ContDiff ℝ ∞ (lineTorusFun g ∘ timeLineOutwardExtCover) := by
  have h : lineTorusFun g ∘ timeLineOutwardExtCover =
      (g : Cell → ℝ) ∘ fun w : Cell => ((2 * Real.pi)⁻¹ • w.1, w.2) :=
    funext fun w => lineTorusFun_cover hg w
  rw [h]
  exact (joinedSmoothAlgebra_contDiff g).comp ((contDiff_fst.const_smul _).prodMk
    contDiff_snd)

theorem continuous_lineTorusFun {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
    Continuous (lineTorusFun g) := continuous_of_cover (contDiff_lineTorusFun hg)

/-- Every smooth function on the torus times space comes from a smooth function of period one. -/
theorem exists_lineTorusFun_eq {ψ : Circle₂ × Space → ℝ}
    (hψ : ContDiff ℝ ∞ (ψ ∘ timeLineOutwardExtCover)) :
    ∃ g : Ball, g ∈ joinedLinearBallPeriodic ∧ lineTorusFun g = ψ := by
  have h₁ (n : Fin 2) (y : Cell) :
      lineTorusPoint (y + joinedLinearTorusUnit n) = lineTorusPoint y := by
    have h (r : ℝ) : ((2 * Real.pi * (r + 1) : ℝ) : AddCircle (2 * Real.pi)) =
        ((2 * Real.pi * r : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [mul_add, mul_one, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    fin_cases n
    · refine Prod.ext (Prod.ext (h y.1.1) ?_) (add_zero _)
      exact congrArg (fun r : ℝ => ((2 * Real.pi * r : ℝ) : AddCircle (2 * Real.pi))) (add_zero _)
    · refine Prod.ext (Prod.ext ?_ (h y.1.2)) (add_zero _)
      exact congrArg (fun r : ℝ => ((2 * Real.pi * r : ℝ) : AddCircle (2 * Real.pi))) (add_zero _)
  refine ⟨⟨fun y => ψ (lineTorusPoint y), mem_joinedSmoothAlgebra (hψ.comp
    ((contDiff_fst.const_smul _).prodMk contDiff_snd))⟩, fun n y => congrArg ψ (h₁ n y), ?_⟩
  exact funext fun p => congrArg ψ (lineTorusPoint_rep p)

section Partial

variable (q : JoinedParams) {i : Fin 4}

/-- The orbit direction on the torus with the periods `2 π` of the time direction `ε⁻¹ Ω`. -/
@[expose] noncomputable def JoinedParams.lineDirection : ℝ × ℝ := (2 * Real.pi) • q.ε⁻¹ • q.Ω

/-- The step on the cover in one of the four directions `∂_τ`, `∂_y`. -/
@[expose] noncomputable def JoinedParams.lineStep (i : Fin 4) : Cell :=
  ((spacetimeBasisDirection i).1 • q.ε⁻¹ • q.Ω, (spacetimeBasisDirection i).2)

theorem lineTorusPoint_add_smul (y : Cell) (i : Fin 4) (s : ℝ) :
    lineTorusPoint (y + s • q.lineStep i) =
      timeLineOutwardExtShift q.lineDirection (spacetimeBasisDirection i) s (lineTorusPoint y) := by
  rw [lineTorusPoint, lineTorusPoint, ← cover_shift]
  refine congrArg timeLineOutwardExtCover (Prod.ext ?_ rfl)
  change (2 * Real.pi) • (y.1 + s • ((spacetimeBasisDirection i).1 • q.ε⁻¹ • q.Ω)) =
    (2 * Real.pi) • y.1 + s • ((spacetimeBasisDirection i).1 • (2 * Real.pi) • q.ε⁻¹ • q.Ω)
  rw [smul_add, smul_comm (2 * Real.pi) s, smul_comm (2 * Real.pi) (spacetimeBasisDirection i).1]

theorem linePhys_eq_fderiv (i : Fin 4) (g : Ball) (y : Cell) :
    (q.linePhys i g : Cell → ℝ) y = fderiv ℝ (g : Cell → ℝ) y (q.lineStep i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [JoinedParams.linePhys_zero_apply]
    exact (congrArg (fun w : ℝ × ℝ => fderiv ℝ (g : Cell → ℝ) y (w, 0))
      (one_smul ℝ (q.ε⁻¹ • q.Ω))).symm
  · rw [JoinedParams.linePhys_succ_apply]
    have h : ((spacetimeBasisDirection j.succ).2 : Space) = ballFrame j := by
      rw [spacetimeBasisDirection_succ, ballFrame, EuclideanSpace.basisFun_apply]
      rfl
    exact (congrArg₂ (fun (w : ℝ × ℝ) (u : Space) => fderiv ℝ (g : Cell → ℝ) y (w, u))
      (zero_smul ℝ (q.ε⁻¹ • q.Ω)) h).symm

/-- A smooth function along one of the four directions. -/
theorem hasDerivAt_lineStep (g : Ball) (i : Fin 4) (y : Cell) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (g : Cell → ℝ) (y + s • q.lineStep i))
      ((q.linePhys i g : Cell → ℝ) (y + s • q.lineStep i)) s := by
  have h₁ : HasDerivAt (fun s : ℝ => y + s • q.lineStep i) (q.lineStep i) s := by
    simpa using ((hasDerivAt_id s).smul_const (q.lineStep i)).const_add y
  rw [linePhys_eq_fderiv]
  exact ((joinedSmoothAlgebra_contDiff g).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h₁

/-- A smooth periodic function on the torus along one of the four directions. -/
theorem hasDerivAt_lineTorusShift {g : Ball} (hg : g ∈ joinedLinearBallPeriodic)
    (hg' : q.linePhys i g ∈ joinedLinearBallPeriodic) (p : Circle₂ × Space) (s : ℝ) :
    HasDerivAt (fun s => lineTorusFun g
      (timeLineOutwardExtShift q.lineDirection (spacetimeBasisDirection i) s p))
        (lineTorusFun (q.linePhys i g)
          (timeLineOutwardExtShift q.lineDirection (spacetimeBasisDirection i) s p)) s := by
  have h := hasDerivAt_lineStep q g i (lineTorusRep p) s
  simp only [← lineTorusFun_point hg, ← lineTorusFun_point hg', lineTorusPoint_add_smul,
    lineTorusPoint_rep] at h
  exact h

/-- The derivatives in the four directions on the torus are `∂_τ` and `∂_y` on the cover. -/
theorem timeLineOutwardExtPartial_lineTorusFun {g : Ball} (hg : g ∈ joinedLinearBallPeriodic)
    (hg' : q.linePhys i g ∈ joinedLinearBallPeriodic) :
    timeLineOutwardExtPartial q.lineDirection i (lineTorusFun g) =
      lineTorusFun (q.linePhys i g) := by
  funext p
  have h := (hasDerivAt_lineTorusShift q hg hg' p 0).deriv
  have h₀ : timeLineOutwardExtShift q.lineDirection (spacetimeBasisDirection i) 0 p = p := by
    have h₁ := lineTorusPoint_add_smul q (lineTorusRep p) i 0
    rw [zero_smul, add_zero, lineTorusPoint_rep] at h₁
    exact h₁.symm
  rw [h₀] at h
  exact h

/-- The four physical fields preserve the periodic functions. -/
theorem linePhys_mem_periodic (i : Fin 4) {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
    q.linePhys i g ∈ joinedLinearBallPeriodic := fun n y => by
  rw [linePhys_eq_fderiv, linePhys_eq_fderiv, ← fderiv_comp_add_right]
  exact congrArg (fun f : Cell → ℝ => fderiv ℝ f y (q.lineStep i)) (funext fun y => hg n y)

end Partial

section Volume

/-- The constant of the change of the periods. -/
@[expose] noncomputable def lineTorusConstant : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2)

private theorem map_circle : ((volume : Measure ℝ).restrict (Icc 0 1)).map
    (fun r => ((2 * Real.pi * r : ℝ) : AddCircle (2 * Real.pi))) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume : Measure (AddCircle (2 * Real.pi))) := by
  have hpos : 0 < 2 * Real.pi := by positivity
  have hm : Measurable fun r : ℝ => 2 * Real.pi * r := measurable_const_mul _
  have h₁ : ((volume : Measure ℝ).restrict (Icc 0 1)).map (fun r => 2 * Real.pi * r) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume : Measure ℝ).restrict (Icc 0 (2 * Real.pi)) := by
    have hpre : (fun r : ℝ => 2 * Real.pi * r) ⁻¹' Icc 0 (2 * Real.pi) = Icc 0 1 := by
      ext r
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨(mul_nonneg_iff_of_pos_left hpos).1 h, le_of_mul_le_mul_left (by linarith) hpos⟩
      · rintro ⟨h, h'⟩
        exact ⟨mul_nonneg hpos.le h, by nlinarith⟩
    rw [← hpre, ← Measure.restrict_map hm measurableSet_Icc, Real.map_volume_mul_left hpos.ne',
      Measure.restrict_smul, abs_of_pos (inv_pos.2 hpos)]
  have hmk : Measurable ((↑) : ℝ → AddCircle (2 * Real.pi)) := AddCircle.measurable_mk'
  have h₂ := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq
  rw [zero_add] at h₂
  have h₃ : (fun r : ℝ => ((2 * Real.pi * r : ℝ) : AddCircle (2 * Real.pi))) =
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ fun r => 2 * Real.pi * r := rfl
  rw [h₃, ← Measure.map_map hmk hm, h₁, Measure.map_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, h₂]
  exact hmk.aemeasurable

/-- The image of Lebesgue measure on a period cell times a measure in space. -/
theorem map_lineTorusPoint (ν : Measure Space) [SFinite ν] :
    (smallTorusMeasure.prod ν).map lineTorusPoint =
      lineTorusConstant • (volume : Measure Circle₂).prod ν := by
  have hm : Measurable fun r : ℝ => ((2 * Real.pi * r : ℝ) : AddCircle (2 * Real.pi)) :=
    AddCircle.measurable_mk'.comp (measurable_const_mul _)
  have hT : smallTorusMeasure.map (fun Θ : ℝ × ℝ => (((2 * Real.pi * Θ.1 : ℝ) :
      AddCircle (2 * Real.pi)), ((2 * Real.pi * Θ.2 : ℝ) : AddCircle (2 * Real.pi)))) =
        lineTorusConstant • (volume : Measure Circle₂) := by
    refine (Measure.map_prod_map (volume.restrict (Icc (0 : ℝ) 1)) (volume.restrict (Icc (0 : ℝ) 1))
      hm hm).symm.trans ?_
    rw [map_circle, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (by positivity), ← pow_two]
    rfl
  have h : lineTorusPoint = Prod.map (fun Θ : ℝ × ℝ => (((2 * Real.pi * Θ.1 : ℝ) :
      AddCircle (2 * Real.pi)), ((2 * Real.pi * Θ.2 : ℝ) : AddCircle (2 * Real.pi)))) id := rfl
  have hm₂ : Measurable (fun Θ : ℝ × ℝ => (((2 * Real.pi * Θ.1 : ℝ) :
      AddCircle (2 * Real.pi)), ((2 * Real.pi * Θ.2 : ℝ) : AddCircle (2 * Real.pi)))) :=
    (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  rw [h, ← Measure.map_prod_map _ _ hm₂ measurable_id, hT, Measure.map_id, Measure.prod_smul_left]

theorem lineTorusConstant_ne_zero : lineTorusConstant ≠ 0 :=
  (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem lineTorusConstant_ne_top : lineTorusConstant ≠ ⊤ := ENNReal.ofReal_ne_top

/-- Integration over the torus times space in the coordinates of the period cell. -/
theorem lintegral_lineTorusPoint (ν : Measure Space) [SFinite ν] {F : Circle₂ × Space → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ y, F (lineTorusPoint y) ∂smallTorusMeasure.prod ν =
      lineTorusConstant * ∫⁻ p, F p ∂(volume : Measure Circle₂).prod ν := by
  rw [← lintegral_map hF continuous_lineTorusPoint.measurable, map_lineTorusPoint,
    lintegral_smul_measure, smul_eq_mul]

end Volume

end NLW
