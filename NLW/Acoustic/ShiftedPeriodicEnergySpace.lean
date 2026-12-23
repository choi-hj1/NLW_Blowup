module

public import NLW.Radial.OuterAverage
public import NLW.Acoustic.ShiftedPeriodicWeak
public import NLW.Acoustic.ShiftedNormalRegularity
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Normed.Operator.Extend
import NLW.Acoustic.AcousticTubeLimit
import NLW.Radial.WeakPairing

/-! # The periodic Dirichlet energy space

A field is stored by its value and its first derivatives in prescribed constant
spatial and phase directions. The energy space is the closure of the smooth
core in the product of the corresponding `L²` spaces. In particular one can
use just the phase velocity direction, without putting a transverse phase
derivative into the energy norm.

The paired-energy limit and translation theorems use regularized solutions
with a uniform bound and consistency on smooth tests. They do not construct
those regularizations for the joined physical/auxiliary operator. Smoothness
of coefficient translates, source translates, and smooth-core field
translates is separate from regularity of the weak solution.
-/

public section

open Function MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Angle" => ℝ × ℝ
local notation "Chart" => Angle × Space
local notation "Domain" => OuterTorus × Space

/-- The covering projection in period-one phase coordinates. -/
@[expose] def periodicEnergyCover (z : Chart) : Domain := ((↑z.1.1, ↑z.1.2), z.2)

private theorem isOpenQuotientMap_periodicEnergyCover :
    IsOpenQuotientMap periodicEnergyCover := by
  have h : IsOpenQuotientMap (fun x : ℝ ↦ (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (h.prodMap h).prodMap IsOpenQuotientMap.id

/-- Smooth periodic functions supported away from the outer sphere. -/
@[expose] def periodicDirichletCore (R : ℝ) : Submodule ℝ (Domain → ℝ) where
  carrier := {f | ContDiff ℝ ∞ (f ∘ periodicEnergyCover) ∧
    ∃ r < R, ∀ z : Domain, r ≤ ‖z.2‖ → f z = 0}
  zero_mem' := ⟨contDiff_const, R - 1, by linarith, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨hf, r, hr, hrf⟩ ⟨hg, s, hs, hsg⟩
    exact ⟨hf.add hg, max r s, max_lt hr hs, fun z hz ↦ by
      change f z + g z = 0
      rw [hrf z ((le_max_left ..).trans hz), hsg z ((le_max_right ..).trans hz), add_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf, r, hr, hrf⟩
    exact ⟨hf.const_smul c, r, hr, fun z hz ↦ by
      change c * f z = 0
      rw [hrf z hz, mul_zero]⟩

/-- The `none` slot is the field and each `some` slot is a directional derivative. -/
@[expose] noncomputable def periodicEnergyJet {I : Type*} (d : I → Chart)
    (f : Domain → ℝ) (z : Domain) : Option I → ℝ
  | none => f z
  | some i => deriv (fun t : ℝ ↦ f (z + periodicEnergyCover (t • d i))) 0

private theorem periodicEnergyCover_add (z w : Chart) :
    periodicEnergyCover (z + w) = periodicEnergyCover z + periodicEnergyCover w := by
  simp only [periodicEnergyCover, Prod.fst_add, Prod.snd_add, AddCircle.coe_add, Prod.mk_add_mk]

private theorem periodicEnergyJet_some_cover {I : Type*} (d : I → Chart)
    {f : Domain → ℝ} (hf : Differentiable ℝ (f ∘ periodicEnergyCover)) (z : Chart) (i : I) :
    periodicEnergyJet d f (periodicEnergyCover z) (some i) =
      fderiv ℝ (f ∘ periodicEnergyCover) z (d i) := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • d i) (d i) 0 := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const (d i)).const_add z)
  have hz : HasFDerivAt (f ∘ periodicEnergyCover) (fderiv ℝ (f ∘ periodicEnergyCover) z)
      (z + (0 : ℝ) • d i) := by simpa only [zero_smul, add_zero] using (hf z).hasFDerivAt
  have h := (hz.comp_hasDerivAt 0 hline).deriv
  simpa only [periodicEnergyJet, Function.comp_def, periodicEnergyCover_add, zero_smul, add_zero]
    using h

private theorem continuous_periodicEnergyJet {I : Type*} (d : I → Chart) {f : Domain → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ periodicEnergyCover)) (i : Option I) :
    Continuous (fun z ↦ periodicEnergyJet d f z i) := by
  apply isOpenQuotientMap_periodicEnergyCover.continuous_comp_iff.mp
  cases i with
  | none => exact hf.continuous
  | some i =>
    have he := periodicEnergyJet_some_cover d (hf.differentiable (by simp))
    simpa only [Function.comp_def, he] using
      ((hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := d i)))

/-- Product measure on the phase torus and the closed auxiliary ball. -/
@[expose] noncomputable def periodicEnergyMeasure (R : ℝ) : Measure Domain :=
  outerTorusMeasure.prod (volume.restrict (closedBall (0 : Space) R))

instance (R : ℝ) : IsFiniteMeasure (periodicEnergyMeasure R) := by
  let : IsFiniteMeasure ((volume : Measure Space).restrict (closedBall 0 R)) :=
    ⟨by simpa using (isCompact_closedBall (0 : Space) R).measure_lt_top (μ := volume)⟩
  unfold periodicEnergyMeasure
  infer_instance

theorem memLp_periodicEnergyJet {I : Type*} (d : I → Chart) {R : ℝ}
    (f : periodicDirichletCore R) (i : Option I) :
    MemLp (fun z ↦ periodicEnergyJet d f.val z i) 2 (periodicEnergyMeasure R) := by
  have hc := continuous_periodicEnergyJet d f.property.1 i
  have hk : IsCompact ((univ : Set OuterTorus) ×ˢ closedBall (0 : Space) R) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  apply MemLp.of_bound hc.aestronglyMeasurable C
  have hμ : periodicEnergyMeasure R = (outerTorusMeasure.prod volume).restrict
      (univ ×ˢ closedBall (0 : Space) R) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  rw [hμ]
  exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_closedBall)).mono hC

/-- Hilbert space of square integrable jet slots. -/
abbrev PeriodicEnergySlots (I : Type*) (R : ℝ) :=
  PiLp 2 (fun _ : Option I ↦ Lp ℝ 2 (periodicEnergyMeasure R))

private theorem jet_add {I : Type*} (d : I → Chart) {R : ℝ}
    (f g : periodicDirichletCore R) (i : Option I) (z : Domain) :
    periodicEnergyJet d (f + g).val z i = periodicEnergyJet d f.val z i +
      periodicEnergyJet d g.val z i := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_periodicEnergyCover.surjective z
  cases i with
  | none => rfl
  | some i =>
    have hf := f.property.1.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hg := g.property.1.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [periodicEnergyJet_some_cover d (f := (f + g).val) (hf.add hg), periodicEnergyJet_some_cover d hf,
      periodicEnergyJet_some_cover d hg]
    change fderiv ℝ ((f.val ∘ periodicEnergyCover) + (g.val ∘ periodicEnergyCover)) x (d i) = _
    rw [fderiv_add (hf x) (hg x)]
    rfl

private theorem jet_smul {I : Type*} (d : I → Chart) {R : ℝ}
    (c : ℝ) (f : periodicDirichletCore R) (i : Option I) (z : Domain) :
    periodicEnergyJet d (c • f).val z i = c • periodicEnergyJet d f.val z i := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_periodicEnergyCover.surjective z
  cases i with
  | none => rfl
  | some i =>
    have hf := f.property.1.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [periodicEnergyJet_some_cover d (f := (c • f).val) (hf.const_smul c), periodicEnergyJet_some_cover d hf]
    change fderiv ℝ (c • (f.val ∘ periodicEnergyCover)) x (d i) = _
    rw [fderiv_const_smul (hf x)]
    rfl

/-- The smooth core embedded as its square-integrable first jet. -/
@[expose] noncomputable def periodicDirichletJet {I : Type*} [Fintype I] (d : I → Chart) (R : ℝ) :
    periodicDirichletCore R →ₗ[ℝ] PeriodicEnergySlots I R where
  toFun f := WithLp.toLp 2 fun i ↦ (memLp_periodicEnergyJet d f i).toLp _
  map_add' f g := by
    apply PiLp.ext
    intro i
    change (memLp_periodicEnergyJet d (f + g) i).toLp _ =
      (memLp_periodicEnergyJet d f i).toLp _ + (memLp_periodicEnergyJet d g i).toLp _
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall (jet_add d f g i))
  map_smul' c f := by
    apply PiLp.ext
    intro i
    change (memLp_periodicEnergyJet d (c • f) i).toLp _ =
      c • (memLp_periodicEnergyJet d f i).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall (jet_smul d c f i))

/-- Energy closure of the double-periodic smooth Dirichlet core (Proposition 5.3). -/
@[expose] noncomputable def periodicDirichletEnergy {I : Type*} [Fintype I]
    (d : I → Chart) (R : ℝ) : Submodule ℝ (PeriodicEnergySlots I R) :=
  (periodicDirichletJet d R).range.topologicalClosure

instance {I : Type*} [Fintype I] (d : I → Chart) (R : ℝ) :
    CompleteSpace (periodicDirichletEnergy d R) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

section Translation

/-- Phase translation, leaving the spatial variable fixed. -/
@[expose] def periodicEnergyShift (θ : OuterTorus) (z : Domain) : Domain := (z.1 + θ, z.2)

theorem measurePreserving_periodicEnergyShift (R : ℝ) (θ : OuterTorus) :
    MeasurePreserving (periodicEnergyShift θ) (periodicEnergyMeasure R) (periodicEnergyMeasure R) :=
  ((measurePreserving_add_right (volume : Measure UnitAddCircle) θ.1).prod
    (measurePreserving_add_right (volume : Measure UnitAddCircle) θ.2)).prod
      (MeasurePreserving.id _)

private noncomputable def translateCore {R : ℝ} (θ : OuterTorus) (f : periodicDirichletCore R) :
    periodicDirichletCore R := by
  refine ⟨f.val ∘ periodicEnergyShift θ, ?_⟩
  obtain ⟨a, ha⟩ := isOpenQuotientMap_periodicEnergyCover.surjective (θ, (0 : Space))
  have he : (f.val ∘ periodicEnergyShift θ) ∘ periodicEnergyCover =
      fun z ↦ (f.val ∘ periodicEnergyCover) (z + a) := by
    funext z
    simp only [Function.comp_apply, periodicEnergyCover_add, ha, periodicEnergyShift]
    apply congrArg f.val
    exact Prod.ext rfl (add_zero _).symm
  refine ⟨he ▸ f.property.1.comp (contDiff_id.add contDiff_const), ?_⟩
  obtain ⟨r, hr, hf⟩ := f.property.2
  exact ⟨r, hr, fun z hz ↦ hf (periodicEnergyShift θ z) hz⟩

private theorem jet_translateCore {I : Type*} (d : I → Chart) {R : ℝ}
    (θ : OuterTorus) (f : periodicDirichletCore R) (i : Option I) (z : Domain) :
    periodicEnergyJet d (translateCore θ f).val z i =
      periodicEnergyJet d f.val (periodicEnergyShift θ z) i := by
  cases i with
  | none => rfl
  | some i =>
    simp only [periodicEnergyJet]
    congr 1
    funext t
    change f.val (periodicEnergyShift θ (z + periodicEnergyCover (t • d i))) =
      f.val (periodicEnergyShift θ z + periodicEnergyCover (t • d i))
    apply congrArg f.val
    apply Prod.ext
    · change (z.1 + (periodicEnergyCover (t • d i)).1) + θ =
        (z.1 + θ) + (periodicEnergyCover (t • d i)).1
      exact add_right_comm ..
    · rfl

/-- Componentwise phase pullback on `L²` jet slots. -/
@[expose] noncomputable def periodicEnergySlotTranslate {I : Type*} [Fintype I]
    (R : ℝ) (θ : OuterTorus) : PeriodicEnergySlots I R →ₗᵢ[ℝ] PeriodicEnergySlots I R where
  toFun u := WithLp.toLp 2 fun i ↦ Lp.compMeasurePreserving (periodicEnergyShift θ)
    (measurePreserving_periodicEnergyShift R θ) (u i)
  map_add' u v := PiLp.ext fun i ↦ map_add (Lp.compMeasurePreserving _ _) (u i) (v i)
  map_smul' c u := PiLp.ext fun i ↦ map_smul (Lp.compMeasurePreservingₗ ℝ _ _) c (u i)
  norm_map' u := by
    change ‖WithLp.toLp 2 (fun i ↦ Lp.compMeasurePreserving _
      (measurePreserving_periodicEnergyShift R θ) (u i))‖ = ‖u‖
    simp only [PiLp.norm_eq_of_L2, Lp.norm_compMeasurePreserving]

private theorem slotTranslate_neg {I : Type*} [Fintype I] (R : ℝ) (θ : OuterTorus)
    (u : PeriodicEnergySlots I R) :
    periodicEnergySlotTranslate R (-θ) (periodicEnergySlotTranslate R θ u) = u := by
  apply PiLp.ext
  intro i
  change Lp.compMeasurePreserving _ (measurePreserving_periodicEnergyShift R (-θ))
    (Lp.compMeasurePreserving _ (measurePreserving_periodicEnergyShift R θ) (u i)) = u i
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : periodicEnergyShift θ ∘ periodicEnergyShift (-θ) = id := by
    funext z
    simp [periodicEnergyShift, add_assoc]
  have hh (g : Domain → Domain) (hg : g = id)
      (hm : MeasurePreserving g (periodicEnergyMeasure R) (periodicEnergyMeasure R)) :
      Lp.compMeasurePreserving g hm (u i) = u i := by
    subst g
    exact Lp.compMeasurePreserving_id_apply (u i)
  exact hh _ he _

private theorem slotTranslate_jet {I : Type*} [Fintype I] (d : I → Chart) {R : ℝ}
    (θ : OuterTorus) (f : periodicDirichletCore R) :
    periodicEnergySlotTranslate R θ (periodicDirichletJet d R f) =
      periodicDirichletJet d R (translateCore θ f) := by
  apply PiLp.ext
  intro i
  change Lp.compMeasurePreserving _ (measurePreserving_periodicEnergyShift R θ)
    ((memLp_periodicEnergyJet d f i).toLp _) =
      (memLp_periodicEnergyJet d (translateCore θ f) i).toLp _
  rw [Lp.toLp_compMeasurePreserving]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ (jet_translateCore d θ f i z).symm)

theorem slotTranslate_mem_periodicDirichletEnergy {I : Type*} [Fintype I] (d : I → Chart)
    {R : ℝ} (θ : OuterTorus) {u : PeriodicEnergySlots I R} (hu : u ∈ periodicDirichletEnergy d R) :
    periodicEnergySlotTranslate R θ u ∈ periodicDirichletEnergy d R := by
  apply map_mem_closure (periodicEnergySlotTranslate R θ).continuous hu
  rintro _ ⟨f, rfl⟩
  rw [slotTranslate_jet]
  exact ⟨translateCore θ f, rfl⟩

/-- Angle translations are linear isometric automorphisms of the Dirichlet energy closure. -/
noncomputable def periodicDirichletTranslate {I : Type*} [Fintype I] (d : I → Chart)
    (R : ℝ) (θ : OuterTorus) : periodicDirichletEnergy d R ≃ₗᵢ[ℝ] periodicDirichletEnergy d R where
  toFun u := ⟨periodicEnergySlotTranslate R θ u.val,
    slotTranslate_mem_periodicDirichletEnergy d θ u.property⟩
  invFun u := ⟨periodicEnergySlotTranslate R (-θ) u.val,
    slotTranslate_mem_periodicDirichletEnergy d (-θ) u.property⟩
  left_inv u := Subtype.ext (slotTranslate_neg R θ u.val)
  right_inv u := Subtype.ext (by simpa only [neg_neg] using slotTranslate_neg R (-θ) u.val)
  map_add' u v := Subtype.ext ((periodicEnergySlotTranslate R θ).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((periodicEnergySlotTranslate R θ).map_smul c u.val)
  norm_map' u := (periodicEnergySlotTranslate R θ).norm_map u.val

/-- Period-one angle pullback in covering coordinates. -/
noncomputable def periodicDirichletAngleTranslate {I : Type*} [Fintype I] (d : I → Chart)
    (R : ℝ) (η : Angle) : periodicDirichletEnergy d R ≃ₗᵢ[ℝ] periodicDirichletEnergy d R :=
  periodicDirichletTranslate d R (periodicEnergyCover (η, 0)).1

theorem periodicDirichletAngleTranslate_periodic₁ {I : Type*} [Fintype I] (d : I → Chart)
    (R : ℝ) : Periodic (periodicDirichletAngleTranslate d R) (1, 0) := by
  intro η
  have h : (periodicEnergyCover (η + (1, 0), 0)).1 = (periodicEnergyCover (η, 0)).1 := by
    change (((↑(η.1 + 1) : UnitAddCircle), (↑(η.2 + 0) : UnitAddCircle))) = _
    simp [periodicEnergyCover]
  unfold periodicDirichletAngleTranslate
  rw [h]

theorem periodicDirichletAngleTranslate_periodic₂ {I : Type*} [Fintype I] (d : I → Chart)
    (R : ℝ) : Periodic (periodicDirichletAngleTranslate d R) (0, 1) := by
  intro η
  have h : (periodicEnergyCover (η + (0, 1), 0)).1 = (periodicEnergyCover (η, 0)).1 := by
    change (((↑(η.1 + 0) : UnitAddCircle), (↑(η.2 + 1) : UnitAddCircle))) = _
    simp [periodicEnergyCover]
  unfold periodicDirichletAngleTranslate
  rw [h]

end Translation

section SmoothCoefficients

variable {K E Y F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def evalDerivative (B : C(K, E →L[ℝ] F)) : E →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun k ↦ B k w, B.continuous.clm_apply continuous_const⟩
      map_add' := fun w₁ w₂ ↦ ContinuousMap.ext fun k ↦ (B k).map_add w₁ w₂
      map_smul' := fun a w ↦ ContinuousMap.ext fun k ↦ (B k).map_smul a w }
    ‖B‖ fun w ↦ by
      change ‖(⟨fun k ↦ B k w, B.continuous.clm_apply continuous_const⟩ : C(K, F))‖ ≤ ‖B‖ * ‖w‖
      exact (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg B) (norm_nonneg w))).2
        (fun k ↦ ((B k).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (B.norm_coe_le_norm k) (norm_nonneg w)))

private theorem hasFDerivAt_curry (g : C(E × K, F)) (D : C(E × K, E →L[ℝ] F))
    (hD : ∀ x k, HasFDerivAt (fun y ↦ g (y, k)) (D (x, k)) x) (x : E) :
    HasFDerivAt g.curry (evalDerivative (D.curry x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hDc : ContinuousAt (fun y : E ↦ D.curry y) x := D.curry.continuous.continuousAt
  have hsub : ContinuousAt (fun y : E ↦ D.curry y - D.curry x) x :=
    hDc.sub continuousAt_const
  have hcont : ContinuousAt (fun y : E ↦ ‖D.curry y - D.curry x‖) x :=
    (continuous_norm (E := C(K, E →L[ℝ] F))).continuousAt.comp hsub
  have hcx : ‖D.curry x - D.curry x‖ < c := by
    rw [sub_self]
    change ‖(0 : C(K, E →L[ℝ] F))‖ < c
    exact (norm_zero (E := C(K, E →L[ℝ] F))) ▸ hc
  have hnear : ∀ᶠ y in 𝓝 x, ‖D.curry y - D.curry x‖ < c :=
    hcont.eventually_lt continuousAt_const hcx
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hnear
  filter_upwards [ball_mem_nhds (0 : E) hr] with w hw
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2
  intro k
  have hbound (y : E) (hy : y ∈ ball x r) : ‖D (y, k) - D (x, k)‖ ≤ c := by
    refine ((D.curry y - D.curry x).norm_coe_le_norm k).trans ?_
    exact (hb hy).le
  have hw' : x + w ∈ ball x r := by simpa [mem_ball, dist_eq_norm] using hw
  have hd (y : E) (hy : y ∈ ball x r) :
      HasFDerivWithinAt (fun y ↦ g (y, k) - D (x, k) (y - x))
        (D (y, k) - D (x, k)) (ball x r) y :=
    by
      have hh := ((D (x, k)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub (hasFDerivAt_const x y)))
      have he : (fun y ↦ g (y, k) - D (x, k) (y - x)) =
          ((fun y ↦ g (y, k)) - ⇑(D (x, k)) ∘ (id - fun _ ↦ x)) := rfl
      rw [he]
      simpa only [sub_zero, ContinuousLinearMap.comp_id] using
        ((hD y k).sub hh).hasFDerivWithinAt (s := ball x r)
  have h := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbound
    (mem_ball_self hr) hw'
  change ‖g (x + w, k) - g (x, k) - D (x, k) w‖ ≤ c * ‖w‖
  simpa only [add_sub_cancel_left, sub_self, map_zero, sub_zero, sub_right_comm] using h

/-- A jointly smooth coefficient, sampled at points of a compact chart, is
smooth into the sup-norm space. This makes the uniformity in the sample
variable explicit before passing to an essential-supremum norm. -/
theorem contDiff_compactSamples (ι : C(K, Y)) {n : ℕ}
    {a : Angle × Y → F} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (⟨fun p : Angle × K ↦ a (p.1, ι p.2),
      ha.continuous.comp (continuous_fst.prodMk (ι.continuous.comp continuous_snd))⟩ :
        C(Angle × K, F)).curry := by
  induction n generalizing a with
  | zero => exact contDiff_zero.mpr (ContinuousMap.continuous _)
  | succ n ih =>
    let g : C(Angle × K, F) := ⟨fun p ↦ a (p.1, ι p.2),
      ha.continuous.comp (continuous_fst.prodMk (ι.continuous.comp continuous_snd))⟩
    let L : Angle →L[ℝ] Angle × Y := (ContinuousLinearMap.id ℝ Angle).prod 0
    have ha' : ContDiff ℝ (n + 1 : WithTop ℕ∞) a := by exact_mod_cast ha
    let D : C(Angle × K, Angle →L[ℝ] F) := ⟨fun p ↦ (fderiv ℝ a (p.1, ι p.2)).comp L,
      ((ha'.continuous_fderiv (by simp)).comp
        (continuous_fst.prodMk (ι.continuous.comp continuous_snd))).clm_comp continuous_const⟩
    have hd (x : Angle) (k : K) : HasFDerivAt (fun y ↦ g (y, k)) (D (x, k)) x := by
      exact ((ha'.differentiable (by simp) (x, ι k)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (ι k) x)))
    have hh (x : Angle) := hasFDerivAt_curry g D hd x
    change ContDiff ℝ (↑(n + 1) : WithTop ℕ∞) g.curry
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hh x).differentiableAt, by simp, ?_⟩
    have hw (w : Angle) : ContDiff ℝ n (fun x ↦ fderiv ℝ g.curry x w) := by
      let b : Angle × Y → F := fun z ↦ fderiv ℝ a z (w, 0)
      have hb : ContDiff ℝ n b := (ha'.fderiv_right le_rfl).clm_apply contDiff_const
      let gb : C(Angle × K, F) := ⟨fun z ↦ b (z.1, ι z.2),
        hb.continuous.comp (continuous_fst.prodMk (ι.continuous.comp continuous_snd))⟩
      have he : (fun x ↦ fderiv ℝ g.curry x w) = ⇑gb.curry := by
        funext x
        rw [(hh x).fderiv]
        rfl
      rw [he]
      exact ih hb
    let p := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Angle (C(K, F)) (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let q := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Angle (C(K, F)) (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have he : fderiv ℝ g.curry = fun x ↦
        p (fderiv ℝ g.curry x (1, 0)) + q (fderiv ℝ g.curry x (0, 1)) := by
      funext x
      apply ContinuousLinearMap.ext
      intro w
      symm
      change w.1 • fderiv ℝ g.curry x (1, 0) + w.2 • fderiv ℝ g.curry x (0, 1) = _
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      exact Prod.ext (by simp) (by simp)
    rw [he]
    exact (p.contDiff.comp (hw (1, 0))).add (q.contDiff.comp (hw (0, 1)))

/-- Smoothness persists after sampling in a compact chart and viewing the
coefficient as an `L∞` function of the physical variable. The sampling map
is measure-preserving for the chosen sample measure (e.g. its pushforward). -/
theorem contDiff_compactSamples_Lp [MeasurableSpace K] [BorelSpace K] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure K} [IsFiniteMeasure ν]
    {s : X → K} (hs : MeasurePreserving s μ ν) (ι : C(K, Y)) {n : ℕ}
    {a : Angle × Y → ℝ} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n fun x ↦ Lp.compMeasurePreserving s hs
      (ContinuousMap.toLp p ν ℝ (⟨fun k ↦ a (x, ι k),
        ha.continuous.comp (continuous_const.prodMk ι.continuous)⟩ : C(K, ℝ))) := by
  exact (Lp.compMeasurePreservingₗᵢ ℝ s hs).toContinuousLinearMap.contDiff.comp
    ((ContinuousMap.toLp p ν ℝ).contDiff.comp (contDiff_compactSamples ι ha))

/-- The essential-supremum case of smooth compact sampling. -/
theorem contDiff_compactSamples_Linfty [MeasurableSpace K] [BorelSpace K]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : Measure K} [IsFiniteMeasure ν]
    {s : X → K} (hs : MeasurePreserving s μ ν) (ι : C(K, Y)) {n : ℕ}
    {a : Angle × Y → ℝ} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n fun x ↦ Lp.compMeasurePreserving s hs
      (ContinuousMap.toLp ∞ ν ℝ (⟨fun k ↦ a (x, ι k),
        ha.continuous.comp (continuous_const.prodMk ι.continuous)⟩ : C(K, ℝ))) :=
  contDiff_compactSamples_Lp ∞ hs ι ha

end SmoothCoefficients

section FundamentalCell

/-- Compact real representatives for the two phase circles and the spatial ball. -/
abbrev PeriodicEnergyCell (R : ℝ) :=
  (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × closedBall (0 : Space) R

instance (R : ℝ) : CompactSpace (PeriodicEnergyCell R) := by
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace (closedBall (0 : Space) R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  infer_instance

/-- Inclusion of the closed fundamental cell into the covering chart. -/
def periodicEnergyCellInclusion (R : ℝ) : C(PeriodicEnergyCell R, Chart) :=
  ⟨fun z ↦ ((z.1.1.val, z.1.2.val), z.2.val),
    ((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_subtypeVal.comp continuous_snd)⟩

private noncomputable def phaseRepresentative (θ : UnitAddCircle) : Icc (0 : ℝ) 1 :=
  let t := AddCircle.measurableEquivIco 1 0 θ
  ⟨t.val, ⟨t.property.1, (by simpa using t.property.2.le)⟩⟩

private theorem measurable_phaseRepresentative : Measurable phaseRepresentative :=
  (measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable).subtype_mk

private theorem coe_phaseRepresentative (θ : UnitAddCircle) :
    (↑(phaseRepresentative θ).val : UnitAddCircle) = θ :=
  (AddCircle.measurableEquivIco 1 0).symm_apply_apply θ

/-- Use half-open phase representatives, and an arbitrary value off the ball
where the restricted measure is zero. -/
noncomputable def periodicEnergySample (R : ℝ) (hR : 0 ≤ R) (z : Domain) : PeriodicEnergyCell R := by
  classical
  exact ((phaseRepresentative z.1.1, phaseRepresentative z.1.2),
    ⟨if z.2 ∈ closedBall (0 : Space) R then z.2 else 0, by
      split
      · assumption
      · exact mem_closedBall_self hR⟩)

theorem measurable_periodicEnergySample (R : ℝ) (hR : 0 ≤ R) :
    Measurable (periodicEnergySample R hR) := by
  classical
  exact ((measurable_phaseRepresentative.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_phaseRepresentative.comp (measurable_snd.comp measurable_fst))).prodMk
      ((measurable_snd.ite (measurable_snd measurableSet_closedBall) measurable_const).subtype_mk)

private theorem periodicEnergySample_cover_ae (R : ℝ) (hR : 0 ≤ R) :
    (fun z ↦ periodicEnergyCover (periodicEnergyCellInclusion R (periodicEnergySample R hR z)))
      =ᵐ[periodicEnergyMeasure R] id := by
  classical
  have hμ : periodicEnergyMeasure R = (outerTorusMeasure.prod volume).restrict
      (univ ×ˢ closedBall (0 : Space) R) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  rw [hμ]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_closedBall)] with z hz
  change ((↑(phaseRepresentative z.1.1).val, ↑(phaseRepresentative z.1.2).val),
    if z.2 ∈ closedBall (0 : Space) R then z.2 else 0) = z
  rw [coe_phaseRepresentative, coe_phaseRepresentative, ite_eq_left hz.2]

/-- The `L∞` realization of a continuous periodic coefficient. -/
noncomputable def periodicEnergyToLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (R : ℝ) (hR : 0 ≤ R) (a : C(Domain, ℝ)) :
    Lp ℝ p (periodicEnergyMeasure R) :=
  let s := periodicEnergySample R hR
  let ν := (periodicEnergyMeasure R).map s
  have hs : MeasurePreserving s (periodicEnergyMeasure R) ν :=
    ⟨measurable_periodicEnergySample R hR, rfl⟩
  Lp.compMeasurePreserving s hs (ContinuousMap.toLp p ν ℝ
    (a.comp ⟨periodicEnergyCover ∘ periodicEnergyCellInclusion R,
      isOpenQuotientMap_periodicEnergyCover.continuous.comp (periodicEnergyCellInclusion R).continuous⟩))

theorem coe_periodicEnergyToLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (R : ℝ) (hR : 0 ≤ R) (a : C(Domain, ℝ)) :
    periodicEnergyToLp p R hR a =ᵐ[periodicEnergyMeasure R] a := by
  let s := periodicEnergySample R hR
  let ν := (periodicEnergyMeasure R).map s
  have hs : MeasurePreserving s (periodicEnergyMeasure R) ν :=
    ⟨measurable_periodicEnergySample R hR, rfl⟩
  let b : C(PeriodicEnergyCell R, ℝ) := a.comp
    ⟨periodicEnergyCover ∘ periodicEnergyCellInclusion R,
      isOpenQuotientMap_periodicEnergyCover.continuous.comp (periodicEnergyCellInclusion R).continuous⟩
  change Lp.compMeasurePreserving _ hs (ContinuousMap.toLp p ν ℝ b) =ᵐ[_] _
  filter_upwards [Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp p ν ℝ b) hs,
    hs.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp ν (𝕜 := ℝ) (p := p) b),
    periodicEnergySample_cover_ae R hR] with z hz hb hc
  rw [hz, Function.comp_apply, hb]
  exact congrArg a hc

/-- The `L∞` realization of a continuous periodic coefficient. -/
noncomputable abbrev periodicEnergyCoefficient := periodicEnergyToLp ∞

theorem coe_periodicEnergyCoefficient (R : ℝ) (hR : 0 ≤ R) (a : C(Domain, ℝ)) :
    periodicEnergyCoefficient R hR a =ᵐ[periodicEnergyMeasure R] a :=
  coe_periodicEnergyToLp ∞ R hR a

/-- Smooth phase translates in the `Lᵖ` norm (Section 6.5, Theorem 3(i)). This treats both `L²`
sources and `L∞` coefficients using the real cover. -/
theorem contDiff_periodicEnergyToLp_translate (p : ℝ≥0∞) [Fact (1 ≤ p)] (R : ℝ) (hR : 0 ≤ R)
    {n : ℕ} (a : C(Domain, ℝ)) (ha : ContDiff ℝ n (a ∘ periodicEnergyCover)) :
    ContDiff ℝ n fun η : Angle ↦ Lp.compMeasurePreserving _
      (measurePreserving_periodicEnergyShift R (periodicEnergyCover (η, 0)).1)
      (periodicEnergyToLp p R hR a) := by
  let s := periodicEnergySample R hR
  let ν := (periodicEnergyMeasure R).map s
  have hs : MeasurePreserving s (periodicEnergyMeasure R) ν :=
    ⟨measurable_periodicEnergySample R hR, rfl⟩
  let b : Angle × Chart → ℝ := fun p ↦ a (periodicEnergyCover (p.2 + (p.1, 0)))
  have hb : ContDiff ℝ n b := ha.comp (contDiff_snd.add (contDiff_fst.prodMk contDiff_const))
  have hh := contDiff_compactSamples_Lp p hs (periodicEnergyCellInclusion R) hb
  have he : ∀ η : Angle, Lp.compMeasurePreserving _
      (measurePreserving_periodicEnergyShift R (periodicEnergyCover (η, 0)).1)
      (periodicEnergyToLp p R hR a) = Lp.compMeasurePreserving _ hs
        (ContinuousMap.toLp p ν ℝ (⟨fun k ↦ b (η, periodicEnergyCellInclusion R k),
          hb.continuous.comp (continuous_const.prodMk (periodicEnergyCellInclusion R).continuous)⟩ :
          C(PeriodicEnergyCell R, ℝ))) := by
    intro η
    let T := periodicEnergyShift (periodicEnergyCover (η, 0)).1
    let hT := measurePreserving_periodicEnergyShift R (periodicEnergyCover (η, 0)).1
    let B : C(PeriodicEnergyCell R, ℝ) := ⟨fun k ↦ b (η, periodicEnergyCellInclusion R k),
      hb.continuous.comp (continuous_const.prodMk (periodicEnergyCellInclusion R).continuous)⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (periodicEnergyToLp p R hR a) hT,
      hT.quasiMeasurePreserving.ae (coe_periodicEnergyToLp p R hR a),
      Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp p ν ℝ B) hs,
      hs.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp ν (𝕜 := ℝ) (p := p) B),
      periodicEnergySample_cover_ae R hR] with z hz₁ hz₂ hz₃ hz₄ hz₅
    change _ = (Lp.compMeasurePreserving s hs (ContinuousMap.toLp p ν ℝ B)) z
    rw [hz₁, hz₃, Function.comp_apply, Function.comp_apply, hz₂, hz₄]
    change a (T z) = a (periodicEnergyCover (periodicEnergyCellInclusion R (s z) + (η, 0)))
    rw [periodicEnergyCover_add, hz₅]
    exact congrArg a (Prod.ext rfl (add_zero _).symm)
  simp_rw [he]
  exact hh

theorem contDiff_periodicEnergyCoefficient_translate (R : ℝ) (hR : 0 ≤ R)
    {n : ℕ} (a : C(Domain, ℝ)) (ha : ContDiff ℝ n (a ∘ periodicEnergyCover)) :
    ContDiff ℝ n fun η : Angle ↦ Lp.compMeasurePreserving _
      (measurePreserving_periodicEnergyShift R (periodicEnergyCover (η, 0)).1)
      (periodicEnergyCoefficient R hR a) :=
  contDiff_periodicEnergyToLp_translate ∞ R hR a ha

end FundamentalCell

section BoundedLifting

open scoped InnerProductSpace

variable {U F S : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- A pointwise bounded solvability estimate gives a bounded linear solver
by projection off the homogeneous kernel. This does not ask for solvability on
the whole residual space or for coercivity of a diagonal pairing. -/
theorem exists_boundedLinearSolver_of_solvable (P : U →L[ℝ] F) (J : S →L[ℝ] F)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ f, ∃ u, ‖u‖ ≤ M * ‖f‖ ∧ P u = J f) :
    ∃ G : S →L[ℝ] U, ‖G‖ ≤ M ∧ P.comp G = J := by
  let K := P.ker
  have : CompleteSpace K := P.isClosed_ker.completeSpace_coe
  have huniq {u v : U} (hu : u ∈ Kᗮ) (hv : v ∈ Kᗮ) (he : P u = P v) : u = v := by
    have hk : u - v ∈ K := by
      change P (u - v) = 0
      rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      ((K.mem_orthogonal (u - v)).mp (Kᗮ.sub_mem hu hv) _ hk))
  choose u hnu he using h
  let v (f : S) : U := Kᗮ.starProjection (u f)
  have hmem (f : S) : v f ∈ Kᗮ := Kᗮ.starProjection_apply_mem _
  have hPv (f : S) : P (v f) = J f := by
    have hh : u f - v f ∈ K := by
      rw [← K.orthogonal_orthogonal]
      exact Kᗮ.sub_starProjection_mem_orthogonal _
    change P (u f - v f) = 0 at hh
    rw [map_sub, he f] at hh
    exact (sub_eq_zero.mp hh).symm
  let L : S →ₗ[ℝ] U :=
    { toFun := v
      map_add' := fun f g ↦ huniq (hmem _) (Kᗮ.add_mem (hmem f) (hmem g)) (by
        rw [hPv, map_add J, map_add P, hPv, hPv])
      map_smul' := fun c f ↦ huniq (hmem _) (Kᗮ.smul_mem c (hmem f)) (by
        rw [hPv, RingHom.id_apply, map_smul J, map_smul P, hPv]) }
  have hL (f : S) : ‖L f‖ ≤ M * ‖f‖ := (Kᗮ.norm_starProjection_apply_le (u f)).trans (hnu f)
  refine ⟨L.mkContinuous M hL, LinearMap.mkContinuous_norm_le _ hM _, ?_⟩
  exact ContinuousLinearMap.ext hPv

end BoundedLifting

section Form

variable {I : Type*} [Fintype I] (d : I → Chart) (R : ℝ)

local notation "V" => (periodicDirichletEnergy d R : Type _)
noncomputable section
example : InnerProductSpace ℝ V := inferInstance

local instance shiftedPeriodicEnergySpaceInst1 : NormedAddCommGroup V := inferInstance
local instance shiftedPeriodicEnergySpaceInst2 : NormedSpace ℝ V := inferInstance
local instance shiftedPeriodicEnergySpaceInst3 : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance shiftedPeriodicEnergySpaceInst4 : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance

local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R)
local notation "S∞" => Lp ℝ ∞ (periodicEnergyMeasure R)

/-- A coefficient matrix for form terms pairing two first jet slots. For the
usual divergence convention the principal block is the negative flux matrix,
and the terms testing against the value belong to the `none` column. -/
abbrev PeriodicEnergyCoefficients (I : Type*) (R : ℝ) :=
  Option I → Option I → Lp ℝ ∞ (periodicEnergyMeasure R)

/-- The continuous projection onto one jet slot. -/
noncomputable def periodicEnergyProj (i : Option I) : V →L[ℝ] S₂ :=
  (PiLp.proj (𝕜 := ℝ) 2 _ i).comp (periodicDirichletEnergy d R).subtypeL

/-- A single form entry, depending continuously and linearly on its coefficient. -/
noncomputable def periodicEnergyFormEntry (i j : Option I) : S∞ →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL (periodicEnergyMeasure R) ∞ 2 2
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (periodicEnergyMeasure R) 2 2
  let Q := (P.precompR V).flip (periodicEnergyProj d R j)
  (ContinuousLinearMap.compL ℝ V S₂ (V →L[ℝ] ℝ) Q).comp
    (((ContinuousLinearMap.compL ℝ V S₂ S₂).flip (periodicEnergyProj d R i)).comp M)

theorem periodicEnergyFormEntry_apply (i j : Option I) (a : S∞) (u v : V) :
    periodicEnergyFormEntry d R i j a u v =
      ∫ z, a z * (u.val i) z * (v.val j) z ∂periodicEnergyMeasure R := by
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing (periodicEnergyMeasure R) 2 2
    ((ContinuousLinearMap.mul ℝ ℝ).holder 2 a (u.val i)) (v.val j) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) a (u.val i)] with z hz
  change ((ContinuousLinearMap.mul ℝ ℝ).holder 2 a (u.val i)) z * (v.val j) z = _
  rw [hz]
  rfl

/-- The bounded bilinear form of a divergence-form coefficient array. This map
is continuous linear in the `L∞` coefficients, in operator norm. -/
noncomputable def periodicEnergyForm : PeriodicEnergyCoefficients I R →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  ∑ i, ∑ j, (periodicEnergyFormEntry d R i j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option I ↦ S∞) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option I ↦ Option I → S∞) i))

theorem periodicEnergyForm_apply (A : PeriodicEnergyCoefficients I R) (u v : V) :
    periodicEnergyForm d R A u v =
      ∑ i, ∑ j, ∫ z, A i j z * (u.val i) z * (v.val j) z ∂periodicEnergyMeasure R := by
  simp only [periodicEnergyForm, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, periodicEnergyFormEntry_apply]

/-- Pull back all coefficients by the same phase translation as the fields. -/
@[expose] noncomputable def periodicEnergyCoefficientTranslate (θ : OuterTorus)
    (A : PeriodicEnergyCoefficients I R) : PeriodicEnergyCoefficients I R :=
  fun i j ↦ Lp.compMeasurePreserving _ (measurePreserving_periodicEnergyShift R θ) (A i j)

private def periodicEnergyShiftEquiv (θ : OuterTorus) : Domain ≃ᵐ Domain where
  toFun := periodicEnergyShift θ
  invFun := periodicEnergyShift (-θ)
  left_inv z := by simp [periodicEnergyShift, add_assoc]
  right_inv z := by simp [periodicEnergyShift, add_assoc]
  measurable_toFun := (measurePreserving_periodicEnergyShift 1 θ).measurable
  measurable_invFun := (measurePreserving_periodicEnergyShift 1 (-θ)).measurable

/-- Change of variables for the full form, on the energy closure (Section 6.5, Theorem 3(i)). No
differentiability of the energy vectors is required. -/
theorem periodicEnergyForm_translate (θ : OuterTorus) (A : PeriodicEnergyCoefficients I R) (u v : V) :
    periodicEnergyForm d R (periodicEnergyCoefficientTranslate R θ A)
      (periodicDirichletTranslate d R θ u) (periodicDirichletTranslate d R θ v) =
        periodicEnergyForm d R A u v := by
  rw [periodicEnergyForm_apply, periodicEnergyForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  let h := measurePreserving_periodicEnergyShift R θ
  change (∫ z, (Lp.compMeasurePreserving _ h (A i j)) z *
    (Lp.compMeasurePreserving _ h (u.val i)) z * (Lp.compMeasurePreserving _ h (v.val j)) z
      ∂periodicEnergyMeasure R) = _
  trans ∫ z, (fun w ↦ A i j w * (u.val i) w * (v.val j) w) (periodicEnergyShift θ z)
    ∂periodicEnergyMeasure R
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving (A i j) h,
      Lp.coeFn_compMeasurePreserving (u.val i) h, Lp.coeFn_compMeasurePreserving (v.val j) h]
      with z ha hu hv
    rw [ha, hu, hv]
    rfl
  · exact MeasurePreserving.integral_comp' (f := periodicEnergyShiftEquiv θ) h
      (fun w ↦ A i j w * (u.val i) w * (v.val j) w : Domain → ℝ)

/-- Operator-norm smoothness of the form follows from `L∞` smoothness of its
coefficient entries. -/
theorem contDiff_periodicEnergyForm {N : ℕ} {A : Angle → PeriodicEnergyCoefficients I R}
    (hA : ∀ i j, ContDiff ℝ N (fun η ↦ A η i j)) :
    ContDiff ℝ N (fun η ↦ periodicEnergyForm d R (A η)) := by
  apply (periodicEnergyForm d R).contDiff.comp
  exact contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hA i j

/-- Smooth jointly periodic coefficients yield a translated family of forms
smooth in the operator norm, not just on fixed test vectors. -/
theorem contDiff_periodicEnergyForm_translate {N : ℕ} (hR : 0 ≤ R)
    (a : Option I → Option I → C(Domain, ℝ))
    (ha : ∀ i j, ContDiff ℝ N (a i j ∘ periodicEnergyCover)) :
    ContDiff ℝ N fun η : Angle ↦ periodicEnergyForm d R
      (periodicEnergyCoefficientTranslate R (periodicEnergyCover (η, 0)).1
        (fun i j ↦ periodicEnergyCoefficient R hR (a i j))) :=
  contDiff_periodicEnergyForm d R fun i j ↦
    contDiff_periodicEnergyCoefficient_translate R hR (a i j) (ha i j)

/-- Phase pullback on the square-integrable source space. -/
noncomputable def periodicEnergySourceTranslate (θ : OuterTorus) : S₂ →ₗᵢ[ℝ] S₂ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_periodicEnergyShift R θ)

/-- Test an `L²` source against the field slot, not against its derivatives. -/
noncomputable def periodicEnergySourceTest (f : S₂) : V →L[ℝ] ℝ :=
  (innerSL ℝ f).comp (periodicEnergyProj d R none)

/-- A pointwise weak existence and energy bound, as in the passage to the limit in Section 5.6,
supplies the bounded base solver used for translation. -/
theorem exists_periodicEnergySolver_of_solvable (A : PeriodicEnergyCoefficients I R)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ f : S₂, ∃ u : V, ‖u‖ ≤ M * ‖f‖ ∧
      ∀ v, periodicEnergyForm d R A u v = periodicEnergySourceTest d R f v) :
    ∃ G : S₂ →L[ℝ] V, ‖G‖ ≤ M ∧ ∀ f v,
      periodicEnergyForm d R A (G f) v = periodicEnergySourceTest d R f v := by
  let J : S₂ →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).precompR V |>.flip (periodicEnergyProj d R none)
  obtain ⟨G, hG, he⟩ := exists_boundedLinearSolver_of_solvable (periodicEnergyForm d R A) J hM
    (fun f ↦ let ⟨u, hu, hEq⟩ := h f; ⟨u, hu, ContinuousLinearMap.ext (hEq)⟩)
  exact ⟨G, hG, fun f v ↦ DFunLike.congr_fun (DFunLike.congr_fun he f) v⟩

theorem periodicEnergySourceTest_translate (θ : OuterTorus) (f : S₂) (v : V) :
    periodicEnergySourceTest d R (periodicEnergySourceTranslate R θ f)
      (periodicDirichletTranslate d R θ v) = periodicEnergySourceTest d R f v := by
  let T := periodicEnergySourceTranslate R θ
  change inner ℝ (T f) (T (v.val none)) = inner ℝ f (v.val none)
  exact T.inner_map_map _ _

/-- Transport of an `L²`-to-energy weak solver (Proposition 5.3, and Section 6.5, Theorem 3(i)).
Unlike the Lax–Milgram interface, this statement neither needs diagonal coercivity nor requires an
inverse for arbitrary energy-dual sources. It transports a base inverse, without constructing it. -/
theorem exists_periodicEnergyTranslatedSolver (A : PeriodicEnergyCoefficients I R)
    (G : S₂ →L[ℝ] V) (hG : ∀ f v,
      periodicEnergyForm d R A (G f) v = periodicEnergySourceTest d R f v)
    (θ : OuterTorus) :
    ∃ Gθ : S₂ →L[ℝ] V, ‖Gθ‖ ≤ ‖G‖ ∧
      (∀ f v, periodicEnergyForm d R (periodicEnergyCoefficientTranslate R θ A) (Gθ f) v =
        periodicEnergySourceTest d R f v) ∧
      ∀ f, Gθ (periodicEnergySourceTranslate R θ f) = periodicDirichletTranslate d R θ (G f) := by
  let T := periodicDirichletTranslate d R θ
  let S := periodicEnergySourceTranslate R (-θ)
  have hinv (f : S₂) : S (periodicEnergySourceTranslate R θ f) = f := by
    let u : PeriodicEnergySlots I R := WithLp.toLp 2 (fun _ ↦ f)
    exact congrArg (fun w : PeriodicEnergySlots I R ↦ w none) (slotTranslate_neg R θ u)
  have hinv' (f : S₂) : periodicEnergySourceTranslate R θ (S f) = f := by
    let u : PeriodicEnergySlots I R := WithLp.toLp 2 (fun _ ↦ f)
    have h := congrArg (fun w : PeriodicEnergySlots I R ↦ w none) (slotTranslate_neg R (-θ) u)
    change periodicEnergySourceTranslate R (-(-θ)) (S f) = f at h
    rwa [neg_neg] at h
  refine ⟨T.toContinuousLinearEquiv.toContinuousLinearMap.comp (G.comp S.toContinuousLinearMap),
    ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G)
    intro f
    change ‖T (G (S f))‖ ≤ ‖G‖ * ‖f‖
    rw [T.norm_map, ← S.norm_map f]
    exact G.le_opNorm _
  · intro f v
    change periodicEnergyForm d R (periodicEnergyCoefficientTranslate R θ A) (T (G (S f))) v = _
    rw [← T.apply_symm_apply v, periodicEnergyForm_translate, hG,
      ← periodicEnergySourceTest_translate d R θ, T.apply_symm_apply, hinv']
  · intro f
    change T (G (S (periodicEnergySourceTranslate R θ f))) = T (G f)
    rw [hinv]

/-- The core inclusion, now with codomain the closed energy space. -/
noncomputable def periodicDirichletCoreInclusion : periodicDirichletCore R →ₗ[ℝ] V :=
  (periodicDirichletJet d R).codRestrict _ fun f ↦ subset_closure ⟨f, rfl⟩

theorem denseRange_periodicDirichletCoreInclusion :
    DenseRange (periodicDirichletCoreInclusion d R) := by
  intro u
  show u ∈ closure (range (periodicDirichletCoreInclusion d R))
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change u.val ∈ closure (Subtype.val '' range (periodicDirichletCoreInclusion d R))
  rw [← range_comp]
  exact u.property

/-- The smooth-core jets have smooth angle orbits in the energy norm. This
is strong differentiability, not merely differentiability of test pairings. -/
theorem contDiff_periodicDirichletAngleTranslate_core {N : ℕ} (hR : 0 ≤ R)
    (f : periodicDirichletCore R) :
    ContDiff ℝ N (fun η ↦ periodicDirichletAngleTranslate d R η
      (periodicDirichletCoreInclusion d R f)) := by
  let g := fun η ↦ periodicDirichletAngleTranslate d R η (periodicDirichletCoreInclusion d R f)
  have he : g = fun η ↦ (periodicDirichletEnergy d R).orthogonalProjectionOnto (g η).val :=
    funext fun η ↦ ((periodicDirichletEnergy d R).orthogonalProjectionOnto_mem_subspace_eq_self
      (g η)).symm
  change ContDiff ℝ N g
  rw [he]
  apply (periodicDirichletEnergy d R).orthogonalProjectionOnto.contDiff.comp
  let S := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option I ↦ S₂)
  apply S.symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  let a : C(Domain, ℝ) := ⟨_, continuous_periodicEnergyJet d f.property.1 i⟩
  have ha : ContDiff ℝ N (a ∘ periodicEnergyCover) := by
    cases i with
    | none => exact f.property.1.of_le (by simp)
    | some j =>
      have he := periodicEnergyJet_some_cover d (f.property.1.differentiable (by simp))
      simpa only [a, ContinuousMap.coe_mk, Function.comp_def, he] using
        ((f.property.1.fderiv_right (m := (N : WithTop ℕ∞)) (by simp)).clm_apply
          (contDiff_const (c := d j)))
  have hlp : (memLp_periodicEnergyJet d f i).toLp _ = periodicEnergyToLp 2 R hR a := by
    apply Lp.ext
    exact (memLp_periodicEnergyJet d f i).coeFn_toLp.trans (coe_periodicEnergyToLp 2 R hR a).symm
  change ContDiff ℝ N (fun η : Angle ↦ Lp.compMeasurePreserving _
    (measurePreserving_periodicEnergyShift R (periodicEnergyCover (η, 0)).1)
    ((memLp_periodicEnergyJet d f i).toLp _))
  simp_rw [hlp]
  exact contDiff_periodicEnergyToLp_translate 2 R hR a ha

/-- Angle translation is jointly continuous on the full energy space. -/
theorem continuous_periodicDirichletAngleTranslate (hR : 0 ≤ R) :
    Continuous (fun p : V × Angle ↦ periodicDirichletAngleTranslate d R p.2 p.1) := by
  apply continuous_prod_of_dense_continuous_lipschitzWith _ 1
    (denseRange_periodicDirichletCoreInclusion d R)
  · rintro _ ⟨f, rfl⟩
    exact (contDiff_periodicDirichletAngleTranslate_core (N := 0) d R hR f).continuous
  · intro η
    exact (periodicDirichletAngleTranslate d R η).isometry.lipschitzWith

/-- On smooth fields the extended form is exactly the integral of the first
jet expression, with no choice of representatives in the integrand. -/
theorem periodicEnergyForm_apply_core (hR : 0 ≤ R)
    (a : Option I → Option I → C(Domain, ℝ)) (u v : periodicDirichletCore R) :
    periodicEnergyForm d R (fun i j ↦ periodicEnergyCoefficient R hR (a i j))
      (periodicDirichletCoreInclusion d R u) (periodicDirichletCoreInclusion d R v) =
        ∑ i, ∑ j, ∫ z, a i j z * periodicEnergyJet d u.val z i *
          periodicEnergyJet d v.val z j ∂periodicEnergyMeasure R := by
  rw [periodicEnergyForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  filter_upwards [coe_periodicEnergyCoefficient R hR (a i j),
    (memLp_periodicEnergyJet d u i).coeFn_toLp,
    (memLp_periodicEnergyJet d v j).coeFn_toLp] with z ha hu hv
  change periodicEnergyCoefficient R hR (a i j) z *
    ((memLp_periodicEnergyJet d u i).toLp _) z * ((memLp_periodicEnergyJet d v j).toLp _) z = _
  rw [ha, hu, hv]

/-- Complete an order-zero paired estimate on a classical solution domain (Proposition 5.3). Only
the dense classical range and the identities on smooth Dirichlet tests are required. The estimate
applies to differences in the classical solution domain, so completion does not use coercivity. -/
theorem exists_periodicEnergySolver_of_denseRange
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A : PeriodicEnergyCoefficients I R) (source : X →ₗ[ℝ] S₂) (energy : X →ₗ[ℝ] V)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, ‖energy x‖ ≤ M * ‖source x‖)
    (hd : DenseRange source) (heq : ∀ x (v : periodicDirichletCore R),
      periodicEnergyForm d R A (energy x) (periodicDirichletCoreInclusion d R v) =
        periodicEnergySourceTest d R (source x) (periodicDirichletCoreInclusion d R v)) :
    ∃ G : S₂ →L[ℝ] V, ‖G‖ ≤ M ∧ (∀ x, G (source x) = energy x) ∧
      ∀ f v, periodicEnergyForm d R A (G f) v = periodicEnergySourceTest d R f v := by
  let G : S₂ →L[ℝ] V := energy.extendOfNorm source
  have hG (x : X) : G (source x) = energy x :=
    LinearMap.extendOfNorm_eq hd ⟨M, hbound⟩ x
  refine ⟨G, LinearMap.opNorm_extendOfNorm_le hd hM hbound, hG, fun f v ↦ ?_⟩
  have hx (x : X) (w : V) : periodicEnergyForm d R A (G (source x)) w =
      periodicEnergySourceTest d R (source x) w := by
    apply congrFun ((denseRange_periodicDirichletCoreInclusion d R).equalizer
      (periodicEnergyForm d R A (G (source x))).continuous
      (periodicEnergySourceTest d R (source x)).continuous ?_) w
    funext p
    change periodicEnergyForm d R A (G (source x)) (periodicDirichletCoreInclusion d R p) = _
    rw [hG]
    exact heq x p
  let J : S₂ →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).precompR V |>.flip (periodicEnergyProj d R none)
  exact congrFun (hd.equalizer
    (((periodicEnergyForm d R A).comp G).flip v).continuous (J.flip v).continuous
    (funext fun x ↦ hx x v)) f

/-- The weak-limit step of the paired-energy construction (Proposition 5.3). A uniform bound on
regularized fields and convergence of residual pairings on fixed smooth tests suffice. In particular
no strong convergence of the first derivatives and no diagonal coercivity is used. -/
theorem exists_periodicEnergySolver_of_testLimits
    {ι : Type*} {l : Filter ι} [l.NeBot] (A : PeriodicEnergyCoefficients I R)
    {M : ℝ} (hM : 0 ≤ M)
    (U : S₂ → ι → V) (hbound : ∀ f, ∀ᶠ t in l, ‖U f t‖ ≤ M * ‖f‖)
    (hres : ∀ f (v : periodicDirichletCore R),
      Tendsto (fun t ↦ periodicEnergyForm d R A (U f t) (periodicDirichletCoreInclusion d R v)) l
        (𝓝 (periodicEnergySourceTest d R f (periodicDirichletCoreInclusion d R v)))) :
    ∃ G : S₂ →L[ℝ] V, ‖G‖ ≤ M ∧
      ∀ f v, periodicEnergyForm d R A (G f) v = periodicEnergySourceTest d R f v := by
  apply exists_periodicEnergySolver_of_solvable d R A hM
  intro f
  obtain ⟨g, u, hg, hgl, hu, hlim⟩ := exists_weak_limit_of_eventually_norm_le (hbound f)
  refine ⟨u, hu, fun v ↦ ?_⟩
  apply congrFun ((denseRange_periodicDirichletCoreInclusion d R).equalizer
    (periodicEnergyForm d R A u).continuous (periodicEnergySourceTest d R f).continuous ?_) v
  funext p
  let w := periodicDirichletCoreInclusion d R p
  let q := (periodicEnergyForm d R A).flip w
  let y := (InnerProductSpace.toDual ℝ V).symm q
  have hy (x : V) : inner ℝ y x = q x := InnerProductSpace.toDual_symm_apply
  have hh := (tendsto_weakSpace_iff_inner.mp hlim) y
  simp only [hy] at hh
  exact tendsto_nhds_unique hh ((hres f p).mono_left hgl)

/-- Equivariant bounded right solvers from the paired-energy approximation (Proposition 5.3, and
Section 6.5, Theorem 3(i)). This gives the weak equation and translation part of the periodic
inverse, but does not infer smoothness of solution orbits from an order-zero bound. -/
theorem exists_equivariant_periodicEnergySolver_of_testLimits
    {ι : Type*} {l : Filter ι} [l.NeBot] (A : PeriodicEnergyCoefficients I R)
    {M : ℝ} (hM : 0 ≤ M)
    (U : S₂ → ι → V) (hbound : ∀ f, ∀ᶠ t in l, ‖U f t‖ ≤ M * ‖f‖)
    (hres : ∀ f (v : periodicDirichletCore R),
      Tendsto (fun t ↦ periodicEnergyForm d R A (U f t) (periodicDirichletCoreInclusion d R v)) l
        (𝓝 (periodicEnergySourceTest d R f (periodicDirichletCoreInclusion d R v)))) :
    ∃ G₀ : S₂ →L[ℝ] V, (∀ f v, periodicEnergyForm d R A (G₀ f) v =
        periodicEnergySourceTest d R f v) ∧
      ∃ G : OuterTorus → S₂ →L[ℝ] V, (∀ θ, ‖G θ‖ ≤ M) ∧
        (∀ θ f v, periodicEnergyForm d R (periodicEnergyCoefficientTranslate R θ A) (G θ f) v =
          periodicEnergySourceTest d R f v) ∧
        ∀ θ f, G θ (periodicEnergySourceTranslate R θ f) = periodicDirichletTranslate d R θ (G₀ f) := by
  obtain ⟨G₀, hG₀, heq⟩ := exists_periodicEnergySolver_of_testLimits d R A hM U hbound hres
  choose G hG heqG equiv using exists_periodicEnergyTranslatedSolver d R A G₀ heq
  exact ⟨G₀, heq, G, fun θ ↦ (hG θ).trans hG₀, heqG, equiv⟩

/-- A sufficient consistency criterion for the paired-energy limit (Proposition 5.3): the
regularized operators need only converge in dual norm on each fixed smooth test, as happens when
averages are transferred to that test. No operator-norm convergence on all tests is required. -/
theorem exists_periodicEnergySolver_of_regularized
    {ι : Type*} {l : Filter ι} [l.NeBot] (A : PeriodicEnergyCoefficients I R)
    (P : ι → periodicDirichletCore R → V →L[ℝ] ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (U : S₂ → ι → V) (hbound : ∀ f, ∀ᶠ t in l, ‖U f t‖ ≤ M * ‖f‖)
    (hEq : ∀ f v, ∀ᶠ t in l, P t v (U f t) =
      periodicEnergySourceTest d R f (periodicDirichletCoreInclusion d R v))
    (hP : ∀ v, Tendsto (fun t ↦ P t v) l
      (𝓝 ((periodicEnergyForm d R A).flip (periodicDirichletCoreInclusion d R v)))) :
    ∃ G : S₂ →L[ℝ] V, ‖G‖ ≤ M ∧
      ∀ f v, periodicEnergyForm d R A (G f) v = periodicEnergySourceTest d R f v := by
  apply exists_periodicEnergySolver_of_testLimits d R A hM U hbound
  intro f v
  let q := (periodicEnergyForm d R A).flip (periodicDirichletCoreInclusion d R v)
  let c := periodicEnergySourceTest d R f (periodicDirichletCoreInclusion d R v)
  change Tendsto (fun t ↦ q (U f t)) l (𝓝 c)
  have hPv : Tendsto (fun t ↦ P t v) l (𝓝 q) := hP v
  have hn : Tendsto (fun t ↦ ‖q - P t v‖ * (M * ‖f‖)) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      (((tendsto_const_nhds (x := q)).sub hPv).norm.mul_const (M * ‖f‖))
  have hzero : Tendsto (fun t ↦ q (U f t) - c) l (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hn
    filter_upwards [hbound f, hEq f v] with t ht he
    change P t v (U f t) = c at he
    change ‖q (U f t) - c‖ ≤ _
    rw [← he]
    change ‖(q - P t v) (U f t)‖ ≤ _
    exact ((q - P t v).le_opNorm (U f t)).trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  simpa only [sub_add_cancel, zero_add] using hzero.add_const c

end
end Form

section InteriorFlux

local notation "ST" => ℝ × Space

/-- The slow-time direction and the three spatial orthonormal frame directions. -/
noncomputable def shiftedInteriorFluxDirection (e : OrthonormalBasis (Fin 3) ℝ Space)
    (i : Option (Fin 3)) (z : ST) : ST :=
  i.elim (1, 0) (fun j ↦ (0, interiorHyperbolicFrameMap z.2 (e j)))

private theorem differentiable_shiftedInteriorFluxDirection
    (e : OrthonormalBasis (Fin 3) ℝ Space) (i : Option (Fin 3)) :
    Differentiable ℝ (shiftedInteriorFluxDirection e i) := by
  cases i with
  | none => exact differentiable_const _
  | some i =>
    exact (contDiff_const.prodMk
      (((contDiff_interiorHyperbolicFrameMap (n := 1)).comp contDiff_snd).clm_apply
        (contDiff_const (c := e i)))).differentiable (by simp)

/-- An ordered coefficient array for the Hessian contraction: both mixed
contributions are in the time-outer row. -/
noncomputable def shiftedInteriorFluxMatrix (α : ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (G : ST → ℝ) (i j : Option (Fin 3)) (z : ST) : ℝ :=
  let M := seedTensor α (acousticInteriorCartesianFirst e G z)
  match i, j with
  | none, none => M.2.2
  | none, some j => 2 * M.2.1 j
  | some _, none => 0
  | some i, some j => M.1 i j

private theorem interior_hessian_flux_sum (α : ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (G u : ST → ℝ) (z : ST) :
    let D := shiftedInteriorFluxDirection e
    let A := shiftedInteriorFluxMatrix α e G
    seedContract (acousticInteriorCartesianSecond e u z)
        (seedTensor α (acousticInteriorCartesianFirst e G z)) =
      (∑ i, ∑ j, A i j z * fderiv ℝ (fderiv ℝ u) z (D i z) (D j z)) -
        ∑ i : Fin 3, ∑ j : Fin 3, A (some i) (some j) z * fderiv ℝ u z
          (0, interiorHyperbolicConnection z.2 (D (some i) z).2 (D (some j) z).2) := by
  simp only [seedContract_apply, acousticInteriorCartesianSecond, Fintype.sum_option,
    shiftedInteriorFluxDirection, shiftedInteriorFluxMatrix, Option.elim, zero_mul, zero_add,
    sub_mul, Finset.sum_sub_distrib]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  abel

private theorem interior_flux_product (d₁ d₂ : ST → ST) (a u : ST → ℝ) (z : ST)
    (hd : DifferentiableAt ℝ d₂ z) (ha : DifferentiableAt ℝ a z)
    (hu : DifferentiableAt ℝ (fderiv ℝ u) z) :
    a z * fderiv ℝ (fderiv ℝ u) z (d₁ z) (d₂ z) =
      fderiv ℝ (fun w ↦ a w * fderiv ℝ u w (d₂ w)) z (d₁ z) -
        fderiv ℝ a z (d₁ z) * fderiv ℝ u z (d₂ z) -
          a z * fderiv ℝ u z (fderiv ℝ d₂ z (d₁ z)) := by
  rw [fderiv_fun_mul ha (hu.clm_apply hd), fderiv_clm_apply hu hd]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

/-- The normalized operator in a frame flux representation (Section 6.5, Theorem 3(i)).
Differentiating the flux introduces first-order terms from the tensor and the frame; the hyperboloid
connection and the shifted variation contribute the other lower-order terms. This is a pointwise
identity on the physical interior, not an extension across the auxiliary seam. -/
theorem shiftedInteriorNormalizedOperator_eq_frameFlux {α δ γ ε : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (G u : ST → ℝ) (y : Space) (hu : ContDiffAt ℝ 2 u (0, similarityToHyperboloid y))
    (hA : ∀ i j, DifferentiableAt ℝ (shiftedInteriorFluxMatrix α e G i j)
      (0, similarityToHyperboloid y)) :
    let z : ST := (0, similarityToHyperboloid y)
    let D := shiftedInteriorFluxDirection e
    let A := shiftedInteriorFluxMatrix α e G
    let p := acousticInteriorCartesianFirst e G z
    let v := acousticInteriorCartesianFirst e u z
    let S : SeedHessianJet 3 := (0, fun i ↦ -γ * v.2 i, -2 * γ * v.1 + γ ^ 2 * u z)
    shiftedInteriorNormalizedOperator α δ γ ε e G u y =
      ((∑ i, ∑ j, (fderiv ℝ (fun w ↦ A i j w * fderiv ℝ u w (D j w)) z (D i z) -
        fderiv ℝ (A i j) z (D i z) * fderiv ℝ u z (D j z) -
        A i j z * fderiv ℝ u z (fderiv ℝ (D j) z (D i z)))) -
        ∑ i : Fin 3, ∑ j : Fin 3, A (some i) (some j) z * fderiv ℝ u z
          (0, interiorHyperbolicConnection z.2 (D (some i) z).2 (D (some j) z).2)) +
        acousticInteriorVariation α δ p (v.1 - γ * u z, v.2)
          (acousticInteriorCartesianSecond e G z) S := by
  dsimp only
  rw [shiftedInteriorNormalizedOperator_principalPart hα hε e G u y hu,
    interior_hessian_flux_sum]
  have hdu := (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
  simp_rw [interior_flux_product _ _ _ _ _
    (differentiable_shiftedInteriorFluxDirection e _ _ ) (hA _ _) hdu]

/-- The coefficients in the frame flux identity are differentiable for a
`C²` background wherever the physical slope and spacelike factor are nonzero. -/
theorem differentiableAt_shiftedInteriorFluxMatrix (α : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {G : ST → ℝ} {z : ST}
    (hG : ContDiffAt ℝ 2 G z)
    (hW : seedSpacelike (acousticInteriorCartesianFirst e G z) ≠ 0)
    (hw : seedSlope (acousticInteriorCartesianFirst e G z) ≠ 0) (i j : Option (Fin 3)) :
    DifferentiableAt ℝ (shiftedInteriorFluxMatrix α e G i j) z := by
  let p := acousticInteriorCartesianFirst e G
  have hG' := (hG.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have ht : DifferentiableAt ℝ (fun x ↦ (p x).1) z := hG'.clm_apply (differentiableAt_const (1, 0))
  have hs (l : Fin 3) : DifferentiableAt ℝ (fun x ↦ (p x).2 l) z :=
    hG'.clm_apply (differentiable_shiftedInteriorFluxDirection e (some l) z)
  have hwd : DifferentiableAt ℝ (fun x ↦ seedSlope (p x)) z := (differentiableAt_const 1).add ht
  have hWd : DifferentiableAt ℝ (fun x ↦ seedSpacelike (p x)) z := by
    unfold seedSpacelike
    exact (differentiableAt_const 1).sub (DifferentiableAt.fun_sum fun l _ ↦ (hs l).pow 2)
  cases i <;> cases j
  · change DifferentiableAt ℝ (fun x ↦ -(1 + 2 * α) * seedSpacelike (p x) / seedSlope (p x) ^ 2) z
    simp only [div_eq_mul_inv]
    exact (hWd.const_mul (-(1 + 2 * α))).mul ((hwd.pow 2).inv (pow_ne_zero 2 hw))
  · rename_i j
    change DifferentiableAt ℝ (fun x ↦ 2 * (-(1 + 2 * α) * (p x).2 j / seedSlope (p x))) z
    simp only [div_eq_mul_inv]
    exact (((hs j).const_mul (-(1 + 2 * α))).mul (hwd.inv hw)).const_mul 2
  · exact differentiableAt_const 0
  · rename_i i j
    change DifferentiableAt ℝ (fun x ↦ (if i = j then 1 else 0) -
      (2 * α * ((p x).2 i * (p x).2 j)) / seedSpacelike (p x)) z
    simp only [div_eq_mul_inv]
    exact (differentiableAt_const _).sub ((((hs i).mul (hs j)).const_mul (2 * α)).mul (hWd.inv hW))

/-- Constant frame for the Cartesian hyperboloid coordinates. The time
entry becomes the angular orbit direction on a slow-time slice. -/
@[expose] noncomputable def shiftedInteriorCartesianDirection (e : OrthonormalBasis (Fin 3) ℝ Space) :
    Option (Fin 3) → ST
  | none => (1, 0)
  | some i => (0, e i)

/-- The four directions entering the physical periodic energy: one orbit
velocity and three spatial directions (no transverse angular derivative). -/
@[expose] noncomputable def shiftedPeriodicEnergyDirection (rate : Angle)
    (e : OrthonormalBasis (Fin 3) ℝ Space) : Option (Fin 3) → Chart
  | none => (rate, 0)
  | some i => (0, e i)

/-- On the smooth core the four energy slots agree with the constant Cartesian derivatives of the
actual slow-time slice (Section 6.5, Theorem 3(i)). -/
theorem periodicEnergyJet_eq_shiftedSlice_fderiv (rate : Angle)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {R : ℝ} (f : periodicDirichletCore R)
    (η : Angle) (x : Space) (i : Option (Fin 3)) :
    periodicEnergyJet (shiftedPeriodicEnergyDirection rate e) f.val
      (periodicEnergyCover (η, x)) (some i) =
        fderiv ℝ (graphTrialBallSlowSlice rate η (f.val ∘ periodicEnergyCover)) (0, x)
          (shiftedInteriorCartesianDirection e i) := by
  let L : ST →L[ℝ] Chart := ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
    (ContinuousLinearMap.snd ℝ ℝ Space)
  let a : ST → Chart := fun q ↦ L q + (η, 0)
  have ha : HasFDerivAt a L (0, x) := L.hasFDerivAt.add_const (η, 0)
  have ha₀ : a (0, x) = (η, x) := by simp [a, L]
  have hf := f.property.1.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have he : graphTrialBallSlowSlice rate η (f.val ∘ periodicEnergyCover) =
      (f.val ∘ periodicEnergyCover) ∘ a := by
    funext q
    simp [a, L, graphTrialBallSlowSlice]
  rw [periodicEnergyJet_some_cover _ hf, he,
    fderiv_comp _ (hf _) ha.differentiableAt, ha.fderiv, ha₀, ContinuousLinearMap.comp_apply]
  congr 1
  cases i <;> simp [L, shiftedInteriorCartesianDirection, shiftedPeriodicEnergyDirection]

private noncomputable def frameCoordinates (e : OrthonormalBasis (Fin 3) ℝ Space)
    (i k : Option (Fin 3)) (z : ST) : ℝ :=
  match i, k with
  | none, none => 1
  | some _, none | none, some _ => 0
  | some i, some k => e.repr (interiorHyperbolicFrameMap z.2 (e i)) k

private theorem differentiable_frameCoordinates (e : OrthonormalBasis (Fin 3) ℝ Space)
    (i k : Option (Fin 3)) : Differentiable ℝ (frameCoordinates e i k) := by
  cases i <;> cases k
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_const _
  · rename_i i k
    have h := (differentiable_shiftedInteriorFluxDirection e (some i)).snd
    have hrepr := e.repr.toContinuousLinearEquiv.differentiable.comp h
    exact ((EuclideanSpace.proj k).differentiable.comp hrepr)

private theorem sum_frameCoordinates (e : OrthonormalBasis (Fin 3) ℝ Space)
    (i : Option (Fin 3)) (z : ST) :
    ∑ k, frameCoordinates e i k z • shiftedInteriorCartesianDirection e k =
      shiftedInteriorFluxDirection e i z := by
  cases i with
  | none => simp [Fintype.sum_option, frameCoordinates, shiftedInteriorCartesianDirection,
      shiftedInteriorFluxDirection]
  | some i =>
    apply Prod.ext
    · simp [Fintype.sum_option, frameCoordinates, shiftedInteriorCartesianDirection,
        shiftedInteriorFluxDirection, Prod.fst_sum]
    · simpa [Fintype.sum_option, frameCoordinates, shiftedInteriorCartesianDirection,
        shiftedInteriorFluxDirection, Prod.snd_sum] using
        e.sum_repr (interiorHyperbolicFrameMap z.2 (e i))

/-- Ordered principal matrix in constant Cartesian directions. In the energy
array the principal entry for trial derivative `l` and test derivative `k`
is the negative of this matrix's `(k,l)` entry. -/
noncomputable def shiftedInteriorCartesianFluxMatrix (α : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (G : ST → ℝ)
    (k l : Option (Fin 3)) (z : ST) : ℝ :=
  ∑ i, ∑ j, (shiftedInteriorFluxMatrix α e G i j z * frameCoordinates e i k z) *
    frameCoordinates e j l z

/-- The constant-frame coefficients are differentiable under the same local
background conditions as the hyperboloid-frame coefficients. -/
theorem differentiableAt_shiftedInteriorCartesianFluxMatrix (α : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {G : ST → ℝ} {z : ST}
    (hG : ContDiffAt ℝ 2 G z)
    (hW : seedSpacelike (acousticInteriorCartesianFirst e G z) ≠ 0)
    (hw : seedSlope (acousticInteriorCartesianFirst e G z) ≠ 0) (k l : Option (Fin 3)) :
    DifferentiableAt ℝ (shiftedInteriorCartesianFluxMatrix α e G k l) z :=
  DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    (((differentiableAt_shiftedInteriorFluxMatrix α e hG hW hw i j).mul
      (differentiable_frameCoordinates e i k z)).mul (differentiable_frameCoordinates e j l z))

private theorem shiftedInteriorCartesianFlux_contraction (α : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (G : ST → ℝ) (z : ST)
    (K : ST →L[ℝ] ST →L[ℝ] ℝ) :
    let D := shiftedInteriorFluxDirection e
    let E := shiftedInteriorCartesianDirection e
    (∑ i, ∑ j, shiftedInteriorFluxMatrix α e G i j z * K (D i z) (D j z)) =
      ∑ k, ∑ l, shiftedInteriorCartesianFluxMatrix α e G k l z * K (E k) (E l) := by
  dsimp only
  let a (i j k l : Option (Fin 3)) :=
    ((shiftedInteriorFluxMatrix α e G i j z * frameCoordinates e i k z) *
      frameCoordinates e j l z) * K (shiftedInteriorCartesianDirection e k)
        (shiftedInteriorCartesianDirection e l)
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, a i j k l := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [← sum_frameCoordinates e i z, ← sum_frameCoordinates e j z]
      simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply,
        smul_eq_mul, Finset.mul_sum, a, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _
      rw [mul_left_comm (frameCoordinates e j l z)]
    _ = ∑ i, ∑ k, ∑ l, ∑ j, a i j k l := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, a i j k l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by simp only [a, shiftedInteriorCartesianFluxMatrix, Finset.sum_mul]

/-- The physical-interior divergence identity in constant directions (Section 6.5, Theorem 3(i)).
The coefficient derivative subtracts from the lower terms, not from the principal matrix. This
identity uses Lebesgue chart volume and makes no assertion about extension past the physical region.
-/
theorem shiftedInteriorNormalizedOperator_eq_cartesianFlux {α δ γ ε : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (G u : ST → ℝ) (y : Space) (hu : ContDiffAt ℝ 2 u (0, similarityToHyperboloid y))
    (hA : ∀ k l, DifferentiableAt ℝ (shiftedInteriorCartesianFluxMatrix α e G k l)
      (0, similarityToHyperboloid y)) :
    let z : ST := (0, similarityToHyperboloid y)
    let D := shiftedInteriorFluxDirection e
    let E := shiftedInteriorCartesianDirection e
    let A := shiftedInteriorFluxMatrix α e G
    let B := shiftedInteriorCartesianFluxMatrix α e G
    let p := acousticInteriorCartesianFirst e G z
    let v := acousticInteriorCartesianFirst e u z
    let S : SeedHessianJet 3 := (0, fun i ↦ -γ * v.2 i, -2 * γ * v.1 + γ ^ 2 * u z)
    shiftedInteriorNormalizedOperator α δ γ ε e G u y =
      ((∑ k, ∑ l, (fderiv ℝ (fun w ↦ B k l w * fderiv ℝ u w (E l)) z (E k) -
        fderiv ℝ (B k l) z (E k) * fderiv ℝ u z (E l))) -
        ∑ i : Fin 3, ∑ j : Fin 3, A (some i) (some j) z * fderiv ℝ u z
          (0, interiorHyperbolicConnection z.2 (D (some i) z).2 (D (some j) z).2)) +
        acousticInteriorVariation α δ p (v.1 - γ * u z, v.2)
          (acousticInteriorCartesianSecond e G z) S := by
  dsimp only
  rw [shiftedInteriorNormalizedOperator_principalPart hα hε e G u y hu,
    interior_hessian_flux_sum, shiftedInteriorCartesianFlux_contraction]
  have hdu := (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simpa only [fderiv_const_apply, _root_.zero_apply, map_zero, mul_zero, sub_zero] using
    interior_flux_product (fun _ ↦ shiftedInteriorCartesianDirection e k)
      (fun _ ↦ shiftedInteriorCartesianDirection e l) (shiftedInteriorCartesianFluxMatrix α e G k l)
      u _ (differentiableAt_const _) (hA k l) hdu

end InteriorFlux

/-- The frozen radial/phase principal block in the shell has both signs. It has a nonzero mixed term
and no pure phase term (5.3). A diagonal ellipticity argument cannot yield the bound (5.40). -/
theorem outer_mixed_principalBlock_changesSign (P k : ℝ) (hk : k ≠ 0) :
    (∃ τ : ℝ, P + k * τ < 0) ∧ (∃ τ : ℝ, 0 < P + k * τ) := by
  refine ⟨⟨(-1 - P) / k, ?_⟩, ⟨(1 - P) / k, ?_⟩⟩
  · rw [mul_comm k, div_mul_cancel₀ _ hk]
    linarith
  · rw [mul_comm k, div_mul_cancel₀ _ hk]
    linarith

end NLW
