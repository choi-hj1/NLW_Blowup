module

public import NLW.Acoustic.GraphTrialSeedReadout
public import NLW.Acoustic.SeedCartesianAxisEquation

/-! # Concrete seed slots and their compatible closure

We compare square integrals to native slots before passing to the closure. The
frozen inverse identifies that closure inside the space satisfying the trace
and distributional tests. Equalities between continuous local readouts can
then be checked before completion.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

section Completion

variable {V W Q Lo T : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo]

/-- The low mode-sum identification of the frozen inverse upgrades to the
native slots when both lifts satisfy the derivative tests. -/
theorem seedFrozenInverse_eq_jet_of_low_match
    (jet : V →ₗ[ℝ] W) (source : V →ₗ[ℝ] Q) (Gi : Q →L[ℝ] W)
    (forget : W →L[ℝ] Lo) (tests : T → W →L[ℝ] ℝ)
    (hmatch : ∀ v, forget (Gi (source v)) = forget (jet v))
    (hGtest : ∀ q t, tests t (Gi q) = 0) (hjet : ∀ v t, tests t (jet v) = 0)
    (hker : ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0) :
    ∀ v, Gi (source v) = jet v := by
  intro v
  apply sub_eq_zero.mp (hker (Gi (source v) - jet v) ?_ ?_)
  · rw [map_sub, hmatch, sub_self]
  · intro t
    rw [map_sub, hGtest, hjet, sub_self]

/-- **The exact phase inside the cone** (Section 6.1): identify the closed tested trial space using
the frozen inverse and its dense smooth source core. No continuity of the frozen operator on the
ambient product is needed. -/
theorem joinedHigherSource_eq_testedSpace_of_inverse
    (jet : V →ₗ[ℝ] W) (source : V →ₗ[ℝ] Q) (Gi : Q →L[ℝ] W) (A : W →ₗ[ℝ] Q)
    (forget : W →L[ℝ] Lo) (D : Submodule ℝ Lo) (hD : IsClosed (D : Set Lo))
    (tests : T → W →L[ℝ] ℝ) (hdense : DenseRange source)
    (hjet : ∀ v, Gi (source v) = jet v)
    (hdir : ∀ q, forget (Gi q) ∈ D) (htest : ∀ q t, tests t (Gi q) = 0)
    (hAG : ∀ q, A (Gi q) = q) (N : Lo → ℝ) (C : ℝ)
    (hN : ∀ z, ‖z‖ ≤ N z) (hlow : ∀ u, N (forget u) ≤ C * ‖A u‖)
    (hker : ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0) :
    (joinedHigherSource jet : Set W) = {u | forget u ∈ D ∧ ∀ t, tests t u = 0} := by
  rw [joinedHigherSource, Submodule.topologicalClosure_coe, LinearMap.coe_range]
  apply Subset.antisymm
  · have hc : IsClosed {u : W | forget u ∈ D ∧ ∀ t, tests t u = 0} := by
      have he : {u : W | forget u ∈ D ∧ ∀ t, tests t u = 0} =
          forget ⁻¹' (D : Set Lo) ∩ ⋂ t, {u | tests t u = 0} := by
        ext u
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
        rfl
      rw [he]
      exact (hD.preimage forget.continuous).inter
        (isClosed_iInter fun t ↦ isClosed_eq (tests t).continuous continuous_const)
    apply closure_minimal _ hc
    rintro _ ⟨v, rfl⟩
    exact ⟨hjet v ▸ hdir (source v), fun t ↦ hjet v ▸ htest (source v) t⟩
  · intro u hu
    have hd : A (u - Gi (A u)) = 0 := by rw [map_sub, hAG, sub_self]
    have hf : forget (u - Gi (A u)) = 0 := by
      apply norm_le_zero_iff.mp
      exact (hN _).trans (by simpa only [hd, norm_zero, mul_zero] using hlow (u - Gi (A u)))
    have ht (t : T) : tests t (u - Gi (A u)) = 0 := by
      rw [map_sub, hu.2 t, htest, sub_self]
    have he := sub_eq_zero.mp (hker _ hf ht)
    rw [he]
    apply (closure_mono (s := Gi '' range source) ?_) (image_closure_subset_closure_image
      Gi.continuous ⟨A u, hdense (A u), rfl⟩)
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, (hjet v).symm⟩

/-- The frozen operator is continuous on the compatible completion, even
if given only as a linear map on the ambient slots. The bounded inverse
argument uses the source completeness and the uniqueness on tested fields. -/
theorem continuous_seedFrozenOperator_on_completion [CompleteSpace W] [CompleteSpace Q]
    (jet : V →ₗ[ℝ] W) (source : V →ₗ[ℝ] Q) (Gi : Q →L[ℝ] W) (A : W →ₗ[ℝ] Q)
    (forget : W →L[ℝ] Lo) (D : Submodule ℝ Lo) (hD : IsClosed (D : Set Lo))
    (tests : T → W →L[ℝ] ℝ) (hdense : DenseRange source)
    (hjet : ∀ v, Gi (source v) = jet v)
    (hdir : ∀ q, forget (Gi q) ∈ D) (htest : ∀ q t, tests t (Gi q) = 0)
    (hAG : ∀ q, A (Gi q) = q) (N : Lo → ℝ) (C : ℝ)
    (hN : ∀ z, ‖z‖ ≤ N z) (hlow : ∀ u, N (forget u) ≤ C * ‖A u‖)
    (hker : ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0) :
    Continuous (fun u : joinedHigherSource jet ↦ A u) := by
  have he := joinedHigherSource_eq_testedSpace_of_inverse jet source Gi A forget D hD tests
    hdense hjet hdir htest hAG N C hN hlow hker
  let J := Gi.codRestrict (joinedHigherSource jet) fun q ↦ by
    change Gi q ∈ (joinedHigherSource jet : Set W)
    rw [he]
    exact ⟨hdir q, htest q⟩
  have hleft (u : joinedHigherSource jet) : J (A u) = u := by
    apply Subtype.ext
    change Gi (A u) = u.val
    have hu := u.property
    change u.val ∈ (joinedHigherSource jet : Set W) at hu
    rw [he] at hu
    have hz : A (Gi (A u) - u.val) = 0 := by rw [map_sub, hAG, sub_self]
    have hf : forget (Gi (A u) - u.val) = 0 := norm_le_zero_iff.mp ((hN _).trans
      (by simpa only [hz, norm_zero, mul_zero] using hlow (Gi (A u) - u.val)))
    exact sub_eq_zero.mp (hker _ hf fun t ↦ by rw [map_sub, htest, hu.2 t, sub_self])
  have hinj : Injective J := fun x y h ↦ (hAG x).symm.trans
    ((congrArg (fun u : joinedHigherSource jet ↦ A u) h).trans (hAG y))
  let graphTrialSeedSlotsComplete : CompleteSpace (joinedHigherSource jet) :=
    IsClosed.completeSpace_coe (hs := by
      rw [joinedHigherSource, Submodule.topologicalClosure_coe]
      exact isClosed_closure)
  let e := ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr fun u ↦ ⟨A u, hleft u⟩)
  exact e.symm.continuous.congr (fun u ↦ by
    have hh : e (A u) = u := hleft u
    exact (congrArg e.symm hh).symm.trans (e.symm_apply_apply (A u)))

/-- Agreement at corresponding points of two compact charts survives completion.
The smooth agreement can include a prescribed scalar transition factor. -/
theorem seedChart_readout_overlap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
    (jet : V →ₗ[ℝ] W) (f : joinedHigherSource jet →L[ℝ] C(X, ℝ))
    (g : joinedHigherSource jet →L[ℝ] C(Y, ℝ)) (x : X) (y : Y) (d : ℝ)
    (h : ∀ v, g (joinedHigherSourceOf jet v) y = d * f (joinedHigherSourceOf jet v) x) :
    ∀ u, g u y = d * f u x := by
  have hf : Continuous (fun u ↦ f u x) := (ContinuousMap.evalCLM ℝ x).continuous.comp f.continuous
  have hg : Continuous (fun u ↦ g u y) := (ContinuousMap.evalCLM ℝ y).continuous.comp g.continuous
  exact congrFun ((denseRange_joinedHigherSourceOf jet).equalizer hg
    (continuous_const.mul hf) (funext h))

/-- Read a completed chart on the ambient product by assigning zero off the
compatible space. No ambient value is used to realize an equation there. -/
@[expose] noncomputable def seedReadoutOnSlots {Y : Type*} [Zero Y]
    (jet : V →ₗ[ℝ] W) (read : joinedHigherSource jet → Y) (u : W) : Y :=
  open Classical in if h : u ∈ joinedHigherSource jet then read ⟨u, h⟩ else 0

end Completion

section SmoothCover

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The smooth core of a coordinate cover. -/
@[expose] def seedSmoothCover : Submodule ℝ (E → F) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : E ↦ (0 : F))
    exact contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    change ContDiff ℝ ∞ (fun x ↦ f x + g x)
    exact hf.add hg
  smul_mem' c f hf := by
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ (fun x ↦ c • f x)
    exact hf.const_smul c

theorem seedSmoothCover.contDiff (f : seedSmoothCover E F) : ContDiff ℝ ∞ f.val := by
  have h := f.property
  change ContDiff ℝ ∞ f.val at h
  exact h

/-- The directional derivative is itself a smooth cover representative. -/
@[expose] noncomputable def seedCoverDirectionalFun (a : E) (f : seedSmoothCover E F) :
    seedSmoothCover E F :=
  ⟨fun x ↦ fderiv ℝ f.val x a, by
    change ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f.val x a)
    exact ((seedSmoothCover.contDiff E F f).fderiv_right (m := ∞) (by simp)).clm_apply
      (g := fun _ : E ↦ a) contDiff_const⟩

/-- Differentiate a smooth cover representative in a fixed direction. -/
@[expose] noncomputable def seedCoverDirectional (a : E) :
    seedSmoothCover E F →ₗ[ℝ] seedSmoothCover E F where
  toFun := seedCoverDirectionalFun E F a
  map_add' f g := by
    ext x
    change fderiv ℝ (fun z ↦ f.val z + g.val z) x a = _
    rw [fderiv_fun_add ((seedSmoothCover.contDiff E F f).differentiable (by simp) x)
      ((seedSmoothCover.contDiff E F g).differentiable (by simp) x)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun z ↦ c • f.val z) x a = _
    rw [fderiv_fun_const_smul ((seedSmoothCover.contDiff E F f).differentiable (by simp) x) c]
    rfl

/-- Multiply by the smooth chart cutoff before sampling derivatives. -/
@[expose] def seedCoverLocalize (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    seedSmoothCover E F →ₗ[ℝ] seedSmoothCover E F where
  toFun f := ⟨fun x ↦ χ x • f.val x, hχ.smul (seedSmoothCover.contDiff E F f)⟩
  map_add' f g := by ext x; exact smul_add _ _ _
  map_smul' c f := by ext x; exact smul_comm _ _ _

/-- A value or repeated directional derivative of a localized smooth field,
sampled on a compact chart. -/
@[expose] noncomputable def seedCoverSlot {X : Type*} [TopologicalSpace X]
    (T : C(X, E)) (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (a : E) (k : ℕ) :
    seedSmoothCover E F →ₗ[ℝ] C(X, F) where
  toFun f := ⟨fun x ↦ (((seedCoverDirectional E F a) ^ k)
    (seedCoverLocalize E F χ hχ f)).val (T x),
    (seedSmoothCover.contDiff E F _).continuous.comp T.continuous⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    simp only [map_add]
    rfl
  map_smul' c f := by
    apply ContinuousMap.ext
    intro x
    simp only [RingHom.id_apply, map_smul]
    rfl

/-- The directional operator on the smooth core differentiates along the
coordinate line, including after any number of previous differentiations. -/
theorem hasDerivAt_seedCoverDirectional (f : seedSmoothCover E F) (a x : E) :
    HasDerivAt (fun t : ℝ ↦ f.val (x + t • a))
      ((seedCoverDirectional E F a f).val x) 0 := by
  have h := ((seedSmoothCover.contDiff E F f).differentiable (by simp) x).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • a) a 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have he : x + (0 : ℝ) • a = x := by rw [zero_smul, add_zero]
  exact h.comp_hasDerivAt_of_eq 0 hl he.symm

/-- The full first derivative, with values in the space of linear maps, can
itself be localized and sampled by `seedCoverSlot`. -/
@[expose] noncomputable def seedCoverFDeriv :
    seedSmoothCover E F →ₗ[ℝ] seedSmoothCover E (E →L[ℝ] F) where
  toFun f := ⟨fderiv ℝ f.val, by
    change ContDiff ℝ ∞ (fderiv ℝ f.val)
    exact (seedSmoothCover.contDiff E F f).fderiv_right (by simp)⟩
  map_add' f g := by
    ext x a
    change fderiv ℝ (fun z ↦ f.val z + g.val z) x a = _
    rw [fderiv_fun_add ((seedSmoothCover.contDiff E F f).differentiable (by simp) x)
      ((seedSmoothCover.contDiff E F g).differentiable (by simp) x)]
    rfl
  map_smul' c f := by
    ext x a
    change fderiv ℝ (fun z ↦ c • f.val z) x a = _
    rw [fderiv_fun_const_smul ((seedSmoothCover.contDiff E F f).differentiable (by simp) x) c]
    rfl

/-- Restriction to a compact patch and zero extension preserve the derivative
identity in its interior for the sampled localized field. -/
theorem hasFDerivAt_seedCoverSlots [CompleteSpace F] {K : Set E}
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (f : seedSmoothCover E F) {x : E} (hx : x ∈ interior K) :
    let T : C(K, E) := ⟨Subtype.val, continuous_subtypeVal⟩
    let val := seedCoverSlot E F T χ hχ 0 0 f
    let der := seedCoverSlot E (E →L[ℝ] F) T (fun _ ↦ 1) contDiff_const 0 0
      (seedCoverFDeriv E F (seedCoverLocalize E F χ hχ f))
    HasFDerivAt (seedChartExtend val) (seedChartExtend der x) x := by
  intro T val der
  let g := seedCoverLocalize E F χ hχ f
  have hd : seedChartExtend der x = fderiv ℝ g.val x := by
    rw [seedChartExtend_apply der ⟨x, interior_subset hx⟩]
    simp only [der, seedCoverSlot, pow_zero, one_apply_eq_self, seedCoverLocalize,
      LinearMap.coe_mk, AddHom.coe_mk, seedCoverFDeriv, one_smul, T, ContinuousMap.coe_mk]
    rfl
  rw [hd]
  apply ((seedSmoothCover.contDiff E F g).differentiable (by simp) x).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  rw [seedChartExtend_apply val ⟨y, interior_subset hy⟩]
  simp only [val, seedCoverSlot, pow_zero, one_apply_eq_self]
  rfl

end SmoothCover

/-- Real coordinate translation projects to the spatial/angle chart flow. -/
theorem seedChartFromReal_add_single (i : Fin 3 ⊕ Fin 2) (t : ℝ) (x : Fin 3 ⊕ Fin 2 → ℝ) :
    seedChartFromReal (x + t • Pi.single i (1 : ℝ)) = seedChartShift i t (seedChartFromReal x) := by
  cases i with
  | inl i =>
    apply Prod.ext
    · funext j
      by_cases h : j = i <;> simp [seedChartFromReal, seedChartShift, Pi.single_apply, h]
    · funext j
      simp [seedChartFromReal, seedChartShift, Pi.single_apply]
  | inr i =>
    apply Prod.ext
    · funext j
      simp [seedChartFromReal, seedChartShift, Pi.single_apply]
    · funext j
      by_cases h : j = i <;>
        simp [seedChartFromReal, seedChartShift, seedCircleShift, Pi.single_apply, h,
          QuotientAddGroup.mk_add]

/-- A derivative sampled on the real cover gives the required chart
derivative of any representatives descended through the two angle circles. -/
theorem hasDerivAt_seedChartShift_of_cover
    (i : Fin 3 ⊕ Fin 2) (f : seedSmoothCover (Fin 3 ⊕ Fin 2 → ℝ) ℂ)
    (val der : (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ)
    (hval : ∀ t, val (seedChartFromReal t) = f.val t)
    (hder : ∀ t, der (seedChartFromReal t) =
      (seedCoverDirectional _ _ (Pi.single i 1) f).val t) (z : (Fin 3 → ℝ) × UnitAddTorus (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ val (seedChartShift i t z)) (der z) 0 := by
  let y (j : Fin 2) := (AddCircle.equivIco (1 : ℝ) 0 (z.2 j)).val
  let x := Sum.elim z.1 y
  have hx : seedChartFromReal x = z := by
    apply Prod.ext
    · rfl
    · funext j
      exact AddCircle.coe_equivIco
  have he (t : ℝ) : val (seedChartShift i t z) = f.val (x + t • Pi.single i 1) := by
    rw [← hx, ← seedChartFromReal_add_single, hval]
  rw [funext he, ← hx, hder]
  exact hasDerivAt_seedCoverDirectional _ _ f _ x

section SquareIntegral

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- A localized chart derivative which pulls back a continuous native slot
has its square integral bounded by the squared native norm with the chart
measure loss. The representative comparison is pointwise, with no assumptions
about which representative the `Lp` coercion chooses. -/
theorem seedChartSquareIntegral_le_toLp_sq
    {f : (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ} (hf : Continuous f)
    (rep : C(X, ℂ)) (T : (Fin 3 ⊕ Fin 2 → ℝ) → X) (hT : Measurable T)
    {D : ℝ} (hD : 0 ≤ D)
    (hm : Measure.map T seedUnitCellMeasure ≤ ENNReal.ofReal (D ^ 2) • μ)
    (hrep : ∀ x, f (seedChartFromReal x) = rep (T x)) :
    seedChartSquareIntegral f ≤ (D * ‖ContinuousMap.toLp (E := ℂ) 2 μ ℝ rep‖) ^ 2 := by
  let u := ContinuousMap.toLp (E := ℂ) 2 μ ℝ rep
  have hq : QuasiMeasurePreserving T seedUnitCellMeasure μ :=
    ⟨hT.aemeasurable, Measure.absolutelyContinuous_of_le_smul hm⟩
  have he₀ : f ∘ seedChartFromReal =ᵐ[seedUnitCellMeasure] rep ∘ T := ae_of_all _ hrep
  have he : f ∘ seedChartFromReal =ᵐ[seedUnitCellMeasure] u ∘ T :=
    he₀.trans (hq.ae_eq_comp (ContinuousMap.coeFn_toLp μ rep)).symm
  rw [seedChartSquareIntegral_eq_lpNorm_sq hf]
  simp only [← toReal_eLpNorm, eLpNorm_congr_ae he]
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg _ 2
  exact lpNorm_seed_chart_pullback_le hT u hD hm

private theorem norm_toLp_seedComplexification (rep : C(X, ℝ)) :
    ‖ContinuousMap.toLp (E := ℂ) 2 μ ℝ
      ⟨fun x ↦ (rep x : ℂ), Complex.continuous_ofReal.comp rep.continuous⟩‖ =
    ‖ContinuousMap.toLp (E := ℝ) 2 μ ℝ rep‖ := by
  let rc : C(X, ℂ) := ⟨fun x ↦ (rep x : ℂ), Complex.continuous_ofReal.comp rep.continuous⟩
  let u := ContinuousMap.toLp (E := ℂ) 2 μ ℝ rc
  let v := ContinuousMap.toLp (E := ℝ) 2 μ ℝ rep
  change ‖u‖ = ‖v‖
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.memLp u).aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ rc,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ rep] with x hx hy
  change u x = rc x at hx
  change v x = rep x at hy
  rw [hx, hy]
  exact Complex.norm_real _

/-- Compare the square integral of a complexified real chart derivative with
its real native slot. -/
theorem seedChartSquareIntegral_le_joinedConcreteJet {V S : Type*} [AddCommGroup V]
    [Module ℝ V] [Fintype S] (rep : S → V →ₗ[ℝ] C(X, ℝ)) (v : V) (j : S)
    {f : (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ} (hf : Continuous f)
    (T : (Fin 3 ⊕ Fin 2 → ℝ) → X) (hT : Measurable T) {D : ℝ} (hD : 0 ≤ D)
    (hm : Measure.map T seedUnitCellMeasure ≤ ENNReal.ofReal (D ^ 2) • μ)
    (hrep : ∀ x, f (seedChartFromReal x) = (rep j v (T x) : ℂ)) :
    seedChartSquareIntegral f ≤ (D * ‖joinedConcreteJet μ rep v‖) ^ 2 := by
  have h := seedChartSquareIntegral_le_toLp_sq (μ := μ) hf
    ⟨fun x ↦ (rep j v x : ℂ), Complex.continuous_ofReal.comp (rep j v).continuous⟩
    T hT hD hm hrep
  rw [norm_toLp_seedComplexification, ← joinedConcreteJet_apply rep v j] at h
  exact h.trans (pow_le_pow_left₀ (mul_nonneg hD (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) hD) 2)

/-- The six localized comparison slots supply the smooth norm bound for a
real readout, including when other native slots are present in the jet. -/
theorem norm_seedChartRep_le_of_concrete_slots {V S Y : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype S] [TopologicalSpace Y] [CompactSpace Y]
    (rep : S → V →ₗ[ℝ] C(X, ℝ)) (v : V) (val : C(Y, ℝ))
    (j : Option (Fin 3 ⊕ Fin 2) → S)
    (T : (Fin 3 ⊕ Fin 2 → ℝ) → X) (hT : Measurable T) {D : ℝ} (hD : 0 ≤ D)
    (hm : Measure.map T seedUnitCellMeasure ≤ ENNReal.ofReal (D ^ 2) • μ)
    (f : (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ)
    (g : (Fin 3 ⊕ Fin 2) → Fin 3 → (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ)
    (hf : Continuous f) (hg : ∀ i k, Continuous (g i k))
    (hrep : ∀ a t, a.elim f (fun i ↦ g i 2) (seedChartFromReal t) = (rep (j a) v (T t) : ℂ))
    (pos : Y → Fin 3 → ℝ) (ang : Y → UnitAddTorus (Fin 2))
    (hpos : ∀ x i, pos x i ∈ Icc (0 : ℝ) 1) (hval : ∀ x, f (pos x, ang x) = (val x : ℂ))
    {η : ℝ} (hη : 0 < η)
    (hz : ∀ x θ i, x i < η ∨ 1 - η < x i → f (x, θ) = 0 ∧ ∀ j k, g j k (x, θ) = 0)
    (hd₀ : ∀ i z, HasDerivAt (fun t : ℝ ↦ f (seedChartShift i t z)) (g i 0 z) 0)
    (hd : ∀ i (k : Fin 2) z,
      HasDerivAt (fun t : ℝ ↦ g i k.castSucc (seedChartShift i t z)) (g i k.succ z) 0) :
    let A := Real.sqrt (∑' k : Fin 5 → ℤ, ((1 + ‖k‖) ^ (6 : ℕ))⁻¹)
    ‖val‖ ≤ (48 * A * D) * ‖joinedConcreteJet μ rep v‖ := by
  intro A
  let M := D * ‖joinedConcreteJet μ rep v‖
  have hM : 0 ≤ M := mul_nonneg hD (norm_nonneg _)
  have hs (a : Option (Fin 3 ⊕ Fin 2)) : seedChartSquareIntegral (a.elim f (fun i ↦ g i 2)) ≤ M ^ 2 := by
    have ha : Continuous (a.elim f (fun i ↦ g i 2)) := by
      cases a with
      | none => exact hf
      | some i => exact hg i 2
    exact seedChartSquareIntegral_le_joinedConcreteJet rep v (j a) ha T hT hD hm (hrep a)
  have hsum : seedChartSquareIntegral f + ∑ i, seedChartSquareIntegral (g i 2) ≤ 6 * M ^ 2 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Option (Fin 3 ⊕ Fin 2))))
      (fun a _ ↦ hs a)
    rw [Fintype.sum_option, Finset.sum_const, Finset.card_univ] at h
    simpa only [Option.elim, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
      Nat.reduceAdd, nsmul_eq_mul, Nat.cast_ofNat] using h
  have hsq : Real.sqrt (64 * (seedChartSquareIntegral f + ∑ i, seedChartSquareIntegral (g i 2))) ≤
      48 * M := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) hM, ?_⟩
    have h := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 64)
    nlinarith only [h, sq_nonneg M]
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hb : 0 ≤ 48 * A * D * ‖joinedConcreteJet μ rep v‖ := by positivity
  apply (ContinuousMap.norm_le _ hb).2
  intro x
  rw [← Complex.norm_real, ← hval]
  exact (norm_seed_localized_chart_le_three_derivatives f g hf hg hη hz hd₀ hd
    (pos x) (ang x) (hpos x)).trans ((mul_le_mul_of_nonneg_left hsq hA).trans_eq (by dsimp [M]; ring))

end SquareIntegral

section BallReadout

/-- Upgrade component chart estimates to a bound on the full Fréchet
readout using the norm of the coordinate functionals. This is applied to the
five directions (three spatial and two angle) before completing the jets. -/
theorem norm_seedChartFDeriv_le_of_components
    {E X J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [CompactSpace X] [Fintype J]
    (der : C(X, E →L[ℝ] ℝ)) (a : J → E) (l : J → E →L[ℝ] ℝ)
    (hcoord : ∀ w : E, (∑ j, l j w • a j) = w)
    (M : J → ℝ) (hM : ∀ j, 0 ≤ M j) (hb : ∀ x j, ‖der x (a j)‖ ≤ M j) :
    ‖der‖ ≤ ∑ j, ‖l j‖ * M j := by
  have hn : 0 ≤ ∑ j, ‖l j‖ * M j := Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hM j)
  apply (ContinuousMap.norm_le _ hn).2
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ hn
  intro w
  conv_lhs => rw [← hcoord w]
  rw [map_sum]
  calc
    _ ≤ ∑ j, ‖der x (l j w • a j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, (‖l j‖ * M j) * ‖w‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul, norm_smul, mul_right_comm]
      exact mul_le_mul ((l j).le_opNorm w) (hb x j) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := (Finset.sum_mul _ _ _).symm

variable {V W I : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Cover" => (ℝ × ℝ) × Space
local notation "BallTorus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂) × Space

/-- Quotient the two angles of the Cartesian cover. -/
@[expose] def seedBallQuotient (L₁ L₂ : ℝ) (z : Cover) : BallTorus[L₁,L₂] :=
  (((z.1.1 : AddCircle L₁), (z.1.2 : AddCircle L₂)), z.2)

/-- **The exact phase inside the cone** (Section 6.1): assemble the value readout and the Sobolev
budget from compact chart bounds on smooth values and derivatives. Overlap agreement is required
only on the smooth core. The ambient readout is zero off the completion. -/
theorem exists_seedBall_readout_of_chart_bounds
    (jet : V →ₗ[ℝ] W) (Kc : I → Set Cover) [∀ i, CompactSpace (Kc i)]
    (val : (i : I) → V →ₗ[ℝ] C(Kc i, ℝ))
    (der : (i : I) → V →ₗ[ℝ] C(Kc i, Cover →L[ℝ] ℝ))
    {L₁ L₂ α L K ε R C D : ℝ} (Ω : ℝ × ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hval : ∀ i v, ‖val i v‖ ≤ C * ‖jet v‖) (hder : ∀ i v, ‖der i v‖ ≤ D * ‖jet v‖)
    (hdiff : ∀ i v z, z ∈ interior (Kc i) →
      HasFDerivAt (seedChartExtend (val i v)) (seedChartExtend (der i v) z) z)
    (hover : ∀ i j (x : Kc i) (y : Kc j), seedBallQuotient L₁ L₂ x = seedBallQuotient L₁ L₂ y →
      ∀ v, val i v x = val j v y)
    (hcover : ∀ θ y, ‖y‖ ≤ interiorSimilarityRadius α L K →
      ∃ i, (θ, similarityToHyperboloid y) ∈ interior (Kc i))
    (hR : ∀ y, ‖y‖ ≤ interiorSimilarityRadius α L K → ‖similarityToHyperboloid y‖ ≤ R) :
    ∃ read : W → BallTorus[L₁,L₂] → ℝ,
      (∀ i v (x : Kc i), read (jet v) (seedBallQuotient L₁ L₂ x) = val i v x) ∧
      ∀ u θ y, ‖y‖ ≤ interiorSimilarityRadius α L K →
        let corr := fun z : ℝ × Space ↦ graphTrialSeedLift (read u) (z.1 • (ε⁻¹ • Ω) + θ, z.2)
        let x := similarityToHyperboloid y
        let B := (max (1 + R) ‖ε⁻¹ • Ω‖ * D) * ‖u‖
        ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ B ∧
        |fderiv ℝ corr (0, x) (1, 0)| ≤ B := by
  classical
  have h i := exists_seedChart_fderiv_readout_of_bounds jet (val i) (der i)
    hC hD (hval i) (hder i) (hdiff i)
  choose r d _ hd hr hdiff' using h
  let proj (s : Σ i, Kc i) := seedBallQuotient L₁ L₂ s.2
  let read₀ (u : joinedHigherSource jet) (p : BallTorus[L₁,L₂]) : ℝ :=
    if h : ∃ s, proj s = p then r h.choose.1 u h.choose.2 else 0
  have hagree (u : joinedHigherSource jet) (i : I) (x : Kc i) :
      read₀ u (seedBallQuotient L₁ L₂ x) = r i u x := by
    have hm : ∃ s, proj s = seedBallQuotient L₁ L₂ x := ⟨⟨i, x⟩, rfl⟩
    dsimp only [read₀]
    rw [dite_eq_left hm]
    have h := seedChart_readout_overlap jet (r i) (r hm.choose.1) x hm.choose.2 1 (by
      intro v
      rw [one_mul, (hr i v).1, (hr hm.choose.1 v).1]
      exact hover _ _ _ _ hm.choose_spec v) u
    rwa [one_mul] at h
  let read := seedReadoutOnSlots jet read₀
  refine ⟨read, ?_, ?_⟩
  · intro i v x
    have hm := (joinedHigherSourceOf jet v).property
    change jet v ∈ joinedHigherSource jet at hm
    simp only [read, seedReadoutOnSlots, dite_eq_left hm]
    rw [hagree]
    exact congrArg (fun f : C(Kc i, ℝ) ↦ f x) (hr i v).1
  · intro u θ y hy
    obtain ⟨i, hi⟩ := hcover θ y hy
    by_cases hu : u ∈ joinedHigherSource jet
    · let v : joinedHigherSource jet := ⟨u, hu⟩
      have he : graphTrialSeedLift (read u) =ᶠ[𝓝 (θ, similarityToHyperboloid y)]
          seedChartExtend (r i v) := by
        filter_upwards [isOpen_interior.mem_nhds hi] with z hz
        have hz' := interior_subset hz
        change read u (seedBallQuotient L₁ L₂ z) = _
        rw [show read u = read₀ v by simp only [read, seedReadoutOnSlots, dite_eq_left hu, v]]
        rw [hagree v i ⟨z, hz'⟩]
        exact (seedChartExtend_apply _ ⟨z, hz'⟩).symm
      have hf := (hdiff' i v _ hi).congr_of_eventuallyEq he
      have hn : ‖seedChartExtend (d i v) (θ, similarityToHyperboloid y)‖ ≤ D * ‖u‖ := by
        rw [show seedChartExtend (d i v) (θ, similarityToHyperboloid y) =
          d i v ⟨_, interior_subset hi⟩ from seedChartExtend_apply _ ⟨_, interior_subset hi⟩]
        exact ((d i v).norm_coe_le_norm _).trans (hd i v)
      have hb := seedBall_readout_budget_of_fderiv (ε := ε) (read u) Ω θ (similarityToHyperboloid y)
        (hR y hy) (mul_nonneg hD (norm_nonneg u)) hf.differentiableAt (hf.fderiv ▸ hn)
      simpa only [mul_assoc] using hb
    · have hz : read u = 0 := by simp only [read, seedReadoutOnSlots, dite_eq_right hu]
      have hf : graphTrialSeedLift (read u) = fun _ : Cover ↦ (0 : ℝ) := by
        rw [hz]
        rfl
      dsimp only
      rw [hf]
      have hn : 0 ≤ (max (1 + R) ‖ε⁻¹ • Ω‖ * D) * ‖u‖ :=
        mul_nonneg (mul_nonneg ((norm_nonneg _).trans (le_max_right _ _)) hD) (norm_nonneg _)
      have hv (x : Space) : hyperboloidDualVector x 0 = 0 := by
        rw [hyperboloidDualVector, inner_zero_left]
        rfl
      rw [show gradient (fun _ : Space ↦ (0 : ℝ)) (similarityToHyperboloid y) = 0 from
        gradient_const _ _, hv, norm_zero]
      change _ ∧ |fderiv ℝ (fun _ : ℝ × Space ↦ (0 : ℝ)) (0, similarityToHyperboloid y) (1, 0)| ≤ _
      rw [fderiv_const_apply]
      exact ⟨hn, by simpa using hn⟩

end BallReadout

section CartesianResidual

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [μ.IsOpenPosMeasure] in
/-- An identification of a continuous operator projection on the smooth core
extends to the compatible completion. This applies to the projected operator
at a diagonal trial input, not only to linear maps. -/
theorem seedSlot_projection_eq_of_core {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (jet : V →ₗ[ℝ] W) (proj : joinedHigherSource jet → Lp ℝ 2 μ)
    (rep : joinedHigherSource jet → C(X, ℝ)) (hp : Continuous proj) (hr : Continuous rep)
    (hcore : ∀ v, proj (joinedHigherSourceOf jet v) =
      ContinuousMap.toLp (E := ℝ) 2 μ ℝ (rep (joinedHigherSourceOf jet v))) :
    ∀ u, proj u = ContinuousMap.toLp (E := ℝ) 2 μ ℝ (rep u) :=
  congrFun ((denseRange_joinedHigherSourceOf jet).equalizer hp
    ((ContinuousMap.toLp (E := ℝ) 2 μ ℝ).continuous.comp hr) (funext hcore))

/-- **The phase equation with damping** (Section 6.1): on a concrete residual slot with the two
cutoffs equal to one, the joined slot equation gives the Cartesian equation for the affine seed
graph. The local operator and source are formed with the acoustic delta and with correction scale `α
* ε / 2`. -/
theorem seedBallGraph_residual_zero_of_concrete_slots {S : Type*} [Fintype S] (j : S)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (z : X → ℝ × Space) (gb : Space → ℝ)
    (corr : X → ℝ × Space → ℝ) {α ε δ B w₀ W₀ : ℝ}
    (χo χs : X → ℝ) (hc : α * ε / 2 ≠ 0)
    (hg : ∀ x, ContDiffAt ℝ 2 (fun q : ℝ × Space ↦ gb q.2) (z x))
    (hu : ∀ x, ContDiffAt ℝ 2 (corr x) (z x))
    (hwpos : 0 < w₀) (hWpos : 0 < W₀) (hB : 0 ≤ B)
    (hwBudget : |α * ε / 2| * B ≤ w₀ / 2)
    (hWBudget : 2 * (|α * ε / 2| * B) + (|α * ε / 2| * B) ^ 2 ≤ W₀ / 2) :
    let c := α * ε / 2
    let p := fun x ↦ acousticInteriorCartesianFirst b (fun q ↦ gb q.2) (z x)
    let v := fun x ↦ acousticInteriorCartesianFirst b (corr x) (z x)
    let H := fun x ↦ acousticInteriorCartesianSecond b (fun q ↦ gb q.2) (z x)
    let K := fun x ↦ acousticInteriorCartesianSecond b (corr x) (z x)
    let op := fun x ↦ χo x * (seedTrialOperator α c (p x) (v x) (v x) (H x) (K x) +
      δ * seedChirpCoefficient (interiorSeedChirp α) c 1 1 (p x) (v x) (v x))
    let src := fun x ↦ χs x * (-seedResidual α (p x) (H x) / c +
      δ * seedChirpSource (interiorSeedChirp α) 1 (1 / c) (p x))
    ∀ (ho : Continuous op) (hs : Continuous src)
      {V : Type*} [AddCommGroup V] [Module ℝ V] (u : V)
      (ops srcs : S → V →ₗ[ℝ] C(X, ℝ)),
      ops j u = ⟨op, ho⟩ → srcs j u = ⟨src, hs⟩ →
      joinedConcreteJet μ ops u = joinedConcreteJet μ srcs u →
      ∀ x, χo x = 1 → χs x = 1 → w₀ ≤ seedSlope (p x) → W₀ ≤ seedSpacelike (p x) →
        |(v x).1| ≤ B → (∑ i, (v x).2 i ^ 2) ≤ B ^ 2 →
        acousticInteriorResidual α δ
          (acousticInteriorCartesianFirst b (seedBallGraph α ε gb (corr x)) (z x))
          (acousticInteriorCartesianSecond b (seedBallGraph α ε gb (corr x)) (z x)) = 0 := by
  intro c p v H K op src ho hs V _ _ u ops srcs hOp hSrc heq x hχo hχs hw hW ht hx
  have hlp := congrArg (fun a : JoinedChartSlots S μ ↦ a j) heq
  change joinedConcreteJet μ ops u j = joinedConcreteJet μ srcs u j at hlp
  rw [joinedConcreteJet_apply, joinedConcreteJet_apply, hOp, hSrc] at hlp
  have hpoint := congrArg (fun f : C(X, ℝ) ↦ f x) (eq_of_seedChart_toLp_eq hlp)
  change op x = src x at hpoint
  dsimp only [op, src] at hpoint
  rw [hχo, hχs, one_mul, one_mul] at hpoint
  have hzero := (acousticInteriorResidual_zero_iff_seedTrialChirp (H x) (K x)
    hc hw hW hwpos hWpos hB ht hx hwBudget hWBudget).mp hpoint
  have hf := acousticInteriorCartesianFirst_seed_segment b
    ((hg x).differentiableAt (by simp)) ((hu x).differentiableAt (by simp)) c 1
  rw [one_mul] at hf
  have hess := acousticInteriorCartesianSecond_seed_add b (hg x) (hu x) c
  change acousticInteriorResidual α δ
    (acousticInteriorCartesianFirst b (fun q ↦ gb q.2 + c * corr x q) (z x))
    (acousticInteriorCartesianSecond b (fun q ↦ gb q.2 + c * corr x q) (z x)) = 0
  rw [hf, hess]
  exact hzero

end CartesianResidual

end NLW
