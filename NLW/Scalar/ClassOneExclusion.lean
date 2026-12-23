module

public import NLW.Scalar.SignExclusion
public import NLW.Scalar.SignPath
import NLW.Scalar.OrientedAverage

/-! # Class (i) stationary-measure exclusion

The two copies separate above the magnitude threshold. The allowed graph uses
the exact signed control there and the entire bounded interval at the join.
The time-circle velocity recovers the control in the stationary trajectory
construction, and the growth test is imposed on paths in the original states.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E} {k : E → ℝ} {M C Cp : ℝ}

/-- The class (i) control graph on the two canonical lifts of the original compact
state set. The separator changes sign at the magnitude threshold. -/
@[expose] noncomputable def classOneAllowedGraph
    (K : Set E) (k : E → ℝ) (M C : ℝ) : Set ((E × ℝ) × ℝ) :=
  classOneControlGraph (signLiftStateSet (fun x ↦ k x - M) K) (k ∘ Prod.fst) Prod.snd M C

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The first coordinate of every state in the canonical lift lies in the original set. -/
theorem fst_mem_of_mem_signLiftStateSet {d : E → ℝ} {y : E × ℝ}
    (hy : y ∈ signLiftStateSet d K) : y.1 ∈ K := by
  rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> exact hx

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Membership in the lifted state set determines the height up to its copy sign. -/
theorem height_eq_or_eq_neg_of_mem_signLiftStateSet {d : E → ℝ} {y : E × ℝ}
    (hy : y ∈ signLiftStateSet d K) :
    y.2 = signLiftHeight (d y.1) ∨ y.2 = -signLiftHeight (d y.1) := by
  rcases hy with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩
  · left
    simp [signLiftGraph, signLift]
  · right
    simp [signLiftGraph, signLift]

omit [NormedSpace ℝ E] in
/-- The actual class (i) control graph over the lifted compact state set is compact. -/
theorem isCompact_classOneAllowedGraph (hK : IsCompact K) (hk : Continuous k) :
    IsCompact (classOneAllowedGraph K k M C) :=
  isCompact_classOneControlGraph (isCompact_signLiftStateSet (hk.sub continuous_const) hK)
    (hk.comp continuous_fst) continuous_snd

omit [NormedSpace ℝ E] in
/-- Closure and interval filling recover the actual class (i) graph. -/
theorem controlIntervalGraph_closure_classOneAllowedGraph
    (hK : IsCompact K) (hk : Continuous k) :
    controlIntervalGraph (closure (classOneAllowedGraph K k M C)) =
      classOneAllowedGraph K k M C :=
  controlIntervalGraph_closure_classOneControlGraph
    (isCompact_signLiftStateSet (hk.sub continuous_const) hK)
    (hk.comp continuous_fst) continuous_snd

omit [NormedSpace ℝ E] in
/-- Filling the class (i) controls leaves the original graph intact. -/
theorem controlIntervalGraph_classOneAllowedGraph (hK : IsCompact K) (hk : Continuous k) :
    controlIntervalGraph (classOneAllowedGraph K k M C) = classOneAllowedGraph K k M C := by
  have h := controlIntervalGraph_closure_classOneAllowedGraph (M := M) (C := C) hK hk
  rwa [(isCompact_classOneAllowedGraph (M := M) (C := C) hK hk).isClosed.closure_eq] at h

omit [NormedSpace ℝ E] in
/-- Every lifted state has precisely the class (i) control fiber. On the separated
region the sign of the nonzero height identifies the singleton control. -/
theorem controlInterval_classOneAllowedGraph (hK : IsCompact K) (hk : Continuous k)
    (hC : 1 ≤ C) {y : E × ℝ} (hy : y ∈ signLiftStateSet (fun x ↦ k x - M) K) :
    controlInterval (classOneAllowedGraph K k M C) y =
      if M < k y.1 then {if 0 < y.2 then 1 else -1} else Icc (-C) C := by
  have he : controlInterval (classOneAllowedGraph K k M C) y =
      {v | (y, v) ∈ classOneAllowedGraph K k M C} := by
    ext v
    change (y, v) ∈ controlIntervalGraph (classOneAllowedGraph K k M C) ↔ _
    rw [controlIntervalGraph_classOneAllowedGraph hK hk]
    rfl
  rw [he]
  apply classOneControlGraph_fiber hC hy
  intro hM
  have hp := signLiftHeight_pos (sub_pos.mpr hM)
  rcases height_eq_or_eq_neg_of_mem_signLiftStateSet hy with h | h
  · rw [h]
    exact hp.ne'
  · rw [h]
    exact (neg_neg_of_pos hp).ne

/-- Pair the original affine state velocity with the class (i) rate `c' * v`. -/
@[expose] def classOneReactionField (Z : E → ℝ →ᵃ[ℝ] E) (c' : ℝ)
    (x : E) : ℝ →ᵃ[ℝ] (E × ℝ) :=
  (Z x).prod ((c' • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap)

/-- The two components of the original velocity and reaction pair. -/
theorem classOneReactionField_apply (Z : E → ℝ →ᵃ[ℝ] E) (c' : ℝ) (x : E) (v : ℝ) :
    classOneReactionField Z c' x v = (Z x v, c' * v) :=
  rfl

/-- The class (i) lifted velocity-action graph is compact, with nonempty compact
convex velocity-action fibers at all the lifted states. -/
theorem classOne_lifted_velocity_graph {Z : E → ℝ →ᵃ[ℝ] E} {c' : ℝ}
    (hK : IsCompact K) (hk : ContDiff ℝ ∞ k) (hC : 1 ≤ C)
    (hZ : Continuous (fun p : E × ℝ ↦ Z p.1 p.2)) :
    let A := liftControlField (fun x ↦ k x - M) signLiftHeight (classOneReactionField Z c')
    let F := controlIntervalImageGraph (classOneAllowedGraph K k M C) A
    IsCompact F ∧ ∀ y ∈ signLiftStateSet (fun x ↦ k x - M) K,
      {w | (y, w) ∈ F}.Nonempty ∧ IsCompact {w | (y, w) ∈ F} ∧
        Convex ℝ {w | (y, w) ∈ F} := by
  intro A F
  have hA₀ : Continuous (fun p : E × ℝ ↦ classOneReactionField Z c' p.1 p.2) := by
    simp only [classOneReactionField_apply]
    exact hZ.prodMk (continuous_const.mul continuous_snd)
  have hd : ContDiff ℝ ∞ (fun x ↦ k x - M) := hk.sub contDiff_const
  have hA : Continuous (fun p : (E × ℝ) × ℝ ↦ A p.1 p.2) :=
    continuous_liftControlField (hd.of_le (by simp)) (contDiff_signLiftHeight.of_le (by simp))
      (fun _ h ↦ signLiftHeight_eq_zero_of_nonpos h) (fun _ h ↦ signLiftHeight_pos h) hA₀
  refine ⟨isCompact_controlIntervalImageGraph
    (isCompact_classOneAllowedGraph hK hk.continuous) hA.continuousOn, ?_⟩
  intro y hy
  refine ⟨?_, ?_, convex_controlIntervalImageGraph_fiber A y⟩
  · rw [show {w | (y, w) ∈ F} = A y '' controlInterval (classOneAllowedGraph K k M C) y
      from controlIntervalImageGraph_fiber A y,
      controlInterval_classOneAllowedGraph hK hk.continuous hC hy]
    apply Nonempty.image
    by_cases hM : M < k y.1
    · rw [ite_eq_left hM]
      exact singleton_nonempty _
    · rw [ite_eq_right hM]
      exact nonempty_Icc.mpr (neg_le_self (zero_le_one.trans hC))
  · rw [show {w | (y, w) ∈ F} = A y '' controlInterval (classOneAllowedGraph K k M C) y
      from controlIntervalImageGraph_fiber A y,
      controlInterval_classOneAllowedGraph hK hk.continuous hC hy]
    apply IsCompact.image
    · by_cases hM : M < k y.1
      · rw [ite_eq_left hM]
        exact isCompact_singleton
      · rw [ite_eq_right hM]
        exact isCompact_Icc
    · exact hA.comp (continuous_const.prodMk continuous_id)

/-- An original class (i) path stays in the given state and magnitude ranges,
satisfies the state ODE almost everywhere, and has one exact control sign
almost everywhere on each connected set of separated times. -/
@[expose] def classOne_admissible_path (K : Set E) (k : E → ℝ) (M C Cp : ℝ)
    (Z : E → ℝ →ᵃ[ℝ] E) (x : ℝ → E) (v : ℝ → ℝ) : Prop :=
  MapsTo x univ K ∧ (∀ t, k (x t) ∈ Icc 1 Cp) ∧ Measurable v ∧
    (∀ a b, AbsolutelyContinuousOnInterval x a b) ∧
    (∀ᵐ t ∂volume, HasDerivAt x (Z (x t) (v t)) t) ∧ (∀ᵐ t ∂volume, |v t| ≤ C) ∧
    ∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, M < k (x t)) →
      (∀ᵐ t ∂volume.restrict I, v t = 1) ∨ (∀ᵐ t ∂volume.restrict I, v t = -1)

/-- Projection sends a lifted class (i) solution to an original admissible path
and preserves the control on every separated interval. -/
theorem classOne_admissible_path_of_lift {Y : ℝ → E × ℝ} {v : ℝ → ℝ} {L : ℝ≥0}
    {A : E → ℝ →ᵃ[ℝ] (E × ℝ)}
    (hK : IsCompact K) (hk : Continuous k) (hmag : ∀ x ∈ K, k x ∈ Icc 1 Cp)
    (hY : LipschitzWith L Y) (hy : MapsTo Y univ (signLiftStateSet (fun x ↦ k x - M) K))
    (hv : Measurable v)
    (hderiv : ∀ᵐ t ∂volume, v t ∈ controlInterval (classOneAllowedGraph K k M C) (Y t) ∧
      HasDerivAt Y (liftControlField (fun x ↦ k x - M) signLiftHeight A (Y t) (v t)).1 t) :
    classOne_admissible_path K k M C Cp (fun x ↦ (AffineMap.fst : E × ℝ →ᵃ[ℝ] E).comp (A x))
      (fun t ↦ (Y t).1) v := by
  have hKa : IsCompact (signLiftStateSet (fun x ↦ k x - M) K) :=
    isCompact_signLiftStateSet (hk.sub continuous_const) hK
  have hclosed := (isCompact_classOneAllowedGraph (M := M) (C := C) hK hk).isClosed
  have hgraph : ∀ᵐ t ∂volume,
      v t ∈ controlInterval (closure (classOneAllowedGraph K k M C)) (Y t) := by
    rw [hclosed.closure_eq]
    exact hderiv.mono fun _ h ↦ h.1
  have hc := classOne_of_signLift_path (M := M) (C := C) hY.continuous hk hKa
    (fun _ h ↦ height_eq_or_eq_neg_of_mem_signLiftStateSet h)
    (fun _ h ↦ hmag _ (fst_mem_of_mem_signLiftStateSet h)) hgraph
  have hx : LipschitzWith (1 * L) (fun t ↦ (Y t).1) := LipschitzWith.prod_fst.comp hY
  refine ⟨fun _ ht ↦ fst_mem_of_mem_signLiftStateSet (hy ht), hc.1, hv,
    fun _ _ ↦ hx.lipschitzOnWith.absolutelyContinuousOnInterval, ?_, hc.2.1, ?_⟩
  · filter_upwards [hderiv] with t ht
    have h := ht.2.hasFDerivAt.fst.hasDerivAt
    simpa only [liftControlField_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply_one, ContinuousLinearMap.coe_fst',
      Prod.fst, AffineMap.comp_apply, AffineMap.coe_fst] using h
  · intro I hI hM
    exact (hc.2.2 I hI hM).imp And.right And.right

private theorem positive_limsup_scaled_of_positive_liminf {v s : ℝ → ℝ} {C c' : ℝ}
    (hv : ∀ᵐ t ∂volume, |v t| ≤ C) (hc' : 0 < c')
    (hs : ∀ᶠ T in atTop, |s T - 0| = T)
    (hg : 0 < liminf (fun T ↦ (∫ t in 0..s T, v t) / T) atTop) :
    0 < limsup (fun T ↦ (∫ t in 0..s T, c' * v t) / T) atTop := by
  have hbound : IsBoundedUnder (· ≥ ·) atTop (fun T ↦ (∫ t in 0..s T, v t) / T) := by
    refine ⟨-C, ?_⟩
    change ∀ᶠ T in atTop, -C ≤ (∫ t in 0..s T, v t) / T
    filter_upwards [hs, eventually_gt_atTop (0 : ℝ)] with T hlen hT
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a := 0) (b := s T) (f := v) (hv.mono fun t ht _ ↦ by simpa only [Real.norm_eq_abs] using ht)
    rw [Real.norm_eq_abs, hlen] at hI
    rw [le_div_iff₀ hT, neg_mul]
    exact (abs_le.mp hI).1
  exact (mul_pos hc' hg).trans_le
    (mul_le_limsup_scaled_action_rate hv hc' hs
      (fun _ hd ↦ (eventually_lt_of_lt_liminf hd hbound).mono fun _ h ↦ h.le))

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The class (i) two-copy stationary measures vanish if each original complete
admissible path has positive signed lower average at one end. The backward
average uses the oriented integral from zero to negative time. The original
time-circle coordinate gives the same control to the state and action equations. -/
theorem measures_eq_zero_of_classOne_stationarity
    {μ : Bool → Measure E} [∀ s, IsFiniteMeasure (μ s)] {u : Bool → E → ℝ}
    {Z : E → ℝ →ᵃ[ℝ] E} {c' Ω : ℝ} (phase : E →L[ℝ] ℝ × ℝ)
    (hK : IsCompact K) (hmag : ∀ x ∈ K, k x ∈ Icc 1 Cp)
    (hk : ContDiff ℝ ∞ k) (hC : 1 ≤ C) (hc' : 0 < c')
    (hZ : Continuous (fun p : E × ℝ ↦ Z p.1 p.2))
    (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K) (hu : ∀ s, AEMeasurable (u s) (μ s))
    (hub : ∀ s, ∀ᵐ x ∂μ s, |u s x| ≤ C)
    (hsign : ∀ s, ∀ᵐ x ∂μ s, M < k x → u s x = if s then 1 else -1)
    (hglobal : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (Z x (u true x)) + c' * u true x * f x ∂μ true) +
      (∫ x, fderiv ℝ f x (Z x (u false x)) + c' * u false x * f x ∂μ false) = 0)
    (hsep : ∀ (s : Bool) (f : E → ℝ), ContDiff ℝ ∞ f → tsupport f ⊆ {x | M < k x} →
      (∫ x, fderiv ℝ f x (Z x (u s x)) + c' * u s x * f x ∂μ s) = 0)
    (hΩ : Ω ≠ 0) (hcircle : ∀ x ∈ K, (phase x).1 ^ 2 + (phase x).2 ^ 2 = 1)
    (hcomponent : ∀ x ∈ K, ∀ v ∈ Icc (-C) C, (M < k x → v = 1 ∨ v = -1) →
      phase (Z x v) = (-Ω * v * (phase x).2, Ω * v * (phase x).1))
    (hgrowth : ∀ x v, classOne_admissible_path K k M C Cp Z x v →
      0 < liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop) :
    μ true = 0 ∧ μ false = 0 := by
  let d : E → ℝ := fun x ↦ k x - M
  let A := classOneReactionField Z c'
  let S := classOneAllowedGraph K k M C
  have hd : ContDiff ℝ ∞ d := hk.sub contDiff_const
  have hA : Continuous (fun p : E × ℝ ↦ A p.1 p.2) := by
    simp only [A, classOneReactionField_apply]
    exact hZ.prodMk (continuous_const.mul continuous_snd)
  have hS : IsCompact S := isCompact_classOneAllowedGraph hK hk.continuous
  have hfilled : controlIntervalGraph S = S := controlIntervalGraph_classOneAllowedGraph hK hk.continuous
  have hallowed (s : Bool) : ∀ᵐ x ∂μ s, u s x ∈ controlInterval S (signLiftGraph d s x) := by
    filter_upwards [hμ s, hub s, hsign s] with x hx hb hs
    change (signLiftGraph d s x, u s x) ∈ controlIntervalGraph S
    rw [hfilled]
    have hstate : signLiftGraph d s x ∈ signLiftStateSet d K := by
      cases s
      · exact Or.inr (mem_image_of_mem _ hx)
      · exact Or.inl (mem_image_of_mem _ hx)
    refine ⟨⟨hstate, abs_le.mp hb⟩, ?_, ?_⟩
    · rintro ⟨hm, hz⟩
      cases s
      · simp only [signLiftGraph, signLift, Bool.false_eq_true, ite_false, neg_one_mul] at hz
        exact ((neg_neg_of_pos (signLiftHeight_pos (sub_pos.mpr hm))).not_gt hz).elim
      · exact hs hm
    · rintro ⟨hm, hz⟩
      cases s
      · exact hs hm
      · simp only [signLiftGraph, signLift, ite_true, one_mul] at hz
        exact ((signLiftHeight_pos (sub_pos.mpr hm)).not_gt hz).elim
  refine measures_eq_zero_of_sign_stationarity (k := d) (A := A) (S := S) (Ω := Ω)
    (phase := phase) (velocity := phase) hK hμ hu
    (fun s ↦ (hub s).mono fun _ h ↦ abs_le.mp h) hd hA ?_ ?_ hS hallowed hΩ
    phase.continuous phase.continuous ?_ ?_ ?_
  · simpa only [A, classOneReactionField_apply] using hglobal
  · intro s f hf hs
    simpa only [A, classOneReactionField_apply] using hsep s f hf
      (fun x hx ↦ sub_pos.mp (hs hx))
  · intro y w hw
    change (y, w) ∈ controlIntervalGraph S at hw
    rw [hfilled] at hw
    exact hcircle _ (fst_mem_of_mem_signLiftStateSet hw.1.1)
  · intro y w hw
    have hp : (y, w) ∈ S := by
      rw [← hfilled]
      exact hw
    refine hcomponent _ (fst_mem_of_mem_signLiftStateSet hp.1.1) _ hp.1.2 ?_
    intro hM
    change w ∈ controlInterval (classOneAllowedGraph K k M C) y at hw
    rw [controlInterval_classOneAllowedGraph hK hk.continuous hC hp.1.1,
      ite_eq_left hM, mem_singleton_iff] at hw
    by_cases hz : 0 < y.2
    · exact Or.inl (hw.trans (ite_eq_left hz))
    · exact Or.inr (hw.trans (ite_eq_right hz))
  · dsimp only
    intro L Y J v hLip hy hv _ _ hderiv _
    have hY : LipschitzWith (1 * L) Y := LipschitzWith.prod_fst.comp hLip
    have hpath : classOne_admissible_path K k M C Cp Z (fun t ↦ (Y t).1) v :=
      classOne_admissible_path_of_lift (A := A) hK hk.continuous hmag hY hy hv
        (hderiv.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
    have hrate (t : ℝ) :
        (liftControlField d signLiftHeight A (Y t) (v t)).2 = c' * v t :=
      liftControlField_rate_eq (fun x w ↦ congrArg Prod.snd (classOneReactionField_apply Z c' x w))
        (Y t) (v t)
    simp only [hrate]
    have hb := hpath.2.2.2.2.2.1
    rcases hgrowth _ _ hpath with hg | hg
    · exact Or.inl (positive_limsup_scaled_of_positive_liminf hb hc'
        ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by simp only [sub_zero, abs_of_nonneg hT]) hg)
    · exact Or.inr (positive_limsup_scaled_of_positive_liminf hb hc'
        ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by
          simp only [sub_zero, abs_neg, abs_of_nonneg hT]) hg)

end NLW
