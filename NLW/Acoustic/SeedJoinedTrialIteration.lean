module

public import NLW.Acoustic.SeedChirpContractionBounds
public import NLW.Radial.JoinedEnergyClosure
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-! # Localized joined trial balls

A single reference weight provides the Hilbert product of native derivative slots.
At each localization center the radius is imposed on the sum of its slot norms.
Distributional tests impose the higher derivative relations, and the joined energy
space imposes the common-chart matching and the homogeneous outer trace.
-/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section Weights

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Reweight an (L^2) slot by a bounded density relative to its reference measure. -/
@[expose] noncomputable def seedDensitySlot {w : X → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hw : w ≤ᵐ[μ] fun _ ↦ c) :
    Lp F 2 μ →L[ℝ] Lp F 2 (μ.withDensity w) :=
  Lp.LpToLpOfMeasureLeSMul hc (by
    rw [← withDensity_const]
    exact withDensity_mono hw)

/-- The reweighting reads the same field in the new measure. -/
theorem coeFn_seedDensitySlot {w : X → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hw : w ≤ᵐ[μ] fun _ ↦ c) (u : Lp F 2 μ) :
    seedDensitySlot hc hw u =ᵐ[μ.withDensity w] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

/-- Reweighting at a center with unit relative density preserves the reference norm. -/
theorem norm_seedDensitySlot_of_ae_one {w : X → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hw : w ≤ᵐ[μ] fun _ ↦ c) (h₁ : w =ᵐ[μ] fun _ ↦ 1) (u : Lp F 2 μ) :
    ‖seedDensitySlot hc hw u‖ = ‖u‖ := by
  have hmeasure : μ.withDensity w = μ := by
    rw [withDensity_congr_ae h₁, withDensity_const, one_smul]
  calc
    ‖seedDensitySlot hc hw u‖ = (eLpNorm u 2 (μ.withDensity w)).toReal :=
      (Lp.norm_def _).trans (congrArg ENNReal.toReal
        (eLpNorm_congr_ae (coeFn_seedDensitySlot hc hw u)))
    _ = ‖u‖ := by rw [hmeasure, Lp.norm_def]

/-- A unit density preserves the reference slot norm. -/
theorem norm_seedDensitySlot_one (u : Lp F 2 μ) :
    ‖seedDensitySlot (w := fun _ ↦ 1) (c := 1) (by simp)
      (show (fun _ : X ↦ (1 : ℝ≥0∞)) ≤ᵐ[μ] fun _ ↦ 1 from ae_of_all _ fun _ ↦ le_rfl)
      u‖ = ‖u‖ := by
  exact norm_seedDensitySlot_of_ae_one _ _ EventuallyEq.rfl u

end Weights

section ClosedBall

variable {S C : Type*} [Fintype S] {X F : S → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℝ (F j)]
  [∀ j, CompleteSpace (F j)]

/-- Native L² derivative slots at a fixed reference center, with the Hilbert
product norm. A native Sobolev group uses a Euclidean space for its slot values,
so that the square sum is taken inside the group norm. -/
abbrev SeedJoinedSlots (F : S → Type*) [∀ j, NormedAddCommGroup (F j)]
    (μ : (j : S) → Measure (X j)) :=
  PiLp 2 (fun j ↦ Lp (F j) 2 (μ j))

variable {μ : (j : S) → Measure (X j)} {ν : C → (j : S) → Measure (X j)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Each center measures the sum of the native (L^2) norms of all its slots. -/
@[expose] noncomputable def seedJoinedCenterNorm
    (reweight : (c : C) → (j : S) → Lp (F j) 2 (μ j) →L[ℝ] Lp (F j) 2 (ν c j))
    (c : C) (u : SeedJoinedSlots F μ) : ℝ :=
  ∑ j, ‖reweight c j (u j)‖

/-- The localized trial ball imposes the joint low derivative graph and trace,
the higher derivative tests, and the same high radius at every center. -/
@[expose] def seedJoinedTrialBall {T : Type*}
    (forget : SeedJoinedSlots F μ →L[ℝ] B) (dirichlet : Submodule ℝ B)
    (tests : T → SeedJoinedSlots F μ →L[ℝ] ℝ)
    (reweight : (c : C) → (j : S) → Lp (F j) 2 (μ j) →L[ℝ] Lp (F j) 2 (ν c j))
    (radius : ℝ) : Set (SeedJoinedSlots F μ) :=
  {u | forget u ∈ dirichlet ∧ (∀ t, tests t u = 0) ∧
    ∀ c, seedJoinedCenterNorm reweight c u ≤ radius}

omit [∀ j, CompleteSpace (F j)] in
/-- Zero is the initial field in every nonnegative-radius joined trial ball. -/
theorem zero_mem_seedJoinedTrialBall {T : Type*}
    (forget : SeedJoinedSlots F μ →L[ℝ] B) (dirichlet : Submodule ℝ B)
    (tests : T → SeedJoinedSlots F μ →L[ℝ] ℝ)
    (reweight : (c : C) → (j : S) → Lp (F j) 2 (μ j) →L[ℝ] Lp (F j) 2 (ν c j))
    {radius : ℝ} (hr : 0 ≤ radius) :
    0 ∈ seedJoinedTrialBall forget dirichlet tests reweight radius := by
  change forget 0 ∈ dirichlet ∧ (∀ t, tests t 0 = 0) ∧
    ∀ c, seedJoinedCenterNorm reweight c 0 ≤ radius
  simp only [map_zero, Submodule.zero_mem, seedJoinedCenterNorm, PiLp.zero_apply,
    norm_zero, Finset.sum_const_zero, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ hr⟩

omit [∀ j, CompleteSpace (F j)] in
/-- A single center's high-radius restriction is convex. -/
theorem convex_seedJoinedCenterNorm_le
    (reweight : (c : C) → (j : S) → Lp (F j) 2 (μ j) →L[ℝ] Lp (F j) 2 (ν c j))
    (c : C) (radius : ℝ) :
    Convex ℝ {u : SeedJoinedSlots F μ | seedJoinedCenterNorm reweight c u ≤ radius} := by
  intro u hu v hv a b ha hb hab
  change seedJoinedCenterNorm reweight c u ≤ radius at hu
  change seedJoinedCenterNorm reweight c v ≤ radius at hv
  change seedJoinedCenterNorm reweight c (a • u + b • v) ≤ radius
  unfold seedJoinedCenterNorm at *
  calc
    _ ≤ ∑ j, (a * ‖reweight c j (u j)‖ + b * ‖reweight c j (v j)‖) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, map_add, map_smul, map_smul]
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using
        norm_add_le (a • reweight c j (u j)) (b • reweight c j (v j))
    _ ≤ radius := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc
        _ ≤ a * radius + b * radius :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
        _ = radius := by rw [← add_mul, hab, one_mul]

omit [∀ j, CompleteSpace (F j)] in
/-- A center's high-radius restriction is weakly closed. Bounded reweighting
makes the slot norm continuous in the strong topology, and convexity then
gives weak closedness. -/
theorem isClosed_weak_seedJoinedCenterNorm_le
    (reweight : (c : C) → (j : S) → Lp (F j) 2 (μ j) →L[ℝ] Lp (F j) 2 (ν c j))
    (c : C) (radius : ℝ) :
    IsClosed ((toWeakSpace ℝ (SeedJoinedSlots F μ)).symm ⁻¹'
      {u | seedJoinedCenterNorm reweight c u ≤ radius}) := by
  let s : Set (SeedJoinedSlots F μ) := {u | seedJoinedCenterNorm reweight c u ≤ radius}
  have hc : IsClosed s := isClosed_le
    (continuous_finsetSum _ fun j _ ↦ ((reweight c j).continuous.comp
      (PiLp.proj (𝕜 := ℝ) 2 _ j).continuous).norm) continuous_const
  have he : (toWeakSpace ℝ (SeedJoinedSlots F μ)).symm ⁻¹' s =
      toWeakSpace ℝ (SeedJoinedSlots F μ) '' s := by
    ext w
    constructor
    · intro hw
      exact ⟨_, hw, LinearEquiv.apply_symm_apply _ w⟩
    · rintro ⟨u, hu, rfl⟩
      simpa only [mem_preimage, LinearEquiv.symm_apply_apply] using hu
  change IsClosed ((toWeakSpace ℝ (SeedJoinedSlots F μ)).symm ⁻¹' s)
  rw [he, ← hc.closure_eq,
    (convex_seedJoinedCenterNorm_le reweight c radius).toWeakSpace_closure ℝ]
  exact isClosed_closure

omit [∀ j, CompleteSpace (F j)] in
/-- The reference center bounds the Hilbert product norm by its sum of slot norms. -/
theorem norm_le_seedJoinedCenterNorm_of_ref
    (reweight : (c : C) → (j : S) → Lp (F j) 2 (μ j) →L[ℝ] Lp (F j) 2 (ν c j))
    (ref : C) (href : ∀ j (u : Lp (F j) 2 (μ j)), ‖reweight ref j u‖ = ‖u‖)
    (u : SeedJoinedSlots F μ) : ‖u‖ ≤ seedJoinedCenterNorm reweight ref u := by
  rw [PiLp.norm_eq_of_L2, seedJoinedCenterNorm]
  simp only [href]
  have hsum : 0 ≤ ∑ j : S, ‖u j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨hsum, ?_⟩
  calc
    _ ≤ ∑ j : S, ‖u j‖ * (∑ k : S, ‖u k‖) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _ ↦ norm_nonneg (u k)) hj) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← pow_two]

omit [∀ j, CompleteSpace (F j)] in
/-- A reference center and uniform bounds for the reweighting maps compare
the product norm with the supremum of the localized norms. This comparison
also applies to the family consisting of just the low slots. -/
theorem seedJoinedCenterNorm_iSup_bounds
    (reweight : (c : C) → (j : S) → Lp (F j) 2 (μ j) →L[ℝ] Lp (F j) 2 (ν c j))
    (ref : C) (href : ∀ j (u : Lp (F j) 2 (μ j)), ‖reweight ref j u‖ = ‖u‖)
    (bound : S → ℝ) (hbound : ∀ c j, ‖reweight c j‖ ≤ bound j)
    (u : SeedJoinedSlots F μ) :
    ‖u‖ ≤ (⨆ c, seedJoinedCenterNorm reweight c u) ∧
      (⨆ c, seedJoinedCenterNorm reweight c u) ≤ (∑ j, bound j) * ‖u‖ := by
  let : Nonempty C := ⟨ref⟩
  have hcenter (c : C) : seedJoinedCenterNorm reweight c u ≤ (∑ j, bound j) * ‖u‖ := by
    rw [seedJoinedCenterNorm, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (reweight c j).le_of_opNorm_le_of_le (hbound c j) (PiLp.norm_apply_le u j)
  have hbdd : BddAbove (range fun c ↦ seedJoinedCenterNorm reweight c u) := by
    refine ⟨(∑ j, bound j) * ‖u‖, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact hcenter c
  exact ⟨(norm_le_seedJoinedCenterNorm_of_ref reweight ref href u).trans
    (le_ciSup hbdd ref), ciSup_le hcenter⟩

/-- Forgetting the higher slots leaves a complete subset of the low ambient
space. Membership in the image retains every center's original bound. -/
theorem isComplete_image_seedJoinedTrialBall [CompleteSpace B] {T : Type*}
    (forget : SeedJoinedSlots F μ →L[ℝ] B) (dirichlet : Submodule ℝ B)
    (hdirichlet : IsClosed (dirichlet : Set B))
    (tests : T → SeedJoinedSlots F μ →L[ℝ] ℝ)
    (reweight : (c : C) → (j : S) → Lp (F j) 2 (μ j) →L[ℝ] Lp (F j) 2 (ν c j))
    (ref : C) (href : ∀ j (u : Lp (F j) 2 (μ j)), ‖reweight ref j u‖ = ‖u‖)
    (radius : ℝ) :
    IsComplete (forget '' seedJoinedTrialBall forget dirichlet tests reweight radius) := by
  have hsets : seedJoinedTrialBall forget dirichlet tests reweight radius =
      ((forget ⁻¹' (dirichlet : Set B)) ∩ (⋂ t, {u | tests t u = 0})) ∩
      ⋂ c, {u | seedJoinedCenterNorm reweight c u ≤ radius} := by
    ext u
    simp only [seedJoinedTrialBall, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    exact and_assoc.symm
  refine isComplete_image_of_bounded_closed_convex forget ?_ ?_ ?_
  · refine (isBounded_closedBall (x := (0 : SeedJoinedSlots F μ)) (r := radius)).subset ?_
    intro u hu
    exact mem_closedBall_zero_iff.mpr
      ((norm_le_seedJoinedCenterNorm_of_ref reweight ref href u).trans (hu.2.2 ref))
  · rw [hsets]
    exact ((hdirichlet.preimage forget.continuous).inter
      (isClosed_iInter fun t ↦ isClosed_eq (tests t).continuous continuous_const)).inter
      (isClosed_iInter fun c ↦
        (isClosed_weak_seedJoinedCenterNorm_le reweight c radius).preimage
          WeakSpace.continuous_toWeakSpace)
  · rw [hsets]
    refine ((dirichlet.convex.linear_preimage forget.toLinearMap).inter
      (convex_iInter fun t ↦ ?_)).inter
      (convex_iInter fun c ↦ convex_seedJoinedCenterNorm_le reweight c radius)
    exact (tests t).ker.convex

end ClosedBall

section Derivatives

variable {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {chartMeasure : Measure Y} [IsLocallyFiniteMeasure chartMeasure] {Ω : Set Y}

/-- The integration-by-parts functional for two consecutive slots read in a
native chart. The test pairs the earlier slot with the derivative of the
test and the later slot with the test itself. -/
noncomputable def seedJoinedDerivativeTest
    (before after : E →L[ℝ] Lp ℝ 2 chartMeasure) (direction : Y) (φ : JoinedPhysicalTest Ω) :
    E →L[ℝ] ℝ :=
  let hφ' : MemLp (fun y ↦ fderiv ℝ φ.val y direction) 2 chartMeasure :=
    Continuous.memLp_of_hasCompactSupport
      ((φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (φ.property.2.1.fderiv_apply (𝕜 := ℝ) direction)
  (innerSL ℝ (hφ'.toLp _)).comp before +
    (innerSL ℝ ((memLp_joinedPhysicalTest φ).toLp φ.val)).comp after

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [BorelSpace Y]
  [IsLocallyFiniteMeasure chartMeasure] in
private theorem seedTestPairing_eq_integral {f : Y → ℝ} (hf : MemLp f 2 chartMeasure)
    (u : Lp ℝ 2 chartMeasure) :
    ⟪hf.toLp f, u⟫_ℝ = ∫ y, u y * f y ∂chartMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  simp only [hy, RCLike.inner_apply, conj_trivial]

/-- Vanishing of the slot test is precisely the weak derivative identity
against that chart test. -/
theorem seedJoinedDerivativeTest_eq_zero_iff
    (before after : E →L[ℝ] Lp ℝ 2 chartMeasure) (direction : Y) (φ : JoinedPhysicalTest Ω) (u : E) :
    seedJoinedDerivativeTest before after direction φ u = 0 ↔
      (∫ y, before u y * fderiv ℝ φ.val y direction ∂chartMeasure) +
        (∫ y, after u y * φ.val y ∂chartMeasure) = 0 := by
  rw [seedJoinedDerivativeTest]
  change (⟪_, before u⟫_ℝ + ⟪_, after u⟫_ℝ = 0) ↔ _
  rw [seedTestPairing_eq_integral, seedTestPairing_eq_integral]

/-- Classical derivative slots satisfy the same integration-by-parts test
used to close the trial ball. -/
theorem seedJoinedDerivativeTest_eq_zero_of_classical
    [FiniteDimensional ℝ Y] [Measure.IsAddHaarMeasure chartMeasure]
    (before after : E →L[ℝ] Lp ℝ 2 chartMeasure) (direction : Y)
    (φ : JoinedPhysicalTest Ω) (u : E) {f : Y → ℝ} (hf : Differentiable ℝ f)
    (hf₂ : MemLp f 2 chartMeasure) (hd₂ : MemLp (fun y ↦ fderiv ℝ f y direction) 2 chartMeasure)
    (hbefore : before u = hf₂.toLp f) (hafter : after u = hd₂.toLp _) :
    seedJoinedDerivativeTest before after direction φ u = 0 := by
  rw [seedJoinedDerivativeTest_eq_zero_iff, hbefore, hafter]
  have hfirst : (∫ y, hf₂.toLp f y * fderiv ℝ φ.val y direction ∂chartMeasure) =
      ∫ y, f y * fderiv ℝ φ.val y direction ∂chartMeasure :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun y hy ↦
      congrArg (fun a ↦ a * fderiv ℝ φ.val y direction) hy)
  have hsecond : (∫ y, hd₂.toLp _ y * φ.val y ∂chartMeasure) =
      ∫ y, fderiv ℝ f y direction * φ.val y ∂chartMeasure :=
    integral_congr_ae (hd₂.coeFn_toLp.mono fun y hy ↦ congrArg (fun a ↦ a * φ.val y) hy)
  rw [hfirst, hsecond]
  have hφ : MemLp φ.val 2 chartMeasure := memLp_joinedPhysicalTest φ
  have hφ' : MemLp (fun y ↦ fderiv ℝ φ.val y direction) 2 chartMeasure :=
    Continuous.memLp_of_hasCompactSupport
      ((φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (φ.property.2.1.fderiv_apply (𝕜 := ℝ) direction)
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hd₂.integrable_mul hφ) (hf₂.integrable_mul hφ') (hf₂.integrable_mul hφ)
    (fun y _ ↦ hf y) (fun y _ ↦ φ.property.1.differentiable (by simp) y), neg_add_cancel]

/-- On a whole native chart, the integration-by-parts tests determine the
later slot uniquely once the earlier slot is fixed. -/
theorem seedJoinedDerivativeTest_unique [FiniteDimensional ℝ Y]
    (before after : E →L[ℝ] Lp ℝ 2 chartMeasure) (direction : Y) {u v : E}
    (hbefore : before u = before v)
    (hu : ∀ φ : JoinedPhysicalTest (Set.univ : Set Y),
      seedJoinedDerivativeTest before after direction φ u = 0)
    (hv : ∀ φ : JoinedPhysicalTest (Set.univ : Set Y),
      seedJoinedDerivativeTest before after direction φ v = 0) :
    after u = after v := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (after u)).locallyIntegrable (by norm_num))
    ((Lp.memLp (after v)).locallyIntegrable (by norm_num))
  intro ψ hψ hs
  let φ : JoinedPhysicalTest (Set.univ : Set Y) := ⟨ψ, hψ, hs, subset_univ _⟩
  have h₁ := (seedJoinedDerivativeTest_eq_zero_iff before after direction φ u).mp (hu φ)
  have h₂ := (seedJoinedDerivativeTest_eq_zero_iff before after direction φ v).mp (hv φ)
  rw [hbefore] at h₁
  simpa only [smul_eq_mul, mul_comm (ψ _)] using add_left_cancel (h₁.trans h₂.symm)

end Derivatives

section Chart

variable {S C : Type*} [Fintype S] {X F : S → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℝ (F j)]
  [∀ j, CompleteSpace (F j)]
  {μ : (j : S) → Measure (X j)} {ν : C → (j : S) → Measure (X j)}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {chartMeasure : Measure Y} [IsLocallyFiniteMeasure chartMeasure] {ball Ω : Set Y}
  {B H J K I : Type*} [Fintype J] [Fintype K] [Fintype I]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : ℝ}

omit [Fintype I] in
/-- The projected localized ball is complete in the reference low norm with
the common-chart matching and homogeneous shell trace. -/
theorem isComplete_image_seedJoinedTrialBall_chart {T : Type*}
    (hab : a < b) (radial : K)
    (chart : JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K →L[ℝ]
      JoinedPhysicalEnergyData chartMeasure ball I) (direction : I → Y)
    (forget : SeedJoinedSlots F μ →L[ℝ] JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K)
    (tests : T → SeedJoinedSlots F μ →L[ℝ] ℝ)
    (reweight : (c : C) → (j : S) → Lp (F j) 2 (μ j) →L[ℝ] Lp (F j) 2 (ν c j))
    (ref : C) (href : ∀ j (u : Lp (F j) 2 (μ j)), ‖reweight ref j u‖ = ‖u‖)
    (radius : ℝ) :
    IsComplete (forget '' seedJoinedTrialBall forget
      (joinedChartDirichletEnergy (Ω := Ω) hab radial chart direction) tests reweight radius) := by
  refine isComplete_image_seedJoinedTrialBall forget _ ?_ tests reweight ref href radius
  have hset : (joinedChartDirichletEnergy (Ω := Ω) hab radial chart direction :
      Set (JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K)) =
      (⋂ j, ⋂ φ : JoinedPhysicalTest Ω,
        {v | joinedPhysicalDerivativeTest direction j φ (chart v) = 0}) ∩
      {v | joinedShellTrace hab radial v = 0} := by
    ext v
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact mem_joinedChartDirichletEnergy hab radial Ω chart direction v
  rw [hset]
  exact (isClosed_iInter fun j ↦ isClosed_iInter fun φ ↦
    isClosed_eq ((joinedPhysicalDerivativeTest direction j φ).continuous.comp chart.continuous)
      continuous_const).inter (isClosed_eq (joinedShellTrace hab radial).continuous continuous_const)

omit [Fintype I] [∀ j, CompleteSpace (F j)] in
/-- Every projected field keeps the joined matching and the zero outer trace
and has a lift with the higher tests and all the center bounds. -/
theorem seedJoinedTrialBall_chart_data {T : Type*}
    (hab : a < b) (radial : K)
    (chart : JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K →L[ℝ]
      JoinedPhysicalEnergyData chartMeasure ball I) (direction : I → Y)
    (forget : SeedJoinedSlots F μ →L[ℝ] JoinedEnergyData B (Lp H 2 (shellIntervalMeasure a b)) J K)
    (tests : T → SeedJoinedSlots F μ →L[ℝ] ℝ)
    (reweight : (c : C) → (j : S) → Lp (F j) 2 (μ j) →L[ℝ] Lp (F j) 2 (ν c j))
    (radius : ℝ) {z}
    (hz : z ∈ forget '' seedJoinedTrialBall forget
      (joinedChartDirichletEnergy (Ω := Ω) hab radial chart direction) tests reweight radius) :
    (∀ j (φ : JoinedPhysicalTest Ω), joinedPhysicalDerivativeTest direction j φ (chart z) = 0) ∧
      joinedShellTrace hab radial z = 0 ∧
      ∃ u, forget u = z ∧ (∀ t, tests t u = 0) ∧
        ∀ c, seedJoinedCenterNorm reweight c u ≤ radius := by
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨hmatch, htrace⟩ :=
    (mem_joinedChartDirichletEnergy hab radial Ω chart direction _).mp hu.1
  exact ⟨hmatch, htrace, u, rfl, hu.2.1, hu.2.2⟩

end Chart

section Difference

variable {X Y C V P Q : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty C]
  [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Blending two native representations multiplies their outputs by the
partition weights, leaving the weights outside differentiation of the field. -/
@[expose] def seedBlendedOperator (χ : X → ℝ)
    (physical outer : V →ₗ[ℝ] X → ℝ) : V →ₗ[ℝ] X → ℝ where
  toFun u x := χ x * physical u x + (1 - χ x) * outer u x
  map_add' u v := by
    funext x
    simp only [map_add, Pi.add_apply, mul_add]
    ring
  map_smul' a u := by
    funext x
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Subtraction of the two inverse equations cancels the single cut residual
in each chart. The undamped difference acts on the second output, and the
chirp estimate puts the resulting difference within half the trial distance. -/
theorem seed_joined_inverse_difference_le
    {μ : C → Measure X} {ν : C → Measure Y}
    (Db Eb : V →ₗ[ℝ] X → ℝ) (Do Eo : V →ₗ[ℝ] Y → ℝ)
    (Jb : V →ₗ[ℝ] X → P) (Jo : V →ₗ[ℝ] Y → Q)
    {Ab Bb : X → P →L[ℝ] ℝ} {Ao Bo : Y → Q →L[ℝ] ℝ}
    (u₁ u₂ : V) (lowNorm : V → ℝ) (cutB residualB : X → ℝ) (cutO residualO : Y → ℝ)
    (eq₁b : ∀ x, Db u₁ x + Ab x (Jb u₁ x) = -cutB x * residualB x)
    (eq₂b : ∀ x, Eb u₂ x + Bb x (Jb u₂ x) = -cutB x * residualB x)
    (eq₁o : ∀ y, Do u₁ y + Ao y (Jo u₁ y) = -cutO y * residualO y)
    (eq₂o : ∀ y, Eo u₂ y + Bo y (Jo u₂ y) = -cutO y * residualO y)
    {v w : X → P} {V₁ W₁ : Y → Q} {lip M gain L base d δ : ℝ}
    (hlip : 0 ≤ lip) (hM : 0 ≤ M) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hbase : L * base ≤ 1 / 4) (hchirp : L * (lip * M * gain) * |δ| ≤ 1 / 4)
    (hb : ∀ c, MemLp ((Eb - Db) u₂) 2 (μ c) ∧ MemLp ((Eo - Do) u₂) 2 (ν c) ∧
      lpNorm ((Eb - Db) u₂) 2 (μ c) + lpNorm ((Eo - Do) u₂) 2 (ν c) ≤ base * d)
    (hvb : ∀ c, MemLp (fun x ↦ v x - w x) 2 (μ c))
    (hvo : ∀ c, MemLp (fun y ↦ V₁ y - W₁ y) 2 (ν c))
    (hjet : ∀ c, lpNorm (fun x ↦ v x - w x) 2 (μ c) +
      lpNorm (fun y ↦ V₁ y - W₁ y) 2 (ν c) ≤ gain * d)
    (hAb : ∀ x, ‖Bb x - Ab x‖ ≤ lip * |δ| * ‖v x - w x‖)
    (hAo : ∀ y, ‖Bo y - Ao y‖ ≤ lip * |δ| * ‖V₁ y - W₁ y‖)
    (hqb : ∀ x, ‖Jb u₂ x‖ ≤ M) (hqo : ∀ y, ‖Jo u₂ y‖ ≤ M)
    (hmb : ∀ c, AEStronglyMeasurable (fun x ↦ (Bb x - Ab x) (Jb u₂ x)) (μ c))
    (hmo : ∀ c, AEStronglyMeasurable (fun y ↦ (Bo y - Ao y) (Jo u₂ y)) (ν c))
    (hInv : ∀ u, lowNorm u ≤ L * seedLocalizedSourceNorm μ ν
      (fun x ↦ Db u x + Ab x (Jb u x)) (fun y ↦ Do u y + Ao y (Jo u y))) :
    lowNorm (u₁ - u₂) ≤ (1 / 2) * d := by
  have hball := seed_chirp_subtract_output_equations Db Eb Jb Ab Bb u₁ u₂
    (fun x ↦ -cutB x * residualB x) eq₁b eq₂b
  have houter := seed_chirp_subtract_output_equations Do Eo Jo Ao Bo u₁ u₂
    (fun y ↦ -cutO y * residualO y) eq₁o eq₂o
  have h := hInv (u₁ - u₂)
  rw [hball, houter] at h
  exact seed_chirp_low_contraction_slack (q := fun x ↦ (Jb u₂ x, (0 : ℝ)))
    (r := fun y ↦ (Jo u₂ y, (0 : ℝ))) hlip hM hL hd hbase hchirp hb hvb hvo hjet hAb hAo
    (fun x ↦ by simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using hqb x)
    (fun y ↦ by simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using hqo y)
    hmb hmo h

end Difference

section Iteration

variable {A E : Type*} [NormedAddCommGroup E]

/-- Geometric iteration in the localized low norm converges in the low image
of the high ball. The limit and its own update have identical low slots.
An injective low projection on the derivative graph then identifies the two
high fields as well. -/
theorem exists_fixedPoint_low_of_half_contraction
    {s : Set A} (forget : A → E) (step : A → A) (start : A)
    (hstart : start ∈ s) (hstep : MapsTo step s s) (hcomplete : IsComplete (forget '' s))
    (N : E → ℝ) (M : ℝ)
    (href : ∀ z, ‖z‖ ≤ N z) (huniform : ∀ z, N z ≤ M * ‖z‖)
    (hcontract : ∀ u ∈ s, ∀ v ∈ s,
      N (forget (step u) - forget (step v)) ≤ (1 / 2) * N (forget u - forget v)) :
    ∃ u ∈ s, forget (step u) = forget u ∧
      Tendsto (fun n : ℕ ↦ N (forget ((step^[n]) start) - forget u)) atTop (𝓝 0) ∧
      (Set.InjOn forget s → step u = u) := by
  let seq (n : ℕ) := (step^[n]) start
  have hsucc (n : ℕ) : seq (n + 1) = step (seq n) :=
    Function.iterate_succ_apply' step n start
  have hmem (n : ℕ) : seq n ∈ s := by
    induction n with
    | zero => exact hstart
    | succ n ih => rw [hsucc]; exact hstep ih
  have hgeo (n : ℕ) : N (forget (seq n) - forget (seq (n + 1))) ≤
      N (forget (seq 0) - forget (seq 1)) * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih =>
      calc
        _ ≤ (1 / 2 : ℝ) * N (forget (seq n) - forget (seq (n + 1))) := by
          simpa only [hsucc n, hsucc (n + 1)] using hcontract _ (hmem n) _ (hmem (n + 1))
        _ ≤ _ := by
          rw [pow_succ, ← mul_assoc, mul_comm (1 / 2 : ℝ)]
          exact mul_le_mul_of_nonneg_right ih (by norm_num)
  have hcauchy : CauchySeq (fun n ↦ forget (seq n)) :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) _ (by norm_num) fun n ↦ by
      rw [dist_eq_norm]
      exact (href _).trans (hgeo n)
  obtain ⟨z, ⟨u, hu, rfl⟩, hlim⟩ :=
    cauchySeq_tendsto_of_isComplete hcomplete (fun n ↦ mem_image_of_mem forget (hmem n)) hcauchy
  have hdist : Tendsto (fun n ↦ ‖forget (seq n) - forget u‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hlim
  have hlocal : Tendsto (fun n ↦ N (forget (seq n) - forget u)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ (norm_nonneg _).trans (href _)) (fun _ ↦ huniform _)
      (by simpa only [mul_zero] using tendsto_const_nhds.mul hdist (a := M))
  have hown : Tendsto (fun n ↦ forget (seq (n + 1))) atTop (𝓝 (forget (step u))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun n ↦ (1 / 2 : ℝ) * N (forget (seq n) - forget u))
      (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
    · rw [dist_eq_norm, hsucc]
      exact (href _).trans (hcontract _ (hmem n) _ hu)
    · simpa only [mul_zero] using tendsto_const_nhds.mul hlocal (a := (1 / 2 : ℝ))
  have hfix : forget (step u) = forget u :=
    tendsto_nhds_unique hown ((tendsto_add_atTop_iff_nat 1).mpr hlim)
  exact ⟨u, hu, hfix, hlocal, fun hinj ↦ hinj (hstep hu) hu hfix⟩

end Iteration

end NLW
