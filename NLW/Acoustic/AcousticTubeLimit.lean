module

public import NLW.Acoustic.TorusTube
public import NLW.Acoustic.TransverseBump
public import NLW.Scalar.BoxCoordinates
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import NLW.Radial.WeakPairing
import Mathlib.MeasureTheory.Function.Holder

/-! # Weak limits of transverse averages on acoustic time segments

The integer Sobolev norm is the Hilbert norm of the finite family of
longitudinal and spatial weak derivatives. For the undifferentiated field,
spatial integration by parts is also imposed against tests crossing the
spatial boundary. It expresses the homogeneous Dirichlet condition by
weak differentiation of the zero extension within the open time interval.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

/-- A bounded family in a real Hilbert space has a weak limit along a finer
nontrivial filter. The same bound holds at the limit. -/
theorem exists_weak_limit_of_eventually_norm_le
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {l : Filter ι} [l.NeBot] {u : ι → H} {M : ℝ} (hM : ∀ᶠ i in l, ‖u i‖ ≤ M) :
    ∃ (g : Filter ι) (x : H), g.NeBot ∧ g ≤ l ∧ ‖x‖ ≤ M ∧
      Tendsto (fun i ↦ toWeakSpace ℝ H (u i)) g (𝓝 (toWeakSpace ℝ H x)) := by
  let G : Ultrafilter ι := Ultrafilter.of l
  have hGl : (↑G : Filter ι) ≤ l := Ultrafilter.of_le l
  have hM₀ : 0 ≤ M := by
    obtain ⟨i, hi⟩ := hM.exists
    exact (norm_nonneg (u i)).trans hi
  have hpair (y : H) : ∃ t : ℝ, |t| ≤ M * ‖y‖ ∧
      Tendsto (fun i ↦ ⟪u i, y⟫_ℝ) (↑G : Filter ι) (𝓝 t) := by
    have hmem : ∀ᶠ i in (↑G : Filter ι), ⟪u i, y⟫_ℝ ∈ Icc (-(M * ‖y‖)) (M * ‖y‖) := by
      filter_upwards [hGl hM] with i hi
      exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg y)))
    obtain ⟨t, ht, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds'
      (G.map (fun i ↦ ⟪u i, y⟫_ℝ)) hmem
    exact ⟨t, abs_le.mpr ht, hlim⟩
  choose q hq hlim using hpair
  let qₗ : H →ₗ[ℝ] ℝ :=
    { toFun := q
      map_add' := fun a b ↦ tendsto_nhds_unique
        (by simpa only [inner_add_right] using hlim (a + b)) ((hlim a).add (hlim b))
      map_smul' := fun c a ↦ tendsto_nhds_unique
        (by simpa only [real_inner_smul_right] using hlim (c • a)) ((hlim a).const_mul c) }
  let Q : StrongDual ℝ H := qₗ.mkContinuous M (fun y ↦ hq y)
  let x := (InnerProductSpace.toDual ℝ H).symm Q
  have hxy (y : H) : ⟪x, y⟫_ℝ = q y := InnerProductSpace.toDual_symm_apply
  refine ⟨↑G, x, inferInstance, hGl, ?_, ?_⟩
  · calc
      ‖x‖ = ‖Q‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map Q
      _ ≤ M := qₗ.mkContinuous_norm_le hM₀ _
  · apply tendsto_weakSpace_iff_inner.mpr
    intro y
    rw [real_inner_comm x y, hxy]
    exact (hlim y).congr fun i ↦ real_inner_comm y (u i)

/-- Four-coordinate multiindices of total order at most `k`. Coordinate zero
represents longitudinal time. -/
abbrev AcousticMultiIndex (k : ℕ) :=
  {α : Fin 4 → Fin (k + 1) // (∑ i, (α i : ℕ)) ≤ k}

namespace AcousticMultiIndex

/-- The multiindex of the field itself. -/
def zero (k : ℕ) : AcousticMultiIndex k :=
  ⟨fun _ ↦ 0, by simp⟩

/-- The total derivative order of a multiindex. -/
def order {k : ℕ} (α : AcousticMultiIndex k) : ℕ :=
  ∑ i, (α.val i : ℕ)

/-- The second multiindex is obtained by differentiating in coordinate `i`. -/
def IsSuccessor {k : ℕ} (α β : AcousticMultiIndex k) (i : Fin 4) : Prop :=
  ∀ j, (β.val j : ℕ) = (α.val j : ℕ) + if j = i then 1 else 0

/-- Every coordinate derivative of a multiindex below the order cap is
again represented in the jet. -/
theorem exists_isSuccessor_of_order_lt {k : ℕ} {α : AcousticMultiIndex k}
    (h : α.order < k) (i : Fin 4) : ∃ β, α.IsSuccessor β i := by
  let val (j : Fin 4) : ℕ := (α.val j : ℕ) + if j = i then 1 else 0
  have hsum : ∑ j, val j = α.order + 1 := by
    simp [val, order, Finset.sum_add_distrib, eq_comm]
  have hle : ∑ j, val j ≤ k := hsum ▸ Nat.succ_le_of_lt h
  have hval (j : Fin 4) : val j < k + 1 := Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hle)
  exact ⟨⟨fun j ↦ ⟨val j, hval j⟩, hle⟩, fun _ ↦ rfl⟩

end AcousticMultiIndex

/-- The finite product of the segment's scalar `L²` derivative spaces with its
square-sum norm. The measure is restricted to the spacetime cylinder. -/
abbrev AcousticSegmentJet (k : ℕ) (I : Set ℝ) (B : Set Space) :=
  PiLp 2 (fun _ : AcousticMultiIndex k ↦ Lp ℝ 2 (volume.restrict (I ×ˢ B)))

/-- Integration by parts for a pair of entries in the derivative family.
The unrestricted spatial tests in the Dirichlet identity are the weak
derivative tests for zero extensions through the lateral boundary. -/
@[expose] def AcousticSegmentIBP {I : Set ℝ} {B : Set Space} (Ω : Set (ℝ × Space))
    (i : Fin 4) (u v : Lp ℝ 2 (volume.restrict (I ×ˢ B))) : Prop :=
  ∀ φ : ℝ × Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ z, u z * spacetimeBasisPartial i φ z ∂volume.restrict (I ×ˢ B)) =
      -∫ z, v z * φ z ∂volume.restrict (I ×ˢ B)

/-- The derivative relations yield the integer Sobolev jet of the zero-order
entry. For its first spatial derivatives, the relations also test across
the lateral boundary, which imposes the zero-extension Dirichlet condition. -/
@[expose] def IsAcousticDirichletJet {k : ℕ} {I : Set ℝ} {B : Set Space}
    (u : AcousticSegmentJet k I B) : Prop :=
  (∀ (α β : AcousticMultiIndex k) (i : Fin 4), α.IsSuccessor β i →
    AcousticSegmentIBP (I ×ˢ B) i (u α) (u β)) ∧
  (∀ (β : AcousticMultiIndex k) (i : Fin 4), i ≠ 0 →
    (AcousticMultiIndex.zero k).IsSuccessor β i →
    AcousticSegmentIBP (I ×ˢ (univ : Set Space)) i (u (AcousticMultiIndex.zero k)) (u β))

private theorem inner_memLp_test {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} (hφ : MemLp φ 2 μ) (u : Lp ℝ 2 μ) :
    ⟪hφ.toLp φ, u⟫_ℝ = ∫ z, u z * φ z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hφ] with z hz
  simp only [hz, RCLike.inner_apply, conj_trivial]

private theorem memLp_spacetimeBasisPartial_test
    {μ : Measure (ℝ × Space)} [IsLocallyFiniteMeasure μ] (i : Fin 4)
    {φ : ℝ × Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp (spacetimeBasisPartial i φ) 2 μ := by
  have hCont : Continuous (spacetimeBasisPartial i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hCont.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (spacetimeBasisDirection i))

/-- Weak convergence of the finite jet passes each integration-by-parts
identity, including identities whose test support meets the spatial boundary. -/
theorem acousticSegmentIBP_of_tendsto_weak
    {ι : Type*} {l : Filter ι} [l.NeBot] {k : ℕ} {I : Set ℝ} {B : Set Space}
    {u : ι → AcousticSegmentJet k I B} {x : AcousticSegmentJet k I B}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) l (𝓝 (toWeakSpace ℝ _ x)))
    {Ω : Set (ℝ × Space)} {i : Fin 4} {α β : AcousticMultiIndex k}
    (h : ∀ᶠ n in l, AcousticSegmentIBP Ω i (u n α) (u n β)) :
    AcousticSegmentIBP Ω i (x α) (x β) := by
  intro φ hφ hc hs
  let μ : Measure (ℝ × Space) := volume.restrict (I ×ˢ B)
  have hφ₂ : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hc
  have hd₂ : MemLp (spacetimeBasisPartial i φ) 2 μ :=
    memLp_spacetimeBasisPartial_test i hφ hc
  have hα := tendsto_weakSpace_iff_inner.mp
    (tendsto_weakSpace_apply (PiLp.proj (𝕜 := ℝ) 2 _ α) hu) (hd₂.toLp _)
  have hβ := tendsto_weakSpace_iff_inner.mp
    (tendsto_weakSpace_apply (PiLp.proj (𝕜 := ℝ) 2 _ β) hu) (hφ₂.toLp _)
  change Tendsto (fun n ↦ ⟪hd₂.toLp _, u n α⟫_ℝ) l (𝓝 (⟪hd₂.toLp _, x α⟫_ℝ)) at hα
  change Tendsto (fun n ↦ ⟪hφ₂.toLp _, u n β⟫_ℝ) l (𝓝 (⟪hφ₂.toLp _, x β⟫_ℝ)) at hβ
  simp only [inner_memLp_test] at hα hβ
  exact tendsto_nhds_unique (hα.congr' (h.mono fun n hn ↦ hn φ hφ hc hs)) hβ.neg

/-- An eventually homogeneous Dirichlet Sobolev jet remains a homogeneous
Dirichlet Sobolev jet under weak convergence. -/
theorem isAcousticDirichletJet_of_tendsto_weak
    {ι : Type*} {l : Filter ι} [l.NeBot] {k : ℕ} {I : Set ℝ} {B : Set Space}
    {u : ι → AcousticSegmentJet k I B} {x : AcousticSegmentJet k I B}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) l (𝓝 (toWeakSpace ℝ _ x)))
    (h : ∀ᶠ n in l, IsAcousticDirichletJet (u n)) :
    IsAcousticDirichletJet x := by
  exact ⟨fun α β i hi ↦ acousticSegmentIBP_of_tendsto_weak hu
    (h.mono fun _ hn ↦ hn.1 α β i hi),
    fun β i hi hβ ↦ acousticSegmentIBP_of_tendsto_weak hu
      (h.mono fun _ hn ↦ hn.2 β i hi hβ)⟩

/-- A bounded approximate Dirichlet solution family on a finite segment
yields an exact solution with the same Sobolev bound if the equation defects
are bounded by a vanishing transverse modulus times a uniform constant. -/
theorem exists_acoustic_segment_solution_of_residual
    {ι : Type*} {l : Filter ι} [l.NeBot] {m : ℕ} {I : Set ℝ} {B : Set Space}
    (A : AcousticSegmentJet (m + 1) I B →L[ℝ] Lp ℝ 2 (volume.restrict (I ×ˢ B)))
    (F : Lp ℝ 2 (volume.restrict (I ×ˢ B)))
    {u : ι → AcousticSegmentJet (m + 1) I B} {C K : ℝ} {modulus : ι → ℝ}
    (hJet : ∀ᶠ n in l, IsAcousticDirichletJet (u n))
    (hBound : ∀ᶠ n in l, ‖u n‖ ≤ C)
    (hResidual : ∀ᶠ n in l, ‖A (u n) - F‖ ≤ modulus n * K)
    (hmodulus : Tendsto modulus l (𝓝 0)) :
    ∃ x, IsAcousticDirichletJet x ∧ A x = F ∧ ‖x‖ ≤ C := by
  obtain ⟨g, x, hg, hgl, hx, hu⟩ := exists_weak_limit_of_eventually_norm_le hBound
  have : g.NeBot := hg
  refine ⟨x, isAcousticDirichletJet_of_tendsto_weak hu (hgl hJet), ?_, hx⟩
  have hStrong : Tendsto (fun n ↦ A (u n)) g (𝓝 F) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (hgl hResidual) ?_
    simpa only [zero_mul] using (hmodulus.mono_left hgl).mul_const K
  apply ext_inner_left ℝ
  intro y
  exact tendsto_nhds_unique
    (tendsto_weakSpace_iff_inner.mp (tendsto_weakSpace_apply A hu) y)
    (((innerSL ℝ y).continuous.tendsto F).comp hStrong)

/-- A second-order segment operator with essentially bounded coefficients,
acting on the coordinate jet. -/
noncomputable def acousticSegmentOperator {k : ℕ} {I : Set ℝ} {B : Set Space}
    (b : AcousticMultiIndex k → Lp ℝ ∞ (volume.restrict (I ×ˢ B))) :
    AcousticSegmentJet k I B →L[ℝ] Lp ℝ 2 (volume.restrict (I ×ˢ B)) :=
  ∑ α ∈ Finset.univ.filter (fun α : AcousticMultiIndex k ↦ α.order ≤ 2),
    ((ContinuousLinearMap.mul ℝ ℝ).holderL _ ∞ 2 2 (b α)).comp
      (PiLp.proj (𝕜 := ℝ) 2 _ α)

/-- The segment operator is represented by the sum of the coefficient times
the corresponding weak derivative for each term of order at most two. -/
theorem acousticSegmentOperator_apply_ae {k : ℕ} {I : Set ℝ} {B : Set Space}
    (b : AcousticMultiIndex k → Lp ℝ ∞ (volume.restrict (I ×ˢ B)))
    (u : AcousticSegmentJet k I B) :
    (acousticSegmentOperator b u : (ℝ × Space) → ℝ) =ᵐ[volume.restrict (I ×ˢ B)]
      fun z ↦ ∑ α ∈ Finset.univ.filter (fun α : AcousticMultiIndex k ↦ α.order ≤ 2),
        b α z * u α z := by
  simp only [acousticSegmentOperator, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h α := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (b α) (u α)
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact Finset.sum_congr rfl fun α _ ↦ hz α

/-- For every positive width cap one can choose a normalized bump inside that
cap and inside the injective torus tube. -/
theorem exists_torus_tube_bump {v e : ℝ × ℝ} (hv : v.1 ≠ 0)
    (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0) (T : ℝ)
    {J ρ : ℝ} (hJ : 0 < J) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧
      Set.InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r} ∧
      ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ {η | |η| < r / 2} ∧ eLpNorm χ 2 (ENNReal.ofReal J • volume) = 1 := by
  obtain ⟨R, hR, hTube⟩ := exists_torus_tube_injOn hv hirr he T
  let r := min R ρ
  have hr : 0 < r := lt_min hR hρ
  obtain ⟨χ, hχ, hc, hs, hn⟩ := exists_normalized_transverse_bump hJ hr
  have hsub : {z : ℝ × ℝ | |z.1| < 2 * T ∧ |z.2| < r} ⊆
      {z : ℝ × ℝ | |z.1| < 2 * T ∧ |z.2| < R} :=
    fun _ hz ↦ ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
  exact ⟨r, hr, min_le_right _ _, hTube.mono hsub, χ, hχ, hc, hs,
    eLpNorm_two_transverse_bump hJ hχ.continuous hc hn⟩

section Average

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {χ : Y → ℝ} (hχ : AEStronglyMeasurable χ ν) (hn : eLpNorm χ 2 ν = 1)

/-- Testing a transverse average against a base `L²` test is equivalent to
testing the tube field against the test lifted by the transverse cutoff. -/
theorem integral_transverseAverageLp_mul (U : Lp ℝ 2 (μ.prod ν))
    {φ : X → ℝ} (hφ : MemLp φ 2 μ) :
    (∫ x, transverseAverageLp hχ hn U x * φ x ∂μ) =
      ∫ z, U z * (χ z.2 * φ z.1) ∂μ.prod ν := by
  have hcoe : (transverseEmbedLp hχ hn (hφ.toLp φ) : X × Y → ℝ) =ᵐ[μ.prod ν]
      fun z ↦ χ z.2 * φ z.1 := by
    refine (coe_transverseEmbedLp hχ hn _).trans ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (MemLp.coeFn_toLp hφ)] with z hz
    simp only [transverseEmbed, smul_eq_mul, hz]
  have hInt : Integrable (fun z ↦ U z * (χ z.2 * φ z.1)) (μ.prod ν) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (transverseEmbedLp hχ hn (hφ.toLp φ)) U).congr ?_
    filter_upwards [hcoe] with z hz
    simp only [RCLike.inner_apply, conj_trivial, hz]
  rw [integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards [coe_transverseAverageLp hχ hn U] with x hx
  rw [hx, transverseAverage, ← integral_mul_const]
  simp only [smul_eq_mul]
  congr 1
  funext y
  rw [mul_assoc, mul_left_comm]

omit [SFinite μ] in
/-- If the tube residual is measured against the lifted source, the segment
equation defect is bounded by the residual's tube `L²` norm. -/
theorem norm_sub_le_of_eq_transverseAverageLp
    (F : Lp ℝ 2 μ) (R : Lp ℝ 2 (μ.prod ν)) {f : Lp ℝ 2 μ}
    (hf : f = transverseAverageLp hχ hn (transverseEmbedLp hχ hn F + R)) :
    ‖f - F‖ ≤ ‖R‖ := by
  have h := (lipschitzWith_transverseAverageLp hχ hn).dist_le_mul
    (transverseEmbedLp hχ hn F + R) (transverseEmbedLp hχ hn F)
  simpa only [NNReal.coe_one, one_mul, ← hf, transverseAverageLp_embedLp,
    dist_eq_norm, add_sub_cancel_left] using h

end Average

/-- Pairing of the weak derivative identity on the tube with the transverse
cutoff times a longitudinal-spatial test. -/
@[expose] def AcousticTubeIBP {I : Set ℝ} {B : Set Space} {ν : Measure ℝ}
    (χ : ℝ → ℝ) (Ω : Set (ℝ × Space)) (i : Fin 4)
    (U V : Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod ν)) : Prop :=
  ∀ φ : ℝ × Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ z, U z * (χ z.2 * spacetimeBasisPartial i φ z.1)
        ∂(volume.restrict (I ×ˢ B)).prod ν) =
      -∫ z, V z * (χ z.2 * φ z.1) ∂(volume.restrict (I ×ˢ B)).prod ν

/-- Transverse averaging commutes with weak differentiation in longitudinal
and spatial coordinates, with the same permitted supports of base tests. -/
theorem acousticSegmentIBP_transverseAverageLp
    {I : Set ℝ} {B : Set Space} {ν : Measure ℝ} [SFinite ν] {χ : ℝ → ℝ}
    (hχ : AEStronglyMeasurable χ ν) (hn : eLpNorm χ 2 ν = 1)
    {Ω : Set (ℝ × Space)} {i : Fin 4}
    {U V : Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod ν)}
    (h : AcousticTubeIBP χ Ω i U V) :
    AcousticSegmentIBP Ω i (transverseAverageLp hχ hn U) (transverseAverageLp hχ hn V) := by
  intro φ hφ hc hs
  have hφ₂ : MemLp φ 2 (volume.restrict (I ×ˢ B)) :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  have hd₂ : MemLp (spacetimeBasisPartial i φ) 2 (volume.restrict (I ×ˢ B)) :=
    memLp_spacetimeBasisPartial_test i hφ hc
  rw [integral_transverseAverageLp_mul hχ hn U hd₂, integral_transverseAverageLp_mul hχ hn V hφ₂]
  exact h φ hφ hc hs

/-- The square-sum Sobolev norm does not increase when taking the transverse
average of each derivative. -/
theorem norm_transverseAverageLp_jet_le {k : ℕ} {I : Set ℝ} {B : Set Space}
    {ν : Measure ℝ} [SFinite ν] {χ : ℝ → ℝ}
    (hχ : AEStronglyMeasurable χ ν) (hn : eLpNorm χ 2 ν = 1)
    (U : PiLp 2 (fun _ : AcousticMultiIndex k ↦ Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod ν))) :
    ‖(WithLp.toLp 2 fun α ↦ transverseAverageLp hχ hn (U α) : AcousticSegmentJet k I B)‖ ≤
      ‖U‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum (fun α _ ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_transverseAverageLp_le hχ hn (U α)))

/-- Integration by parts for the restricted measure gives the weak derivative
of the zero extension on the test domain. For the lateral identity the
test domain is the time interval times the full ambient space. -/
theorem AcousticSegmentIBP.hasWeakSpacetimePartialOn_zeroExtension
    {I : Set ℝ} {B : Set Space} (hI : MeasurableSet I) (hB : MeasurableSet B)
    {Ω : Set (ℝ × Space)} {i : Fin 4} {u v : Lp ℝ 2 (volume.restrict (I ×ˢ B))}
    (h : AcousticSegmentIBP Ω i u v) :
    HasWeakSpacetimePartialOn Ω i ((I ×ˢ B).indicator u) ((I ×ˢ B).indicator v) := by
  have hs := hI.prod hB
  have hLoc (f : Lp ℝ 2 (volume.restrict (I ×ˢ B))) :
      LocallyIntegrable ((I ×ˢ B).indicator (f : ℝ × Space → ℝ)) volume :=
    ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)).locallyIntegrable
      one_le_two
  refine ⟨(hLoc u).locallyIntegrableOn _, (hLoc v).locallyIntegrableOn _, ?_⟩
  intro φ hφ hc hsub
  simpa only [← Set.indicator_mul_left, integral_indicator hs] using h φ hφ hc hsub

/-- On a fixed segment, the estimates in a narrowing family of tubes yield
an exact Dirichlet solution. The inputs are the directional Sobolev bound,
the weak derivative identities tested with the cutoff, and the segment
equation with averaged defect controlled by the transverse modulus. -/
theorem exists_acoustic_segment_solution_of_tube_estimates
    {ι : Type*} {l : Filter ι} [l.NeBot] {m : ℕ} {I : Set ℝ} {B : Set Space}
    {ν : Measure ℝ} [SFinite ν] {χ : ι → ℝ → ℝ}
    (hχ : ∀ n, AEStronglyMeasurable (χ n) ν) (hn : ∀ n, eLpNorm (χ n) 2 ν = 1)
    (b : AcousticMultiIndex (m + 1) → Lp ℝ ∞ (volume.restrict (I ×ˢ B)))
    (F : AcousticSegmentJet m I B)
    (U : ι → PiLp 2 (fun _ : AcousticMultiIndex (m + 1) ↦
      Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod ν)))
    (R : ι → Lp ℝ 2 (volume.restrict (I ×ˢ B)))
    {C K : ℝ} {modulus : ι → ℝ}
    (hInterior : ∀ᶠ n in l, ∀ (α β : AcousticMultiIndex (m + 1)) (i : Fin 4),
      α.IsSuccessor β i → AcousticTubeIBP (χ n) (I ×ˢ B) i (U n α) (U n β))
    (hLateral : ∀ᶠ n in l, ∀ (β : AcousticMultiIndex (m + 1)) (i : Fin 4), i ≠ 0 →
      (AcousticMultiIndex.zero (m + 1)).IsSuccessor β i →
      AcousticTubeIBP (χ n) (I ×ˢ (univ : Set Space)) i
        (U n (AcousticMultiIndex.zero (m + 1))) (U n β))
    (hDirectional : ∀ᶠ n in l, ‖U n‖ ≤ C * ‖F‖)
    (hEquation : ∀ᶠ n in l,
      acousticSegmentOperator b (WithLp.toLp 2 fun α ↦ transverseAverageLp (hχ n) (hn n) (U n α)) =
        F (AcousticMultiIndex.zero m) + R n)
    (hResidual : ∀ᶠ n in l, ‖R n‖ ≤ modulus n * K)
    (hmodulus : Tendsto modulus l (𝓝 0)) :
    ∃ x : AcousticSegmentJet (m + 1) I B, IsAcousticDirichletJet x ∧
      acousticSegmentOperator b x = F (AcousticMultiIndex.zero m) ∧ ‖x‖ ≤ C * ‖F‖ := by
  let u : ι → AcousticSegmentJet (m + 1) I B :=
    fun n ↦ WithLp.toLp 2 (fun α ↦ transverseAverageLp (hχ n) (hn n) (U n α))
  apply exists_acoustic_segment_solution_of_residual (u := u) (K := K)
    (acousticSegmentOperator b) (F (AcousticMultiIndex.zero m)) _ _ _ hmodulus
  · filter_upwards [hInterior, hLateral] with n hInt hLat
    exact ⟨fun α β i hi ↦ acousticSegmentIBP_transverseAverageLp (hχ n) (hn n) (hInt α β i hi),
      fun β i hi hβ ↦ acousticSegmentIBP_transverseAverageLp (hχ n) (hn n) (hLat β i hi hβ)⟩
  · exact hDirectional.mono fun n hD ↦ (norm_transverseAverageLp_jet_le (hχ n) (hn n) (U n)).trans hD
  · filter_upwards [hEquation, hResidual] with n he hr
    change ‖acousticSegmentOperator b
      (WithLp.toLp 2 fun α ↦ transverseAverageLp (hχ n) (hn n) (U n α)) -
        F (AcousticMultiIndex.zero m)‖ ≤ _
    rw [he, add_sub_cancel_left]
    exact hr

end NLW
