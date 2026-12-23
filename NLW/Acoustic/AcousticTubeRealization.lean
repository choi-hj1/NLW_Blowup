module

public import NLW.Acoustic.AcousticTubeLimit
public import NLW.Acoustic.TransverseTubeResidual

import all NLW.Acoustic.AcousticTubeLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Data.List.Perm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Realizing acoustic segment estimates by transverse averaging

The same normalized bump lifts the source and averages the longitudinal and
spatial jets. The ordered differential monomials on the tube are collected
into the coordinate multiindices of the segment operator.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

private theorem contDiff_tubeDeriv_realization
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (v : X) :
    ContDiff ℝ ∞ (tubeDeriv v u) :=
  (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const

private theorem tubeDeriv_comm_realization
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (v w : X) :
    tubeDeriv v (tubeDeriv w u) = tubeDeriv w (tubeDeriv v u) := by
  have h (a b : X) (x : X) :
      tubeDeriv a (tubeDeriv b u) x = fderiv ℝ (fderiv ℝ u) x a b := by
    have hd := ((contDiff_infty_iff_fderiv.mp hu).2.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : X →L[ℝ] ℝ => L a)
      (((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt).comp x hd).fderiv
  funext x
  rw [h, h]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

/-- The base coordinate directions in the Cartesian cover, with zero transverse component. -/
@[expose] noncomputable def acousticTubeDirection (i : Fin 4) : (ℝ × Space) × ℝ :=
  (spacetimeBasisDirection i, 0)

private def acousticMultiIndexWord {k : ℕ} (α : AcousticMultiIndex k) : List (Fin 4) :=
  List.replicate (α.val 0 : ℕ) 0 ++ List.replicate (α.val 1 : ℕ) 1 ++
    List.replicate (α.val 2 : ℕ) 2 ++ List.replicate (α.val 3 : ℕ) 3

private theorem count_acousticMultiIndexWord {k : ℕ} (α : AcousticMultiIndex k) (i : Fin 4) :
    (acousticMultiIndexWord α).count i = (α.val i : ℕ) := by
  fin_cases i <;> simp [acousticMultiIndexWord, List.count_replicate]

/-- The ordered list of directions in a differential monomial. -/
@[expose] def acousticTubeWord (q : TubeJetIndex (Fin 4)) : List (Fin 4) :=
  match q with
  | none => []
  | some (.inl i) => [i]
  | some (.inr (i, j)) => [i, j]

private theorem sum_count_acousticTubeWord (q : TubeJetIndex (Fin 4)) :
    ∑ i : Fin 4, (acousticTubeWord q).count i = (acousticTubeWord q).length := by
  rcases q with (_ | i | ⟨i, j⟩) <;>
    simp [acousticTubeWord, List.count_cons, Finset.sum_add_distrib]

/-- The coordinate multiindex of an ordered tube monomial, with both orders
of a mixed derivative mapped to the same multiindex. -/
@[expose] def acousticTubeJetMultiIndex {k : ℕ} (hk : 2 ≤ k)
    (q : TubeJetIndex (Fin 4)) : AcousticMultiIndex k :=
  ⟨fun i => ⟨(acousticTubeWord q).count i, Nat.lt_succ_of_le
      ((List.count_le_length).trans ((show (acousticTubeWord q).length ≤ 2 by
        rcases q with (_ | i | ⟨i, j⟩) <;> simp [acousticTubeWord]).trans hk))⟩,
    by
      rw [sum_count_acousticTubeWord]
      exact (show (acousticTubeWord q).length ≤ 2 by
        rcases q with (_ | i | ⟨i, j⟩) <;> simp [acousticTubeWord]).trans hk⟩

/-- The orders of the coordinate multiindices associated with tube monomials are at most two. -/
theorem acousticTubeJetMultiIndex_order_le {k : ℕ} (hk : 2 ≤ k) (q : TubeJetIndex (Fin 4)) :
    (acousticTubeJetMultiIndex hk q).order ≤ 2 := by
  unfold AcousticMultiIndex.order
  change ∑ i : Fin 4, (acousticTubeWord q).count i ≤ 2
  rw [sum_count_acousticTubeWord]
  rcases q with (_ | i | ⟨i, j⟩) <;> simp [acousticTubeWord]

private noncomputable def smoothTubePartial
    (i : Fin 4) (u : {u : ((ℝ × Space) × ℝ) → ℝ // ContDiff ℝ ∞ u}) :
    {u : ((ℝ × Space) × ℝ) → ℝ // ContDiff ℝ ∞ u} :=
  ⟨tubeDeriv (acousticTubeDirection i) u.val, contDiff_tubeDeriv_realization u.property _⟩

private theorem acousticTubeWord_foldr_perm (a b : List (Fin 4)) (h : a.Perm b)
    (u : {u : ((ℝ × Space) × ℝ) → ℝ // ContDiff ℝ ∞ u}) :
    a.foldr smoothTubePartial u = b.foldr smoothTubePartial u := by
  let _ : LeftCommutative smoothTubePartial :=
    ⟨fun i j f => Subtype.ext (tubeDeriv_comm_realization f.property (acousticTubeDirection i) (acousticTubeDirection j))⟩
  exact h.foldr_eq u

/-- The classical coordinate multiindex jet of a smooth tube field.
Only the four longitudinal and spatial coordinates are differentiated. -/
noncomputable def acousticTubePartial {k : ℕ} {u : ((ℝ × Space) × ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (α : AcousticMultiIndex k) : ((ℝ × Space) × ℝ) → ℝ :=
  ((acousticMultiIndexWord α).foldr smoothTubePartial ⟨u, hu⟩).val

/-- Every classical tube jet of a smooth field is smooth. -/
theorem contDiff_acousticTubePartial {k : ℕ} {u : ((ℝ × Space) × ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (α : AcousticMultiIndex k) :
    ContDiff ℝ ∞ (acousticTubePartial hu α) :=
  ((acousticMultiIndexWord α).foldr smoothTubePartial ⟨u, hu⟩).property

/-- The zeroth entry of the classical tube jet is the field. -/
@[simp] theorem acousticTubePartial_zero {k : ℕ} {u : ((ℝ × Space) × ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) : acousticTubePartial hu (AcousticMultiIndex.zero k) = u := by
  have hw : acousticMultiIndexWord (AcousticMultiIndex.zero k) = [] := by simp [acousticMultiIndexWord, AcousticMultiIndex.zero]
  simp only [acousticTubePartial, hw, List.foldr_nil]

/-- Differentiating a classical tube jet in a base coordinate gives its successor entry. -/
theorem tubeDeriv_acousticTubePartial {k : ℕ} {u : ((ℝ × Space) × ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) {α β : AcousticMultiIndex k} {i : Fin 4}
    (h : α.IsSuccessor β i) :
    tubeDeriv (acousticTubeDirection i) (acousticTubePartial hu α) = acousticTubePartial hu β := by
  unfold AcousticMultiIndex.IsSuccessor at h
  have hp : (i :: acousticMultiIndexWord α).Perm (acousticMultiIndexWord β) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [List.count_cons, count_acousticMultiIndexWord, count_acousticMultiIndexWord, h j]
    by_cases he : j = i
    · subst j
      simp [Nat.add_comm]
    · simp [he, Ne.symm he]
  exact congrArg Subtype.val (acousticTubeWord_foldr_perm _ _ hp ⟨u, hu⟩)

/-- The ordered monomials in the coefficient-freezing identity are exactly the
corresponding entries in the classical multiindex jet. -/
theorem tubeJet_eq_acousticTubePartial {k : ℕ} (hk : 2 ≤ k)
    {u : ((ℝ × Space) × ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (q : TubeJetIndex (Fin 4)) :
    tubeJet acousticTubeDirection u q = acousticTubePartial hu (acousticTubeJetMultiIndex hk q) := by
  have hp : (acousticTubeWord q).Perm (acousticMultiIndexWord (acousticTubeJetMultiIndex hk q)) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [count_acousticMultiIndexWord]
    rfl
  have he := congrArg Subtype.val (acousticTubeWord_foldr_perm _ _ hp ⟨u, hu⟩)
  rcases q with (_ | i | ⟨i, j⟩) <;> exact he

/-- For an angular-cover solution, the classical tube jets through order two
are the corresponding lifted angular-time and spatial derivatives. In
particular, this includes the mixed derivatives used by the tube operator. -/
theorem acousticTubePartial_angularTimeTubeWithSpace {k : ℕ} (hk : 2 ≤ k)
    {N : ℕ} {ε : ℝ} {e : ℝ × ℝ} {u : (ℝ × ℝ) × Space → ℝ} (hu : ContDiff ℝ ∞ u)
    (q : TubeJetIndex (Fin 4)) :
    acousticTubePartial (hu.comp (angularTimeTubeWithSpace N ε e).contDiff)
        (acousticTubeJetMultiIndex hk q) =
      tubeJet (fun i =>
        ((spacetimeBasisDirection i).1 • (ε⁻¹ • angularTime N), (spacetimeBasisDirection i).2))
        u q ∘ angularTimeTubeWithSpace N ε e := by
  rw [← tubeJet_eq_acousticTubePartial hk]
  have hd (i : Fin 4) :
      angularTimeTubeWithSpace N ε e (acousticTubeDirection i) =
        ((spacetimeBasisDirection i).1 • (ε⁻¹ • angularTime N), (spacetimeBasisDirection i).2) := by
    simpa only [acousticTubeDirection, Prod.mk.eta] using
      angularTimeTubeWithSpace_baseDirection (N := N) (ε := ε) (e := e)
        (spacetimeBasisDirection i).1 (spacetimeBasisDirection i).2
  simpa only [hd] using tubeJet_comp_continuousLinearMap
    (angularTimeTubeWithSpace N ε e) acousticTubeDirection hu q

section AveragedEquation

variable {I : Set ℝ} {B : Set Space} {ν : Measure ℝ}
local notation "Base" => ℝ × Space
local notation "Tube" => (ℝ × Space) × ℝ
local notation "μ" => (volume.restrict (Set.prod I B) : Measure Base)

/-- The lifted classical jet as a finite square-sum of restricted product
(L²) spaces, using the same Jacobian measure in every coordinate. -/
noncomputable def acousticTubeLpJet {k : ℕ} {u : Tube → ℝ} (hu : ContDiff ℝ ∞ u)
    (hU : ∀ α : AcousticMultiIndex k, MemLp (acousticTubePartial hu α) 2 ((μ).prod ν)) :
    PiLp 2 (fun _ : AcousticMultiIndex k => Lp ℝ 2 ((μ).prod ν)) :=
  WithLp.toLp 2 fun α => (hU α).toLp _

/-- Collect the central values of ordered coefficients with the same
coordinate multiindex, including the two orderings of mixed derivatives. -/
@[expose] noncomputable def acousticTubeCentralCoefficient {k : ℕ} (hk : 2 ≤ k)
    (c : TubeJetIndex (Fin 4) → Tube → ℝ) (α : AcousticMultiIndex k) (x : Base) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q => acousticTubeJetMultiIndex hk q = α), c q (x, 0)

private theorem acousticTubeCentral_sum {k : ℕ} (hk : 2 ≤ k)
    (c : TubeJetIndex (Fin 4) → Tube → ℝ) (d : AcousticMultiIndex k → ℝ) (x : Base) :
    (∑ α ∈ Finset.univ.filter (fun α : AcousticMultiIndex k => α.order ≤ 2),
      acousticTubeCentralCoefficient hk c α x * d α) =
      ∑ q, c q (x, 0) * d (acousticTubeJetMultiIndex hk q) := by
  classical
  let f := acousticTubeJetMultiIndex hk
  let S := Finset.univ.filter (fun α : AcousticMultiIndex k => α.order ≤ 2)
  have hmap : ∀ q ∈ (Finset.univ : Finset (TubeJetIndex (Fin 4))), f q ∈ S :=
    fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, acousticTubeJetMultiIndex_order_le hk q⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun q => c q (x, 0) * d (f q))]
  apply Finset.sum_congr rfl
  intro α _
  rw [acousticTubeCentralCoefficient, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  change _ = c q (x, 0) * d (acousticTubeJetMultiIndex hk q)
  rw [(Finset.mem_filter.mp hq).2]

/-- On a smooth lifted solution the segment operator applied to the averaged
jet equals the same source plus the actual transverse coefficient residual.
Its norm is bounded by the half-width, the transverse Lipschitz constants,
and the directional Sobolev norm of that solution. -/
theorem acousticSegmentOperator_average_eq_of_smooth_tube
    [IsLocallyFiniteMeasure ν] [SFinite ν] {k : ℕ} (hk : 2 ≤ k)
    (hs : MeasurableSet (I ×ˢ B)) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hn : eLpNorm χ 2 ν = 1)
    {r : ℝ} (hr : 0 < r) (hχr : tsupport χ ⊆ {η | |η| < r / 2})
    {u : Tube → ℝ} (hu : ContDiff ℝ ∞ u)
    (hU : ∀ α : AcousticMultiIndex k, MemLp (acousticTubePartial hu α) 2 ((μ).prod ν))
    (c : TubeJetIndex (Fin 4) → Tube → ℝ) (hcont : ∀ q, Continuous (c q))
    (b : AcousticMultiIndex k → Lp ℝ ∞ μ)
    (hb : ∀ α, (b α : Base → ℝ) =ᵐ[μ] acousticTubeCentralCoefficient hk c α)
    (F : Lp ℝ 2 μ)
    (hEq : ∀ᵐ x ∂μ, ∀ η ∈ tsupport χ,
      tubeOperator acousticTubeDirection c u (x, η) = χ η * F x)
    (L : TubeJetIndex (Fin 4) → ℝ) (hL : ∀ q, 0 ≤ L q)
    (hLip : ∀ q x, x ∈ I ×ˢ B → ∀ η, |η| < r / 2 →
      |c q (x, 0) - c q (x, η)| ≤ L q * |η|) :
    ∃ R : Lp ℝ 2 μ,
      (R : Base → ℝ) =ᵐ[μ] transverseTubeResidual ν χ spacetimeBasisDirection c u ∧
      acousticSegmentOperator b (WithLp.toLp 2 fun α =>
        transverseAverageLp hχ.aestronglyMeasurable hn (acousticTubeLpJet hu hU α)) = F + R ∧
      ‖R‖ ≤ r / 2 * Real.sqrt (∑ q, (L q) ^ 2) *
        (Real.sqrt (Fintype.card (TubeJetIndex (Fin 4))) * ‖acousticTubeLpJet hu hU‖) := by
  let U := acousticTubeLpJet hu hU
  let w : AcousticSegmentJet k I B :=
    WithLp.toLp 2 fun α => transverseAverageLp hχ.aestronglyMeasurable hn (U α)
  have hcoe (α : AcousticMultiIndex k) :
      (U α : Tube → ℝ) =ᵐ[(μ).prod ν] acousticTubePartial hu α := by
    simpa only [U, acousticTubeLpJet, PiLp.toLp_apply] using MemLp.coeFn_toLp (hU α)
  have hw (α : AcousticMultiIndex k) :
      (w α : Base → ℝ) =ᵐ[μ] transverseAverage ν χ (acousticTubePartial hu α) :=
    (coe_transverseAverageLp hχ.aestronglyMeasurable hn _).trans
      (transverseAverage_congr_ae (hcoe α))
  have hjet (q : TubeJetIndex (Fin 4)) : MemLp (tubeJet acousticTubeDirection u q) 2 ((μ).prod ν) :=
    tubeJet_eq_acousticTubePartial hk hu q ▸ hU (acousticTubeJetMultiIndex hk q)
  obtain ⟨R, hR, hnorm⟩ := exists_lp_transverseTubeResidual hχ hn hr hχr hs hu
    spacetimeBasisDirection c hcont L hL hLip hjet
  refine ⟨R, hR, ?_, ?_⟩
  · change acousticSegmentOperator b w = F + R
    apply Lp.ext
    filter_upwards [acousticSegmentOperator_apply_ae b w, ae_all_iff.mpr hb,
      ae_all_iff.mpr hw, hEq, hR, Lp.coeFn_add F R] with x hop hb' hw' he hr' hadd
    rw [hop, hadd]
    change _ = F x + R x
    rw [hr']
    calc
      _ = ∑ α ∈ Finset.univ.filter (fun α : AcousticMultiIndex k => α.order ≤ 2),
          acousticTubeCentralCoefficient hk c α x *
            transverseAverage ν χ (acousticTubePartial hu α) x := by
        apply Finset.sum_congr rfl
        intro α _
        rw [hb' α, hw' α]
      _ = tubeOperator spacetimeBasisDirection (fun q y => c q (y, 0))
          (transverseAverage ν χ u) x := by
        rw [acousticTubeCentral_sum]
        unfold tubeOperator
        apply Finset.sum_congr rfl
        intro q _
        rw [tubeJet_transverseAverage hχ hc hu, ← tubeJet_eq_acousticTubePartial hk hu]
        rfl
      _ = _ := tubeOperator_transverseAverage_eq hχ hc hn hu spacetimeBasisDirection c hcont he
  · refine hnorm.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
    have hq (q : TubeJetIndex (Fin 4)) :
        ‖(hjet q).toLp (tubeJet acousticTubeDirection u q)‖ ≤ ‖U‖ := by
      have he : (hjet q).toLp (tubeJet acousticTubeDirection u q) =
          U (acousticTubeJetMultiIndex hk q) := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hjet q), hcoe (acousticTubeJetMultiIndex hk q)]
          with z hz hw
        exact hz.trans ((congrFun (tubeJet_eq_acousticTubePartial hk hu q) z).trans hw.symm)
      rw [he]
      exact PiLp.norm_apply_le U _
    calc
      _ ≤ Real.sqrt (∑ _ : TubeJetIndex (Fin 4), ‖U‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.sum_le_sum fun q _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hq q) 2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

end AveragedEquation

section Boundary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem smooth_hasCompactSupport_lipschitz {f : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ∃ C : ℝ≥0, LipschitzWith C f := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩,
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable (by simp)) ?_⟩
  intro x
  change ‖fderiv ℝ f x‖ ≤ max C 0
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h)), norm_zero]
    exact le_max_right _ _

omit [MeasurableSpace X] [BorelSpace X] in
private theorem lipschitzWith_indicator_of_zero_frontier {s : Set X} {f : X → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hz : ∀ x ∈ frontier s, f x = 0) :
    LipschitzWith C (s.indicator f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  have hcross (x y : X) (hx : x ∈ s) (hy : y ∉ s) :
      dist (f x) 0 ≤ C * dist x y := by
    obtain ⟨z, hz', hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx (fun h => hy (h ▸ mem_univ y))
    rw [← hz z hz']
    exact (hf.dist_le_mul x z).trans
      (mul_le_mul_of_nonneg_left (hdist ▸ Metric.infDist_le_dist_of_mem hy) C.coe_nonneg)
  intro x y
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · simpa only [indicator_of_mem hx, indicator_of_mem hy] using hf.dist_le_mul x y
  · simpa only [indicator_of_mem hx, indicator_of_notMem hy] using hcross x y hx hy
  · rw [dist_comm x y, dist_comm]
    simpa only [indicator_of_notMem hx, indicator_of_mem hy] using hcross y x hy hx
  · simp only [indicator_of_notMem hx, indicator_of_notMem hy, dist_self]
    exact mul_nonneg C.coe_nonneg dist_nonneg

private theorem integral_eq_zero_of_compactSupport_lineDeriv
    {μ₀ : Measure X} [IsAddHaarMeasure μ₀] {f g : X → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hc : HasCompactSupport f) (v : X)
    (hg : ∀ᵐ x ∂μ₀, HasLineDerivAt ℝ f (g x) x v) :
    ∫ x, g x ∂μ₀ = 0 := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : X)
  let K := Metric.closedBall (0 : X) (R + ‖v‖)
  let Q (t : ℝ) (x : X) := t⁻¹ • (f (x + t • v) - f x)
  have ha (t : ℝ) : Integrable (fun x => f (x + t • v)) μ₀ :=
    (hf.continuous.integrable_of_hasCompactSupport hc).comp_add_right _
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := μ₀) hc
  have hz (t : ℝ) : ∫ x, Q t x ∂μ₀ = 0 := by
    rw [show Q t = (fun x => t⁻¹ • (f (x + t • v) - f x)) from rfl, integral_smul,
      integral_sub (ha t) hi, integral_add_right_eq_self, sub_self, smul_zero]
  have hK : Integrable (K.indicator (fun _ => (C : ℝ) * ‖v‖)) μ₀ := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  have hlim : Tendsto (fun t : ℝ => ∫ x, Q t x ∂μ₀) (𝓝[>] 0) (𝓝 (∫ x, g x ∂μ₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := Q) (f := g)
      (K.indicator (fun _ => (C : ℝ) * ‖v‖)) ?_ ?_ hK ?_
    · exact Eventually.of_forall fun t => (((ha t).sub hi).smul t⁻¹).aestronglyMeasurable
    · have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
      filter_upwards [ht] with t ht
      filter_upwards with x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        calc
          ‖Q t x‖ ≤ t⁻¹ * ((C : ℝ) * ‖(x + t • v) - x‖) := by
            change ‖t⁻¹ • (f (x + t • v) - f x)‖ ≤ _
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.1.le)]
            exact mul_le_mul_of_nonneg_left (hf.norm_sub_le _ _) (inv_nonneg.mpr ht.1.le)
          _ = _ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
            rw [← mul_assoc, mul_comm t⁻¹ (C : ℝ), mul_assoc, ← mul_assoc t⁻¹ t,
              inv_mul_cancel₀ ht.1.ne', one_mul]
      · rw [indicator_of_notMem hx]
        have hx' : x ∉ tsupport f := fun h => hx (Metric.closedBall_subset_closedBall
          (le_add_of_nonneg_right (norm_nonneg v)) (hR h))
        have hx'' : x + t • v ∉ tsupport f := by
          intro h
          apply hx
          rw [Metric.mem_closedBall, dist_zero_right]
          have hnorm := hR h
          rw [Metric.mem_closedBall, dist_zero_right] at hnorm
          calc
            ‖x‖ = ‖(x + t • v) - t • v‖ := by rw [add_sub_cancel_right]
            _ ≤ ‖x + t • v‖ + ‖t • v‖ := norm_sub_le _ _
            _ ≤ R + ‖v‖ := add_le_add hnorm (by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
              exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le)
        change ‖t⁻¹ • (f (x + t • v) - f x)‖ ≤ 0
        simp only [image_eq_zero_of_notMem_tsupport hx', image_eq_zero_of_notMem_tsupport hx'',
          sub_self, smul_zero, norm_zero, le_refl]
    · exact hg.mono fun x hx => hx.tendsto_slope_zero_right
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun t => (hz t).symm))

private theorem integral_smooth_mul_direction_on_open
    {μ₀ : Measure X} [IsAddHaarMeasure μ₀] {s : Set X} (hs : IsOpen s)
    {f φ : X → ℝ} (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : X)
    (htrace : ∀ x ∈ frontier s, f x * φ x = 0)
    (hboundary : ∀ᵐ x ∂μ₀, x ∉ frontier s ∨ x ∉ tsupport φ) :
    (∫ x in s, f x * tubeDeriv v φ x ∂μ₀) =
      -∫ x in s, tubeDeriv v f x * φ x ∂μ₀ := by
  let F : X → ℝ := fun x => f x * φ x
  let G : X → ℝ := s.indicator F
  have hF : ContDiff ℝ ∞ F := hf.mul hφ
  have hFc : HasCompactSupport F := hc.mul_left
  obtain ⟨C, hC⟩ := smooth_hasCompactSupport_lipschitz hF hFc
  have hG := lipschitzWith_indicator_of_zero_frontier hC htrace
  have hGc : HasCompactSupport G := by
    apply hFc.mono'
    intro x hx
    apply subset_tsupport F
    intro hn
    exact hx (indicator_apply_eq_zero.mpr (fun _ => hn))
  have hderiv : ∀ᵐ x ∂μ₀, HasLineDerivAt ℝ G (s.indicator (tubeDeriv v F) x) x v := by
    filter_upwards [hboundary] with x hx
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
      apply ((hF.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).congr_of_eventuallyEq
      filter_upwards [hs.mem_nhds hxs] with y hy
      exact indicator_of_mem hy _
    · rw [indicator_of_notMem hxs]
      apply (hasFDerivAt_const (0 : ℝ) x).hasLineDerivAt v |>.congr_of_eventuallyEq
      rcases hx with hx | hx
      · have hn : x ∉ closure s := fun h => hx ⟨h, fun hi => hxs (interior_subset hi)⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
        exact indicator_of_notMem (fun h => hy (subset_closure h)) _
      · filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
        have hzero : F y = 0 := mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)
        exact indicator_apply_eq_zero.mpr (fun _ => hzero)
  have hzero := integral_eq_zero_of_compactSupport_lineDeriv hG hGc v hderiv
  rw [integral_indicator hs.measurableSet] at hzero
  have he : tubeDeriv v F = fun x => tubeDeriv v f x * φ x + f x * tubeDeriv v φ x := by
    funext x
    change fderiv ℝ (f * φ) x v = _
    rw [fderiv_mul (hf.differentiable (by simp) x)
      (hφ.differentiable (by simp) x)]
    simp [tubeDeriv, mul_comm, add_comm]
  have h₁ : IntegrableOn (fun x => tubeDeriv v f x * φ x) s μ₀ :=
    ((contDiff_tubeDeriv_realization hf v).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have h₂ : IntegrableOn (fun x => f x * tubeDeriv v φ x) s μ₀ :=
    (hf.continuous.mul (contDiff_tubeDeriv_realization hφ v).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left
  rw [he, integral_add h₁ h₂, add_eq_zero_iff_eq_neg'] at hzero
  exact hzero

end Boundary

section SmoothIBP

variable {I : Set ℝ} {B : Set Space} {ν : Measure ℝ}
local notation "Base" => ℝ × Space
local notation "Tube" => (ℝ × Space) × ℝ
local notation "μ" => (volume.restrict (Set.prod I B) : Measure Base)

private theorem integrable_tube_test_mul [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {g : Tube → ℝ} (hg : Continuous g)
    {φ : Base → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z => g z * (χ z.2 * φ z.1)) ((μ).prod ν) := by
  have hc' : HasCompactSupport (fun z : Tube => g z * (χ z.2 * φ z.1)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hφc.prod hc)
    intro z hz
    change g z * (χ z.2 * φ z.1) ≠ 0 at hz
    refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
    · intro h
      exact hz (by simp only [h, mul_zero])
    · intro h
      exact hz (by simp only [h, zero_mul, mul_zero])
  have hCont : Continuous (fun z => g z * (χ z.2 * φ z.1)) :=
    hg.mul ((hχ.comp continuous_snd).mul (hφ.comp continuous_fst))
  exact (hCont.integrable_of_hasCompactSupport hc').mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)

private theorem acousticTubeIBP_of_smooth [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    (hI : IsOpen I) (hB : IsOpen B) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) {g : Tube → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 4)
    (hgLp : MemLp g 2 ((μ).prod ν))
    (hdLp : MemLp (tubeDeriv (acousticTubeDirection i) g) 2 ((μ).prod ν))
    {Ω : Set Base}
    (htrace : ∀ x ∈ frontier (I ×ˢ B), x ∈ Ω → ∀ η ∈ tsupport χ, g (x, η) = 0)
    (hboundary : ∀ᵐ x ∂(volume : Measure Base), x ∉ frontier (I ×ˢ B) ∨ x ∉ Ω) :
    AcousticTubeIBP χ Ω i (hgLp.toLp g) (hdLp.toLp _) := by
  intro φ hφ hφc hφΩ
  let d := tubeDeriv (acousticTubeDirection i) g
  have hφ' : Continuous (spacetimeBasisPartial i φ) :=
    (contDiff_tubeDeriv_realization hφ (spacetimeBasisDirection i)).continuous
  have hφc' : HasCompactSupport (spacetimeBasisPartial i φ) :=
    hφc.fderiv_apply ℝ (spacetimeBasisDirection i)
  have hleft :
      (∫ z, hgLp.toLp g z * (χ z.2 * spacetimeBasisPartial i φ z.1) ∂(μ).prod ν) =
        ∫ η, ∫ x, g (x, η) * (χ η * spacetimeBasisPartial i φ x) ∂μ ∂ν := by
    rw [← integral_prod_symm _ (integrable_tube_test_mul hχ hc hg.continuous hφ' hφc')]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hgLp] with z hz
    rw [hz]
  have hright :
      (∫ z, hdLp.toLp d z * (χ z.2 * φ z.1) ∂(μ).prod ν) =
        ∫ η, ∫ x, d (x, η) * (χ η * φ x) ∂μ ∂ν := by
    rw [← integral_prod_symm _ (integrable_tube_test_mul hχ hc
      (contDiff_tubeDeriv_realization hg _).continuous hφ.continuous hφc)]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hdLp] with z hz
    rw [hz]
  change (∫ z, hgLp.toLp g z * (χ z.2 * spacetimeBasisPartial i φ z.1) ∂(μ).prod ν) =
    -∫ z, hdLp.toLp d z * (χ z.2 * φ z.1) ∂(μ).prod ν
  rw [hleft, hright, ← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun η => ?_
  by_cases hη : η ∈ tsupport χ
  · let f : Base → ℝ := fun x => g (x, η)
    have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_id.prodMk contDiff_const)
    have he (x : Base) : tubeDeriv (spacetimeBasisDirection i) f x = d (x, η) := by
      let A := ContinuousLinearMap.inl ℝ Base ℝ
      have ha : HasFDerivAt (fun y : Base => (y, η)) A x := by
        simpa only [A, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero]
          using (A.hasFDerivAt (x := x)).add_const (0, η)
      exact congrArg (fun L : Base →L[ℝ] ℝ => L (spacetimeBasisDirection i))
        (((hg.differentiable (by simp) (x, η)).hasFDerivAt).comp x ha).fderiv
    let _ : IsAddHaarMeasure (volume : Measure Base) := by
      change IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Space))
      infer_instance
    have h := integral_smooth_mul_direction_on_open (hI.prod hB) hf hφ hφc
      (spacetimeBasisDirection i)
      (fun x hx => by
        by_cases hφx : x ∈ tsupport φ
        · exact mul_eq_zero_of_left (htrace x hx (hφΩ hφx) η hη) _
        · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hφx))
      (hboundary.mono fun x hx => hx.imp id (fun h hφx => h (hφΩ hφx)))
    simp_rw [he] at h
    change (∫ x, f x * (χ η * spacetimeBasisPartial i φ x) ∂μ) =
      -∫ x, d (x, η) * (χ η * φ x) ∂μ
    simp_rw [mul_left_comm _ (χ η), integral_const_mul, ← mul_neg]
    exact congrArg (χ η * ·) h
  · simp only [image_eq_zero_of_notMem_tsupport hη, zero_mul, mul_zero, integral_zero, neg_zero]

/-- A smooth lifted jet satisfies every interior weak derivative identity with
the same transverse cutoff that lifts the source. -/
theorem acousticTubeIBP_interior_of_smooth [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    {k : ℕ} (hI : IsOpen I) (hB : IsOpen B) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) {u : Tube → ℝ} (hu : ContDiff ℝ ∞ u)
    (hU : ∀ α : AcousticMultiIndex k, MemLp (acousticTubePartial hu α) 2 ((μ).prod ν))
    {α β : AcousticMultiIndex k} {i : Fin 4} (hβ : α.IsSuccessor β i) :
    AcousticTubeIBP χ (I ×ˢ B) i (acousticTubeLpJet hu hU α) (acousticTubeLpJet hu hU β) := by
  have he := tubeDeriv_acousticTubePartial hu hβ
  have hdis := disjoint_frontier_iff_isOpen.mpr (hI.prod hB)
  have h := acousticTubeIBP_of_smooth hI hB hχ hc (contDiff_acousticTubePartial hu α) i
    (hU α) (he ▸ hU β) (Ω := I ×ˢ B)
    (fun x hx hxs => (Set.disjoint_left.mp hdis hx hxs).elim)
    (Eventually.of_forall fun x => by
      by_cases hxs : x ∈ I ×ˢ B
      · exact Or.inl fun hx => Set.disjoint_left.mp hdis hx hxs
      · exact Or.inr hxs)
  simpa only [acousticTubeLpJet, PiLp.toLp_apply, he] using h

/-- Pointwise homogeneous lateral boundary data for the smooth lifted field
give the zero-extension weak derivative tested across the spatial boundary.
The cylinder boundary is assumed to have volume zero. -/
theorem acousticTubeIBP_lateral_of_smooth [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    {k : ℕ} (hI : IsOpen I) (hB : IsOpen B)
    (hnull : (volume : Measure Base) (frontier (I ×ˢ B)) = 0)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {u : Tube → ℝ} (hu : ContDiff ℝ ∞ u)
    (hU : ∀ α : AcousticMultiIndex k, MemLp (acousticTubePartial hu α) 2 ((μ).prod ν))
    (hzero : ∀ a ∈ I, ∀ y ∈ frontier B, ∀ η ∈ tsupport χ, u ((a, y), η) = 0)
    {β : AcousticMultiIndex k} {i : Fin 4} (hβ : (AcousticMultiIndex.zero k).IsSuccessor β i) :
    AcousticTubeIBP χ (I ×ˢ (univ : Set Space)) i
      (acousticTubeLpJet hu hU (AcousticMultiIndex.zero k)) (acousticTubeLpJet hu hU β) := by
  have he : tubeDeriv (acousticTubeDirection i) u = acousticTubePartial hu β := by
    simpa only [acousticTubePartial_zero] using tubeDeriv_acousticTubePartial hu hβ
  have hmem : MemLp u 2 ((μ).prod ν) := acousticTubePartial_zero hu ▸ hU (AcousticMultiIndex.zero k)
  have h := acousticTubeIBP_of_smooth hI hB hχ hc hu i hmem (he ▸ hU β)
    (Ω := I ×ˢ (univ : Set Space))
    (fun x hx hxs η hη => by
      have hy : x.2 ∈ frontier B := by
        rw [frontier_prod_eq] at hx
        rcases hx with hx | hx
        · exact hx.2
        · exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hI) hx.1 hxs.1).elim
      exact hzero x.1 hxs.1 x.2 hy η hη)
    ((ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hnull)).mono
      fun _ hx => Or.inl hx)
  simpa only [acousticTubeLpJet, PiLp.toLp_apply, acousticTubePartial_zero, he] using h

end SmoothIBP

section Limit

variable {I : Set ℝ} {B : Set Space} {ν : Measure ℝ}
local notation "Base" => ℝ × Space
local notation "Tube" => (ℝ × Space) × ℝ
local notation "μ" => (volume.restrict (Set.prod I B) : Measure Base)

/-- A family of smooth solutions with the same segment source lifted by each
normalized bump yields an exact weak Dirichlet solution on the segment. The
uniform input is the directional Sobolev estimate on the lifted solutions. -/
theorem exists_acoustic_segment_solution_of_smooth_tubes
    [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    {ι : Type*} {l : Filter ι} [l.NeBot] {m : ℕ} (hm : 2 ≤ m + 1)
    (hI : IsOpen I) (hB : IsOpen B) (hnull : (volume : Measure Base) (frontier (I ×ˢ B)) = 0)
    {r : ι → ℝ} (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r l (𝓝 0))
    {χ : ι → ℝ → ℝ} (hχ : ∀ n, Continuous (χ n)) (hc : ∀ n, HasCompactSupport (χ n))
    (hn : ∀ n, eLpNorm (χ n) 2 ν = 1)
    (hχr : ∀ n, tsupport (χ n) ⊆ {η | |η| < r n / 2})
    {u : ι → Tube → ℝ} (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hU : ∀ n (α : AcousticMultiIndex (m + 1)),
      MemLp (acousticTubePartial (hu n) α) 2 ((μ).prod ν))
    (c : ι → TubeJetIndex (Fin 4) → Tube → ℝ) (hcont : ∀ n q, Continuous (c n q))
    (b : AcousticMultiIndex (m + 1) → Lp ℝ ∞ μ)
    (hb : ∀ n α, (b α : Base → ℝ) =ᵐ[μ] acousticTubeCentralCoefficient hm (c n) α)
    (F : AcousticSegmentJet m I B)
    (hEq : ∀ n, ∀ᵐ x ∂μ, ∀ η ∈ tsupport (χ n),
      tubeOperator acousticTubeDirection (c n) (u n) (x, η) =
        χ n η * F (AcousticMultiIndex.zero m) x)
    (hzero : ∀ n, ∀ a ∈ I, ∀ y ∈ frontier B, ∀ η ∈ tsupport (χ n),
      u n ((a, y), η) = 0)
    (L : TubeJetIndex (Fin 4) → ℝ) (hL : ∀ q, 0 ≤ L q)
    (hLip : ∀ n q x, x ∈ I ×ˢ B → ∀ η, |η| < r n / 2 →
      |c n q (x, 0) - c n q (x, η)| ≤ L q * |η|)
    {C : ℝ} (hBound : ∀ n, ‖acousticTubeLpJet (hu n) (hU n)‖ ≤ C * ‖F‖) :
    ∃ x : AcousticSegmentJet (m + 1) I B, IsAcousticDirichletJet x ∧
      acousticSegmentOperator b x = F (AcousticMultiIndex.zero m) ∧ ‖x‖ ≤ C * ‖F‖ := by
  have hres (n : ι) := acousticSegmentOperator_average_eq_of_smooth_tube hm
    (hI.prod hB).measurableSet (hχ n) (hc n) (hn n) (hr n) (hχr n) (hu n) (hU n)
    (c n) (hcont n) b (hb n) (F (AcousticMultiIndex.zero m)) (hEq n) L hL (hLip n)
  choose R _ hR hRnorm using hres
  let K := Real.sqrt (∑ q, (L q) ^ 2) *
    (Real.sqrt (Fintype.card (TubeJetIndex (Fin 4))) * (C * ‖F‖))
  have hmod : Tendsto (fun n => r n / 2) l (𝓝 0) := by
    simpa only [zero_div] using hr₀.div_const 2
  refine exists_acoustic_segment_solution_of_tube_estimates
    (fun n => (hχ n).aestronglyMeasurable) hn b F (fun n => acousticTubeLpJet (hu n) (hU n)) R
    (K := K) (Eventually.of_forall ?_) (Eventually.of_forall ?_) (Eventually.of_forall hBound)
    (Eventually.of_forall hR) (Eventually.of_forall ?_) hmod
  · intro n α β i hβ
    exact acousticTubeIBP_interior_of_smooth hI hB (hχ n) (hc n) (hu n) (hU n) hβ
  · intro n β i _ hβ
    exact acousticTubeIBP_lateral_of_smooth hI hB hnull (hχ n) (hc n) (hu n) (hU n) (hzero n) hβ
  · intro n
    refine (hRnorm n).trans ?_
    dsimp only [K]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hBound n) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (div_nonneg (hr n).le (by norm_num))

/-- Arbitrarily small injective torus tubes carry smooth bumps normalized for
the actual constant Cartesian Jacobian. The same unrestricted transverse
measure is used for all widths, since the bumps are supported inside their
respective tubes. -/
theorem exists_shrinking_jacobian_acoustic_tube_bumps
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1))
    (he : planarDet v e ≠ 0) (T : ℝ) :
    ∃ (r : ℕ → ℝ) (χ : ℕ → ℝ → ℝ), Tendsto r atTop (𝓝 0) ∧
      ∀ n, 0 < r n ∧ Set.InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r n} ∧
        ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        tsupport (χ n) ⊆ {η | |η| < r n / 2} ∧
        eLpNorm (χ n) 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 := by
  have h (n : ℕ) := exists_torus_tube_bump hv hirr he T (abs_pos.mpr he)
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  choose r hr hcap hinj χ hχ hc hs hn using h
  refine ⟨r, χ, ?_, fun n => ⟨hr n, hinj n, hχ n, hc n, hs n, hn n⟩⟩
  exact squeeze_zero (fun n => (hr n).le) hcap tendsto_one_div_add_atTop_nhds_zero_nat

end Limit

section Localization

variable {I : Set ℝ} {B : Set Space} {ν : Measure ℝ}
local notation "Base" => ℝ × Space
local notation "Tube" => (ℝ × Space) × ℝ
local notation "μ" => (volume.restrict (Set.prod I B) : Measure Base)

private theorem tubeDeriv_mul_transverse {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {u : Tube → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    tubeDeriv (acousticTubeDirection i) (fun z => p z.2 * u z) =
      fun z => p z.2 * tubeDeriv (acousticTubeDirection i) u z := by
  funext z
  have h := ((hp.differentiable (by simp) z.2).hasFDerivAt).comp z
    (ContinuousLinearMap.snd ℝ Base ℝ).hasFDerivAt
  change fderiv ℝ ((p ∘ Prod.snd) * u) z (acousticTubeDirection i) = _
  rw [fderiv_mul h.differentiableAt (hu.differentiable (by simp) z), h.fderiv]
  simp [tubeDeriv, acousticTubeDirection]

/-- Multiplication by a smooth transverse function commutes with the entire
classical longitudinal and spatial jet. -/
theorem acousticTubePartial_mul_transverse {k : ℕ} {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {u : Tube → ℝ} (hu : ContDiff ℝ ∞ u) (α : AcousticMultiIndex k) :
    acousticTubePartial ((hp.comp contDiff_snd).mul hu) α =
      fun z => p z.2 * acousticTubePartial hu α z := by
  unfold acousticTubePartial
  induction acousticMultiIndexWord α with
  | nil => rfl
  | cons i w ih =>
    simp only [List.foldr_cons, smoothTubePartial]
    rw [ih]
    exact tubeDeriv_mul_transverse hp (w.foldr smoothTubePartial ⟨u, hu⟩).property i

/-- A smooth tube field may be cut off transversely between the half-width and
the side of the tube. Its jets are unchanged on the half-width interval, and
the norm on the ambient product is bounded by the original norm on the tube. -/
theorem exists_smooth_acoustic_tube_localization [SFinite ν] {k : ℕ} {r : ℝ} (hr : 0 < r)
    {u : Tube → ℝ} (hu : ContDiff ℝ ∞ u)
    (hU : ∀ α : AcousticMultiIndex k, MemLp (acousticTubePartial hu α) 2
      ((μ).prod (ν.restrict {η | |η| < r}))) :
    ∃ (w : Tube → ℝ) (hw : ContDiff ℝ ∞ w)
      (hW : ∀ α : AcousticMultiIndex k, MemLp (acousticTubePartial hw α) 2 ((μ).prod ν)),
      (∀ (α : AcousticMultiIndex k) x η, |η| < r / 2 →
        acousticTubePartial hw α (x, η) = acousticTubePartial hu α (x, η)) ∧
      ‖acousticTubeLpJet hw hW‖ ≤ ‖acousticTubeLpJet hu hU‖ := by
  let p : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  let w : Tube → ℝ := fun z => p z.2 * u z
  have hw : ContDiff ℝ ∞ w := (p.contDiff.comp contDiff_snd).mul hu
  let S : Set Tube := univ ×ˢ {η | |η| < r}
  have hS : MeasurableSet S :=
    MeasurableSet.univ.prod (measurableSet_lt continuous_abs.measurable measurable_const)
  have hμ : ((μ).prod ν).restrict S = (μ).prod (ν.restrict {η | |η| < r}) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hind (α : AcousticMultiIndex k) :
      MemLp (S.indicator (acousticTubePartial hu α)) 2 ((μ).prod ν) :=
    memLp_indicator_iff_restrict hS.nullMeasurableSet |>.mpr (hμ ▸ hU α)
  have hpt (α : AcousticMultiIndex k) (z : Tube) :
      ‖acousticTubePartial hw α z‖ ≤ ‖S.indicator (acousticTubePartial hu α) z‖ := by
    rw [acousticTubePartial_mul_transverse p.contDiff hu]
    change ‖p z.2 * acousticTubePartial hu α z‖ ≤ _
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, norm_mul, Real.norm_eq_abs, abs_of_nonneg p.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) p.le_one
    · have hpz : p z.2 = 0 := p.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]
        exact le_of_not_gt fun h => hz ⟨mem_univ _, h⟩)
      rw [indicator_of_notMem hz, hpz, zero_mul]
  have hW (α : AcousticMultiIndex k) :
      MemLp (acousticTubePartial hw α) 2 ((μ).prod ν) :=
    (hind α).of_le (contDiff_acousticTubePartial hw α).continuous.aestronglyMeasurable
      (Eventually.of_forall (hpt α))
  refine ⟨w, hw, hW, ?_, ?_⟩
  · intro α x η hη
    have hpη : p η = 1 := p.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hη.le)
    rw [acousticTubePartial_mul_transverse p.contDiff hu]
    change p η * acousticTubePartial hu α (x, η) = _
    rw [hpη, one_mul]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro α _
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    simp only [acousticTubeLpJet, PiLp.toLp_apply, Lp.norm_toLp]
    rw [← hμ, ← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
    apply ENNReal.toReal_mono (hind α).eLpNorm_ne_top
    exact eLpNorm_mono_ae (hW α).aestronglyMeasurable (Eventually.of_forall (hpt α))

/-- The smooth tube-to-segment limit uses only the norms on the shrinking
tubes themselves. Transverse localization supplies the common ambient measure
needed by the weak limit without changing the fields or jets on the source
bump supports. -/
theorem exists_acoustic_segment_solution_of_smooth_shrinking_tubes
    [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    {ι : Type*} {l : Filter ι} [l.NeBot] {m : ℕ} (hm : 2 ≤ m + 1)
    (hI : IsOpen I) (hB : IsOpen B) (hnull : (volume : Measure Base) (frontier (I ×ˢ B)) = 0)
    {r : ι → ℝ} (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r l (𝓝 0))
    {χ : ι → ℝ → ℝ} (hχ : ∀ n, Continuous (χ n)) (hc : ∀ n, HasCompactSupport (χ n))
    (hn : ∀ n, eLpNorm (χ n) 2 ν = 1)
    (hχr : ∀ n, tsupport (χ n) ⊆ {η | |η| < r n / 2})
    {u : ι → Tube → ℝ} (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hU : ∀ n (α : AcousticMultiIndex (m + 1)), MemLp (acousticTubePartial (hu n) α) 2
      ((μ).prod (ν.restrict {η | |η| < r n})))
    (c : ι → TubeJetIndex (Fin 4) → Tube → ℝ) (hcont : ∀ n q, Continuous (c n q))
    (b : AcousticMultiIndex (m + 1) → Lp ℝ ∞ μ)
    (hb : ∀ n α, (b α : Base → ℝ) =ᵐ[μ] acousticTubeCentralCoefficient hm (c n) α)
    (F : AcousticSegmentJet m I B)
    (hEq : ∀ n, ∀ᵐ x ∂μ, ∀ η ∈ tsupport (χ n),
      tubeOperator acousticTubeDirection (c n) (u n) (x, η) =
        χ n η * F (AcousticMultiIndex.zero m) x)
    (hzero : ∀ n, ∀ a ∈ I, ∀ y ∈ frontier B, ∀ η ∈ tsupport (χ n),
      u n ((a, y), η) = 0)
    (L : TubeJetIndex (Fin 4) → ℝ) (hL : ∀ q, 0 ≤ L q)
    (hLip : ∀ n q x, x ∈ I ×ˢ B → ∀ η, |η| < r n / 2 →
      |c n q (x, 0) - c n q (x, η)| ≤ L q * |η|)
    {C : ℝ} (hBound : ∀ n, ‖acousticTubeLpJet (hu n) (hU n)‖ ≤ C * ‖F‖) :
    ∃ x : AcousticSegmentJet (m + 1) I B, IsAcousticDirichletJet x ∧
      acousticSegmentOperator b x = F (AcousticMultiIndex.zero m) ∧ ‖x‖ ≤ C * ‖F‖ := by
  choose w hw hW hjet hnorm using
    fun n => exists_smooth_acoustic_tube_localization (hr n) (hu n) (hU n)
  refine exists_acoustic_segment_solution_of_smooth_tubes hm hI hB hnull hr hr₀
    hχ hc hn hχr hw hW c hcont b hb F ?_ ?_ L hL hLip
      (fun n => (hnorm n).trans (hBound n))
  · intro n
    filter_upwards [hEq n] with x hx
    intro η hη
    rw [← hx η hη]
    unfold tubeOperator
    apply Finset.sum_congr rfl
    intro q _
    rw [tubeJet_eq_acousticTubePartial hm (hw n), tubeJet_eq_acousticTubePartial hm (hu n),
      hjet n _ x η (hχr n hη)]
  · intro n a ha y hy η hη
    have hv := hjet n (AcousticMultiIndex.zero (m + 1)) (a, y) η (hχr n hη)
    simpa only [acousticTubePartial_zero, hzero n a ha y hy η hη] using hv

end Localization

/-- The spacetime cylinder formed by a finite interval and a spatial ball has
volume-zero boundary. -/
theorem volume_frontier_acoustic_ball_cylinder (T R : ℝ) (y : Space) :
    (volume : Measure (ℝ × Space))
      (frontier (Metric.ball (0 : ℝ) T ×ˢ Metric.ball y R)) = 0 := by
  have ht : (volume : Measure ℝ) (frontier (Metric.ball 0 T)) = 0 :=
    measure_mono_null Metric.frontier_ball_subset_sphere (addHaar_sphere volume 0 T)
  have hs : (volume : Measure Space) (frontier (Metric.ball y R)) = 0 :=
    measure_mono_null Metric.frontier_ball_subset_sphere (addHaar_sphere volume y R)
  rw [frontier_prod_eq]
  apply measure_union_null
  · change ((volume : Measure ℝ).prod (volume : Measure Space)) _ = 0
    rw [Measure.prod_prod, hs, mul_zero]
  · change ((volume : Measure ℝ).prod (volume : Measure Space)) _ = 0
    rw [Measure.prod_prod, ht, zero_mul]

section JacobianTubes

variable {T R₀ : ℝ} {y₀ : Space} {v e : ℝ × ℝ}
local notation "I₀" => Metric.ball (0 : ℝ) T
local notation "B₀" => Metric.ball y₀ R₀
local notation "Base" => ℝ × Space
local notation "Tube" => (ℝ × Space) × ℝ
local notation "μ₀" => (volume.restrict (Set.prod I₀ B₀) : Measure Base)
local notation "ν₀" => (ENNReal.ofReal (abs (planarDet v e)) • (volume : Measure ℝ))

/-- Smooth solvability and the uniform estimate on injective torus tubes with
the lifted source give the segment solution on the spatial ball. The bumps
and widths are selected together using the determinant of the tube map. -/
theorem exists_acoustic_segment_solution_of_jacobian_tubes
    (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {m : ℕ} (hm : 2 ≤ m + 1)
    (b : AcousticMultiIndex (m + 1) → Lp ℝ ∞ μ₀) (F : AcousticSegmentJet m I₀ B₀)
    (L : TubeJetIndex (Fin 4) → ℝ) (hL : ∀ q, 0 ≤ L q) (C : ℝ)
    (hSolve : ∀ (r : ℝ) (χ : ℝ → ℝ), 0 < r →
      Set.InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r} →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ {η | |η| < r / 2} →
      eLpNorm χ 2 ν₀ = 1 →
      ∃ (u : Tube → ℝ) (hu : ContDiff ℝ ∞ u)
        (hU : ∀ α : AcousticMultiIndex (m + 1), MemLp (acousticTubePartial hu α) 2
          ((μ₀).prod ((ν₀).restrict {η | |η| < r})))
        (c : TubeJetIndex (Fin 4) → Tube → ℝ),
        (∀ q, Continuous (c q)) ∧
        (∀ α, (b α : Base → ℝ) =ᵐ[μ₀] acousticTubeCentralCoefficient hm c α) ∧
        (∀ᵐ x ∂μ₀, ∀ η ∈ tsupport χ,
          tubeOperator acousticTubeDirection c u (x, η) = χ η * F (AcousticMultiIndex.zero m) x) ∧
        (∀ a ∈ I₀, ∀ y ∈ frontier B₀, ∀ η ∈ tsupport χ, u ((a, y), η) = 0) ∧
        (∀ q x, x ∈ Set.prod I₀ B₀ → ∀ η, |η| < r / 2 →
          |c q (x, 0) - c q (x, η)| ≤ L q * |η|) ∧
        ‖acousticTubeLpJet hu hU‖ ≤ C * ‖F‖) :
    ∃ x : AcousticSegmentJet (m + 1) I₀ B₀, IsAcousticDirichletJet x ∧
      acousticSegmentOperator b x = F (AcousticMultiIndex.zero m) ∧ ‖x‖ ≤ C * ‖F‖ := by
  obtain ⟨r, χ, hr₀, hχ⟩ := exists_shrinking_jacobian_acoustic_tube_bumps hv hirr he T
  have h (n : ℕ) := by
    obtain ⟨hr, hinj, hs, hc, hsub, hn⟩ := hχ n
    exact hSolve (r n) (χ n) hr hinj hs hc hsub hn
  choose u hu hU c hcont hb hEq hzero hLip hBound using h
  have hnTop : ENNReal.ofReal |planarDet v e| ≠ ⊤ := ENNReal.ofReal_ne_top
  let _ : SigmaFinite (ν₀) := by
    rw [← ENNReal.coe_toNNReal hnTop]
    exact SMul.sigmaFinite _
  let _ : IsLocallyFiniteMeasure (ν₀) := (volume : Measure ℝ).isLocallyFiniteMeasure_smul hnTop
  exact exists_acoustic_segment_solution_of_smooth_shrinking_tubes hm
    Metric.isOpen_ball Metric.isOpen_ball (volume_frontier_acoustic_ball_cylinder T R₀ y₀)
    (fun n => (hχ n).1) hr₀ (fun n => (hχ n).2.2.1.continuous)
    (fun n => (hχ n).2.2.2.1) (fun n => (hχ n).2.2.2.2.2) (fun n => (hχ n).2.2.2.2.1)
    hu hU c hcont b hb F hEq hzero L hL hLip hBound

end JacobianTubes

end NLW
