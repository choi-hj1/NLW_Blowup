module

public import NLW.Acoustic.AcousticTubeRealization

import all NLW.Acoustic.AcousticTubeRealization
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Acoustic tube restriction for directional Sobolev jets

Distributional derivatives on the tube are taken along the segment and in
space. The transverse variable is integrated against the normalized bump.
The defect is estimated using a transverse modulus for the coefficients.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

section Averaging

variable {X Q : Type*} [MeasurableSpace X] [Fintype Q]
  {μ : Measure X} {ν : Measure ℝ} [SFinite ν]

/-- Averaging the coefficient equation on the bump support yields the frozen
coefficient expression plus the actual coefficient residual. The bound uses
the individual uniform coefficient changes on that support and the square-sum
of the (L^2) norms of the given derivatives. -/
theorem exists_lp_transverseTubeResidual_of_ae
    {χ : ℝ → ℝ} (hχ : AEStronglyMeasurable χ ν) (hn : eLpNorm χ 2 ν = 1)
    {t : Set ℝ} (ht : MeasurableSet t) (hsupp : Function.support χ ⊆ t)
    (D : Q → Lp ℝ 2 (μ.prod ν)) (c : Q → X × ℝ → ℝ) (c₀ : Q → X → ℝ)
    (hc : ∀ q, Measurable (c q)) (hc₀ : ∀ q, Measurable (c₀ q))
    (A : Q → ℝ) (hA : ∀ q, 0 ≤ A q)
    (hmod : ∀ q, ∀ᵐ z ∂μ.prod ν, z.2 ∈ t → |c₀ q z.1 - c q z| ≤ A q)
    (F : X → ℝ)
    (hEq : ∀ᵐ z ∂μ.prod ν, z.2 ∈ t → ∑ q, c q z * D q z = χ z.2 * F z.1) :
    ∃ R : Lp ℝ 2 μ,
      (R : X → ℝ) =ᵐ[μ] (fun x => ∑ q,
        transverseAverage ν χ (fun z => (c₀ q z.1 - c q z) * D q z) x) ∧
      (∀ᵐ x ∂μ, ∑ q, c₀ q x * transverseAverageLp hχ hn (D q) x = F x + R x) ∧
      ‖R‖ ≤ Real.sqrt (∑ q, (A q) ^ 2) * Real.sqrt (∑ q, ‖D q‖ ^ 2) := by
  let S : Set (X × ℝ) := Prod.snd ⁻¹' t
  let δ (q : Q) (z : X × ℝ) := (c₀ q z.1 - c q z) * D q z
  let Δ (q : Q) := S.indicator (δ q)
  have hb (q : Q) : ∀ᵐ z ∂μ.prod ν, ‖Δ q z‖ ≤ A q * ‖D q z‖ := by
    filter_upwards [hmod q] with z hz
    by_cases h : z ∈ S
    · dsimp only [Δ]
      rw [indicator_of_mem h, norm_mul, Real.norm_eq_abs (c₀ q z.1 - c q z)]
      exact mul_le_mul_of_nonneg_right (hz h) (norm_nonneg _)
    · dsimp only [Δ]
      rw [indicator_of_notMem h, norm_zero]
      exact mul_nonneg (hA q) (norm_nonneg _)
  have hΔ (q : Q) : MemLp (Δ q) 2 (μ.prod ν) :=
    (Lp.memLp (D q)).of_le_mul
      ((((hc₀ q).comp measurable_fst |>.sub (hc q)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (D q))).indicator (measurable_snd ht)) (hb q)
  let E (q : Q) := (hΔ q).toLp (Δ q)
  let Rq (q : Q) := transverseAverageLp hχ hn (E q)
  let R := ∑ q, Rq q
  have hRq (q : Q) : (Rq q : X → ℝ) =ᵐ[μ] transverseAverage ν χ (Δ q) :=
    (coe_transverseAverageLp hχ hn (E q)).trans
      (transverseAverage_congr_ae (MemLp.coeFn_toLp (hΔ q)))
  have hR : (R : X → ℝ) =ᵐ[μ] fun x => ∑ q, transverseAverage ν χ (Δ q) x := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    exact (eventuallyEq_sum fun q (_ : q ∈ Finset.univ) => hRq q).mono
      fun x hx => by simpa only [Finset.sum_apply] using hx
  refine ⟨R, hR.trans (.of_forall ?_), ?_, ?_⟩
  · intro x
    apply Finset.sum_congr rfl
    intro q _
    apply integral_congr_ae
    exact .of_forall fun η => by
      change χ η • Δ q (x, η) = χ η • δ q (x, η)
      by_cases h : η ∈ t
      · dsimp only [Δ]
        rw [indicator_of_mem (show (x, η) ∈ S from h)]
      · have hzero : χ η = 0 := by
          by_contra hnz
          exact h (hsupp hnz)
        simp only [hzero, zero_smul]
  · have hD (q : Q) := ae_integrable_transverseAverage hn (Lp.memLp (D q))
    have hΔ' (q : Q) := ae_integrable_transverseAverage hn (hΔ q)
    filter_upwards [hR, ae_all_iff.mpr (fun q => coe_transverseAverageLp hχ hn (D q)),
      ae_all_iff.mpr hD, ae_all_iff.mpr hΔ', Measure.ae_ae_of_ae_prod hEq]
      with x hx hw hi hj he
    simp only [smul_eq_mul] at hi hj
    rw [← sub_eq_iff_eq_add, hx, ← Finset.sum_sub_distrib]
    have hterm (q : Q) :
        c₀ q x * transverseAverageLp hχ hn (D q) x - transverseAverage ν χ (Δ q) x =
          ∫ η, c₀ q x * (χ η * D q (x, η)) - χ η * Δ q (x, η) ∂ν := by
      rw [hw q, transverseAverage, transverseAverage]
      simp only [smul_eq_mul]
      rw [← integral_const_mul, integral_sub ((hi q).const_mul _) (hj q)]
    simp_rw [hterm]
    calc
      _ = ∫ η, (∑ q, (c₀ q x * (χ η * D q (x, η)) - χ η * Δ q (x, η))) ∂ν := by
        have hf (q : Q) : Integrable (fun η =>
            c₀ q x * (χ η * D q (x, η)) - χ η * Δ q (x, η)) ν :=
          ((hi q).const_mul _).sub (hj q)
        simpa only [Finset.sum_apply] using
          (integral_finsetSum Finset.univ (fun q _ => hf q)).symm
      _ = transverseAverage ν χ (transverseEmbed χ F) x := by
        apply integral_congr_ae
        filter_upwards [he] with η hη
        change (∑ q, (c₀ q x * (χ η * D q (x, η)) - χ η * Δ q (x, η))) =
          χ η * (χ η * F x)
        by_cases h : η ∈ t
        · rw [← hη h, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          dsimp only [Δ]
          rw [indicator_of_mem (show (x, η) ∈ S from h)]
          ring
        · have hzero : χ η = 0 := by
            by_contra hnz
            exact h (hsupp hnz)
          simp only [hzero, zero_mul, mul_zero, sub_zero, Finset.sum_const_zero]
      _ = F x := congrFun (transverseAverage_embed hχ hn F) x
  · calc
      ‖R‖ ≤ ∑ q, ‖Rq q‖ := norm_sum_le _ _
      _ ≤ ∑ q, A q * ‖D q‖ := by
        apply Finset.sum_le_sum
        intro q _
        refine (norm_transverseAverageLp_le hχ hn (E q)).trans ?_
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [MemLp.coeFn_toLp (hΔ q), hb q] with z hz hzb
        rw [hz]
        exact hzb
      _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end Averaging

/-- A finite family of continuous coefficients has a common vanishing
transverse modulus on a compact base. The bound is uniform in the base
point and applies to the half-width support of a normalized bump. -/
theorem exists_transverse_coefficient_modulus {X Q : Type*} [PseudoMetricSpace X] [Fintype Q]
    {K : Set X} (hK : IsCompact K) (c : Q → X × ℝ → ℝ)
    (hc : ∀ q, ContinuousOn (c q) (K ×ˢ (univ : Set ℝ))) :
    ∃ modulus : ℝ → ℝ, Tendsto modulus (𝓝[>] 0) (𝓝 0) ∧ (∀ r > 0, 0 ≤ modulus r) ∧
      ∀ q r x, x ∈ K → ∀ η : ℝ, |η| < r / 2 → |c q (x, 0) - c q (x, η)| ≤ modulus r := by
  let g (z : X × ℝ) := ∑ q, |c q (z.1, 0) - c q z|
  have hmap : MapsTo (fun z : X × ℝ => (z.1, (0 : ℝ)))
      (K ×ˢ (univ : Set ℝ)) (K ×ˢ (univ : Set ℝ)) :=
    fun _ hz => ⟨hz.1, mem_univ _⟩
  have hg : ContinuousOn g (K ×ˢ (univ : Set ℝ)) := by
    refine continuousOn_finsetSum Finset.univ fun q _ => ?_
    exact (((hc q).comp (continuous_fst.prodMk continuous_const).continuousOn hmap).sub
      (hc q)).abs
  let S (r : ℝ) := insert 0 (g '' (K ×ˢ Metric.closedBall (0 : ℝ) (r / 2)))
  have hzero (r : ℝ) : 0 ∈ S r := mem_insert _ _
  have hbdd (r : ℝ) : BddAbove (S r) := by
    apply BddAbove.insert
    exact (hK.prod (isCompact_closedBall _ _)).bddAbove_image
      (hg.mono (Set.prod_mono_right (subset_univ _)))
  have hnonneg (r : ℝ) : 0 ≤ sSup (S r) := le_csSup (hbdd r) (hzero r)
  refine ⟨fun r => sSup (S r), ?_, fun r _ => hnonneg r, ?_⟩
  · apply tendsto_order.mpr
    refine ⟨fun a ha => .of_forall fun r => ha.trans_le (hnonneg r), ?_⟩
    intro a ha
    have hu := (hK.prod (isCompact_closedBall (0 : ℝ) 1)).uniformContinuousOn_of_continuous
      (hg.mono (Set.prod_mono_right (subset_univ _)))
    obtain ⟨ε, hε, hδ⟩ := Metric.uniformContinuousOn_iff.mp hu (a / 2) (half_pos ha)
    have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min ε 1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hε zero_lt_one))
    filter_upwards [hnear, self_mem_nhdsWithin] with r hr hrpos
    refine (csSup_le ⟨0, hzero r⟩ ?_).trans_lt (half_lt_self ha)
    intro y hy
    rcases (mem_insert_iff.mp hy) with rfl | ⟨⟨x, η⟩, hz, rfl⟩
    · exact (half_pos ha).le
    · have hr0 : 0 < r := hrpos
      have hη : |η| ≤ r / 2 := by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hz.2
      have hηr := hη.trans_lt (half_lt_self hr0)
      have h₁ : (x, η) ∈ K ×ˢ Metric.closedBall (0 : ℝ) 1 :=
        ⟨hz.1, by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using
          (hηr.trans (hr.trans_le (min_le_right ε 1))).le⟩
      have h₂ : (x, (0 : ℝ)) ∈ K ×ˢ Metric.closedBall (0 : ℝ) 1 :=
        ⟨hz.1, Metric.mem_closedBall_self zero_le_one⟩
      have hd : dist (x, η) (x, (0 : ℝ)) < ε := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero]
        exact hηr.trans (hr.trans_le (min_le_left ε 1))
      have hg₀ : g (x, 0) = 0 := by simp [g]
      have he := hδ _ h₁ _ h₂ hd
      rw [hg₀, Real.dist_eq, sub_zero] at he
      exact (le_abs_self _).trans he.le
  · intro q r x hx η hη
    have he : (x, η) ∈ K ×ˢ Metric.closedBall (0 : ℝ) (r / 2) :=
      ⟨hx, by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hη.le⟩
    exact (Finset.single_le_sum (f := fun j => |c j (x, 0) - c j (x, η)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ q)).trans
      (le_csSup (hbdd r) (mem_insert_of_mem _ ⟨(x, η), he, rfl⟩))

section Directional

variable {I : Set ℝ} {B : Set Space} {J : Set ℝ} {ν : Measure ℝ}
local notation "Base" => ℝ × Space
local notation "Tube" => (ℝ × Space) × ℝ
local notation "μ" => (volume.restrict (Set.prod I B) : Measure Base)

/-- The directional Sobolev jet on a tube chart, using the product measure
in longitudinal, spatial, and transverse coordinates. -/
abbrev AcousticWeakTubeJet (k : ℕ) (I : Set ℝ) (B : Set Space) (ν : Measure ℝ) :=
  PiLp 2 (fun _ : AcousticMultiIndex k => Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod ν))

/-- Distributional differentiation along a base coordinate, tested with
arbitrary compactly supported smooth functions on the indicated product.
The measure of the field is confined to the spatial domain. -/
@[expose] def HasWeakAcousticTubePartialOn (Ω : Set Base) (J : Set ℝ) (i : Fin 4)
    (U V : Lp ℝ 2 ((μ).prod ν)) : Prop :=
  ∀ ψ : Tube → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω ×ˢ J →
    (∫ z, U z * tubeDeriv (acousticTubeDirection i) ψ z ∂(μ).prod ν) =
      -∫ z, V z * ψ z ∂(μ).prod ν

/-- Directional Sobolev identities in the interior and the lateral
Dirichlet condition expressed through the first spatial derivatives
of the zero extension. -/
@[expose] def IsAcousticDirichletTubeJet {k : ℕ} (J : Set ℝ)
    (U : AcousticWeakTubeJet k I B ν) : Prop :=
  (∀ (α β : AcousticMultiIndex k) (i : Fin 4), α.IsSuccessor β i →
    HasWeakAcousticTubePartialOn (I ×ˢ B) J i (U α) (U β)) ∧
  (∀ (β : AcousticMultiIndex k) (i : Fin 4), i ≠ 0 →
    (AcousticMultiIndex.zero k).IsSuccessor β i →
    HasWeakAcousticTubePartialOn (I ×ˢ (univ : Set Space)) J i
      (U (AcousticMultiIndex.zero k)) (U β))

/-- Testing a directional weak derivative with a product of the bump
and a base test gives the tube pairing needed for Fubini. -/
theorem acousticTubeIBP_of_weakPartial {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hχJ : tsupport χ ⊆ J)
    {Ω : Set Base} {i : Fin 4} {U V : Lp ℝ 2 ((μ).prod ν)}
    (h : HasWeakAcousticTubePartialOn Ω J i U V) :
    AcousticTubeIBP χ Ω i U V := by
  intro φ hφ hφc hφΩ
  let ψ : Tube → ℝ := fun z => χ z.2 * φ z.1
  have hsub : tsupport ψ ⊆ tsupport φ ×ˢ tsupport χ := by
    apply closure_minimal _ ((isClosed_tsupport φ).prod (isClosed_tsupport χ))
    intro z hz
    have hp : χ z.2 * φ z.1 ≠ 0 := hz
    exact ⟨subset_tsupport _ (fun h => hp (mul_eq_zero_of_right _ h)),
      subset_tsupport _ (fun h => hp (mul_eq_zero_of_left h _))⟩
  have hψ : ContDiff ℝ ∞ ψ := (hχ.comp contDiff_snd).mul (hφ.comp contDiff_fst)
  have hψc : HasCompactSupport ψ := hφc.prod hc |>.of_isClosed_subset
    (isClosed_tsupport ψ) hsub
  have hd (z : Tube) :
      tubeDeriv (acousticTubeDirection i) ψ z = χ z.2 * spacetimeBasisPartial i φ z.1 := by
    have h₁ := ((hχ.differentiable (by simp) z.2).hasFDerivAt.comp z
      (ContinuousLinearMap.snd ℝ Base ℝ).hasFDerivAt)
    have h₂ := ((hφ.differentiable (by simp) z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ Base ℝ).hasFDerivAt)
    change fderiv ℝ ((χ ∘ Prod.snd) * (φ ∘ Prod.fst)) z _ = _
    rw [(h₁.mul h₂).fderiv]
    simp [acousticTubeDirection, spacetimeBasisPartial, mul_comm]
  have htest := h ψ hψ hψc (hsub.trans (Set.prod_mono hφΩ hχJ))
  simp only [hd, ψ] at htest
  exact htest

/-- Fubini commutes the weak longitudinal and spatial derivatives with the
bump average and carries the lateral zero extension condition to the segment. -/
theorem isAcousticDirichletJet_transverseAverageLp [SFinite ν] {k : ℕ}
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχJ : tsupport χ ⊆ J) (hn : eLpNorm χ 2 ν = 1)
    {U : AcousticWeakTubeJet k I B ν} (hU : IsAcousticDirichletTubeJet J U) :
    IsAcousticDirichletJet (WithLp.toLp 2 fun α =>
      transverseAverageLp hχ.continuous.aestronglyMeasurable hn (U α) : AcousticSegmentJet k I B) := by
  refine ⟨fun α β i hα => ?_, fun β i hi hβ => ?_⟩
  · exact acousticSegmentIBP_transverseAverageLp hχ.continuous.aestronglyMeasurable hn
      (acousticTubeIBP_of_weakPartial hχ hc hχJ (hU.1 α β i hα))
  · exact acousticSegmentIBP_transverseAverageLp hχ.continuous.aestronglyMeasurable hn
      (acousticTubeIBP_of_weakPartial hχ hc hχJ (hU.2 β i hi hβ))

end Directional

section Realization

variable {I : Set ℝ} {B : Set Space} {ν : Measure ℝ} [SFinite ν]
local notation "Base" => ℝ × Space
local notation "Tube" => (ℝ × Space) × ℝ
local notation "μ" => (volume.restrict (Set.prod I B) : Measure Base)

/-- The almost-everywhere coefficient equation for the weak tube jet
gives an equation in segment (L^2). The defect is the average of the
coefficient change times the weak derivatives. A transverse coefficient
modulus bounded by `d * L q` gives the stated bound, in particular with
`d = r / 2` for Lipschitz coefficients in a half-width bump. -/
theorem acousticSegmentOperator_average_eq_of_weak_tube
    {k : ℕ} (hk : 2 ≤ k) {χ : ℝ → ℝ} (hχ : AEStronglyMeasurable χ ν)
    (hn : eLpNorm χ 2 ν = 1) {t : Set ℝ} (ht : MeasurableSet t)
    (hsupp : Function.support χ ⊆ t)
    (U : AcousticWeakTubeJet k I B ν)
    (c : TubeJetIndex (Fin 4) → Tube → ℝ) (hc : ∀ q, Measurable (c q))
    (b : AcousticMultiIndex k → Lp ℝ ∞ μ)
    (hb : ∀ α, (b α : Base → ℝ) =ᵐ[μ] acousticTubeCentralCoefficient hk c α)
    (F : Lp ℝ 2 μ)
    (hEq : ∀ᵐ z ∂(μ).prod ν, z.2 ∈ t →
      ∑ q, c q z * U (acousticTubeJetMultiIndex hk q) z = χ z.2 * F z.1)
    {d : ℝ} (hd : 0 ≤ d) (L : TubeJetIndex (Fin 4) → ℝ) (hL : ∀ q, 0 ≤ L q)
    (hmod : ∀ q, ∀ᵐ z ∂(μ).prod ν, z.2 ∈ t → |c q (z.1, 0) - c q z| ≤ d * L q) :
    ∃ R : Lp ℝ 2 μ,
      (R : Base → ℝ) =ᵐ[μ] (fun x => ∑ q, transverseAverage ν χ
        (fun z => (c q (z.1, 0) - c q z) * U (acousticTubeJetMultiIndex hk q) z) x) ∧
      acousticSegmentOperator b (WithLp.toLp 2 fun α => transverseAverageLp hχ hn (U α)) =
        F + R ∧
      ‖R‖ ≤ d * Real.sqrt (∑ q, (L q) ^ 2) *
        (Real.sqrt (Fintype.card (TubeJetIndex (Fin 4))) * ‖U‖) := by
  let w : AcousticSegmentJet k I B :=
    WithLp.toLp 2 fun α => transverseAverageLp hχ hn (U α)
  have hc₀ (q : TubeJetIndex (Fin 4)) : Measurable (fun x : Base => c q (x, 0)) :=
    (hc q).comp (measurable_id.prodMk measurable_const)
  obtain ⟨R, hR, he, hnorm⟩ := exists_lp_transverseTubeResidual_of_ae hχ hn ht hsupp
    (fun q => U (acousticTubeJetMultiIndex hk q)) c _ hc hc₀
    (fun q => d * L q) (fun q => mul_nonneg hd (hL q)) hmod F hEq
  refine ⟨R, hR, ?_, ?_⟩
  · change acousticSegmentOperator b w = F + R
    apply Lp.ext
    filter_upwards [acousticSegmentOperator_apply_ae b w, ae_all_iff.mpr hb,
      he, Lp.coeFn_add F R] with x hop hbx hex hadd
    rw [hop, hadd]
    change _ = F x + R x
    calc
      _ = ∑ α ∈ Finset.univ.filter (fun α : AcousticMultiIndex k => α.order ≤ 2),
          acousticTubeCentralCoefficient hk c α x * w α x :=
        Finset.sum_congr rfl fun α _ => by rw [hbx α]
      _ = _ := (acousticTubeCentral_sum hk c (fun α => w α x) x).trans hex
  · have hdL : Real.sqrt (∑ q, (d * L q) ^ 2) = d * Real.sqrt (∑ q, (L q) ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd]
    rw [hdL] at hnorm
    refine hnorm.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hd (Real.sqrt_nonneg _)))
    calc
      _ ≤ Real.sqrt (∑ _ : TubeJetIndex (Fin 4), ‖U‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _)
          (PiLp.norm_apply_le U (acousticTubeJetMultiIndex hk q)) 2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

end Realization

section Jacobian

variable {T R₀ : ℝ} {y₀ : Space} {v e : ℝ × ℝ}
local notation "I₀" => Metric.ball (0 : ℝ) T
local notation "B₀" => Metric.ball y₀ R₀
local notation "Base" => ℝ × Space
local notation "Tube" => (ℝ × Space) × ℝ
local notation "μ₀" => (volume.restrict (Set.prod I₀ B₀) : Measure Base)
local notation "ν₀" => (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ))
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ => |η| < r)
local notation "νr[" r "]" => Measure.restrict ν₀ (chart[r])

/-- On an actual Jacobian chart, transverse Lipschitz control gives the
half-width bound for the weak segment equation defect. The bump is
normalized for the Jacobian on the full transverse line. -/
theorem norm_acousticSegmentOperator_sub_source_le_of_weak_jacobian_tube
    {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hsupp : tsupport χ ⊆ chart[r / 2])
    (hn : eLpNorm χ 2 ν₀ = 1)
    (U : AcousticWeakTubeJet k I₀ B₀ (νr[r]))
    (c : TubeJetIndex (Fin 4) → Tube → ℝ) (hc : ∀ q, Measurable (c q))
    (b : AcousticMultiIndex k → Lp ℝ ∞ μ₀)
    (hb : ∀ α, (b α : Base → ℝ) =ᵐ[μ₀] acousticTubeCentralCoefficient hk c α)
    (F : Lp ℝ 2 μ₀)
    (hEq : ∀ᵐ z ∂(μ₀).prod (νr[r]), z.2 ∈ chart[r / 2] →
      ∑ q, c q z * U (acousticTubeJetMultiIndex hk q) z = χ z.2 * F z.1)
    (L : TubeJetIndex (Fin 4) → ℝ) (hL : ∀ q, 0 ≤ L q)
    (hLip : ∀ q, ∀ᵐ z ∂(μ₀).prod (νr[r]), z.2 ∈ chart[r / 2] →
      |c q (z.1, 0) - c q z| ≤ L q * |z.2|) :
    ∃ w : AcousticSegmentJet k I₀ B₀,
      (∀ α, (w α : Base → ℝ) =ᵐ[μ₀] transverseAverage (νr[r]) χ (U α)) ∧
      ‖acousticSegmentOperator b w - F‖ ≤
        r / 2 * Real.sqrt (∑ q, (L q) ^ 2) *
          (Real.sqrt (Fintype.card (TubeJetIndex (Fin 4))) * ‖U‖) := by
  let : SigmaFinite ν₀ := by
    rw [← ENNReal.coe_toNNReal (a := ENNReal.ofReal |planarDet v e|) ENNReal.ofReal_ne_top]
    exact SMul.sigmaFinite _
  have hsub : Function.support χ ⊆ chart[r] :=
    fun η hη => (hsupp (subset_tsupport _ hη)).trans (half_lt_self hr)
  have hn' : eLpNorm χ 2 (νr[r]) = 1 :=
    (eLpNorm_restrict_eq_of_support_subset hχ.aestronglyMeasurable hsub).trans hn
  have ht : MeasurableSet (chart[r / 2]) :=
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hmod (q : TubeJetIndex (Fin 4)) :
      ∀ᵐ z ∂(μ₀).prod (νr[r]), z.2 ∈ chart[r / 2] →
        |c q (z.1, 0) - c q z| ≤ r / 2 * L q :=
    (hLip q).mono fun z hz hη => calc
      _ ≤ L q * |z.2| := hz hη
      _ ≤ L q * (r / 2) := mul_le_mul_of_nonneg_left (le_of_lt hη) (hL q)
      _ = _ := mul_comm _ _
  obtain ⟨R, _, hR, hnorm⟩ := acousticSegmentOperator_average_eq_of_weak_tube hk
    hχ.aestronglyMeasurable hn' ht ((subset_tsupport _).trans hsupp) U c hc b hb F hEq
    (half_pos hr).le L hL hmod
  refine ⟨WithLp.toLp 2 fun α => transverseAverageLp hχ.aestronglyMeasurable hn' (U α),
    fun α => coe_transverseAverageLp hχ.aestronglyMeasurable hn' _, ?_⟩
  rw [hR, add_sub_cancel_left]
  exact hnorm

/-- Restriction to the segment from directional Sobolev solutions on
injective Jacobian tubes. The source and average use the same bump.
The coefficient modulus is uniform on the half-width core, where any
additional real-time coefficient perturbation agrees with its central value.
The directional norm bound passes to the segment with its original constant. -/
theorem exists_acoustic_segment_solution_of_weak_jacobian_tubes
    (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {m : ℕ} (hm : 2 ≤ m + 1)
    (b : AcousticMultiIndex (m + 1) → Lp ℝ ∞ μ₀) (F : AcousticSegmentJet m I₀ B₀)
    (L : TubeJetIndex (Fin 4) → ℝ) (hL : ∀ q, 0 ≤ L q) (C : ℝ)
    (modulus : ℝ → ℝ) (hmodulus : Tendsto modulus (𝓝[>] 0) (𝓝 0))
    (hmodulus_nonneg : ∀ r > 0, 0 ≤ modulus r)
    (hSolve : ∀ (r : ℝ) (χ : ℝ → ℝ), 0 < r →
      Set.InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r} →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
      eLpNorm χ 2 ν₀ = 1 →
      ∃ (U : AcousticWeakTubeJet (m + 1) I₀ B₀ (νr[r]))
        (c : TubeJetIndex (Fin 4) → Tube → ℝ),
        IsAcousticDirichletTubeJet (chart[r]) U ∧
        (∀ q, Measurable (c q)) ∧
        (∀ α, (b α : Base → ℝ) =ᵐ[μ₀] acousticTubeCentralCoefficient hm c α) ∧
        (∀ᵐ z ∂(μ₀).prod (νr[r]), z.2 ∈ chart[r / 2] →
          ∑ q, c q z * U (acousticTubeJetMultiIndex hm q) z =
            χ z.2 * F (AcousticMultiIndex.zero m) z.1) ∧
        (∀ q, ∀ᵐ z ∂(μ₀).prod (νr[r]), z.2 ∈ chart[r / 2] →
          |c q (z.1, 0) - c q z| ≤ modulus r * L q) ∧
        ‖U‖ ≤ C * ‖F‖) :
    ∃ x : AcousticSegmentJet (m + 1) I₀ B₀, IsAcousticDirichletJet x ∧
      acousticSegmentOperator b x = F (AcousticMultiIndex.zero m) ∧ ‖x‖ ≤ C * ‖F‖ := by
  let : SigmaFinite ν₀ := by
    rw [← ENNReal.coe_toNNReal (a := ENNReal.ofReal |planarDet v e|) ENNReal.ofReal_ne_top]
    exact SMul.sigmaFinite _
  obtain ⟨r, χ, hr₀, hbump⟩ := exists_shrinking_jacobian_acoustic_tube_bumps hv hirr he T
  have hχ (n : ℕ) := (hbump n).2.2.1
  have hcompact (n : ℕ) := (hbump n).2.2.2.1
  have hhalf (n : ℕ) := (hbump n).2.2.2.2.1
  have hfull (n : ℕ) : tsupport (χ n) ⊆ chart[r n] := fun η hη =>
    (hhalf n hη).trans (half_lt_self (hbump n).1)
  have hn (n : ℕ) : eLpNorm (χ n) 2 (νr[r n]) = 1 :=
    (eLpNorm_restrict_eq_of_support_subset (hχ n).continuous.aestronglyMeasurable
      ((subset_tsupport _).trans (hfull n))).trans (hbump n).2.2.2.2.2
  have hSolveₙ (n : ℕ) := hSolve (r n) (χ n) (hbump n).1 (hbump n).2.1
    (hχ n) (hcompact n) (hhalf n) (hbump n).2.2.2.2.2
  choose U c hweak hc hb hEq hmod hBound using hSolveₙ
  let w (n : ℕ) : AcousticSegmentJet (m + 1) I₀ B₀ :=
    WithLp.toLp 2 fun α => transverseAverageLp (hχ n).continuous.aestronglyMeasurable
      (hn n) (U n α)
  have hlim : Tendsto (fun n => modulus (r n)) atTop (𝓝 0) :=
    hmodulus.comp (tendsto_nhdsWithin_iff.mpr ⟨hr₀, .of_forall fun n => (hbump n).1⟩)
  refine exists_acoustic_segment_solution_of_residual (l := atTop) (u := w)
    (K := Real.sqrt (∑ q, (L q) ^ 2) *
      (Real.sqrt (Fintype.card (TubeJetIndex (Fin 4))) * (C * ‖F‖)))
    (acousticSegmentOperator b) (F (AcousticMultiIndex.zero m)) ?_ ?_ ?_ hlim
  · exact .of_forall fun n =>
      isAcousticDirichletJet_transverseAverageLp (hχ n) (hcompact n) (hfull n) (hn n) (hweak n)
  · exact .of_forall fun n =>
      (norm_transverseAverageLp_jet_le _ (hn n) (U n)).trans (hBound n)
  · apply Eventually.of_forall
    intro n
    have ht : MeasurableSet (chart[r n / 2]) :=
      (isOpen_lt continuous_abs continuous_const).measurableSet
    have hd := hmodulus_nonneg (r n) (hbump n).1
    obtain ⟨R, _, hR, hnorm⟩ := acousticSegmentOperator_average_eq_of_weak_tube hm
      (hχ n).continuous.aestronglyMeasurable (hn n) ht
      ((subset_tsupport _).trans (hhalf n)) (U n) (c n) (hc n) b (hb n)
      (F (AcousticMultiIndex.zero m)) (hEq n) hd L hL (hmod n)
    change ‖acousticSegmentOperator b (w n) - F (AcousticMultiIndex.zero m)‖ ≤ _
    change acousticSegmentOperator b (w n) = _ at hR
    rw [hR, add_sub_cancel_left]
    refine hnorm.trans ?_
    rw [mul_assoc]
    gcongr
    exact hBound n

/-- The finite-regularity tube restriction with the original coefficients
continuous on the spatial ball and time segment. A coefficient change
constant in the transverse variable on the core cancels in the difference.
The needed vanishing modulus follows from compactness. -/
theorem exists_acoustic_segment_solution_of_continuous_weak_jacobian_tubes
    (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {m : ℕ} (hm : 2 ≤ m + 1)
    (b : AcousticMultiIndex (m + 1) → Lp ℝ ∞ μ₀) (F : AcousticSegmentJet m I₀ B₀)
    (c₀ : TubeJetIndex (Fin 4) → Tube → ℝ)
    (hc₀ : ∀ q, ContinuousOn (c₀ q)
      ((Metric.closedBall (0 : ℝ) T ×ˢ Metric.closedBall y₀ R₀) ×ˢ (univ : Set ℝ)))
    (C : ℝ)
    (hSolve : ∀ (r : ℝ) (χ : ℝ → ℝ), 0 < r →
      Set.InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r} →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
      eLpNorm χ 2 ν₀ = 1 →
      ∃ (U : AcousticWeakTubeJet (m + 1) I₀ B₀ (νr[r]))
        (c : TubeJetIndex (Fin 4) → Tube → ℝ),
        IsAcousticDirichletTubeJet (chart[r]) U ∧
        (∀ q, Measurable (c q)) ∧
        (∀ α, (b α : Base → ℝ) =ᵐ[μ₀] acousticTubeCentralCoefficient hm c α) ∧
        (∀ᵐ z ∂(μ₀).prod (νr[r]), z.2 ∈ chart[r / 2] →
          ∑ q, c q z * U (acousticTubeJetMultiIndex hm q) z =
            χ z.2 * F (AcousticMultiIndex.zero m) z.1) ∧
        (∀ q, ∀ᵐ z ∂(μ₀).prod (νr[r]), z.2 ∈ chart[r / 2] →
          c q (z.1, 0) - c q z = c₀ q (z.1, 0) - c₀ q z) ∧
        ‖U‖ ≤ C * ‖F‖) :
    ∃ x : AcousticSegmentJet (m + 1) I₀ B₀, IsAcousticDirichletJet x ∧
      acousticSegmentOperator b x = F (AcousticMultiIndex.zero m) ∧ ‖x‖ ≤ C * ‖F‖ := by
  obtain ⟨modulus, hlim, hpos, hmod⟩ := exists_transverse_coefficient_modulus
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) c₀ hc₀
  refine exists_acoustic_segment_solution_of_weak_jacobian_tubes hv hirr he hm b F
    (fun _ => 1) (fun _ => zero_le_one) C modulus hlim hpos ?_
  intro r χ hr hinj hχ hc hs hn
  obtain ⟨U, c, hU, hcm, hb, heq, hdiff, hbound⟩ := hSolve r χ hr hinj hχ hc hs hn
  refine ⟨U, c, hU, hcm, hb, heq, fun q => ?_, hbound⟩
  let : SigmaFinite ν₀ := by
    rw [← ENNReal.coe_toNNReal (a := ENNReal.ofReal |planarDet v e|) ENNReal.ofReal_ne_top]
    exact SMul.sigmaFinite _
  have hbase : ∀ᵐ x ∂μ₀, x ∈ I₀ ×ˢ B₀ :=
    ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  filter_upwards [hdiff q, Measure.quasiMeasurePreserving_fst.ae hbase] with z hz hbase
  intro hη
  rw [hz hη, mul_one]
  exact hmod q r z.1
    ⟨Metric.ball_subset_closedBall hbase.1, Metric.ball_subset_closedBall hbase.2⟩ z.2 hη

end Jacobian

end NLW
