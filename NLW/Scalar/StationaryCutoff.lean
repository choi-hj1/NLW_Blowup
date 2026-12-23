module

public import NLW.Scalar.NormalizeRate
public import NLW.Scalar.StationaryTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Ring

/-! # Weak stationarity on compactly concentrated measures

A cutoff equal to one near the concentration set preserves the first jet of
an ambient test there. Smooth approximation then extends stationarity to
arbitrary `C¹` tests, both on an open separated region and for the global
sum over two copies. The same identities apply after reciprocal reweighting.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A test can be made compactly supported without enlarging its topological
support or changing it on a neighborhood of any point of a given compact set. -/
theorem exists_hasCompactSupport_contDiff_eventuallyEq {K : Set E}
    (hK : IsCompact K) {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ tsupport g ⊆ tsupport f ∧
      ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
  let χ : ContDiffBump (0 : E) := ⟨r, r + 1, hr, lt_add_of_pos_right _ zero_lt_one⟩
  refine ⟨(χ : E → ℝ) * f, χ.contDiff.mul hf, χ.hasCompactSupport.mul_right,
    tsupport_mul_subset_right, ?_⟩
  intro x hx
  filter_upwards [χ.eventuallyEq_one_of_mem_ball (hKr hx)] with y hy
  change χ y = 1 at hy
  change χ y * f y = f y
  rw [hy, one_mul]

omit [FiniteDimensional ℝ E] in
private theorem stationaryIntegrand_congr_nhds {Z : E → E} {q f g : E → ℝ} {x : E}
    (h : f =ᶠ[𝓝 x] g) : stationaryIntegrand Z q f x = stationaryIntegrand Z q g x := by
  rw [stationaryIntegrand, stationaryIntegrand, h.fderiv_eq, h.eq_of_nhds]

variable [MeasurableSpace E] [BorelSpace E]

/-- Smooth stationarity in an open region extends to any ambient `C¹` test
supported in that region. The measure may also charge the complement of the region. -/
theorem stationaryIntegrand_eq_zero_of_smooth_of_compact_concentration
    {μ : Measure E} [IsFiniteMeasure μ] {K U : Set E} {R : ℝ}
    {Z : E → E} {q f : E → ℝ}
    (hK : IsCompact K) (hμK : ∀ᵐ x ∂μ, x ∈ K) (hU : IsOpen U)
    (hZ : Measurable Z) (hq : Measurable q) (hR : ∀ᵐ x ∂μ, ‖(Z x, q x)‖ ≤ R)
    (hsmooth : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      (∫ x, stationaryIntegrand Z q g x ∂μ) = 0)
    (hf : ContDiff ℝ 1 f) (hfU : tsupport f ⊆ U) :
    Integrable (stationaryIntegrand Z q f) μ ∧
      (∫ x, stationaryIntegrand Z q f x ∂μ) = 0 := by
  obtain ⟨g, hg, hgc, hgf, hnear⟩ := exists_hasCompactSupport_contDiff_eventuallyEq hK hf
  have hpair : stationaryIntegrand Z q f =ᵐ[μ] stationaryIntegrand Z q g :=
    hμK.mono fun x hx ↦ (stationaryIntegrand_congr_nhds (hnear x hx)).symm
  exact ⟨integrable_stationaryIntegrand_of_compact_concentration hK hμK hZ hq hR hf,
    (integral_congr_ae hpair).trans
      (integral_stationaryIntegrand_eq_zero_of_contDiff_one hU hZ hq hR hsmooth hg hgc
        (hgf.trans hfU))⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem norm_sub_integral_stationaryIntegrand_le
    {μ : Measure E} [IsFiniteMeasure μ] {Z : E → E} {q f g : E → ℝ} {R ε : ℝ}
    (hR : ∀ᵐ x ∂μ, ‖(Z x, q x)‖ ≤ R) (hε : 0 ≤ ε)
    (hfi : Integrable (stationaryIntegrand Z q f) μ)
    (hgi : Integrable (stationaryIntegrand Z q g) μ)
    (hclose : ∀ x, dist (g x) (f x) ≤ ε ∧ dist (fderiv ℝ g x) (fderiv ℝ f x) ≤ ε) :
    ‖(∫ x, stationaryIntegrand Z q f x ∂μ) - ∫ x, stationaryIntegrand Z q g x ∂μ‖ ≤
      ε * ((max R 0 + max R 0) * μ.real univ) := by
  rw [← integral_sub hfi hgi]
  calc
    _ ≤ ∫ _ : E, ε * (max R 0 + max R 0) ∂μ := by
      refine norm_integral_le_of_norm_le (integrable_const _) ?_
      filter_upwards [hR] with x hx
      have hz := (norm_fst_le (Z x, q x)).trans (hx.trans (le_max_left R 0))
      have hqx := (norm_snd_le (Z x, q x)).trans (hx.trans (le_max_left R 0))
      obtain ⟨hv, hd⟩ := hclose x
      rw [dist_comm, dist_eq_norm] at hv hd
      change ‖stationaryIntegrand Z q f x - stationaryIntegrand Z q g x‖ ≤ _
      have hdiff : stationaryIntegrand Z q f x - stationaryIntegrand Z q g x =
          (fderiv ℝ f x - fderiv ℝ g x) (Z x) + q x * (f x - g x) := by
        simp only [stationaryIntegrand, _root_.sub_apply, mul_sub]
        abel
      rw [hdiff, mul_add]
      calc
        _ ≤ ‖(fderiv ℝ f x - fderiv ℝ g x) (Z x)‖ + ‖q x * (f x - g x)‖ :=
          norm_add_le _ _
        _ ≤ ‖fderiv ℝ f x - fderiv ℝ g x‖ * ‖Z x‖ + ‖f x - g x‖ * ‖q x‖ := by
          rw [norm_mul, mul_comm ‖q x‖]
          exact add_le_add ((fderiv ℝ f x - fderiv ℝ g x).le_opNorm (Z x)) le_rfl
        _ ≤ _ := add_le_add (mul_le_mul hd hz (norm_nonneg _) hε)
          (mul_le_mul hv hqx (norm_nonneg _) hε)
    _ = _ := by rw [integral_const, smul_eq_mul]; ring

/-- For a common ambient test, the two-copy smooth global identity extends
to every `C¹` test. Each integral uses its own measure, velocity, and rate. -/
theorem stationaryIntegrand_add_eq_zero_of_smooth_of_compact_concentration
    {μ : Bool → Measure E} [∀ s, IsFiniteMeasure (μ s)]
    {K : Set E} {R : ℝ} {Z : Bool → E → E} {q : Bool → E → ℝ} {f : E → ℝ}
    (hK : IsCompact K) (hμK : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
    (hZ : ∀ s, Measurable (Z s)) (hq : ∀ s, Measurable (q s))
    (hR : ∀ s, ∀ᵐ x ∂μ s, ‖(Z s x, q s x)‖ ≤ R)
    (hsmooth : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, stationaryIntegrand (Z true) (q true) g x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (q false) g x ∂μ false) = 0)
    (hf : ContDiff ℝ 1 f) :
    (∀ s, Integrable (stationaryIntegrand (Z s) (q s) f) (μ s)) ∧
      (∫ x, stationaryIntegrand (Z true) (q true) f x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (q false) f x ∂μ false) = 0 := by
  have hint (a : E → ℝ) (ha : ContDiff ℝ 1 a) (s : Bool) :=
    integrable_stationaryIntegrand_of_compact_concentration hK (hμK s) (hZ s) (hq s) (hR s) ha
  refine ⟨hint f hf, ?_⟩
  obtain ⟨a, ha, hac, _, hnear⟩ := exists_hasCompactSupport_contDiff_eventuallyEq hK hf
  have hpair (s : Bool) :
      (∫ x, stationaryIntegrand (Z s) (q s) f x ∂μ s) =
      ∫ x, stationaryIntegrand (Z s) (q s) a x ∂μ s :=
    integral_congr_ae ((hμK s).mono fun x hx ↦ (stationaryIntegrand_congr_nhds (hnear x hx)).symm)
  rw [hpair true, hpair false]
  obtain ⟨L, hL, _, happrox⟩ :=
    exists_contDiff_approx_first_jet isOpen_univ ha hac (subset_univ _)
  let B (s : Bool) := (max R 0 + max R 0) * (μ s).real univ
  have hB (s : Bool) : 0 ≤ B s :=
    mul_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) measureReal_nonneg
  apply eq_of_forall_dist_le
  intro η hη
  let ε := η / (B true + B false + 1)
  have hden : 0 < B true + B false + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (hB true) (hB false)) zero_lt_one
  have hε : 0 < ε := div_pos hη hden
  obtain ⟨g, hg, hgL, hclose⟩ := happrox ε hε
  have hgc : HasCompactSupport g := hL.of_isClosed_subset (isClosed_tsupport g) hgL
  have herror (s : Bool) :
      ‖(∫ x, stationaryIntegrand (Z s) (q s) a x ∂μ s) -
        ∫ x, stationaryIntegrand (Z s) (q s) g x ∂μ s‖ ≤ ε * B s :=
    norm_sub_integral_stationaryIntegrand_le (hR s) hε.le (hint a ha s)
      (hint g (hg.of_le (by simp)) s) hclose
  rw [← hsmooth g hg hgc, dist_eq_norm, add_sub_add_comm]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε * B true + ε * B false := add_le_add (herror true) (herror false)
    _ = ε * (B true + B false) := (mul_add _ _ _).symm
    _ ≤ ε * (B true + B false + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
    _ = η := div_mul_cancel₀ η hden.ne'

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem ae_classOne_magnitude_velocity
    {μ : Measure E} {Z : E → E} {k e v : E → ℝ} {c δ : ℝ}
    (hvelocity : ∀ᵐ x ∂μ, fderiv ℝ k x (Z x) = (δ + e x) * v x * k x) :
    ∀ᵐ x ∂μ, fderiv ℝ k x (Z x) =
      ((2 * c + e x) * v x - (2 * c - δ) * v x) * k x := by
  filter_upwards [hvelocity] with x hx
  rw [hx]
  ring

/-- Class (i) reciprocal reweighting converts smooth stationarity at
`(2 * c + e) * v` to `C¹` stationarity at `(2 * c - δ) * v`.
Take `U = univ` for a global identity, or use the separated open region
for the identity on one copy. -/
theorem stationaryIntegrand_magnitudeReweightedMeasure_eq_zero_of_smooth
    {μ : Measure E} [IsFiniteMeasure μ] {K U : Set E} {R : ℝ}
    {Z : E → E} {k e v f : E → ℝ} {c δ : ℝ}
    (hK : IsCompact K) (hμK : ∀ᵐ x ∂μ, x ∈ K) (hU : IsOpen U)
    (hZ : Measurable Z) (hq : Measurable (fun x ↦ (2 * c + e x) * v x))
    (hR : ∀ᵐ x ∂μ, ‖(Z x, (2 * c + e x) * v x)‖ ≤ R)
    (hk : ContDiff ℝ 1 k) (hk₁ : ∀ᵐ x ∂μ, 1 ≤ k x)
    (hvelocity : ∀ᵐ x ∂μ, fderiv ℝ k x (Z x) = (δ + e x) * v x * k x)
    (hsmooth : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      (∫ x, stationaryIntegrand Z (fun y ↦ (2 * c + e y) * v y) g x ∂μ) = 0)
    (hf : ContDiff ℝ 1 f) (hfU : tsupport f ⊆ U) :
    Integrable (stationaryIntegrand Z (fun x ↦ (2 * c - δ) * v x) f)
      (magnitudeReweightedMeasure μ k) ∧
    (∫ x, stationaryIntegrand Z (fun y ↦ (2 * c - δ) * v y) f x
      ∂magnitudeReweightedMeasure μ k) = 0 := by
  let w : E → ℝ := fun x ↦ magnitudeReciprocal (k x)
  have hw : ContDiff ℝ 1 w := contDiff_magnitudeReciprocal.comp hk
  obtain ⟨hi, hz⟩ := stationaryIntegrand_eq_zero_of_smooth_of_compact_concentration
    hK hμK hU hZ hq hR hsmooth (hw.mul hf) (tsupport_mul_subset_right.trans hfU)
  obtain ⟨htransfer, hpair⟩ := stationaryIntegrand_magnitudeReweightedMeasure hk hf hk₁
    (ae_classOne_magnitude_velocity (c := c) hvelocity)
  exact ⟨htransfer.mpr hi, hpair.trans hz⟩

/-- The class (i) global two-copy identity survives reciprocal reweighting
with the same magnitude coordinate and a separate control on each copy.
Only the sum of the original weak pairings is assumed to vanish globally. -/
theorem stationaryIntegrand_magnitudeReweightedMeasure_add_eq_zero_of_smooth
    {μ : Bool → Measure E} [∀ s, IsFiniteMeasure (μ s)]
    {K : Set E} {R : ℝ} {Z : Bool → E → E} {e v : Bool → E → ℝ} {k f : E → ℝ} {c δ : ℝ}
    (hK : IsCompact K) (hμK : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
    (hZ : ∀ s, Measurable (Z s)) (hq : ∀ s, Measurable (fun x ↦ (2 * c + e s x) * v s x))
    (hR : ∀ s, ∀ᵐ x ∂μ s, ‖(Z s x, (2 * c + e s x) * v s x)‖ ≤ R)
    (hk : ContDiff ℝ 1 k) (hk₁ : ∀ s, ∀ᵐ x ∂μ s, 1 ≤ k x)
    (hvelocity : ∀ s, ∀ᵐ x ∂μ s, fderiv ℝ k x (Z s x) = (δ + e s x) * v s x * k x)
    (hsmooth : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, stationaryIntegrand (Z true) (fun y ↦ (2 * c + e true y) * v true y) g x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (fun y ↦ (2 * c + e false y) * v false y) g x ∂μ false) = 0)
    (hf : ContDiff ℝ 1 f) :
    (∀ s, Integrable (stationaryIntegrand (Z s) (fun x ↦ (2 * c - δ) * v s x) f)
      (magnitudeReweightedMeasure (μ s) k)) ∧
    (∫ x, stationaryIntegrand (Z true) (fun y ↦ (2 * c - δ) * v true y) f x
      ∂magnitudeReweightedMeasure (μ true) k) +
    (∫ x, stationaryIntegrand (Z false) (fun y ↦ (2 * c - δ) * v false y) f x
      ∂magnitudeReweightedMeasure (μ false) k) = 0 := by
  let w : E → ℝ := fun x ↦ magnitudeReciprocal (k x)
  have hw : ContDiff ℝ 1 w := contDiff_magnitudeReciprocal.comp hk
  have htransfer (s : Bool) :=
    stationaryIntegrand_magnitudeReweightedMeasure hk hf (hk₁ s)
      (ae_classOne_magnitude_velocity (c := c) (hvelocity s))
  obtain ⟨hi, hz⟩ := stationaryIntegrand_add_eq_zero_of_smooth_of_compact_concentration
    hK hμK hZ hq hR hsmooth (hw.mul hf)
  exact ⟨fun s ↦ (htransfer s).1.mpr (hi s),
    (congrArg₂ (· + ·) (htransfer true).2 (htransfer false).2).trans hz⟩

end NLW
