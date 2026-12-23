module

public import NLW.Acoustic.VanishCloseFixedRowsAmplitude
public import NLW.Acoustic.VanishCloseMeasureTransportLimits

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests on phase space as symbols of the extraction

(8.8), and Lemma 8.10. A test of the scale, the phase, the scaled covector and the position gives a
smooth symbol of the compact variables of the extraction. At a small scale this symbol is again a
test on phase space, with the same values at scale zero.

* `exists_measureTransport_bump`: cutoffs.
* `exists_measureTransport_slot`: the symbol of a test.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "WS" => WeylPhaseAmbient × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- A smooth cutoff which is one on a compact set and has compact support in an open neighborhood. -/
theorem exists_measureTransport_bump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K O : Set E} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨W, hW, hKW, hWO, hWc⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨χ, hχ, -, hχs, hχK⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW hK.isClosed hKW
  have hts : tsupport χ = closure W := by rw [tsupport, hχs]
  refine ⟨χ, hχ, ?_, hts.trans_subset hWO, fun x hx ↦ (hχK x).mp hx⟩
  rw [HasCompactSupport, hts]
  exact hWc

/-- The product of a cutoff with a function which is smooth on its support. -/
theorem contDiff_measureTransport_bump_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ g : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hg : ∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ g x) :
    ContDiff ℝ ∞ fun x ↦ χ x * g x := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hg x hx)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

variable {outer : ℝ} (ho : 0 < outer) {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}

/-- The covector of the compact variables, before the normalization of the direction. -/
private def slotCovector (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (w : WeylTestAmbient) : Space :=
  (w.2.2.2.1 / (1 - w.2.2.2.1) / √⟪w.2.2.1, B (w.1, w.2.1) w.2.2.1⟫_ℝ) • w.2.2.1

/-- The covector `ζ (1 + H ^ 2 / ⟨B ζ, ζ⟩) ^ (1 / 2)` seen by the extraction at the scale `H`. -/
private def slotShift (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (x : PS × Space) : Space :=
  √(1 + x.1.1 ^ 2 / ⟪x.1.2.2, B (x.1.2.1, x.2) x.1.2.2⟫_ℝ) • x.1.2.2

private theorem contDiffAt_slotCovector (hB : ContDiff ℝ ∞ B) {w : WeylTestAmbient}
    (h₁ : 0 < ⟪w.2.2.1, B (w.1, w.2.1) w.2.2.1⟫_ℝ) (h₂ : w.2.2.2.1 < 1) :
    ContDiffAt ℝ ∞ (slotCovector B) w := by
  have hd : ContDiff ℝ ∞ fun w : WeylTestAmbient ↦ w.2.2.1 := contDiff_snd.snd.fst
  have hu : ContDiff ℝ ∞ fun w : WeylTestAmbient ↦ w.2.2.2.1 := contDiff_snd.snd.snd.fst
  have hq : ContDiff ℝ ∞ fun w : WeylTestAmbient ↦ ⟪w.2.2.1, B (w.1, w.2.1) w.2.2.1⟫_ℝ :=
    hd.inner ℝ ((hB.comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_apply hd)
  exact ((hu.contDiffAt.div (contDiff_const.sub hu).contDiffAt (sub_pos.mpr h₂).ne').div
    (hq.contDiffAt.sqrt h₁.ne') (Real.sqrt_pos.mpr h₁).ne').smul hd.contDiffAt

private theorem contDiffAt_slotShift (hB : ContDiff ℝ ∞ B) {x : PS × Space}
    (h₁ : 0 < ⟪x.1.2.2, B (x.1.2.1, x.2) x.1.2.2⟫_ℝ) : ContDiffAt ℝ ∞ (slotShift B) x := by
  have hd : ContDiff ℝ ∞ fun x : PS × Space ↦ x.1.2.2 := contDiff_fst.snd.snd
  have hq : ContDiff ℝ ∞ fun x : PS × Space ↦ ⟪x.1.2.2, B (x.1.2.1, x.2) x.1.2.2⟫_ℝ :=
    hd.inner ℝ ((hB.comp (contDiff_fst.snd.fst.prodMk contDiff_snd)).clm_apply hd)
  have hH : ContDiff ℝ ∞ fun x : PS × Space ↦ x.1.1 ^ 2 := contDiff_fst.fst.pow 2
  have hp : 0 < 1 + x.1.1 ^ 2 / ⟪x.1.2.2, B (x.1.2.1, x.2) x.1.2.2⟫_ℝ := by positivity
  exact ((contDiffAt_const.add (hH.contDiffAt.div hq.contDiffAt h₁.ne')).sqrt hp.ne').smul hd.contDiffAt

/-- The covector of the compact variables of a frequency is the shifted scaled frequency. -/
private theorem slotCovector_point (hκ : 0 < κ) {p : WeylPhaseAmbient} {y : Space}
    (hell : ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, B (p, y) x⟫_ℝ) {H : ℝ} (hH : 0 < H) (ξ : Space) :
    slotCovector B (fixedRowsPoint B p H ξ y) = slotShift B ((H, p, H • ξ), y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · unfold slotCovector slotShift
    simp [fixedRowsPoint]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let Q := ⟪ξ, B (p, y) ξ⟫_ℝ
  have hQ : 0 < Q := (by positivity : 0 < κ * ‖ξ‖ ^ 2).trans_le (hell ξ)
  have hm : graphJoinCompactMagnitude (fixedRowsPoint B p H ξ y) = H * √(1 + Q) :=
    fixedRowsPoint_magnitude hH.le ξ y
  have h₁ : ⟪‖ξ‖⁻¹ • ξ, B (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ = (‖ξ‖⁻¹) ^ 2 * Q := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have h₂ : ⟪H • ξ, B (p, y) (H • ξ)⟫_ℝ = H ^ 2 * Q := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  change (graphJoinCompactMagnitude (fixedRowsPoint B p H ξ y) /
    √⟪‖ξ‖⁻¹ • ξ, B (p, y) (‖ξ‖⁻¹ • ξ)⟫_ℝ) • (‖ξ‖⁻¹ • ξ) =
      √(1 + H ^ 2 / ⟪H • ξ, B (p, y) (H • ξ)⟫_ℝ) • (H • ξ)
  rw [hm, h₁, h₂, smul_smul, smul_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hn.le)]
  congr 1
  have h₃ : 1 + H ^ 2 / (H ^ 2 * Q) = (1 + Q) / Q := by
    field_simp
    ring
  rw [h₃, Real.sqrt_div (by positivity)]
  have hs : 0 < √Q := Real.sqrt_pos.mpr hQ
  field_simp

/-- Lemma 8.10: a test with covectors longer than `β` and positions where the cutoff of the
extraction does not vanish is the symbol, times this cutoff, of a smooth function of the compact
variables. This function lives in a compact range of slots in `(0, 1)`. At small scales the symbol
of the extraction is a test on phase space with the same values at scale zero. -/
theorem exists_measureTransport_slot (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) {β : ℝ} (hβ : 0 < β)
    {F : PS × Space → ℝ} (hF : AssembleTest F) (hFr : tsupport F ⊆ measureTransportRegion ho β) :
    ∃ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q ∧
      (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → x.val.2.2.2.1 < 1 →
        graphSourceCutoff ho (lt_add_one outer) x.val.2.1 * q x.val = F (measureTransportPoint B x.val)) ∧
      (∃ a > (0 : ℝ), ∃ b < (1 : ℝ), ∀ x, q x ≠ 0 → x ∈ fixedRowsSlots a b) ∧
      ∃ F' : PS × Space → ℝ, AssembleTest F' ∧
        (∀ p ∈ weylPhaseTorus, ∀ ζ y : Space, F' ((0, p, ζ), y) = F ((0, p, ζ), y)) ∧
        ∃ H₀ > (0 : ℝ), ∀ H ∈ Ioc 0 H₀, ∀ p ∈ weylPhaseTorus, ∀ ξ y : Space,
          fixedRowsTest ho B q p H ξ y = ((F' ((H, p, H • ξ), y) : ℝ) : ℂ) := by
  let χ₀ := graphSourceCutoff ho (lt_add_one outer)
  obtain ⟨hχ₀, -, hχK, -, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  -- the test divided by the cutoff
  let F₁ (x : PS × Space) : ℝ := (χ₀ x.2)⁻¹ * F x
  have hF₁ : AssembleTest F₁ := hF.mul fun x hx ↦
    (hχ₀.contDiffAt.comp x contDiff_snd.contDiffAt).inv (hFr hx).2
  have hFF (x : PS × Space) : χ₀ x.2 * F₁ x = F x := by
    by_cases hx : x ∈ tsupport F
    · exact mul_inv_cancel_left₀ (hFr hx).2 _
    · simp only [F₁, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  -- the size of the support
  obtain ⟨R, hR₀, hR⟩ := hF.compact.isCompact.isBounded.subset_ball_lt 0 (0 : PS × Space)
  have hFn {x : PS × Space} (hx : F x ≠ 0) : β < ‖x.1.2.2‖ ∧ ‖x.1.2.2‖ ≤ R ∧
      x.2 ∈ closedBall (0 : Space) (outer + 1) := by
    have h := subset_tsupport F hx
    refine ⟨(hFr h).1, ?_, ?_⟩
    · exact ((norm_snd_le x.1.2).trans ((norm_snd_le x.1).trans (norm_fst_le x))).trans
        (mem_ball_zero_iff.mp (hR h)).le
    · exact ball_subset_closedBall (hχK (subset_tsupport _ (hFr h).2))
  have hT : IsCompact (weylPhaseTorus ×ˢ closedBall (0 : Space) (outer + 1)) :=
    isCompact_weylPhaseTorus.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hT.exists_bound_of_continuousOn hB.continuous.continuousOn
  let M' := |M| + 1
  have hM' : 0 < M' := by positivity
  have hup {p : WeylPhaseAmbient} (hp : p ∈ weylPhaseTorus) {y : Space}
      (hy : y ∈ closedBall (0 : Space) (outer + 1)) (d : Space) (hd : ‖d‖ = 1) :
      ⟪d, B (p, y) d⟫_ℝ ≤ M' := by
    refine (real_inner_le_norm _ _).trans ?_
    have h := (B (p, y)).le_opNorm d
    rw [hd, mul_one] at h
    rw [hd, one_mul]
    exact (h.trans ((hM (p, y) ⟨hp, hy⟩).trans (le_abs_self M))).trans (le_add_of_nonneg_right zero_le_one)
  -- the cutoff in the compact variables
  let m₂ := R * √M'
  have hm₂ : 0 ≤ m₂ := by positivity
  let u₂ := m₂ / (1 + m₂)
  have hu₂ : u₂ < 1 := (div_lt_one (by positivity)).mpr (by linarith only)
  let m₁ := β * √κ
  have hm₁ : 0 < m₁ := by positivity
  let u₁ := m₁ / (1 + m₁)
  have hu₁ : 0 < u₁ := by positivity
  let K : Set WeylTestAmbient := weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
    (sphere (0 : Space) 1 ×ˢ (Icc u₁ u₂ ×ˢ Icc (0 : ℝ) 1)))
  have hK : IsCompact K := isCompact_weylPhaseTorus.prod ((isCompact_closedBall _ _).prod
    ((isCompact_sphere _ _).prod (isCompact_Icc.prod isCompact_Icc)))
  let O : Set WeylTestAmbient := {w | 0 < ⟪w.2.2.1, B (w.1, w.2.1) w.2.2.1⟫_ℝ ∧
    w.2.2.2.1 ∈ Ioo (u₁ / 2) ((u₂ + 1) / 2)}
  have hQc : Continuous fun w : WeylTestAmbient ↦ ⟪w.2.2.1, B (w.1, w.2.1) w.2.2.1⟫_ℝ :=
    continuous_snd.snd.fst.inner
      ((hB.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply continuous_snd.snd.fst)
  have huc : Continuous fun w : WeylTestAmbient ↦ w.2.2.2.1 := continuous_snd.snd.snd.fst
  have hOo : IsOpen O := (isOpen_lt continuous_const hQc).inter (isOpen_Ioo.preimage huc)
  have hO₁ {w : WeylTestAmbient} (hw : w ∈ O) : w.2.2.2.1 < 1 := by linarith only [hw.2.2, hu₂]
  have hKO : K ⊆ O := fun w hw ↦ by
    refine ⟨?_, by linarith only [hw.2.2.2.1.1, hu₁], by linarith only [hw.2.2.2.1.2, hu₂]⟩
    have h := hell w.1 hw.1 w.2.1 w.2.2.1
    rw [mem_sphere_zero_iff_norm.mp hw.2.2.1, one_pow, mul_one] at h
    exact hκ.trans_le h
  obtain ⟨Θ, hΘ, -, hΘO, hΘK⟩ := exists_measureTransport_bump hK hOo hKO
  -- the cutoff on phase space
  let H₀ := min 1 (min (β / 4) (β * √κ / 2))
  have hH₀ : 0 < H₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  let K' : Set (PS × Space) := (Icc (0 : ℝ) H₀ ×ˢ (weylPhaseTorus ×ˢ
    (closedBall (0 : Space) R ∩ {ζ | β / 2 ≤ ‖ζ‖}))) ×ˢ closedBall (0 : Space) (outer + 1)
  have hK' : IsCompact K' := (isCompact_Icc.prod (isCompact_weylPhaseTorus.prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)))).prod
      (isCompact_closedBall _ _)
  let O' : Set (PS × Space) := {x | 0 < ⟪x.1.2.2, B (x.1.2.1, x.2) x.1.2.2⟫_ℝ}
  have hOo' : IsOpen O' := isOpen_lt continuous_const (continuous_fst.snd.snd.inner
    ((hB.continuous.comp (continuous_fst.snd.fst.prodMk continuous_snd)).clm_apply continuous_fst.snd.snd))
  have hKO' : K' ⊆ O' := fun x hx ↦ by
    have h : 0 < ‖x.1.2.2‖ := (half_pos hβ).trans_le hx.1.2.2.2
    exact (by positivity : 0 < κ * ‖x.1.2.2‖ ^ 2).trans_le (hell _ hx.1.2.1 _ _)
  obtain ⟨Θ', hΘ', hΘc', hΘO', hΘK'⟩ := exists_measureTransport_bump hK' hOo' hKO'
  -- the symbols
  let q (w : WeylTestAmbient) : ℝ := Θ w * F₁ ((0, w.1, slotCovector B w), w.2.1)
  let F' (x : PS × Space) : ℝ := Θ' x * F ((0, x.1.2.1, slotShift B x), x.2)
  refine ⟨q, ?_, fun x hx hu ↦ ?_, ⟨u₁ / 2, half_pos hu₁, (u₂ + 1) / 2, by linarith only [hu₂], fun x hx ↦ ?_⟩, F', ⟨⟨?_, hΘc'.mul_right⟩, fun x hx h₀ ↦ ?_⟩,
    fun p hp ζ y ↦ ?_, H₀, hH₀, fun H hH p hp ξ y ↦ ?_⟩
  · refine contDiff_measureTransport_bump_mul hΘ fun w hw ↦ hF₁.smooth.contDiffAt.comp w
      ((contDiffAt_const.prodMk (contDiffAt_fst.prodMk ?_)).prodMk contDiffAt_snd.fst)
    exact contDiffAt_slotCovector hB (hΘO hw).1 (hO₁ (hΘO hw))
  · -- the values on the finite face
    obtain ⟨hp, hy, -, hux, hl⟩ : x.val.1 ∈ weylPhaseTorus ∧ x.val.2.1 ∈ closedBall (0 : Space) (outer + 1) ∧
        x.val.2.2.1 ∈ closedBall (0 : Space) 1 ∧ x.val.2.2.2.1 ∈ Icc (0 : ℝ) 1 ∧
          x.val.2.2.2.2 ∈ Icc (0 : ℝ) 1 := x.property
    have hz : slotCovector B x.val = measureTransportCovector B x.val := by
      unfold slotCovector measureTransportCovector graphJoinCompactMagnitude
      rw [vanishCloseQuad_of_unit _ hx, real_inner_comm]
    have hq : χ₀ x.val.2.1 * q x.val = Θ x.val * F (measureTransportPoint B x.val) := by
      change χ₀ x.val.2.1 * (Θ x.val * F₁ ((0, x.val.1, slotCovector B x.val), x.val.2.1)) = _
      rw [hz, mul_left_comm]
      exact congrArg (Θ x.val * ·) (hFF (measureTransportPoint B x.val))
    refine hq.trans ?_
    by_cases h : F (measureTransportPoint B x.val) = 0
    · rw [h, mul_zero]
    · have hn := (hFn h).2.1
      have hn₁ := (hFn h).1.le
      change ‖measureTransportCovector B x.val‖ ≤ R at hn
      change β ≤ ‖measureTransportCovector B x.val‖ at hn₁
      have hB₀ : 0 < ⟪x.val.2.2.1, B (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ := by
        have h := hell x.val.1 hp x.val.2.1 x.val.2.2.1
        rw [hx, one_pow, mul_one] at h
        exact hκ.trans_le h
      have hd := sub_pos.mpr hu
      have hs := Real.sqrt_pos.mpr hB₀
      have hmag : 0 ≤ x.val.2.2.2.1 / (1 - x.val.2.2.2.1) := div_nonneg hux.1 hd.le
      rw [← hz] at hn hn₁
      unfold slotCovector at hn hn₁
      rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (div_nonneg hmag hs.le), div_le_iff₀ hs] at hn
      rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (div_nonneg hmag hs.le), le_div_iff₀ hs] at hn₁
      have hκB : √κ ≤ √⟪x.val.2.2.1, B (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ := by
        have h := hell x.val.1 hp x.val.2.1 x.val.2.2.1
        rw [hx, one_pow, mul_one] at h
        exact Real.sqrt_le_sqrt h
      have hm' : m₁ ≤ x.val.2.2.2.1 / (1 - x.val.2.2.2.1) :=
        (mul_le_mul_of_nonneg_left hκB hβ.le).trans hn₁
      have hu'' : u₁ ≤ x.val.2.2.2.1 := by
        rw [le_div_iff₀ hd] at hm'
        rw [div_le_iff₀ (by positivity)]
        linarith only [hm']
      have hm : x.val.2.2.2.1 / (1 - x.val.2.2.2.1) ≤ m₂ := hn.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hup hp hy _ hx)) hR₀.le)
      have hu' : x.val.2.2.2.1 ≤ u₂ := by
        rw [div_le_iff₀ hd] at hm
        rw [le_div_iff₀ (by positivity)]
        linarith only [hm]
      rw [hΘK x.val ⟨hp, hy, mem_sphere_zero_iff_norm.mpr hx, ⟨hu'', hu'⟩, hl⟩, one_mul]
  · -- the range of the slots
    have h := (hΘO (subset_tsupport Θ (left_ne_zero_of_mul hx))).2
    exact ⟨h.1.le, h.2.le⟩
  · refine contDiff_measureTransport_bump_mul hΘ' fun x hx ↦ hF.smooth.contDiffAt.comp x
      ((contDiffAt_const.prodMk (contDiffAt_fst.snd.fst.prodMk ?_)).prodMk contDiffAt_snd)
    exact contDiffAt_slotShift hB (hΘO' hx)
  · -- the support avoids the zero covector
    have h : 0 < ⟪x.1.2.2, B (x.1.2.1, x.2) x.1.2.2⟫_ℝ := hΘO' (tsupport_mul_subset_left hx)
    rw [h₀, inner_zero_left] at h
    exact lt_irrefl _ h
  · -- scale zero
    have hs : slotShift B ((0, p, ζ), y) = ζ := by
      unfold slotShift
      simp
    change Θ' ((0, p, ζ), y) * F ((0, p, slotShift B ((0, p, ζ), y)), y) = _
    rw [hs]
    by_cases h : F ((0, p, ζ), y) = 0
    · rw [h, mul_zero]
    · obtain ⟨h₁, h₂, h₃⟩ := hFn h
      rw [hΘK' ((0, p, ζ), y) ⟨⟨⟨le_rfl, hH₀.le⟩, hp, mem_closedBall_zero_iff.mpr h₂,
        (half_le_self hβ.le).trans h₁.le⟩, h₃⟩, one_mul]
  · -- small scales
    have hH' := hH.1
    have hz := slotCovector_point (B := B) hκ (hell p hp y) hH' ξ
    rw [fixedRowsTest_apply]
    congr 1
    have hq : χ₀ y * q (fixedRowsPoint B p H ξ y) = Θ (fixedRowsPoint B p H ξ y) *
        F ((0, p, slotShift B ((H, p, H • ξ), y)), y) := by
      change χ₀ y * (Θ _ * F₁ ((0, p, slotCovector B (fixedRowsPoint B p H ξ y)), y)) = _
      rw [hz, mul_left_comm]
      exact congrArg (Θ _ * ·) (hFF ((0, p, slotShift B ((H, p, H • ξ), y)), y))
    change fixedRowsLow ξ ^ 2 * (χ₀ y * q (fixedRowsPoint B p H ξ y)) =
      Θ' ((H, p, H • ξ), y) * F ((0, p, slotShift B ((H, p, H • ξ), y)), y)
    rw [hq]
    by_cases h : F ((0, p, slotShift B ((H, p, H • ξ), y)), y) = 0
    · rw [h, mul_zero, mul_zero, mul_zero]
    obtain ⟨h₁, h₂, h₃⟩ := hFn h
    change β < ‖slotShift B ((H, p, H • ξ), y)‖ at h₁
    change ‖slotShift B ((H, p, H • ξ), y)‖ ≤ R at h₂
    change y ∈ closedBall (0 : Space) (outer + 1) at h₃
    have hξ : ξ ≠ 0 := by
      rintro rfl
      unfold slotShift at h₁
      simp only [smul_zero, norm_zero] at h₁
      exact h₁.not_gt hβ
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let ζ := H • ξ
    have hζ : ‖ζ‖ = H * ‖ξ‖ := by rw [norm_smul, Real.norm_of_nonneg hH'.le]
    have hζ₀ : 0 < ‖ζ‖ := by
      rw [hζ]
      positivity
    have hQ : κ * ‖ζ‖ ^ 2 ≤ ⟪ζ, B (p, y) ζ⟫_ℝ := hell p hp y ζ
    have hQ₀ : 0 < ⟪ζ, B (p, y) ζ⟫_ℝ := (by positivity : 0 < κ * ‖ζ‖ ^ 2).trans_le hQ
    have hl₁ : 1 ≤ √(1 + H ^ 2 / ⟪ζ, B (p, y) ζ⟫_ℝ) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
    have hsn : ‖slotShift B ((H, p, H • ξ), y)‖ = √(1 + H ^ 2 / ⟪ζ, B (p, y) ζ⟫_ℝ) * ‖ζ‖ := by
      change ‖√(1 + H ^ 2 / ⟪ζ, B (p, y) ζ⟫_ℝ) • ζ‖ = _
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hζR : ‖ζ‖ ≤ R := (le_mul_of_one_le_left hζ₀.le hl₁).trans (hsn.symm.le.trans h₂)
    have hsq : ‖slotShift B ((H, p, H • ξ), y)‖ ^ 2 ≤ ‖ζ‖ ^ 2 + H ^ 2 / κ := by
      rw [hsn, mul_pow, Real.sq_sqrt (by positivity), add_mul, one_mul]
      refine add_le_add le_rfl ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hQ₀ hκ]
      have := mul_le_mul_of_nonneg_left hQ (sq_nonneg H)
      linarith only [this]
    have hHκ : H ^ 2 / κ ≤ β ^ 2 / 4 := by
      have h₄ : H ≤ β * √κ / 2 := hH.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h₅ := pow_le_pow_left₀ hH'.le h₄ 2
      rw [div_pow, mul_pow, Real.sq_sqrt hκ.le] at h₅
      rw [div_le_iff₀ hκ]
      linarith only [h₅]
    have hζβ : β / 2 ≤ ‖ζ‖ := by
      refine le_of_sq_le_sq ?_ hζ₀.le
      have h₆ := pow_le_pow_left₀ hβ.le h₁.le 2
      have h₇ : (β / 2) ^ 2 = β ^ 2 / 4 := by ring
      rw [h₇]
      linarith only [h₆, hsq, hHκ, sq_nonneg β]
    have hlow : fixedRowsLow ξ = 1 := fixedRowsLow_eq_one (by
      have h₄ : H ≤ β / 4 := hH.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [hζ] at hζβ
      by_contra! h₅
      have h₆ := mul_lt_mul_of_pos_left h₅ hH'
      linarith only [h₄, h₆, hζβ])
    have hΘ'₁ : Θ' ((H, p, H • ξ), y) = 1 := hΘK' _ ⟨⟨⟨hH'.le, hH.2⟩, hp,
      mem_closedBall_zero_iff.mpr hζR, hζβ⟩, h₃⟩
    -- the compact variables lie in the region where the cutoff is one
    let d := ‖ξ‖⁻¹ • ξ
    have hd : ‖d‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    let m := H * √(1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
    have hm₀ : 0 ≤ m := by positivity
    have hm : m₁ ≤ m ∧ m ≤ m₂ := by
      have hB₀ : 0 < ⟪d, B (p, y) d⟫_ℝ := by
        have h := hell p hp y d
        rw [hd, one_pow, mul_one] at h
        exact hκ.trans_le h
      have hs := Real.sqrt_pos.mpr hB₀
      have hmag : (fixedRowsPoint B p H ξ y).2.2.2.1 / (1 - (fixedRowsPoint B p H ξ y).2.2.2.1) = m :=
        fixedRowsPoint_magnitude hH'.le ξ y
      rw [← hz] at h₁ h₂
      unfold slotCovector at h₁ h₂
      rw [hmag] at h₁ h₂
      change ‖(m / √⟪d, B (p, y) d⟫_ℝ) • d‖ ≤ R at h₂
      change β < ‖(m / √⟪d, B (p, y) d⟫_ℝ) • d‖ at h₁
      rw [norm_smul, hd, mul_one, Real.norm_of_nonneg (div_nonneg hm₀ hs.le), div_le_iff₀ hs] at h₂
      rw [norm_smul, hd, mul_one, Real.norm_of_nonneg (div_nonneg hm₀ hs.le), lt_div_iff₀ hs] at h₁
      have hκB : √κ ≤ √⟪d, B (p, y) d⟫_ℝ := by
        have h := hell p hp y d
        rw [hd, one_pow, mul_one] at h
        exact Real.sqrt_le_sqrt h
      exact ⟨(mul_le_mul_of_nonneg_left hκB hβ.le).trans h₁.le,
        h₂.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hup hp h₃ d hd)) hR₀.le)⟩
    have hΘ₁ : Θ (fixedRowsPoint B p H ξ y) = 1 := by
      refine hΘK _ ⟨hp, h₃, mem_sphere_zero_iff_norm.mpr hd, ⟨?_, ?_⟩, ?_, ?_⟩
      · change m₁ / (1 + m₁) ≤ m / (1 + m)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hm.1]
      · change m / (1 + m) ≤ m₂ / (1 + m₂)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hm.2]
      · have hN : 0 ≤ m / max 1 (Real.log (1 / H)) := by positivity
        exact div_nonneg hN (by positivity)
      · have hN : 0 ≤ m / max 1 (Real.log (1 / H)) := by positivity
        exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)
    rw [hlow, hΘ₁, hΘ'₁, one_pow, one_mul]

end NLW
