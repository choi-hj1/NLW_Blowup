module

public import NLW.Angular.OutgoingTrace
public import NLW.Angular.OutgoingSlowComparison
public import NLW.Angular.LayerRoot
public import NLW.Angular.InwardPhysicalTrace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Phase primitive for the outer expansion -/

public section

open Set Filter
open scoped ContDiff Topology Interval

namespace NLW

section Splice

variable {Y : Type*}

/-- The inward weight is zero below the splice and one above it. -/
@[expose] noncomputable def outerExpansionInwardWeight (ε κ : ℝ) : ℝ :=
  Real.smoothTransition ((κ - (1 - ε ^ 2)) / ε ^ 2)

/-- Interpolate the two primitives in physical height, holding the other labels fixed. -/
@[expose] noncomputable def outerExpansionSplice (ε : ℝ) (I O : ℝ × Y → ℝ) (p : ℝ × Y) : ℝ :=
  outerExpansionInwardWeight ε p.1 * I p + (1 - outerExpansionInwardWeight ε p.1) * O p

private theorem weight_mem_Icc (ε κ : ℝ) : outerExpansionInwardWeight ε κ ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The splice is as smooth as its two extensions at each point. -/
theorem contDiffAt_outerExpansionSplice {n : ℕ∞} (ε : ℝ)
    {I O : ℝ × Y → ℝ} {p : ℝ × Y} (hI : ContDiffAt ℝ n I p)
    (hO : ContDiffAt ℝ n O p) : ContDiffAt ℝ n (outerExpansionSplice ε I O) p := by
  have hw : ContDiff ℝ n (fun q : ℝ × Y ↦ outerExpansionInwardWeight ε q.1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_fst.sub contDiff_const).div_const _)
  exact (hw.contDiffAt.mul hI).add ((contDiffAt_const.sub hw.contDiffAt).mul hO)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- At and above height one the splice has the inward value. -/
theorem outerExpansionSplice_eq_inward {ε : ℝ} (hε : ε ≠ 0)
    (I O : ℝ × Y → ℝ) {p : ℝ × Y} (hp : 1 ≤ p.1) :
    outerExpansionSplice ε I O p = I p := by
  have hw : outerExpansionInwardWeight ε p.1 = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sq_pos_of_ne_zero hε)).2 (by linarith))
  simp [outerExpansionSplice, hw]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- At and below the lower edge of the splice its value is outgoing. -/
theorem outerExpansionSplice_eq_outgoing {ε : ℝ} (I O : ℝ × Y → ℝ)
    {p : ℝ × Y} (hp : p.1 ≤ 1 - ε ^ 2) : outerExpansionSplice ε I O p = O p := by
  have hw : outerExpansionInwardWeight ε p.1 = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp)
      (sq_nonneg ε))
  simp [outerExpansionSplice, hw]

private theorem abs_blend_le {w x y B : ℝ} (hw : w ∈ Icc 0 1)
    (hx : |x| ≤ B) (hy : |y| ≤ B) : |w * x + (1 - w) * y| ≤ B := by
  calc
    _ ≤ |w * x| + |(1 - w) * y| := abs_add_le _ _
    _ = w * |x| + (1 - w) * |y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg (sub_nonneg.mpr hw.2)]
    _ ≤ w * B + (1 - w) * B :=
      add_le_add (mul_le_mul_of_nonneg_left hx hw.1)
        (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hw.2))
    _ = B := by ring

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- The splice preserves a common bound on the two values. -/
theorem abs_outerExpansionSplice_le (ε : ℝ) {I O : ℝ × Y → ℝ} {p : ℝ × Y} {B : ℝ}
    (hI : |I p| ≤ B) (hO : |O p| ≤ B) : |outerExpansionSplice ε I O p| ≤ B :=
  abs_blend_le (weight_mem_Icc ε p.1) hI hO

/-- Differentiation in a label direction produces the convex combination of the two derivatives. -/
theorem fderiv_outerExpansionSplice_label (ε : ℝ) {I O : ℝ × Y → ℝ} {p : ℝ × Y}
    (hI : DifferentiableAt ℝ I p) (hO : DifferentiableAt ℝ O p) (v : Y) :
    fderiv ℝ (outerExpansionSplice ε I O) p (0, v) =
      outerExpansionInwardWeight ε p.1 * fderiv ℝ I p (0, v) +
      (1 - outerExpansionInwardWeight ε p.1) * fderiv ℝ O p (0, v) := by
  let c := outerExpansionInwardWeight ε p.1
  have hv : HasDerivAt (fun t : ℝ ↦ p.2 + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p.2
  have hpath : HasDerivAt (fun t : ℝ ↦ (p.1, p.2 + t • v)) (0, v) 0 :=
    (hasDerivAt_const (0 : ℝ) p.1).prodMk hv
  have hp : (p.1, p.2 + (0 : ℝ) • v) = p := by simp
  have hline {F : ℝ × Y → ℝ} (hF : DifferentiableAt ℝ F p) :
      HasDerivAt (fun t : ℝ ↦ F (p.1, p.2 + t • v)) (fderiv ℝ F p (0, v)) 0 := by
    have hD : HasFDerivAt F (fderiv ℝ F p) (p.1, p.2 + (0 : ℝ) • v) := by
      rw [hp]
      exact hF.hasFDerivAt
    exact hD.comp_hasDerivAt 0 hpath
  have hi := hline hI
  have ho := hline hO
  have hs := ((hi.const_mul c).add (ho.const_mul (1 - c))).deriv
  have hd : DifferentiableAt ℝ (outerExpansionSplice ε I O) p := by
    have hc : ContDiff ℝ 1 (fun q : ℝ × Y ↦ outerExpansionInwardWeight ε q.1) :=
      Real.smoothTransition.contDiff.comp ((contDiff_fst.sub contDiff_const).div_const _)
    have hw := (hc.differentiable (by simp)) p
    exact (hw.mul hI).add (((differentiableAt_const (1 : ℝ)).sub hw).mul hO)
  exact (hline hd).deriv.symm.trans hs

private theorem abs_sub_le_mul_distance_to_one {a κ B : ℝ} {I O : ℝ → ℝ}
    (hκ : κ ∈ Icc a 1) (hmatch : I 1 = O 1)
    (hI : ∀ t ∈ Icc a 1, DifferentiableAt ℝ I t ∧ |deriv I t| ≤ B)
    (hO : ∀ t ∈ Icc a 1, DifferentiableAt ℝ O t ∧ |deriv O t| ≤ B) :
    |I κ - O κ| ≤ 2 * B * (1 - κ) := by
  have hbound (F : ℝ → ℝ)
      (hF : ∀ t ∈ Icc a 1, DifferentiableAt ℝ F t ∧ |deriv F t| ≤ B) :
      |F 1 - F κ| ≤ B * (1 - κ) := by
    simpa only [Real.norm_eq_abs] using
      (norm_image_sub_le_of_norm_deriv_le_segment'
        (a := κ) (b := 1) (f := F) (f' := deriv F)
        (fun t ht ↦ ((hF t ⟨hκ.1.trans ht.1, ht.2⟩).1.hasDerivAt).hasDerivWithinAt)
        (fun t ht ↦ by simpa only [Real.norm_eq_abs] using
          (hF t ⟨hκ.1.trans ht.1, ht.2.le⟩).2)
        1 ⟨hκ.2, le_rfl⟩)
  calc
    |I κ - O κ| = |-(I 1 - I κ) + (O 1 - O κ)| := by rw [hmatch]; congr 1; ring
    _ ≤ |I 1 - I κ| + |O 1 - O κ| := by
      simpa only [abs_neg] using (abs_add_le (-(I 1 - I κ)) (O 1 - O κ))
    _ ≤ B * (1 - κ) + B * (1 - κ) := add_le_add (hbound I hI) (hbound O hO)
    _ = _ := by ring

/-- Matching at one and bounded branch derivatives control the difference on the
entire splice interval by its width. -/
theorem abs_outerExpansionSplice_difference_le {ε κ B : ℝ} {I O : ℝ → ℝ}
    (hκ : κ ∈ Icc (1 - ε ^ 2) 1) (hB : 0 ≤ B) (hmatch : I 1 = O 1)
    (hI : ∀ t ∈ Icc (1 - ε ^ 2) 1, DifferentiableAt ℝ I t ∧ |deriv I t| ≤ B)
    (hO : ∀ t ∈ Icc (1 - ε ^ 2) 1, DifferentiableAt ℝ O t ∧ |deriv O t| ≤ B) :
    |I κ - O κ| ≤ 2 * B * ε ^ 2 :=
  (abs_sub_le_mul_distance_to_one hκ hmatch hI hO).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hκ.1]) (by positivity))

private theorem exists_abs_deriv_smoothTransition_le :
    ∃ M ≥ (0 : ℝ), ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have hc := (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (f := fun t : ℝ ↦ |deriv Real.smoothTransition t|)
    hc.abs.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hM (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  · have he : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp (show ¬ (0 ≤ t ∧ t ≤ 1) from ht) with h | h
      · have hn := Iio_mem_nhds (lt_of_not_ge h)
        calc
          deriv Real.smoothTransition t = deriv (fun _ : ℝ ↦ (0 : ℝ)) t :=
            (Filter.EventuallyEq.deriv_eq (by
              filter_upwards [hn] with u hu
              exact Real.smoothTransition.zero_of_nonpos (le_of_lt (show u < 0 from hu))))
          _ = 0 := deriv_const _ _
      · have hn := Ioi_mem_nhds (lt_of_not_ge h)
        calc
          deriv Real.smoothTransition t = deriv (fun _ : ℝ ↦ (1 : ℝ)) t :=
            (Filter.EventuallyEq.deriv_eq (by
              filter_upwards [hn] with u hu
              exact Real.smoothTransition.one_of_one_le (le_of_lt (show 1 < u from hu))))
          _ = 0 := deriv_const _ _
    simpa only [he, abs_zero] using (le_max_left (0 : ℝ) M)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- The physical radial derivative stays bounded across the splice as its width tends to zero. -/
theorem exists_bound_deriv_outerExpansionSplice :
    ∃ M ≥ (0 : ℝ), ∀ {ε κ B : ℝ} (_hε : ε ≠ 0) {I O : ℝ × Y → ℝ} (y : Y),
      κ ∈ Icc (1 - ε ^ 2) 1 → 0 ≤ B → I (1, y) = O (1, y) →
      (∀ t ∈ Icc (1 - ε ^ 2) 1,
        DifferentiableAt ℝ (fun k ↦ I (k, y)) t ∧ |deriv (fun k ↦ I (k, y)) t| ≤ B) →
      (∀ t ∈ Icc (1 - ε ^ 2) 1,
        DifferentiableAt ℝ (fun k ↦ O (k, y)) t ∧ |deriv (fun k ↦ O (k, y)) t| ≤ B) →
      |deriv (fun k ↦ outerExpansionSplice ε I O (k, y)) κ| ≤ (1 + 2 * M) * B := by
  obtain ⟨M, hM, hder⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨M, hM, ?_⟩
  intro ε κ B hε I O y hκ hB hm hi ho
  let x := (κ - (1 - ε ^ 2)) / ε ^ 2
  let w := outerExpansionInwardWeight ε κ
  have hw : HasDerivAt (outerExpansionInwardWeight ε)
      (deriv Real.smoothTransition x / ε ^ 2) κ := by
    unfold outerExpansionInwardWeight
    simpa only [x, Function.comp_def, div_eq_mul_inv, one_mul] using
      (Real.smoothTransition.contDiff (n := 1) |>.differentiable (by simp) <| x).hasDerivAt.comp κ
        (((hasDerivAt_id' κ).sub_const (1 - ε ^ 2)).div_const (ε ^ 2))
  have h := ((hw.mul (hi κ hκ).1.hasDerivAt).add
    ((hw.const_sub 1).mul (ho κ hκ).1.hasDerivAt)).deriv
  change deriv (fun k ↦ outerExpansionSplice ε I O (k, y)) κ = _ at h
  rw [h]
  have hd := abs_outerExpansionSplice_difference_le hκ hB hm hi ho
  have hcost : |deriv Real.smoothTransition x / ε ^ 2 * (I (κ, y) - O (κ, y))|
      ≤ 2 * M * B := by
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ε)]
    calc
      _ ≤ (M / ε ^ 2) * (2 * B * ε ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_right (hder x) (sq_nonneg ε)) hd
          (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  calc
    _ = |(w * deriv (fun k ↦ I (k, y)) κ +
          (1 - w) * deriv (fun k ↦ O (k, y)) κ) +
        deriv Real.smoothTransition x / ε ^ 2 * (I (κ, y) - O (κ, y))| := by
      simp only [w]
      congr 1; ring
    _ ≤ B + 2 * M * B :=
      (abs_add_le _ _).trans (add_le_add
        (abs_blend_le (weight_mem_Icc ε κ) (hi κ hκ).2 (ho κ hκ).2) hcost)
    _ = _ := by ring

end Splice

section Packet

/-- Incoming summand evaluated at the physical axial phase. -/
@[expose] noncomputable def outerExpansionInwardWave (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε κ : ℝ) (y θ : ℝ × ℝ) (i : AngularIndex N) : ℝ :=
  incidentWave N Λ lam i (κ, y, angularPhase (angularLabel N i) (angularOffset N i) θ -
    angularRadial N Λ i * ((κ - 1) / ε))

/-- Outgoing summand evaluated at the transported phase. -/
@[expose] noncomputable def outerExpansionOutgoingWave (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε κ : ℝ) (y θ : ℝ × ℝ) (i : AngularIndex N) : ℝ :=
  outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
    (incidentAmplitude N Λ lam) (κ, y, outgoingAngularPhase N Λ ε i κ θ)

/-- The weighted inward packet sum before applying the spherical tapers. -/
@[expose] noncomputable def outerExpansionInwardPacket (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε κ : ℝ) (y θ : ℝ × ℝ) : ℝ :=
  ∑ i, (-ε * κ ^ 2 * (angularRadial N Λ i / angularTemporal N i)) *
    outerExpansionInwardWave N Λ lam ε κ y θ i

/-- The weighted outgoing packet sum before applying the spherical taper. -/
@[expose] noncomputable def outerExpansionOutgoingPacket (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε κ : ℝ) (y θ : ℝ × ℝ) : ℝ :=
  ∑ i, (-ε * κ * (outgoingAngularRoot N Λ i κ / angularTemporal N i)) *
    outerExpansionOutgoingWave N Λ lam ε κ y θ i

/-- The packet primitives agree at one, mode by mode. -/
theorem outerExpansionInwardPacket_one_eq_outgoing (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε : ℝ) (y θ : ℝ × ℝ) :
    outerExpansionInwardPacket N Λ lam ε 1 y θ =
      outerExpansionOutgoingPacket N Λ lam ε 1 y θ := by
  simp only [outerExpansionInwardPacket, outerExpansionOutgoingPacket, outerExpansionInwardWave,
    outerExpansionOutgoingWave, outgoingAngularRoot_one, outgoingAngularPhase_one,
    outgoingIncidentWave_one, incidentWave, burgWave_one, sub_self, zero_div, mul_zero, sub_zero,
    one_pow, mul_one]

variable {N Λ : ℕ} {aStar J D d : ℝ}

/-- Evaluate a packet sum with the same chord cutoffs and phase translations as
the inward spherical graph. -/
@[expose] noncomputable def outerExpansionSphereSum (P : InwardPacketData N Λ aStar J D d)
    (ε : ℝ) (F : (ℝ × ℝ → ℝ) → ℝ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (z : InwardSpherePoint) : ℝ :=
  ∑ k, radialCutoff P.taper_pos P.taper_lt (z.2.1 - (P.centers k : Space)) *
    F (P.envelope k) ε z.1 (frameProjection (P.centers k) (J • z.2.1))
      (z.2.2 + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • frameProjection (P.centers k) (J • z.2.1))

/-- The tapered inward branch of the outer primitive. -/
@[expose] noncomputable def outerExpansionInward (P : InwardPacketData N Λ aStar J D d)
    (ε K : ℝ) (z : InwardSpherePoint) : ℝ :=
  inwardRadialCutoff (z.1 / K) * outerExpansionSphereSum P ε
    (outerExpansionInwardPacket N Λ) z

/-- The tapered outgoing branch of the outer primitive. -/
@[expose] noncomputable def outerExpansionOutgoing (P : InwardPacketData N Λ aStar J D d)
    (ε : ℝ) : InwardSpherePoint → ℝ :=
  outerExpansionSphereSum P ε (outerExpansionOutgoingPacket N Λ)

/-- The physical primitive obtained by splicing the two tapered sums. -/
@[expose] noncomputable def outerExpansionPrimitive (P : InwardPacketData N Λ aStar J D d)
    (ε K : ℝ) : InwardSpherePoint → ℝ :=
  outerExpansionSplice ε (outerExpansionInward P ε K) (outerExpansionOutgoing P ε)

/-- The inward radial taper is identically one at the matching slice. -/
theorem outerExpansionInward_one_eq_outgoing (P : InwardPacketData N Λ aStar J D d)
    (ε : ℝ) {K : ℝ} (hK : 4 ≤ K) (q : Space × (ℝ × ℝ)) :
    outerExpansionInward P ε K (1, q) = outerExpansionOutgoing P ε (1, q) := by
  have hm : (1 : ℝ) / K ≤ 1 / 4 := (div_le_iff₀ (by linarith only [hK])).2 (by linarith)
  simp only [outerExpansionInward, outerExpansionOutgoing, outerExpansionSphereSum,
    inwardRadialCutoff_eq_one hm, one_mul, outerExpansionInwardPacket_one_eq_outgoing]

/-- The primitive vanishes on the full inward neighborhood of the core threshold. -/
theorem outerExpansionPrimitive_eq_zero (P : InwardPacketData N Λ aStar J D d)
    {ε K : ℝ} (hε : ε ≠ 0) (hK : 4 ≤ K) {z : InwardSpherePoint} (hz : K / 2 ≤ z.1) :
    outerExpansionPrimitive P ε K z = 0 := by
  have ht : 1 ≤ z.1 := by linarith only [hK, hz]
  have hc : (1 : ℝ) / 2 ≤ z.1 / K := (le_div_iff₀ (by linarith only [hK])).2 (by linarith)
  rw [outerExpansionPrimitive, outerExpansionSplice_eq_inward hε _ _ ht,
    outerExpansionInward, inwardRadialCutoff_eq_zero hc, zero_mul]

/-- The patched fast part of the actual inward potential is the axial substitution
of the same chord-tapered independent profiles. The slow part is retained exactly. -/
theorem outerExpansion_inward_potential_trace
    {a : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) (ε K : ℝ) (Gb : ℝ → ℝ) (z : InwardSpherePoint) :
    inwardTaperedGraph K Gb (S.sphereCorrection P A r ε) z =
      Gb z.1 + inwardRadialCutoff (z.1 / K) *
        (S.sphereSlow P r ε z + ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) *
          inwardPhysicalAxial ε (S.sphereFastAxialProfile P A ε j) z) := by
  rw [inwardTaperedGraph, S.sphereCorrection_eq_sum_physicalAxial P A r ε z]

private theorem hasDerivAt_weightedAngularPhase {N : ℕ} (i : AngularIndex N)
    (φ : ℝ) (θ : ℝ × ℝ) :
    HasDerivAt (fun b : ℝ ↦ angularPhase (angularLabel N i) φ (θ + b • angularTime N))
      (angularTemporal N i) 0 := by
  have h := (contDiff_angularPhase (angularLabel N i) φ).differentiable (by simp) θ
  have ht : HasDerivAt (fun b : ℝ ↦ θ + b • angularTime N) (angularTime N) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (angularTime N)).const_add θ
  have hz : θ + (0 : ℝ) • angularTime N = θ := by simp
  have hh : HasFDerivAt (angularPhase (angularLabel N i) φ)
      (fderiv ℝ (angularPhase (angularLabel N i) φ) θ) (θ + (0 : ℝ) • angularTime N) := by
    rw [hz]
    exact h.hasFDerivAt
  simpa only [fderiv_angularPhase_apply, angular_label_pair_time, Function.comp_def] using hh.comp_hasDerivAt 0 ht

/-- Inward axial differentiation and physical time differentiation carry the
same angle derivative, with their respective frequencies. -/
theorem hasDerivAt_outerExpansionInwardPacket_time (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    {ε κ : ℝ} (hε : ε ≠ 0) (y θ : ℝ × ℝ)
    (hn : ∀ i : AngularIndex N, angularTemporal N i ≠ 0)
    (hq : ∀ i : AngularIndex N,
      DifferentiableAt ℝ (fun t ↦ incidentWave N Λ lam i (κ, y, t))
        (angularPhase (angularLabel N i) (angularOffset N i) θ -
          angularRadial N Λ i * ((κ - 1) / ε))) :
    HasDerivAt
      (fun b : ℝ ↦ outerExpansionInwardPacket N Λ lam ε κ y (θ + (b / ε) • angularTime N))
      (κ ^ 2 * deriv (qIn N Λ lam κ y θ) ((κ - 1) / ε)) 0 := by
  let x := (κ - 1) / ε
  let u := fun i : AngularIndex N ↦ angularPhase (angularLabel N i) (angularOffset N i) θ
  let q := fun (i : AngularIndex N) (t : ℝ) ↦ incidentWave N Λ lam i (κ, y, t)
  have hx : HasDerivAt (qIn N Λ lam κ y θ)
      (∑ i, deriv (q i) (u i - angularRadial N Λ i * x) * (-angularRadial N Λ i)) x := by
    unfold qIn
    apply HasDerivAt.fun_sum
    intro i _
    exact (hq i).hasDerivAt.comp x
      ((hasDerivAt_const_mul (x := x) (angularRadial N Λ i)).const_sub (u i))
  rw [hx.deriv]
  unfold outerExpansionInwardPacket
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  let phase := fun b : ℝ ↦ angularPhase (angularLabel N i) (angularOffset N i)
    (θ + b • angularTime N) - angularRadial N Λ i * x
  have hphase : HasDerivAt phase (angularTemporal N i) ((0 : ℝ) / ε) := by
    rw [zero_div]
    exact (hasDerivAt_weightedAngularPhase i (angularOffset N i) θ).sub_const _
  have hchain := hphase.comp 0 ((hasDerivAt_id' (0 : ℝ)).div_const ε)
  have hd : HasDerivAt (q i) (deriv (q i) (u i - angularRadial N Λ i * x))
      (phase (0 / ε)) := by
    simpa only [phase, u, zero_div, zero_smul, add_zero] using (hq i).hasDerivAt
  have hh := ((hd.comp 0 hchain).const_mul
    (-ε * κ ^ 2 * (angularRadial N Λ i / angularTemporal N i)))
  apply hh.congr_deriv
  field_simp [hε, hn i]

/-- The outgoing physical time derivative gives height times the rapid radial
velocity derivative. The slower fixed-angle radial derivative remains separate. -/
theorem hasDerivAt_outerExpansionOutgoingPacket_time (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    {ε κ : ℝ} (hε : ε ≠ 0) (y θ : ℝ × ℝ)
    (hn : ∀ i : AngularIndex N, angularTemporal N i ≠ 0)
    (hq : ∀ i : AngularIndex N, let v := outgoingAngularPhase N Λ ε i κ θ
      DifferentiableAt ℝ (fun t ↦ outgoingIncidentWave (angularTemporal N i)
        (angularWaveVector N Λ i) (incidentAmplitude N Λ lam) (κ, y, t)) v) :
    HasDerivAt
      (fun b : ℝ ↦ outerExpansionOutgoingPacket N Λ lam ε κ y (θ + (b / ε) • angularTime N))
      (κ * ∑ i : AngularIndex N, -outgoingAngularRoot N Λ i κ *
        deriv (fun t ↦ outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
          (incidentAmplitude N Λ lam) (κ, y, t)) (outgoingAngularPhase N Λ ε i κ θ)) 0 := by
  unfold outerExpansionOutgoingPacket
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  let shift := (∫ t in (1 : ℝ)..κ, outgoingAngularRoot N Λ i t) / ε
  let phase := fun b : ℝ ↦ angularPhase (angularLabel N i) (angularOffset N i)
    (θ + b • angularTime N) - shift
  have hphase : HasDerivAt phase (angularTemporal N i) ((0 : ℝ) / ε) := by
    rw [zero_div]
    exact (hasDerivAt_weightedAngularPhase i (angularOffset N i) θ).sub_const _
  have hchain := hphase.comp 0 ((hasDerivAt_id' (0 : ℝ)).div_const ε)
  let q := fun t ↦ outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
    (incidentAmplitude N Λ lam) (κ, y, t)
  have hd : HasDerivAt q (deriv q (outgoingAngularPhase N Λ ε i κ θ)) (phase (0 / ε)) := by
    simpa only [phase, shift, outgoingAngularPhase, zero_div, zero_smul, add_zero] using
      (hq i).hasDerivAt
  have hh := ((hd.comp 0 hchain).const_mul
    (-ε * κ * (outgoingAngularRoot N Λ i κ / angularTemporal N i)))
  apply hh.congr_deriv
  field_simp [hε, hn i]
  ring

end Packet

section TraceBounds

/-- A velocity perturbation measured with the inward radial weight gives
the reciprocal defect on the same slice. -/
theorem outerExpansion_inward_defect {κ R c E : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hR : c ≤ κ * R) (hvel : |κ ^ 2 * (R - 1 / κ)| ≤ E) :
    max (κ - 1 / R) 0 ≤ E / c := by
  have hp := hc.trans_le hR
  have hr : 0 < R := pos_of_mul_pos_right hp hκ.le
  have he : 0 ≤ E := (abs_nonneg _).trans hvel
  have heq : κ - 1 / R = (κ ^ 2 * (R - 1 / κ)) / (κ * R) := by
    field_simp
  rw [heq, max_le_iff]
  exact ⟨((div_le_div_of_nonneg_right ((le_abs_self _).trans hvel) hp.le)).trans
    (div_le_div_of_nonneg_left he hc hR), div_nonneg he hc.le⟩

/-- The inward background derivative cancels the constant in the expansion.
The remaining error depends on both the velocity and the acceleration traces. -/
theorem outerExpansion_inward_acceleration {κ R Rκ W c E B e : ℝ}
    (hκ : 1 ≤ κ) (hc : 0 < c) (hR : c ≤ κ * R)
    (hvel : |κ ^ 2 * (R - 1 / κ)| ≤ E)
    (hw : |κ ^ 2 * W| ≤ B) (hacc : |κ ^ 2 * (Rκ + 1 / κ ^ 2 - W)| ≤ e) :
    κ ^ 2 * W - (E * (1 + B) + e) / c ≤ 1 + κ * Rκ / R := by
  have hp := hc.trans_le hR
  have hk : 0 < κ := zero_lt_one.trans_le hκ
  have hr : 0 < R := pos_of_mul_pos_right hp hk.le
  have hE : 0 ≤ E := (abs_nonneg _).trans hvel
  have hκR : |κ * R - 1| ≤ E := by
    have h : κ ^ 2 * (R - 1 / κ) = κ * (κ * R - 1) := by field_simp
    rw [h, abs_mul, abs_of_pos hk] at hvel
    exact (le_mul_of_one_le_left (abs_nonneg _) hκ).trans hvel
  have hcoef : |1 - κ ^ 2 * W| ≤ 1 + B := by
    rw [sub_eq_add_neg]
    refine (abs_add_le (1 : ℝ) (-(κ ^ 2 * W))).trans ?_
    rw [abs_one, abs_neg]
    exact add_le_add_right hw 1
  have hnum : |(κ * R - 1) * (1 - κ ^ 2 * W) + κ ^ 2 * (Rκ + 1 / κ ^ 2 - W)| ≤
      E * (1 + B) + e := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hacc)
    rw [abs_mul]
    exact mul_le_mul hκR hcoef (abs_nonneg _) hE
  have hid : 1 + κ * Rκ / R - κ ^ 2 * W =
      ((κ * R - 1) * (1 - κ ^ 2 * W) + κ ^ 2 * (Rκ + 1 / κ ^ 2 - W)) /
        (κ * R) := by field_simp; ring
  have hb : |1 + κ * Rκ / R - κ ^ 2 * W| ≤ (E * (1 + B) + e) / c := by
    rw [hid, abs_div, abs_of_pos hp]
    exact (div_le_div_of_nonneg_right hnum hp.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hnum) hc hR)
  linarith only [(abs_le.mp hb).1]

/-- Near the matching slice the reciprocal defect follows from the
height bound and the velocity's distance from one. -/
theorem outerExpansion_near_defect {κ R c E H : ℝ} (hc : 0 < c)
    (hR : c ≤ R) (hH : 0 ≤ H) (hκ : κ - 1 ≤ H) (hvel : |R - 1| ≤ E) :
    max (κ - 1 / R) 0 ≤ H + E / c := by
  have hr := hc.trans_le hR
  have he : 0 ≤ E := (abs_nonneg _).trans hvel
  have hd := (div_le_div_of_nonneg_right ((le_abs_self _).trans hvel) hr.le).trans
    (div_le_div_of_nonneg_left he hc hR)
  have hid : κ - 1 / R = κ - 1 + (R - 1) / R := by field_simp; ring
  rw [hid, max_le_iff]
  exact ⟨add_le_add hκ hd, add_nonneg hH (div_nonneg he hc.le)⟩

/-- Near the matching slice the background acceleration interpolates between
minus one and zero. A nonnegative layer contribution can be retained in the
lower bound; the amplitude and fixed-angle errors have explicit costs. -/
theorem outerExpansion_near_acceleration {κ R Rκ W b L c E H B e : ℝ}
    (hc : 0 < c) (hR : c ≤ R) (hH : 0 ≤ H) (hκ : κ - 1 ≤ H) (hκ₂ : |κ| ≤ 2)
    (hb : b ∈ Icc 0 1) (hL : 0 ≤ κ * L)
    (hv : |R - 1| ≤ E) (hw : |W| ≤ B) (ha : |Rκ - (-b + W + L)| ≤ e) :
    κ * W - (H + (2 * E + 2 * E * B + 2 * e) / c) ≤ 1 + κ * Rκ / R := by
  have hr := hc.trans_le hR
  have he : 0 ≤ E := (abs_nonneg _).trans hv
  have hφ : 1 - κ * b ≥ -H := by
    by_cases h : 0 ≤ κ
    · have hbκ := mul_le_mul_of_nonneg_left hb.2 h
      linarith only [hbκ, hκ]
    · have hbκ := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hb.1
      linarith only [hbκ, hH]
  have hbabs : |1 - R| ≤ E := by rwa [abs_sub_comm]
  have hm : |κ * W - κ * b| ≤ 2 * (B + 1) := by
    rw [← mul_sub, abs_mul]
    have hwb : |W - b| ≤ B + 1 := by
      calc
        |W - b| ≤ |W| + |b| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le W (-b)
        _ ≤ B + 1 := add_le_add hw (by simpa only [abs_of_nonneg hb.1] using hb.2)
    exact mul_le_mul hκ₂ hwb (abs_nonneg _) (by norm_num)
  have hcomp : |(1 - R) * (κ * (W - b)) + κ * (Rκ - (-b + W + L))| ≤
      2 * E * (B + 1) + 2 * e := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_sub]
      exact (mul_le_mul hbabs hm (abs_nonneg _) he).trans_eq (by ring)
    · rw [abs_mul]
      exact mul_le_mul hκ₂ ha (abs_nonneg _) (by norm_num)
  have hdiv :
      -((2 * E * (B + 1) + 2 * e) / c) ≤
        ((1 - R) * (κ * (W - b)) + κ * (Rκ - (-b + W + L))) / R := by
    have hd : |((1 - R) * (κ * (W - b)) + κ * (Rκ - (-b + W + L))) / R| ≤
        (2 * E * (B + 1) + 2 * e) / c := by
      rw [abs_div, abs_of_pos hr]
      exact (div_le_div_of_nonneg_right hcomp hr.le).trans
        (div_le_div_of_nonneg_left ((abs_nonneg _).trans hcomp) hc hR)
    exact (abs_le.mp hd).1
  have hid : 1 + κ * Rκ / R = 1 - κ * b + κ * W + κ * L / R +
      ((1 - R) * (κ * (W - b)) + κ * (Rκ - (-b + W + L))) / R := by
    field_simp
    ring
  rw [hid]
  have hL' := div_nonneg hL hr.le
  have hbudget : (2 * E * (B + 1) + 2 * e) / c =
      (2 * E + 2 * E * B + 2 * e) / c := by ring
  rw [hbudget] at hdiv
  linarith only [hφ, hL', hdiv]

end TraceBounds

section OutgoingRate

/-- Physical differentiation of one outgoing summand splits into the rapid
transported angle and the fixed-angle profile derivative. The latter is
given by the normalized Burgers equation. -/
theorem hasDerivAt_outerExpansionOutgoingWave_radial
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {ε κ : ℝ} (hε : ε ≠ 0)
    (i : AngularIndex N) (y θ : ℝ × ℝ)
    (hn : angularTemporal N i ≠ 0)
    (hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam))
    (hp : (κ, y, outgoingAngularPhase N Λ ε i κ θ) ∈
      outgoingIncidentRegion (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ lam)) :
    let n := angularTemporal N i
    let k := angularWaveVector N Λ i
    let μ := outgoingAngularRoot N Λ i κ
    let Q := outgoingIncidentWave n k (incidentAmplitude N Λ lam)
    let z := (κ, y, outgoingAngularPhase N Λ ε i κ θ)
    HasDerivAt (fun t ↦ ε * outerExpansionOutgoingWave N Λ lam ε t y θ i)
      (-μ * deriv (fun u ↦ Q (κ, y, u)) z.2.2 +
        ε * (outgoingIncidentLinear n (planarNormSq k) κ * Q z -
          fderiv ℝ Q z (0, outgoingIncidentVelocity n k κ, 0) -
          outgoingIncidentNonlinear n (planarNormSq k) κ * Q z *
            deriv (fun u ↦ Q (κ, y, u)) z.2.2)) κ := by
  intro n k μ Q z
  have hQ : DifferentiableAt ℝ Q z :=
    (contDiffAt_outgoingIncidentWave hn hA hp).differentiableAt (by simp)
  have hpath : HasDerivAt (fun t ↦ (t, y, outgoingAngularPhase N Λ ε i t θ))
      (1, 0, -(μ / ε)) κ :=
    (hasDerivAt_id' κ).prodMk ((hasDerivAt_const κ y).prodMk
      (hasDerivAt_outgoingAngularPhase N Λ ε κ i θ))
  have hrad : HasDerivAt (fun t ↦ (t, y, z.2.2)) (1, 0, 0) κ :=
    (hasDerivAt_id' κ).prodMk (hasDerivAt_const κ (y, z.2.2))
  have hangle : HasDerivAt (fun t ↦ (κ, y, t)) (0, 0, 1) z.2.2 :=
    (hasDerivAt_const z.2.2 κ).prodMk
      ((hasDerivAt_const z.2.2 y).prodMk (hasDerivAt_id' z.2.2))
  have hr := (hQ.hasFDerivAt.comp_hasDerivAt κ hrad).deriv
  have ht := (hQ.hasFDerivAt.comp_hasDerivAt z.2.2 hangle).deriv
  simp only [Function.comp_def] at hr ht
  have h := (hQ.hasFDerivAt.comp_hasDerivAt κ hpath).const_mul ε
  have hsplit : ((1, 0, -(μ / ε)) : ℝ × (ℝ × ℝ) × ℝ) =
      (1, 0, 0) + (-(μ / ε)) • (0, 0, 1) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have hpde := outgoingIncidentWave_pde hn hA hp
  change deriv (fun s ↦ Q (s, y, z.2.2)) κ +
      fderiv ℝ Q z (0, outgoingIncidentVelocity n k κ, 0) -
      outgoingIncidentLinear n (planarNormSq k) κ * Q z +
      outgoingIncidentNonlinear n (planarNormSq k) κ * Q z *
        deriv (fun u ↦ Q (κ, y, u)) z.2.2 = 0 at hpde
  refine h.congr_deriv ?_
  change ε * fderiv ℝ Q z (1, 0, -(μ / ε)) = _
  rw [hsplit, map_add, map_smul, smul_eq_mul, ← hr, ← ht]
  have hs : ε * (-(μ / ε)) = -μ := by field_simp
  rw [mul_add, ← mul_assoc, hs]
  rw [show deriv (fun s ↦ Q (s, y, z.2.2)) κ =
      outgoingIncidentLinear n (planarNormSq k) κ * Q z -
        fderiv ℝ Q z (0, outgoingIncidentVelocity n k κ, 0) -
        outgoingIncidentNonlinear n (planarNormSq k) κ * Q z *
          deriv (fun u ↦ Q (κ, y, u)) z.2.2 by linarith only [hpde]
  ]
  ring

/-- A slow outgoing section carries the signed acceleration margin of the
actual corrected velocity, with the absolute cost controlled by its two
independent derivative estimates. -/
theorem outerExpansion_slow_acceleration_range {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ε Γ c₀ κ Rₛ eₛ M : ℝ}
    (hε : ε ≠ 0) (hΓ : 0 < Γ) (y : V) {F : ℝ × V → ℝ} {G R : ℝ → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hs₀ : 0 < 1 + ε ^ 2 * c₀ - κ) (hs₁ : 1 + ε ^ 2 * c₀ - κ ≤ 3 / 2)
    (hR : HasDerivAt R Rₛ (1 + ε ^ 2 * c₀ - κ))
    (hbase : (fun k ↦ R (1 + ε ^ 2 * c₀ - k)) =ᶠ[𝓝 κ] fun k ↦ 2 * deriv G k)
    (hm : ε ^ 2 * Γ / (4 * (1 + ε ^ 2 * c₀ - κ)) ≤ Rₛ)
    (hc : HasDerivAt
      (fun k ↦ ε ^ 2 * (2 * fderiv ℝ F ((1 + ε ^ 2 * c₀ - k) / ε ^ 2, y) (1, 0)))
      eₛ κ)
    (he : |eₛ| ≤ ε ^ 2 * Γ / 12) (hM : Rₛ ≤ M) :
    deriv (fun k ↦ 2 * deriv
      (fun z ↦ G z + ε ^ 4 * F ((1 + ε ^ 2 * c₀ - z) / ε ^ 2, y)) k) κ ∈
      Icc (-(M + ε ^ 2 * Γ / 12)) (-(ε ^ 2 * Γ / 12)) := by
  refine ⟨?_, outgoing_slow_fixed_height_sign hε hΓ y hF hG hs₀ hs₁ hR hbase hm hc he⟩
  have hs : HasDerivAt (fun k : ℝ ↦ 1 + ε ^ 2 * c₀ - k) (-1) κ :=
    (hasDerivAt_id' κ).const_sub (1 + ε ^ 2 * c₀)
  have hK := (hR.comp κ hs).congr_of_eventuallyEq hbase.symm
  have hcorrected := (hK.sub hc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun k ↦ outgoing_slow_simple_section_velocity hε hF hG k y)
  change -(M + ε ^ 2 * Γ / 12) ≤ _
  rw [hcorrected.deriv]
  linarith only [hM, (abs_le.mp he).2]

/-- The leading transition-layer derivative is nonnegative after conversion
to a positive fixed-height scale. -/
theorem outerExpansion_transition_layer_nonneg {Γ r dB κ : ℝ}
    (hΓ : 0 < Γ) (hdB : 0 < dB) (hκ : 0 ≤ κ) :
    0 ≤ κ * (deriv (layerRoot Γ) r / dB) :=
  mul_nonneg hκ (div_nonneg (deriv_layer_root_mem_Ioo hΓ).1.le hdB.le)

end OutgoingRate

section PhaseEstimate

/-- Physical time differentiation at fixed height and angular position. -/
@[expose] noncomputable def outerExpansionTimeDerivative (N : ℕ) (ε : ℝ)
    (Z : InwardSpherePoint → ℝ) (z : InwardSpherePoint) : ℝ :=
  deriv (fun b : ℝ ↦ Z (z.1, z.2.1, z.2.2 + (b / ε) • angularTime N)) 0

/-- The time derivative is a convex combination because the splice weight
depends on height alone. -/
theorem outerExpansionTimeDerivative_splice {N : ℕ} {ε : ℝ}
    {I O : InwardSpherePoint → ℝ} {z : InwardSpherePoint}
    (hi : DifferentiableAt ℝ
      (fun b : ℝ ↦ I (z.1, z.2.1, z.2.2 + (b / ε) • angularTime N)) 0)
    (ho : DifferentiableAt ℝ
      (fun b : ℝ ↦ O (z.1, z.2.1, z.2.2 + (b / ε) • angularTime N)) 0) :
    outerExpansionTimeDerivative N ε (outerExpansionSplice ε I O) z =
      outerExpansionInwardWeight ε z.1 * outerExpansionTimeDerivative N ε I z +
        (1 - outerExpansionInwardWeight ε z.1) * outerExpansionTimeDerivative N ε O z :=
  by
    unfold outerExpansionTimeDerivative outerExpansionSplice
    exact ((hi.hasDerivAt.const_mul (outerExpansionInwardWeight ε z.1)).add
      (ho.hasDerivAt.const_mul (1 - outerExpansionInwardWeight ε z.1))).deriv

/-- The branch time derivatives match at one and remain close throughout the
transition with a cost proportional to the bound on mixed derivatives. -/
theorem abs_outerExpansionTimeDerivative_sub_le {N Λ : ℕ} {aStar J D d ε K τ B : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (hK : 4 ≤ K) (q : Space × (ℝ × ℝ)) {κ : ℝ}
    (hκ : κ ∈ Icc τ 1)
    (hi : ∀ t ∈ Icc τ 1, let F := fun k ↦
        outerExpansionTimeDerivative N ε (outerExpansionInward P ε K) (k, q)
      DifferentiableAt ℝ F t ∧ |deriv F t| ≤ B)
    (ho : ∀ t ∈ Icc τ 1, let F := fun k ↦
        outerExpansionTimeDerivative N ε (outerExpansionOutgoing P ε) (k, q)
      DifferentiableAt ℝ F t ∧ |deriv F t| ≤ B) :
    |outerExpansionTimeDerivative N ε (outerExpansionInward P ε K) (κ, q) -
      outerExpansionTimeDerivative N ε (outerExpansionOutgoing P ε) (κ, q)| ≤
        2 * B * (1 - κ) := by
  apply abs_sub_le_mul_distance_to_one hκ _ hi ho
  unfold outerExpansionTimeDerivative
  congr 1
  funext b
  exact outerExpansionInward_one_eq_outgoing P ε hK _

/-- A directional bound in angular position passes through the splice. -/
theorem abs_fderiv_outerExpansionPrimitive_angular_le
    {N Λ : ℕ} {aStar J D d ε K A : ℝ} (P : InwardPacketData N Λ aStar J D d)
    {z : InwardSpherePoint} (v : Space)
    (hi : DifferentiableAt ℝ (outerExpansionInward P ε K) z)
    (ho : DifferentiableAt ℝ (outerExpansionOutgoing P ε) z)
    (hAi : |fderiv ℝ (outerExpansionInward P ε K) z (0, v, 0)| ≤ A)
    (hAo : |fderiv ℝ (outerExpansionOutgoing P ε) z (0, v, 0)| ≤ A) :
    |fderiv ℝ (outerExpansionPrimitive P ε K) z (0, v, 0)| ≤ A := by
  rw [outerExpansionPrimitive, fderiv_outerExpansionSplice_label ε hi ho]
  exact abs_blend_le (weight_mem_Icc ε z.1) hAi hAo

/-- The comparison of weighted expansion with the spliced primitive on a
transition slice. The outward rapid derivative is the leading part of the
acceleration, after accounting for the logarithmic layer term. -/
theorem outerExpansion_phase_Z_transition
    {N Λ : ℕ} {aStar J D d ε K τ A B M e c Γ r dB : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (hK : 4 ≤ K)
    {z : InwardSpherePoint} (hz : z.1 ∈ Icc τ 1) (hz₀ : 0 ≤ z.1)
    {R Rκ W : ℝ} (hc : 0 < c) (hR : c ≤ R)
    (hv : |R - 1| ≤ A) (hw : |W| ≤ B) (hΓ : 0 < Γ) (hdB : 0 < dB)
    (ha : |Rκ - (-1 + W + deriv (layerRoot Γ) r / dB)| ≤ e)
    (hWo : outerExpansionTimeDerivative N ε (outerExpansionOutgoing P ε) z = z.1 * W)
    (hi : DifferentiableAt ℝ
      (fun b : ℝ ↦ outerExpansionInward P ε K (z.1, z.2.1,
        z.2.2 + (b / ε) • angularTime N)) 0)
    (ho : DifferentiableAt ℝ
      (fun b : ℝ ↦ outerExpansionOutgoing P ε (z.1, z.2.1,
        z.2.2 + (b / ε) • angularTime N)) 0)
    (hmi : ∀ t ∈ Icc τ 1, let F := fun k ↦
        outerExpansionTimeDerivative N ε (outerExpansionInward P ε K) (k, z.2)
      DifferentiableAt ℝ F t ∧ |deriv F t| ≤ M)
    (hmo : ∀ t ∈ Icc τ 1, let F := fun k ↦
        outerExpansionTimeDerivative N ε (outerExpansionOutgoing P ε) (k, z.2)
      DifferentiableAt ℝ F t ∧ |deriv F t| ≤ M) :
    max (z.1 - 1 / R) 0 ≤ A / c ∧
    outerExpansionTimeDerivative N ε (outerExpansionPrimitive P ε K) z -
        ((2 * A + 2 * A * B + 2 * e) / c + 2 * M * (1 - z.1)) ≤
      1 + z.1 * Rκ / R := by
  let w := outerExpansionInwardWeight ε z.1
  have hdiff := abs_outerExpansionTimeDerivative_sub_le P hK z.2 hz hmi hmo
  have hδ : 0 ≤ 2 * M * (1 - z.1) := (abs_nonneg _).trans hdiff
  have hκ₂ : |z.1| ≤ 2 := by rw [abs_of_nonneg hz₀]; exact hz.2.trans (by norm_num)
  have hκ₁ : z.1 - 1 ≤ 0 := sub_nonpos.mpr hz.2
  refine ⟨by simpa only [zero_add] using outerExpansion_near_defect hc hR le_rfl hκ₁ hv, ?_⟩
  have hr := outerExpansion_near_acceleration (b := 1) hc hR le_rfl hκ₁ hκ₂
    (by norm_num) (outerExpansion_transition_layer_nonneg hΓ hdB hz₀) hv hw ha
  have hD := outerExpansionTimeDerivative_splice (N := N) (ε := ε) (z := z) hi ho
  change outerExpansionTimeDerivative N ε (outerExpansionPrimitive P ε K) z = _ at hD
  have hbound : outerExpansionTimeDerivative N ε (outerExpansionPrimitive P ε K) z ≤
      z.1 * W + 2 * M * (1 - z.1) := by
    have hi₁ : outerExpansionTimeDerivative N ε (outerExpansionInward P ε K) z ≤
        z.1 * W + 2 * M * (1 - z.1) := by
      have h := (le_abs_self _).trans hdiff
      linarith only [h, hWo]
    change _ = w * _ + (1 - w) * _ at hD
    rw [hD, hWo]
    have hweight : w ∈ Icc 0 1 := weight_mem_Icc ε z.1
    calc
      _ ≤ w * (z.1 * W + 2 * M * (1 - z.1)) + (1 - w) * (z.1 * W + 2 * M * (1 - z.1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hi₁ hweight.1)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) (sub_nonneg.mpr hweight.2))
      _ = _ := by ring
  linarith only [hr, hbound]

end PhaseEstimate

section OuterSides

variable {N Λ : ℕ} {aStar J D d ε K : ℝ}

/-- On the inward interval both expansion estimates use the actual velocity
and its height derivative with the inward radial weights. -/
theorem outerExpansion_phase_Z_inward
    (P : InwardPacketData N Λ aStar J D d) (hε : ε ≠ 0)
    {z : InwardSpherePoint} (hz : 1 ≤ z.1) {R Rκ W A B e c : ℝ}
    (hc : 0 < c) (hR : c ≤ z.1 * R)
    (hv : |z.1 ^ 2 * (R - 1 / z.1)| ≤ A) (hw : |z.1 ^ 2 * W| ≤ B)
    (ha : |z.1 ^ 2 * (Rκ + 1 / z.1 ^ 2 - W)| ≤ e)
    (ht : outerExpansionTimeDerivative N ε (outerExpansionInward P ε K) z = z.1 ^ 2 * W) :
    max (z.1 - 1 / R) 0 ≤ A / c ∧
      outerExpansionTimeDerivative N ε (outerExpansionPrimitive P ε K) z -
        (A * (1 + B) + e) / c ≤ 1 + z.1 * Rκ / R := by
  refine ⟨outerExpansion_inward_defect (zero_lt_one.trans_le hz) hc hR hv, ?_⟩
  have he : outerExpansionTimeDerivative N ε (outerExpansionPrimitive P ε K) z =
      outerExpansionTimeDerivative N ε (outerExpansionInward P ε K) z := by
    unfold outerExpansionTimeDerivative
    congr 1
    funext b
    exact outerExpansionSplice_eq_inward hε _ _ hz
  rw [he, ht]
  exact outerExpansion_inward_acceleration hz hc hR hv hw ha

/-- Beyond the splice the broad outgoing region uses the same acceleration
comparison with zero background acceleration. -/
theorem outerExpansion_phase_Z_outgoing
    (P : InwardPacketData N Λ aStar J D d) {z : InwardSpherePoint}
    (hz : z.1 ≤ 1 - ε ^ 2) (hz₂ : |z.1| ≤ 2) {R Rκ W A B e c : ℝ}
    (hc : 0 < c) (hR : c ≤ R) (hv : |R - 1| ≤ A) (hw : |W| ≤ B)
    (ha : |Rκ - W| ≤ e)
    (ht : outerExpansionTimeDerivative N ε (outerExpansionOutgoing P ε) z = z.1 * W) :
    max (z.1 - 1 / R) 0 ≤ A / c ∧
      outerExpansionTimeDerivative N ε (outerExpansionPrimitive P ε K) z -
        (2 * A + 2 * A * B + 2 * e) / c ≤ 1 + z.1 * Rκ / R := by
  have hκ : z.1 - 1 ≤ 0 := by linarith only [hz, sq_nonneg ε]
  refine ⟨by simpa only [zero_add] using outerExpansion_near_defect hc hR le_rfl hκ hv, ?_⟩
  have he : outerExpansionTimeDerivative N ε (outerExpansionPrimitive P ε K) z =
      outerExpansionTimeDerivative N ε (outerExpansionOutgoing P ε) z := by
    unfold outerExpansionTimeDerivative
    congr 1
    funext b
    exact outerExpansionSplice_eq_outgoing _ _ hz
  rw [he, ht]
  simpa only [zero_add, neg_zero, add_zero] using
    outerExpansion_near_acceleration (b := 0) (L := 0) hc hR le_rfl hκ hz₂
      (by norm_num) (by simp) hv hw (by simpa only [neg_zero, zero_add, add_zero] using ha)

/-- A common size estimate on the active branches controls the entire primitive. -/
theorem abs_outerExpansionPrimitive_le
    (P : InwardPacketData N Λ aStar J D d) {z : InwardSpherePoint} {A : ℝ}
    (hi : |outerExpansionInward P ε K z| ≤ A) (ho : |outerExpansionOutgoing P ε z| ≤ A) :
    |outerExpansionPrimitive P ε K z| ≤ A :=
  abs_outerExpansionSplice_le ε hi ho

/-- The radial derivative estimate on the splice uses the actual common trace
of the packet sums at height one. -/
theorem exists_bound_deriv_outerExpansionPrimitive
    (P : InwardPacketData N Λ aStar J D d) :
    ∃ M ≥ (0 : ℝ), ∀ {ε K κ B : ℝ} (_hε : ε ≠ 0) (_hK : 4 ≤ K)
      (q : Space × (ℝ × ℝ)), κ ∈ Icc (1 - ε ^ 2) 1 → 0 ≤ B →
      (∀ t ∈ Icc (1 - ε ^ 2) 1,
        DifferentiableAt ℝ (fun k ↦ outerExpansionInward P ε K (k, q)) t ∧
          |deriv (fun k ↦ outerExpansionInward P ε K (k, q)) t| ≤ B) →
      (∀ t ∈ Icc (1 - ε ^ 2) 1,
        DifferentiableAt ℝ (fun k ↦ outerExpansionOutgoing P ε (k, q)) t ∧
          |deriv (fun k ↦ outerExpansionOutgoing P ε (k, q)) t| ≤ B) →
      |deriv (fun k ↦ outerExpansionPrimitive P ε K (k, q)) κ| ≤ (1 + 2 * M) * B := by
  obtain ⟨M, hM, h⟩ := exists_bound_deriv_outerExpansionSplice (Y := Space × (ℝ × ℝ))
  refine ⟨M, hM, fun hε hK q hκ hB hi ho ↦ ?_⟩
  exact h hε q hκ hB (outerExpansionInward_one_eq_outgoing P _ hK q) hi ho

end OuterSides

section SphericalTime

variable {N Λ : ℕ} {aStar J D d ε K : ℝ}
variable (P : InwardPacketData N Λ aStar J D d) (z : InwardSpherePoint)

private theorem hasDerivAt_outerExpansionSphereSum_time
    {F : (ℝ × ℝ → ℝ) → ℝ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    {Q : Fin P.count → ℝ}
    (h : ∀ k, let y := frameProjection (P.centers k) (J • z.2.1)
      let θ := z.2.2 + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • y
      HasDerivAt (fun b : ℝ ↦ F (P.envelope k) ε z.1 y (θ + (b / ε) • angularTime N))
        (Q k) 0) :
    HasDerivAt (fun b : ℝ ↦ outerExpansionSphereSum P ε F
      (z.1, z.2.1, z.2.2 + (b / ε) • angularTime N))
      (∑ k, radialCutoff P.taper_pos P.taper_lt (z.2.1 - (P.centers k : Space)) * Q k) 0 := by
  unfold outerExpansionSphereSum
  apply HasDerivAt.fun_sum
  intro k _
  simpa only [add_right_comm] using (h k).const_mul
    (radialCutoff P.taper_pos P.taper_lt (z.2.1 - (P.centers k : Space)))

/-- The patched inward time derivative is the tapered axial derivative of the
incident velocity at the physical phase. -/
theorem outerExpansionTimeDerivative_inward (hε : ε ≠ 0)
    (hn : ∀ i : AngularIndex N, angularTemporal N i ≠ 0)
    (hq : ∀ k : Fin P.count, let y := frameProjection (P.centers k) (J • z.2.1)
      let θ := z.2.2 + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • y
      ∀ i : AngularIndex N, DifferentiableAt ℝ
        (fun t ↦ incidentWave N Λ (P.envelope k) i (z.1, y, t))
        (angularPhase (angularLabel N i) (angularOffset N i) θ -
          angularRadial N Λ i * ((z.1 - 1) / ε))) :
    outerExpansionTimeDerivative N ε (outerExpansionInward P ε K) z =
      z.1 ^ 2 * inwardRadialCutoff (z.1 / K) *
        outerExpansionSphereSum P ε
          (fun lam e κ y θ ↦ deriv (qIn N Λ lam κ y θ) ((κ - 1) / e)) z := by
  have h := (hasDerivAt_outerExpansionSphereSum_time (P := P) (z := z)
    (fun k ↦ hasDerivAt_outerExpansionInwardPacket_time N Λ (P.envelope k) hε _ _ hn (hq k)))
  unfold outerExpansionTimeDerivative outerExpansionInward
  rw [(h.const_mul (inwardRadialCutoff (z.1 / K))).deriv]
  unfold outerExpansionSphereSum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The patched outgoing time derivative is height times the rapid part
of the fixed-height velocity derivative. -/
theorem outerExpansionTimeDerivative_outgoing (hε : ε ≠ 0)
    (hn : ∀ i : AngularIndex N, angularTemporal N i ≠ 0)
    (hq : ∀ k : Fin P.count, let y := frameProjection (P.centers k) (J • z.2.1)
      let θ := z.2.2 + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • y
      ∀ i : AngularIndex N, DifferentiableAt ℝ
        (fun t ↦ outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
          (incidentAmplitude N Λ (P.envelope k)) (z.1, y, t))
        (outgoingAngularPhase N Λ ε i z.1 θ)) :
    outerExpansionTimeDerivative N ε (outerExpansionOutgoing P ε) z =
      z.1 * outerExpansionSphereSum P ε (fun lam e κ y θ ↦
        ∑ i : AngularIndex N, -outgoingAngularRoot N Λ i κ *
          deriv (fun u ↦ outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
            (incidentAmplitude N Λ lam) (κ, y, u)) (outgoingAngularPhase N Λ e i κ θ)) z := by
  have h := hasDerivAt_outerExpansionSphereSum_time (P := P) (z := z)
    (fun k ↦ hasDerivAt_outerExpansionOutgoingPacket_time N Λ (P.envelope k) hε _ _ hn (hq k))
  unfold outerExpansionTimeDerivative outerExpansionOutgoing
  rw [h.deriv]
  unfold outerExpansionSphereSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end SphericalTime

/-- Differentiate the root-normalized fixed-angle profile and express its
single-wave residual in Burgers normalization. Here the derivative acts
before the transported angle is substituted. -/
theorem outerExpansionOutgoing_fixed_angle_normalization {n k κ : ℝ}
    {q : ℝ → ℝ} {qy qθ : ℝ} (hq : DifferentiableAt ℝ q κ)
    (hn : n ≠ 0) (hk : 0 < k) (hd : 0 < outgoingDiscriminant n k κ) :
    let μ := outgoingRoot n k κ
    let gap := n - 2 * (κ - 1) * μ
    (-μ / gap) * ((n - (κ - 1) * μ) *
      (-deriv (fun t ↦ q t / outgoingRoot n k t) κ) +
      (κ - 1) * deriv q κ - qy / (2 * μ) - μ * q κ * qθ) =
    deriv q κ + qy / (2 * gap) -
      (n - (κ - 1) * μ) * μ / gap ^ 2 * q κ + μ ^ 2 / gap * q κ * qθ := by
  have hroot : DifferentiableAt ℝ (outgoingRoot n k) κ :=
    (hasDerivAt_outgoing_root hn hd).differentiableAt
  have hμ : outgoingRoot n k κ ≠ 0 := by
    unfold outgoingRoot
    exact div_ne_zero hk.ne' (mul_ne_zero (mul_ne_zero (by norm_num) hn)
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)).ne')
  dsimp only
  have hquot : deriv (fun t ↦ q t / outgoingRoot n k t) κ =
      (deriv q κ * outgoingRoot n k κ - q κ * deriv (outgoingRoot n k) κ) /
        outgoingRoot n k κ ^ 2 := (hq.hasDerivAt.div hroot.hasDerivAt hμ).deriv
  rw [hquot, ← neg_div]
  exact outgoing_root_burgers_normalization hn hk hd (q κ) (deriv q κ) qy qθ

/-- Assemble the outer expansion and reciprocal-defect estimates across the
three regions from velocity comparisons at physical height. The mixed-jet
budget is multiplied by the distance from the interface. -/
theorem outerExpansion_phase_Z_of_velocity_traces
    {N Λ : ℕ} {aStar J D d ε K τ A B M e c η Γ r dB : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (hε : 0 < ε) (hK : 4 ≤ K)
    {z : InwardSpherePoint} (hz : -1 / 4 ≤ z.1)
    (hτ₀ : 0 ≤ τ) (hτ : τ ≤ 1 - ε ^ 2) (hc : 0 < c) (hM : 0 ≤ M)
    (hΓ : 0 < Γ) (hdB : 0 < dB)
    (hηi : (A * ε * (1 + B) + e) / c ≤ η)
    (hηo : (2 * (A * ε) + 2 * (A * ε) * B + 2 * e) / c + 2 * M * (1 - τ) ≤ η)
    (R : InwardSpherePoint → ℝ) (Wi Wo : ℝ)
    (hWi : outerExpansionTimeDerivative N ε (outerExpansionInward P ε K) z = z.1 ^ 2 * Wi)
    (hWo : outerExpansionTimeDerivative N ε (outerExpansionOutgoing P ε) z = z.1 * Wo)
    (hI : 1 ≤ z.1 → c ≤ z.1 * R z ∧ |z.1 ^ 2 * (R z - 1 / z.1)| ≤ A * ε ∧
      |z.1 ^ 2 * Wi| ≤ B ∧
      |z.1 ^ 2 * (deriv (fun k ↦ R (k, z.2)) z.1 + 1 / z.1 ^ 2 - Wi)| ≤ e)
    (hO : z.1 < 1 → c ≤ R z ∧ |R z - 1| ≤ A * ε ∧ |Wo| ≤ B)
    (hOR : z.1 < τ → |deriv (fun k ↦ R (k, z.2)) z.1 - Wo| ≤ e)
    (hTR : z.1 ∈ Icc τ 1 →
      |deriv (fun k ↦ R (k, z.2)) z.1 - (-1 + Wo + deriv (layerRoot Γ) r / dB)| ≤ e)
    (hi : z.1 ∈ Icc τ 1 → DifferentiableAt ℝ
      (fun b : ℝ ↦ outerExpansionInward P ε K (z.1, z.2.1,
        z.2.2 + (b / ε) • angularTime N)) 0)
    (ho : z.1 ∈ Icc τ 1 → DifferentiableAt ℝ
      (fun b : ℝ ↦ outerExpansionOutgoing P ε (z.1, z.2.1,
        z.2.2 + (b / ε) • angularTime N)) 0)
    (hmi : ∀ t ∈ Icc τ 1, let F := fun k ↦
        outerExpansionTimeDerivative N ε (outerExpansionInward P ε K) (k, z.2)
      DifferentiableAt ℝ F t ∧ |deriv F t| ≤ M)
    (hmo : ∀ t ∈ Icc τ 1, let F := fun k ↦
        outerExpansionTimeDerivative N ε (outerExpansionOutgoing P ε) (k, z.2)
      DifferentiableAt ℝ F t ∧ |deriv F t| ≤ M) :
    max (z.1 - 1 / R z) 0 ≤ (A / c) * ε ∧
      outerExpansionTimeDerivative N ε (outerExpansionPrimitive P ε K) z - η ≤
        1 + z.1 * deriv (fun k ↦ R (k, z.2)) z.1 / R z := by
  have hdiv : A * ε / c = (A / c) * ε := by ring
  by_cases hz₁ : 1 ≤ z.1
  · obtain ⟨hR, hv, hw, ha⟩ := hI hz₁
    obtain ⟨hp, hphase⟩ := outerExpansion_phase_Z_inward P hε.ne' hz₁ hc hR hv hw ha hWi
    exact ⟨hp.trans_eq hdiv, (sub_le_sub_left hηi _).trans hphase⟩
  · have hz₁' := lt_of_not_ge hz₁
    obtain ⟨hR, hv, hw⟩ := hO hz₁'
    have hτ₁ : τ ≤ 1 := hτ.trans (by linarith only [sq_nonneg ε])
    by_cases hzt : z.1 < τ
    · have hz₂ : |z.1| ≤ 2 := abs_le.mpr
        ⟨(by norm_num : (-2 : ℝ) ≤ -1 / 4).trans hz, hz₁'.le.trans (by norm_num)⟩
      obtain ⟨hp, hphase⟩ := outerExpansion_phase_Z_outgoing P (hzt.le.trans hτ) hz₂ hc
        hR hv hw (hOR hzt) hWo
      have hcost : 0 ≤ 2 * M * (1 - τ) :=
        mul_nonneg (mul_nonneg (by norm_num) hM) (sub_nonneg.mpr hτ₁)
      have hη : (2 * (A * ε) + 2 * (A * ε) * B + 2 * e) / c ≤ η :=
        (le_add_of_nonneg_right hcost).trans hηo
      exact ⟨hp.trans_eq hdiv, (sub_le_sub_left hη _).trans hphase⟩
    · have hzt' : z.1 ∈ Icc τ 1 := ⟨le_of_not_gt hzt, hz₁'.le⟩
      obtain ⟨hp, hphase⟩ := outerExpansion_phase_Z_transition P hK hzt' (hτ₀.trans hzt'.1)
        hc hR hv hw hΓ hdB (hTR hzt') hWo (hi hzt') (ho hzt') hmi hmo
      have hcost : 2 * M * (1 - z.1) ≤ 2 * M * (1 - τ) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hzt'.1 1) (mul_nonneg (by norm_num) hM)
      have hη : (2 * (A * ε) + 2 * (A * ε) * B + 2 * e) / c + 2 * M * (1 - z.1) ≤ η :=
        (add_le_add_right hcost _).trans hηo
      exact ⟨hp.trans_eq hdiv, (sub_le_sub_left hη _).trans hphase⟩

/-- On the portion of the transition above height one the splice is inward,
but the velocity still has the layer acceleration. The two radial weights
differ by at most twice the height offset times the leading wave bound. -/
theorem outerExpansion_phase_Z_transition_above
    {N Λ : ℕ} {aStar J D d ε K A B H e c Γ r dB : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (hε : ε ≠ 0)
    {z : InwardSpherePoint} (hz : z.1 ∈ Icc 1 2) (hH : z.1 - 1 ≤ H)
    {R Rκ W : ℝ} (hc : 0 < c) (hR : c ≤ R)
    (hv : |R - 1| ≤ A) (hw : |W| ≤ B) (hΓ : 0 < Γ) (hdB : 0 < dB)
    (ha : |Rκ - (-1 + W + deriv (layerRoot Γ) r / dB)| ≤ e)
    (ht : outerExpansionTimeDerivative N ε (outerExpansionInward P ε K) z = z.1 ^ 2 * W) :
    max (z.1 - 1 / R) 0 ≤ H + A / c ∧
    outerExpansionTimeDerivative N ε (outerExpansionPrimitive P ε K) z -
        (H + (2 * A + 2 * A * B + 2 * e) / c + 2 * H * B) ≤
      1 + z.1 * Rκ / R := by
  have hz₀ : 0 ≤ z.1 := zero_le_one.trans hz.1
  have hH₀ : 0 ≤ H := (sub_nonneg.mpr hz.1).trans hH
  have hz₂ : |z.1| ≤ 2 := by rw [abs_of_nonneg hz₀]; exact hz.2
  refine ⟨outerExpansion_near_defect hc hR hH₀ hH hv, ?_⟩
  have hPhase := outerExpansion_near_acceleration (b := 1) hc hR hH₀ hH hz₂
    (by norm_num) (outerExpansion_transition_layer_nonneg hΓ hdB hz₀) hv hw ha
  have he : outerExpansionTimeDerivative N ε (outerExpansionPrimitive P ε K) z =
      outerExpansionTimeDerivative N ε (outerExpansionInward P ε K) z := by
    unfold outerExpansionTimeDerivative
    congr 1
    funext b
    exact outerExpansionSplice_eq_inward hε _ _ hz.1
  have hweight : z.1 ^ 2 * W - z.1 * W ≤ 2 * H * B := by
    have heq : z.1 ^ 2 * W - z.1 * W = z.1 * (z.1 - 1) * W := by ring
    rw [heq]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hz₀, abs_of_nonneg (sub_nonneg.mpr hz.1)]
    exact mul_le_mul (mul_le_mul hz.2 hH (sub_nonneg.mpr hz.1) (by norm_num))
      hw (abs_nonneg _) (mul_nonneg (by norm_num) hH₀)
  rw [he, ht]
  linarith only [hPhase, hweight]

/-- The actual inward radial velocity is the derivative of the reconstructed
tapered axial trace, including the background and the slow component. -/
theorem outerExpansion_inward_velocity_trace
    {N Λ : ℕ} {a aStar J D d ε K : ℝ}
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hS : ContDiffOn ℝ ∞ (S.sphereCorrection P A r ε) (Ici a ×ˢ univ))
    {z : InwardSpherePoint} (hz : a ≤ z.1) :
    inwardGraphRadial a (inwardTaperedGraph K Gb (S.sphereCorrection P A r ε)) z =
      2 * derivWithin (fun k ↦ Gb k + inwardRadialCutoff (k / K) *
        (S.sphereSlow P r ε (k, z.2) + ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) *
          inwardPhysicalAxial ε (S.sphereFastAxialProfile P A ε j) (k, z.2))) (Ici a) z.1 := by
  rw [inwardGraphRadial_eq_derivWithin (contDiffOn_inwardTaperedGraph hGb hS) hz]
  have he : (fun k ↦ inwardTaperedGraph K Gb (S.sphereCorrection P A r ε) (k, z.2)) =
      fun k ↦ Gb k + inwardRadialCutoff (k / K) *
        (S.sphereSlow P r ε (k, z.2) + ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) *
          inwardPhysicalAxial ε (S.sphereFastAxialProfile P A ε j) (k, z.2)) :=
    funext fun k ↦ outerExpansion_inward_potential_trace P S A r ε K Gb (k, z.2)
  rw [he]

end NLW
