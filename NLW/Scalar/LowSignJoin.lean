module

public import NLW.Scalar.ClassTwoExclusion
public import NLW.Scalar.CurrentGluing
public import NLW.Scalar.LowMeasureTransport
import NLW.Scalar.StationaryCutoff
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Joining the low sign sheets and the finite positive-frequency current

The resolved direction is part of the ambient state even at zero frequency.
The low diagonal masses are reweighted separately. The whole high mass,
including the threshold, goes on the true sheet with the high current density.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

section Measures

variable {X : Type*} [MeasurableSpace X]

/-- The sign of the low diagonal indexed by a Boolean sheet. -/
@[expose] def lowSheetSign (s : Bool) : ℝ := if s then 1 else -1

/-- The low diagonal squared measure, restricted before the density change. -/
@[expose] noncomputable def lowSheetDiagonal (k : X → ℝ) (Y : Bool → Measure X)
    (s : Bool) : Measure X :=
  (Y s).restrict {x | k x < classTwoThreshold}

/-- The joined mass keeps both reweighted low measures and assigns the high mass
to the true sheet, including the slice at the threshold. -/
@[expose] noncomputable def lowSignJoinMeasure (k b : X → ℝ) (Y : Bool → Measure X)
    (μ : Measure X) (s : Bool) : Measure X :=
  lowTransportMeasure (lowSheetDiagonal k Y s) b +
    if s then μ.restrict {x | classTwoThreshold ≤ k x} else 0

/-- The joined control uses the respective reciprocal velocity below the
threshold and the high current density on the true sheet above it. -/
@[expose] noncomputable def lowSignJoinControl (k b v : X → ℝ) (s : Bool) (x : X) : ℝ :=
  if k x < classTwoThreshold then lowTransportVelocity (lowSheetSign s) b x
  else if s then v x else 0

/-- The two nonnegative parts used to represent the joined signed current.
Below the threshold these are the diagonal squared measures before reweighting. -/
@[expose] noncomputable def lowSignJoinCurrent (k : X → ℝ) (Y ν : Bool → Measure X)
    (s : Bool) : Measure X :=
  lowSheetDiagonal k Y s + (ν s).restrict {x | classTwoThreshold ≤ k x}

omit [MeasurableSpace X] in
private theorem low_inter_high (k : X → ℝ) :
    {x | k x < classTwoThreshold} ∩ {x | classTwoThreshold ≤ k x} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨h₁, h₂⟩
  exact (not_lt.mpr (show classTwoThreshold ≤ k x from h₂)) h₁

/-- Restricting either joined measure below the threshold recovers its
reweighted low diagonal. -/
theorem lowSignJoinMeasure_restrict_lt (k b : X → ℝ) (Y : Bool → Measure X) (μ : Measure X)
    (hk : Measurable k) (s : Bool) :
    (lowSignJoinMeasure k b Y μ s).restrict {x | k x < classTwoThreshold} =
      lowTransportMeasure (lowSheetDiagonal k Y s) b := by
  have hL := measurableSet_lt hk (measurable_const (a := classTwoThreshold))
  rw [lowSignJoinMeasure, Measure.restrict_add, lowTransportMeasure,
    restrict_withDensity hL, show (lowSheetDiagonal k Y s).restrict
      {x | k x < classTwoThreshold} = lowSheetDiagonal k Y s by
      rw [lowSheetDiagonal, Measure.restrict_restrict hL, inter_self]]
  cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false, Measure.restrict_zero,
    Measure.restrict_restrict hL, low_inter_high, Measure.restrict_empty, add_zero]

/-- On the closed high region the true sheet carries all the mass and the
false sheet has zero mass. -/
theorem lowSignJoinMeasure_restrict_ge (k b : X → ℝ) (Y : Bool → Measure X) (μ : Measure X)
    (hk : Measurable k) (s : Bool) :
    (lowSignJoinMeasure k b Y μ s).restrict {x | classTwoThreshold ≤ k x} =
      if s then μ.restrict {x | classTwoThreshold ≤ k x} else 0 := by
  have hR := measurableSet_le (measurable_const (a := classTwoThreshold)) hk
  rw [lowSignJoinMeasure, Measure.restrict_add, lowTransportMeasure, restrict_withDensity hR,
    lowSheetDiagonal, Measure.restrict_restrict hR, inter_comm, low_inter_high,
    Measure.restrict_empty, withDensity_zero_left, zero_add]
  cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false, Measure.restrict_zero,
    Measure.restrict_restrict hR, inter_self]

/-- If the diagonals reconstruct the original low mass, the two joined sheets
reconstruct the whole mass, with the threshold counted exactly once. -/
theorem lowSignJoinMeasure_add (k b : X → ℝ) (Y : Bool → Measure X) (μ : Measure X)
    (hk : Measurable k)
    (hmass : lowTransportMeasure (lowSheetDiagonal k Y true) b +
      lowTransportMeasure (lowSheetDiagonal k Y false) b =
        μ.restrict {x | k x < classTwoThreshold}) :
    lowSignJoinMeasure k b Y μ true + lowSignJoinMeasure k b Y μ false = μ := by
  simp only [lowSignJoinMeasure, ite_true, Bool.false_eq_true, ite_false, add_zero]
  rw [add_right_comm, hmass]
  have hc : {x | classTwoThreshold ≤ k x} = {x | k x < classTwoThreshold}ᶜ := by
    ext x
    change classTwoThreshold ≤ k x ↔ ¬ k x < classTwoThreshold
    exact not_lt.symm
  rw [hc, Measure.restrict_add_restrict_compl (measurableSet_lt hk measurable_const)]

end Measures

section Stationarity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The field `Z_v` of (7.2) and the coefficient `(2c + 𝔢) v` of (7.6) as a single affine map of the
control. -/
@[expose] noncomputable def lowSignJoinField (H T : E → E) (e : E → ℝ) (c : ℝ)
    (x : E) : ℝ →ᵃ[ℝ] (E × ℝ) :=
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (-T x, 2 * c + e x)).toAffineMap +
    AffineMap.const ℝ ℝ (H x, 0)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Evaluation of the affine field on either sheet. -/
theorem lowSignJoinField_apply (H T : E → E) (e : E → ℝ) (c : ℝ) (x : E) (v : ℝ) :
    lowSignJoinField H T e c x v = (H x - v • T x, (2 * c + e x) * v) := by
  change v • (-T x, 2 * c + e x) + (H x, 0) = _
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_neg, smul_eq_mul,
    sub_eq_add_neg, add_comm, mul_comm, zero_add]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The affine field is continuous in state and control when its coefficients are. -/
theorem continuous_lowSignJoinField {H T : E → E} {e : E → ℝ} {c : ℝ}
    (hH : Continuous H) (hT : Continuous T) (he : Continuous e) :
    Continuous (fun p : E × ℝ ↦ lowSignJoinField H T e c p.1 p.2) := by
  simp only [lowSignJoinField_apply]
  exact ((hH.comp continuous_fst).sub (continuous_snd.smul (hT.comp continuous_fst))).prodMk
    ((continuous_const.add (he.comp continuous_fst)).mul continuous_snd)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem integrable_on_concentration {ξ : Measure E} [IsFiniteMeasure ξ]
    {K : Set E} {f : E → ℝ} (hK : IsCompact K) (hξ : ∀ᵐ x ∂ξ, x ∈ K)
    (hf : Continuous f) : Integrable f ξ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable M
    (hξ.mono fun x hx ↦ hM x hx)

variable {μ : Measure E} {Y ν : Bool → Measure E}
  [IsFiniteMeasure μ] [∀ s, IsFiniteMeasure (Y s)] [∀ s, IsFiniteMeasure (ν s)]
  {K : Set E} {k e : E → ℝ} {H T : E → E} {β : ℝ → ℝ} {α c C D a u : ℝ}

/-- Construct the class (ii) stationary pair from the joined two-measures
identity and the separate low diagonal equations. The high current is given by
its setwise domination on finite bands. The cutoff need not be a null slice.
All tests and derivatives are taken in the ambient resolved coordinates. -/
theorem exists_lowSignJoin_stationarity
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hY : ∀ s, ∀ᵐ x ∂Y s, x ∈ K) (hν : ∀ s, ∀ᵐ x ∂ν s, x ∈ K)
    (hk : ContDiff ℝ ∞ k) (hk₀ : ∀ x ∈ K, 0 ≤ k x)
    (hH : Continuous H) (hT : Continuous T) (he : Continuous e)
    (ha : a < 0) (hu : classTwoThreshold < u) (hβ : ContDiffOn ℝ ∞ β (Ioo a u))
    (hzeroβ : HasDerivAt β (1 / Real.sqrt (1 + 2 * α)) 0)
    (hb : ∀ r ∈ Icc 0 classTwoThreshold, 3 / 4 < deriv β r ∧ deriv β r < 5 / 4)
    (herr : ∀ r ∈ Icc 0 classTwoThreshold, |deriv β r - 1| ≤ D)
    (hC : (4 : ℝ) / 3 ≤ C)
    (hdom : ∀ (n : ℕ) B, MeasurableSet B →
      B ⊆ {x | classTwoThreshold ≤ k x ∧ k x ≤ (n : ℝ)} →
      |(ν true).real B - (ν false).real B| ≤ C * μ.real B)
    (hmass : lowTransportMeasure (lowSheetDiagonal k Y true) (deriv β ∘ k) +
      lowTransportMeasure (lowSheetDiagonal k Y false) (deriv β ∘ k) =
        μ.restrict {x | k x < classTwoThreshold})
    (hweak : ∀ s Q, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ {x | k x < classTwoThreshold} →
      (∫ x, (fderiv ℝ Q x (T x - (lowSheetSign s * deriv β (k x)) • H x) +
        (-e x - 2 * c) * Q x) ∂lowSheetDiagonal k Y s) = 0)
    (hjoined : ∀ Q, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      let F := fun x ↦ fderiv ℝ Q x (T x) - (2 * c + e x) * Q x
      (∫ x, fderiv ℝ Q x (H x) ∂μ) =
        (∫ x, F x ∂lowSignJoinCurrent k Y ν true) -
        (∫ x, F x ∂lowSignJoinCurrent k Y ν false)) :
    let m := lowSignJoinMeasure k (deriv β ∘ k) Y μ
    let A := lowSignJoinField H T e c
    let w := Real.sqrt (1 + 2 * α)
    ∃ v : E → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧
      (∀ F : E → ℝ, Integrable F (μ.restrict {x | classTwoThreshold ≤ k x}) →
        (∀ s, Integrable F ((ν s).restrict {x | classTwoThreshold ≤ k x})) →
        (∫ x in {x | classTwoThreshold ≤ k x}, F x ∂ν true) -
        (∫ x in {x | classTwoThreshold ≤ k x}, F x ∂ν false) =
          ∫ x in {x | classTwoThreshold ≤ k x}, v x * F x ∂μ) ∧
      let U := lowSignJoinControl k (deriv β ∘ k) v
      m true + m false = μ ∧
      (∀ s, IsFiniteMeasure (m s)) ∧ (∀ s, ∀ᵐ x ∂m s, x ∈ K) ∧
      (∀ s, Measurable (U s)) ∧ (∀ s, ∀ᵐ x ∂m s, U s x ∈ Icc (-C) C) ∧
      (∀ s, ∀ᵐ x ∂m s, k x < classTwoThreshold →
        |U s x - (if s then w else -w)| ≤ 4 * D) ∧
      (∀ s, ∀ᵐ x ∂m s, k x = 0 → U s x = if s then w else -w) ∧
      (∀ ε > 0, ∃ η > 0, ∀ s, ∀ᵐ x ∂m s,
        k x ∈ Ioo 0 (min η classTwoThreshold) → |U s x - (if s then w else -w)| ≤ ε) ∧
      (∀ Q : E → ℝ, ContDiff ℝ ∞ Q →
        (∫ x, fderiv ℝ Q x (A x (U true x)).1 + (A x (U true x)).2 * Q x ∂m true) +
        (∫ x, fderiv ℝ Q x (A x (U false x)).1 + (A x (U false x)).2 * Q x ∂m false) = 0) ∧
      (∀ s (Q : E → ℝ), ContDiff ℝ ∞ Q → tsupport Q ⊆ {x | k x < classTwoThreshold} →
        (∫ x, fderiv ℝ Q x (A x (U s x)).1 + (A x (U s x)).2 * Q x ∂m s) = 0) := by
  intro m A w
  let L : Set E := {x | k x < classTwoThreshold}
  let R : Set E := {x | classTwoThreshold ≤ k x}
  let B := deriv β ∘ k
  let Yₗ := lowSheetDiagonal k Y
  let mₗ := fun s ↦ lowTransportMeasure (Yₗ s) B
  let mᵣ := μ.restrict R
  let vₗ := fun s ↦ lowTransportVelocity (lowSheetSign s) B
  have hLm : MeasurableSet L := measurableSet_lt hk.continuous.measurable measurable_const
  have hRm : MeasurableSet R := measurableSet_le measurable_const hk.continuous.measurable
  let (s : Bool) : IsFiniteMeasure (Yₗ s) :=
    show IsFiniteMeasure ((Y s).restrict L) from inferInstance
  have hYₗ (s : Bool) : ∀ᵐ x ∂Yₗ s, x ∈ K ∧ x ∈ L :=
    (ae_restrict_of_ae (hY s)).and (ae_restrict_mem hLm)
  have hband (s : Bool) : ∀ᵐ x ∂Yₗ s, k x ∈ Icc 0 classTwoThreshold :=
    (hYₗ s).mono fun x hx ↦ ⟨hk₀ x hx.1, hx.2.le⟩
  have hB : Measurable B := (measurable_deriv β).comp hk.continuous.measurable
  have hBpos (s : Bool) : ∀ᵐ x ∂Yₗ s, 0 < B x :=
    (hband s).mono fun x hx ↦ (by norm_num : (0 : ℝ) < 3 / 4).trans (hb (k x) hx).1
  have hmₗ (s : Bool) : ∀ᵐ x ∂mₗ s, x ∈ K ∧ x ∈ L :=
    (ae_lowTransportMeasure_iff hB (hBpos s)).2 (hYₗ s)
  have hmᵣ : ∀ᵐ x ∂mᵣ, x ∈ K ∧ x ∈ R :=
    (ae_restrict_of_ae hμ).and (ae_restrict_mem hRm)
  have hsum : m true + m false = μ := lowSignJoinMeasure_add k B Y μ hk.continuous.measurable hmass
  have hmK (s : Bool) : ∀ᵐ x ∂m s, x ∈ K := by
    cases s
    · exact (ae_add_measure_iff.mpr ⟨(hmₗ false).mono fun _ hx ↦ hx.1, by simp⟩)
    · exact (ae_add_measure_iff.mpr ⟨(hmₗ true).mono fun _ hx ↦ hx.1, hmᵣ.mono fun _ hx ↦ hx.1⟩)
  have hmle (s : Bool) : m s ≤ μ := by
    rw [← hsum]
    cases s
    · exact Measure.le_add_left le_rfl
    · exact Measure.le_add_right le_rfl
  let (s : Bool) : IsFiniteMeasure (m s) := isFiniteMeasure_of_le _ (hmle s)
  let (s : Bool) : IsFiniteMeasure (mₗ s) := by
    apply isFiniteMeasure_lowTransportMeasure
    exact (hband s).mono fun x hx ↦ (hb (k x) hx).2.le
  obtain ⟨v, hv, hvb, _, hvint⟩ :=
    exists_bounded_current_density_on_frequency_ge μ (ν true) (ν false) k
      hk.continuous.measurable classTwoThreshold ((by norm_num : (0 : ℝ) ≤ 4 / 3).trans hC) hdom
  refine ⟨v, hv, hvb, fun F hF hFν ↦ hvint F hF (hFν true) (hFν false), ?_⟩
  let U := lowSignJoinControl k B v
  have hUm (s : Bool) : Measurable (U s) := by
    have hi : Measurable (fun x : E ↦ if s then v x else 0) := by
      cases s
      · exact measurable_const
      · exact hv
    exact (measurable_const.div hB).ite hLm hi
  have hUL (s : Bool) : U s =ᵐ[mₗ s] vₗ s :=
    (hmₗ s).mono fun _ hx ↦ ite_eq_left hx.2
  have hUR : U true =ᵐ[mᵣ] v :=
    hmᵣ.mono fun x hx ↦
      ite_eq_right (not_lt.mpr (show classTwoThreshold ≤ k x from hx.2))
  have hσ (s : Bool) : lowSheetSign s = 1 ∨ lowSheetSign s = -1 := by
    cases s <;> simp [lowSheetSign]
  have habsσ (s : Bool) : |lowSheetSign s| = 1 := by
    rcases hσ s with h | h <;> rw [h] <;> norm_num
  have hubL (s : Bool) : ∀ᵐ x ∂mₗ s, |U s x| ≤ C := by
    filter_upwards [(ae_lowTransportMeasure_iff hB (hBpos s)).2 (hband s),
      (ae_lowTransportMeasure_iff hB (hBpos s)).2 (hBpos s),
      hUL s] with x hx hp hU
    rw [hU]
    change |lowSheetSign s / B x| ≤ C
    rw [abs_div, habsσ, abs_of_pos hp]
    exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) (hb _ hx).1.le).trans
      (by norm_num; exact hC)
  have hsplitAE {P : Bool → E → Prop}
      (hL : ∀ s, ∀ᵐ x ∂mₗ s, P s x) (hR : ∀ᵐ x ∂mᵣ, P true x) :
      ∀ s, ∀ᵐ x ∂m s, P s x := by
    intro s
    cases s
    · exact ae_add_measure_iff.mpr ⟨hL false, by simp⟩
    · exact ae_add_measure_iff.mpr ⟨hL true, hR⟩
  have hub (s : Bool) : ∀ᵐ x ∂m s, |U s x| ≤ C :=
    hsplitAE hubL (hUR.mono fun x hx ↦ hx ▸ hvb x) s
  have hcenter (s : Bool) : lowSheetSign s * w = if s then w else -w := by
    cases s <;> simp [lowSheetSign]
  have hvel (s : Bool) :=
    lowTransportVelocity_band_bounds (hσ s) hzeroβ (fun r hr ↦ (hb r hr).1) herr
  have h0t : (0 : ℝ) < classTwoThreshold := by norm_num [classTwoThreshold]
  have hdev : ∀ s, ∀ᵐ x ∂m s, k x < classTwoThreshold →
      |U s x - (if s then w else -w)| ≤ 4 * D := by
    apply hsplitAE
    · intro s
      filter_upwards [hUL s, (ae_lowTransportMeasure_iff hB (hBpos s)).2 (hband s)]
        with x hx hxb _
      rw [hx, ← hcenter s]
      exact (hvel s).2 (k x) hxb
    · exact hmᵣ.mono fun x hx h ↦ (not_lt.mpr (show classTwoThreshold ≤ k x from hx.2) h).elim
  have hzero : ∀ s, ∀ᵐ x ∂m s, k x = 0 → U s x = if s then w else -w := by
    apply hsplitAE
    · intro s
      filter_upwards [hUL s] with x hx hz
      rw [hx, ← hcenter s]
      simpa only [vₗ, lowTransportVelocity, B, Function.comp_apply, hz] using (hvel s).1
    · exact hmᵣ.mono fun x hx hz ↦ (not_le.mpr h0t (hz ▸ (show classTwoThreshold ≤ k x from hx.2))).elim
  have hsmall : ∀ ε > 0, ∃ η > 0, ∀ s, ∀ᵐ x ∂m s,
      k x ∈ Ioo 0 (min η classTwoThreshold) → |U s x - (if s then w else -w)| ≤ ε := by
    intro ε hε
    have h0 : (0 : ℝ) ∈ Ioo a u := ⟨ha, h0t.trans hu⟩
    have hder : ContinuousAt (deriv β) 0 :=
      (hβ.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
        (isOpen_Ioo.mem_nhds h0)
    have hz : (0 : ℝ) ∈ Icc 0 classTwoThreshold := ⟨le_rfl, h0t.le⟩
    have hne : deriv β 0 ≠ 0 :=
      ((by norm_num : (0 : ℝ) < 3 / 4).trans (hb 0 hz).1).ne'
    have hcont (s : Bool) : ContinuousAt (lowTransportVelocity (lowSheetSign s) (deriv β)) 0 :=
      continuousAt_const.div hder hne
    have hnear (s : Bool) := Metric.continuousAt_iff.mp (hcont s) ε hε
    obtain ⟨η₁, hp₁, hh₁⟩ := hnear true
    obtain ⟨η₂, hp₂, hh₂⟩ := hnear false
    refine ⟨min η₁ η₂, lt_min hp₁ hp₂, ?_⟩
    apply hsplitAE
    · intro s
      filter_upwards [hUL s] with x hx hxr
      rw [hx, ← hcenter s, ← (hvel s).1, ← Real.dist_eq]
      have hd : dist (k x) 0 = k x := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hxr.1]
      cases s
      · exact (hh₂ (hd.trans_lt (hxr.2.trans_le
          ((min_le_left _ _).trans (min_le_right _ _))))).le
      · exact (hh₁ (hd.trans_lt (hxr.2.trans_le
          ((min_le_left _ _).trans (min_le_left _ _))))).le
    · exact hmᵣ.mono fun x hx h ↦
        (not_lt.mpr (show classTwoThreshold ≤ k x from hx.2)
          (h.2.trans_le (min_le_right _ _))).elim
  let Z (s : Bool) (x : E) := H x - U s x • T x
  let q (s : Bool) (x : E) := (2 * c + e x) * U s x
  let Zₗ (s : Bool) (x : E) := H x - vₗ s x • T x
  let qₗ (s : Bool) (x : E) := (2 * c + e x) * vₗ s x
  have hZ (s : Bool) : Measurable (Z s) := hH.measurable.sub ((hUm s).smul hT.measurable)
  have hq (s : Bool) : Measurable (q s) := (measurable_const.add he.measurable).mul (hUm s)
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_Icc (a := -C) (b := C))).exists_bound_of_continuousOn
    (continuous_lowSignJoinField (c := c) hH hT he).continuousOn
  have hcoef (s : Bool) : ∀ᵐ x ∂m s, ‖(Z s x, q s x)‖ ≤ M := by
    filter_upwards [hmK s, hub s] with x hx hux
    simpa only [lowSignJoinField_apply] using hM (x, U s x) ⟨hx, abs_le.mp hux⟩
  refine ⟨hsum, fun s ↦ inferInstance, hmK, hUm, fun s ↦ (hub s).mono fun _ hx ↦ abs_le.mp hx,
    hdev, hzero, hsmall, ?_, ?_⟩
  · intro Q hQ
    simp only [A, lowSignJoinField_apply]
    change (∫ x, stationaryIntegrand (Z true) (q true) Q x ∂m true) +
      (∫ x, stationaryIntegrand (Z false) (q false) Q x ∂m false) = 0
    apply (stationaryIntegrand_add_eq_zero_of_smooth_of_compact_concentration
      hK hmK hZ hq hcoef ?_ (hQ.of_le (by simp))).2
    intro g hg hgc
    let P := fun x ↦ fderiv ℝ g x (H x)
    let F := fun x ↦ fderiv ℝ g x (T x) - (2 * c + e x) * g x
    have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
    have hP : Continuous P := (hg₁.continuous_fderiv one_ne_zero).clm_apply hH
    have hF : Continuous F := ((hg₁.continuous_fderiv one_ne_zero).clm_apply hT).sub
      ((continuous_const.add he).mul hg₁.continuous)
    have hPall := integrable_on_concentration hK hμ hP
    have hFₗ (s : Bool) : Integrable F (Yₗ s) :=
      integrable_on_concentration hK ((hYₗ s).mono fun _ hx ↦ hx.1) hF
    have hFᵣ (s : Bool) : Integrable F ((ν s).restrict R) :=
      integrable_on_concentration hK (ae_restrict_of_ae (hν s)) hF
    have hFmass (s : Bool) : Integrable F (m s) :=
      integrable_on_concentration hK (hmK s) hF
    have hiU (s : Bool) : Integrable (fun x ↦ U s x * F x) (m s) :=
      (hFmass s).bdd_mul (hUm s).aestronglyMeasurable
        ((hub s).mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx)
    have hPmass (s : Bool) : Integrable P (m s) := hPall.mono_measure (hmle s)
    have hsplit (s : Bool) (x : E) :
        stationaryIntegrand (Z s) (q s) g x = P x - U s x * F x := by
      simp only [stationaryIntegrand, Z, q, P, F, map_sub, map_smul, smul_eq_mul]
      ring
    have hcₗ (s : Bool) : (∫ x, U s x * F x ∂mₗ s) =
        lowSheetSign s * ∫ x, F x ∂Yₗ s := by
      rw [integral_congr_ae ((hUL s).mono fun x hx ↦ congrArg (· * F x) hx)]
      exact integral_lowTransportVelocity_mul hB (hBpos s) (lowSheetSign s)
    have hcᵣ : (∫ x, U true x * F x ∂mᵣ) =
        (∫ x, F x ∂(ν true).restrict R) - (∫ x, F x ∂(ν false).restrict R) := by
      rw [integral_congr_ae (hUR.mono fun x hx ↦ congrArg (· * F x) hx)]
      exact (hvint F (integrable_on_concentration hK (hmᵣ.mono fun _ hx ↦ hx.1) hF)
        (hFᵣ true) (hFᵣ false)).symm
    have hcTrue : (∫ x, U true x * F x ∂m true) =
        (∫ x, U true x * F x ∂mₗ true) + (∫ x, U true x * F x ∂mᵣ) := by
      have hi : Integrable (fun x ↦ U true x * F x) (mₗ true + mᵣ) := hiU true
      exact integral_add_measure (integrable_add_measure.mp hi).1 (integrable_add_measure.mp hi).2
    have hcFalse : (∫ x, U false x * F x ∂m false) =
        ∫ x, U false x * F x ∂mₗ false := by
      simp only [m, lowSignJoinMeasure, Bool.false_eq_true, ite_false, add_zero, mₗ, Yₗ, B]
    have hjoin : (∫ x, P x ∂μ) =
        ((∫ x, F x ∂Yₗ true) + ∫ x, F x ∂(ν true).restrict R) -
        ((∫ x, F x ∂Yₗ false) + ∫ x, F x ∂(ν false).restrict R) := by
      simpa only [lowSignJoinCurrent, ← integral_add_measure (hFₗ true) (hFᵣ true),
        ← integral_add_measure (hFₗ false) (hFᵣ false)] using hjoined g hg hgc
    have hPsum : (∫ x, P x ∂m true) + (∫ x, P x ∂m false) = ∫ x, P x ∂μ := by
      rw [← integral_add_measure (hPmass true) (hPmass false), hsum]
    simp_rw [hsplit]
    rw [integral_sub (hPmass true) (hiU true), integral_sub (hPmass false) (hiU false),
      hcTrue, hcFalse, hcₗ true, hcₗ false, hcᵣ]
    simp only [lowSheetSign, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
    linarith only [hPsum, hjoin]
  · intro s Q hQ hQL
    simp only [A, lowSignJoinField_apply]
    change (∫ x, stationaryIntegrand (Z s) (q s) Q x ∂m s) = 0
    apply (stationaryIntegrand_eq_zero_of_smooth_of_compact_concentration hK (hmK s)
      (isOpen_lt hk.continuous continuous_const) (hZ s) (hq s) (hcoef s) ?_
      (hQ.of_le (by simp)) hQL).2
    intro g hg hgc hgL
    have hbandContinuous : ContinuousOn B (k ⁻¹' Icc 0 classTwoThreshold) := by
      apply (hβ.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).comp hk.continuous.continuousOn
      exact fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hu⟩
    have hi := integrable_low_ray (μY := Yₗ s) (σ := lowSheetSign s) (c := c)
      (Q := g) (isClosed_Icc.preimage hk.continuous) (hband s) hB hbandContinuous
      he hH hT (hg.of_le (by simp)) hgc
    have hLstat : (∫ x, stationaryIntegrand (Zₗ s) (qₗ s) g x ∂mₗ s) = 0 :=
      (stationaryIntegrand_lowTransport_eq_zero (hσ s) hB (hBpos s) hi
        (hweak s g hg hgc hgL)).2
    have hLstat' : (∫ x, stationaryIntegrand (Z s) (q s) g x ∂mₗ s) = 0 := by
      have hEq : stationaryIntegrand (Z s) (q s) g =ᵐ[mₗ s]
          stationaryIntegrand (Zₗ s) (qₗ s) g :=
        (hUL s).mono fun x hx ↦ by simp only [stationaryIntegrand, Z, q, Zₗ, qₗ, hx]
      exact (integral_congr_ae hEq).trans hLstat
    cases s
    · simpa only [m, lowSignJoinMeasure, Bool.false_eq_true, ite_false, add_zero,
        mₗ, Yₗ, B] using hLstat'
    · have hvanish : stationaryIntegrand (Z true) (q true) g =ᵐ[mᵣ] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hmᵣ] with x hx
        have hxt : x ∉ tsupport g := fun ht ↦ not_lt.mpr (show classTwoThreshold ≤ k x from hx.2) (hgL ht)
        simp only [stationaryIntegrand, fderiv_of_notMem_tsupport ℝ hxt,
          image_eq_zero_of_notMem_tsupport hxt, mul_zero, add_zero]
        rfl
      have hi : Integrable (stationaryIntegrand (Z true) (q true) g) (mₗ true + mᵣ) :=
        integrable_stationaryIntegrand_of_compact_concentration hK (hmK true)
          (hZ true) (hq true) (hcoef true) (hg.of_le (by simp))
      change (∫ x, stationaryIntegrand (Z true) (q true) g x ∂(mₗ true + mᵣ)) = 0
      rw [integral_add_measure (integrable_add_measure.mp hi).1 (integrable_add_measure.mp hi).2,
        hLstat', integral_congr_ae hvanish, integral_zero, add_zero]

end Stationarity

end NLW
