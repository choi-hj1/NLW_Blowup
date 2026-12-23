module

public import NLW.Acoustic.LogBandCombinedEstimate
public import NLW.Acoustic.GraphBasicBracketLimits
public import NLW.Scalar.GraphScalarFaceExtraction
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelTimeCutoff

/-! # Residual pairing for the basic graph transport calculation

The midpoint cutoff with a time ramp is symmetric. Pairing its differential
commutator with a real test requires the transpose shift, not the original
shift. This is the finite-scale step before identifying the signed Weyl rows.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space

private theorem integral_levelMidpoint_slice_mul_comm
    {r lo hi a : ℝ} {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {u w : ST → ℝ}
    (hk : Continuous (levelMidpointLowKernel r H g lo hi))
    (hu : Continuous u) (hw : Continuous w) (huc : HasCompactSupport u)
    (hwc : HasCompactSupport w) :
    (∫ x, levelMidpointHighCutoff r H g lo hi u (a, x) * w (a, x)) =
      ∫ x, levelMidpointHighCutoff r H g lo hi w (a, x) * u (a, x) := by
  let k (x y : Space) := levelMidpointLowKernel r H g lo hi ((a, x), y)
  let f (p : Space × Space) := k p.1 p.2 * u (a, p.2) * w (a, p.1)
  let U := Prod.snd '' tsupport u
  let W := Prod.snd '' tsupport w
  have hU : IsCompact U := huc.image continuous_snd
  have hW : IsCompact W := hwc.image continuous_snd
  have hu₀ {x : Space} (hx : x ∉ U) : u (a, x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(a, x), h, rfl⟩
  have hw₀ {x : Space} (hx : x ∉ W) : w (a, x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(a, x), h, rfl⟩
  have hf : Continuous f :=
    ((hk.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).mul
      (hu.comp (continuous_const.prodMk continuous_snd))).mul
      (hw.comp (continuous_const.prodMk continuous_fst))
  have hfc : HasCompactSupport f := by
    refine (hW.prod hU).of_isClosed_subset (isClosed_tsupport _) ?_
    apply closure_minimal _ (hW.prod hU).isClosed
    intro p hp
    exact ⟨not_imp_comm.mp (fun h ↦ by simp [f, hw₀ h]) hp,
      not_imp_comm.mp (fun h ↦ by simp [f, hu₀ h]) hp⟩
  have hfint := hf.integrable_of_hasCompactSupport (μ := (volume : Measure Space).prod volume) hfc
  have h₁ : Integrable (fun x ↦ (∫ y, k x y * u (a, y)) * w (a, x)) := by
    simpa only [f, integral_mul_const] using hfint.integral_prod_left
  have h₂ : Integrable (fun y ↦ (∫ x, k y x * w (a, x)) * u (a, y)) := by
    have he (x y : Space) : f (x, y) = k y x * w (a, x) * u (a, y) := by
      dsimp only [f, k]
      rw [levelMidpointLowKernel_swap r H g lo hi a y x]
      ring
    have hh := hfint.swap.integral_prod_left
    change Integrable (fun y ↦ ∫ x, f (x, y)) at hh
    simpa only [he, integral_mul_const] using hh
  have h₀ : Integrable (fun x ↦ u (a, x) * w (a, x)) := by
    apply ((hu.comp (continuous_const.prodMk continuous_id)).mul
      (hw.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    refine hU.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hU.isClosed)
    intro x hx
    by_contra hn
    exact hx (by simp [hu₀ hn])
  simp only [levelMidpointHighCutoff, physicalLevelKernelTest, sub_mul]
  change (∫ x, u (a, x) * w (a, x) - (∫ y, k x y * u (a, y)) * w (a, x)) =
    ∫ x, w (a, x) * u (a, x) - (∫ y, k x y * w (a, y)) * u (a, x)
  rw [integral_sub h₀ h₁, integral_sub (by simpa only [mul_comm] using h₀) h₂]
  congr 1
  · exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  · calc
      _ = ∫ x, ∫ y, f (x, y) := by simp only [f, integral_mul_const]
      _ = ∫ y, ∫ x, f (x, y) := integral_integral_swap hfint
      _ = _ := by
        apply integral_congr_ae
        refine .of_forall fun y ↦ ?_
        change (∫ x, f (x, y)) = (∫ x, k y x * w (a, x)) * u (a, y)
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact .of_forall fun x ↦ by
          dsimp only [f, k]
          rw [levelMidpointLowKernel_swap r H g lo hi a y x]
          ring

/-- In a pairing as in (8.21), with the ramp of the formal proof: the real midpoint high cutoff with
the time ramp is symmetric for the physical spacetime pairing. -/
theorem integral_ramped_midpoint_mul_comm
    {r A R lo hi c radius : ℝ} {H : ℝ → ℝ} {T : Set ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {u w : ST → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (huc : HasCompactSupport u) (hwc : HasCompactSupport w)
    (hus : tsupport u ⊆ T ×ˢ Metric.closedBall x₀ radius)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius) :
    let Q := levelMidpointHighCutoff r H g lo hi
    let θ := levelRamp A R
    (∫ z, (θ z.1 * Q u z) * w z) = ∫ z, (θ z.1 * Q w z) * u z := by
  intro Q θ
  have hθ : Continuous (fun z : ST ↦ θ z.1) :=
    (contDiff_levelRamp A R).continuous.comp continuous_fst
  have hqu := (levelMidpointHighCutoff_test hr hT.isClosed hH hHp hg hc hell hlo hhi hu huc hus).1
  have hqw := (levelMidpointHighCutoff_test hr hT.isClosed hH hHp hg hc hell hlo hhi hw hwc hws).1
  let f (z : ST) := (θ z.1 * Q u z) * w z
  let j (z : ST) := (θ z.1 * Q w z) * u z
  have hf : Integrable f ((volume : Measure ℝ).prod volume) :=
    ((hθ.mul hqu.continuous).mul hw.continuous).integrable_of_hasCompactSupport hwc.mul_left
  have hj : Integrable j ((volume : Measure ℝ).prod volume) :=
    ((hθ.mul hqw.continuous).mul hu.continuous).integrable_of_hasCompactSupport huc.mul_left
  change (∫ z, f z) = ∫ z, j z
  change (∫ z, f z ∂((volume : Measure ℝ).prod volume)) =
    ∫ z, j z ∂((volume : Measure ℝ).prod volume)
  rw [integral_prod f hf, integral_prod j hj]
  apply integral_congr_ae
  refine .of_forall fun a ↦ ?_
  change (∫ x, (θ a * Q u (a, x)) * w (a, x)) = ∫ x, (θ a * Q w (a, x)) * u (a, x)
  simp only [mul_assoc, integral_const_mul]
  exact congrArg (θ a * ·) (integral_levelMidpoint_slice_mul_comm
    (contDiff_levelMidpointLowKernel hH hHp hg hc hell hlo hhi).continuous
    hu.continuous hw.continuous huc hwc)

/-- In a pairing as in (8.21), with the ramp of the formal proof: after pairing the ramped midpoint
test with `w`, the residual contributions cancel exactly, with the transposed shift in the first
term. No estimate on the untruncated velocity is used. -/
theorem integral_physicalLevelOperator_ramped_adjoint_commutator_eq_zero
    {r A R lo hi c b radius : ℝ} {H : ℝ → ℝ} {T : Set ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hsym : ∀ i j, g i j = g j i) (hV : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius) :
    let Q := levelMidpointHighCutoff r H g lo hi
    let θ := levelRamp A R
    let q := fun z ↦ θ z.1 * Q w z
    let res := physicalLevelOperator B g V b w
    (∫ z, physicalLevelOperator B g V (-b) q z * w z) -
      (∫ z, (θ z.1 * Q res z) * w z) = 0 := by
  intro Q θ q res
  have hq : ContDiff ℝ ∞ q := ((contDiff_levelRamp A R).comp contDiff_fst).mul
    (levelMidpointHighCutoff_test hr hT.isClosed hH hHp hg hc hell hlo hhi hw hwc hws).1
  have hqc : HasCompactSupport q := (hasCompactSupport_levelMidpointHighCutoff hr hT hws
    (H := H) (g := g) (lo := lo) (hi := hi)).mul_left
  obtain ⟨hres, hress⟩ := physicalLevelOperator_test hB hg hV b hw
  have hresc : HasCompactSupport res := hwc.of_isClosed_subset (isClosed_tsupport _) hress
  rw [integral_physicalLevelOperator_mul_eq hB hg hsym hV.continuous hq hqc hw hwc b,
    integral_ramped_midpoint_mul_comm (A := A) (R := R) hr hT hH hHp hg hc hell hlo hhi
      hres hw hresc hwc (hress.trans hws) hws, sub_self]

private theorem physicalLevelOperator_sub_neg_shift
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V q : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hq : ContDiff ℝ ∞ q) (b : ℝ) (z : ST) :
    physicalLevelOperator B g V b q z - physicalLevelOperator B g V (-b) q z =
      (4 * b) * scalarTransport (fun i ↦ B i ∘ levelPhysicalCoordinates)
        (q ∘ levelPhysicalCoordinates) (levelPhysicalCoordinates.symm z) := by
  let e := levelPhysicalCoordinates
  let β := fun i ↦ B i ∘ e
  let u := q ∘ e
  let x := e.symm z
  have hβ i : ContDiff ℝ ∞ (β i) := (hB i).comp e.contDiff
  have hu : ContDiff ℝ ∞ u := hq.comp e.contDiff
  have hD := differentiable_scalarTransport hβ hu
  have hlin (s : ℝ) : scalarTransport β (scalarTransport β u + s • u) x =
      scalarTransport β (scalarTransport β u) x + s * scalarTransport β u x := by
    have h := scalarTransport_add_at (fun i ↦ (hβ i).differentiable (by simp) x)
      (hD x) ((hu.const_smul s).differentiable (by simp) x)
    change scalarTransport β (scalarTransport β u + s • u) x = _ at h
    rw [h]
    have hs := scalarTransport_time_smul (s := fun _ ↦ s)
      (fun i ↦ (hβ i).differentiable (by simp) x) (differentiableAt_const s)
      (hu.differentiable (by simp) x)
    simpa only [deriv_const, zero_smul, zero_mul, add_zero, smul_eq_mul] using
      congrArg (scalarTransport β (scalarTransport β u) x + ·) hs
  change scalarShiftedOperator β _ _ b u x - scalarShiftedOperator β _ _ (-b) u x = _
  simp only [scalarShiftedOperator, Pi.add_apply, Pi.smul_apply, hlin, smul_eq_mul]
  ring

/-- In a pairing as in (8.21), with the ramp of the formal proof: the same-shift ramped commutator
pairs to `4b` times the transport of the ramped test. In particular, small residual alone does not
justify dropping the commutator pairing at nonzero shift. -/
theorem integral_physicalLevelOperator_ramped_commutator_eq_transport
    {r A R lo hi c b radius : ℝ} {H : ℝ → ℝ} {T : Set ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hsym : ∀ i j, g i j = g j i) (hV : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius) :
    let Q := levelMidpointHighCutoff r H g lo hi
    let θ := levelRamp A R
    let q := fun z ↦ θ z.1 * Q w z
    let P := physicalLevelOperator B g V b
    (∫ z, (P q z - θ z.1 * Q (P w) z) * w z) =
      (4 * b) * ∫ z, scalarTransport (fun i ↦ B i ∘ levelPhysicalCoordinates)
        (q ∘ levelPhysicalCoordinates) (levelPhysicalCoordinates.symm z) * w z := by
  intro Q θ q P
  have hq : ContDiff ℝ ∞ q := ((contDiff_levelRamp A R).comp contDiff_fst).mul
    (levelMidpointHighCutoff_test hr hT.isClosed hH hHp hg hc hell hlo hhi hw hwc hws).1
  obtain ⟨hres, hs⟩ := physicalLevelOperator_test hB hg hV b hw
  have hresc := hwc.of_isClosed_subset (isClosed_tsupport _) hs
  have hQr := (levelMidpointHighCutoff_test hr hT.isClosed hH hHp hg hc hell hlo hhi
    hres hresc (hs.trans hws)).1
  have hInt (d : ℝ) : Integrable (fun z ↦ physicalLevelOperator B g V d q z * w z) :=
    (((physicalLevelOperator_test hB hg hV d hq).1.continuous).mul hw.continuous).integrable_of_hasCompactSupport
      hwc.mul_left
  have hI : Integrable (fun z : ST ↦ (θ z.1 * Q (P w) z) * w z) :=
    ((((contDiff_levelRamp A R).continuous.comp continuous_fst).mul hQr.continuous).mul
      hw.continuous).integrable_of_hasCompactSupport hwc.mul_left
  simp only [sub_mul]
  rw [integral_sub (hInt b) hI]
  have hzero := integral_physicalLevelOperator_ramped_adjoint_commutator_eq_zero
    (A := A) (R := R) (b := b) hr hT hH hHp hg hc hell hlo hhi hB hsym hV hw hwc hws
  dsimp only at hzero
  rw [← sub_eq_zero.mp hzero, ← integral_sub (hInt b) (hInt (-b)), ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    dsimp only
    rw [← sub_mul, physicalLevelOperator_sub_neg_shift hB hq, mul_assoc]

/-- In a pairing as in (8.21), with the ramp of the formal proof: the pointwise separated ramp
commutator gives an exact integrated balance, with the transpose correction on the right. The
differentiated-input row still contains the cutoff of the actual velocity. -/
theorem integral_physicalLevelOperator_ramped_commutator_split
    {r A R lo hi c b radius : ℝ} {H : ℝ → ℝ} {T : Set ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hsym : ∀ i j, g i j = g j i) (hV : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius) :
    let Q := levelMidpointHighCutoff r H g lo hi
    let θ := levelRamp A R
    let e := levelPhysicalCoordinates
    let P₀ := physicalLevelOperator B g 0 b
    let k₁ := physicalLevelWeylKernel (levelMidpointDiagonal r)
      (levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi))
    let retained (z : ST) := θ z.1 * (P₀ (Q w) z - Q (P₀ w) z) +
      (2 * deriv θ z.1) * (-physicalLevelKernelTest k₁ w z +
        (∑ j, scalarSkewDirection (scalarSpatialDirection j) (B j ∘ e) (Q w ∘ e) (e.symm z)) +
        b * Q w z) + deriv (deriv θ) z.1 * Q w z
    let error (z : ST) := (2 * deriv θ z.1) * Q (physicalLevelTimeDerivative w) z -
      θ z.1 * (Q (V * w) z - V z * Q w z)
    let q := fun z ↦ θ z.1 * Q w z
    (∫ z, (retained z + error z) * w z) =
      (4 * b) * ∫ z, scalarTransport (fun i ↦ B i ∘ e) (q ∘ e) (e.symm z) * w z := by
  intro Q θ e P₀ k₁ retained error q
  refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans
    (integral_physicalLevelOperator_ramped_commutator_eq_transport (A := A) (R := R)
      (b := b) hr hT hH hHp hg hc hell hlo hhi hB hsym hV hw hwc hws)
  congr 1
  have hz := physicalLevelOperator_ramped_commutator_split (r := r) (A := A) (R := R)
    (b := b) hH hHp hg hc hell hlo hhi hB hw hwc hV z
  dsimp only at hz
  dsimp only [retained, error, Q, θ, e, P₀, k₁]
  linarith only [hz]

/-- Lemma 8.5, for the basic sequences of Section 8.11: the normalized basic displacement extraction
has a scalar unit-mass diagonal carried by the two closed frequency faces. The logarithmic
coordinate uses the unrebased forward orbit. -/
theorem exists_graph_join_basic_unit_mass_on_two_scale_faces
    {r : ℝ} (hr : 0 < r) {v : ℕ → ScalarCoordinates 3 → ℂ}
    (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) = 1)
    (hz : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 ≤ δ) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh₀ : Tendsto h atTop (𝓝 0)) (rate : ℝ × ℝ) (L₁ L₂ : ℝ)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {k : ℝ}
    (hk : 0 < k) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, k * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) :
    let phase := graphJoinLargeRebasedPhase rate L₁ L₂ 0
    let H n := carrierScale (h n) δ
    let N n a := max 1 (Real.log (1 / H n a))
    let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
    let χ := graphSourceCutoff hr (lt_add_one r)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let X := weylPolynomialTestSet (r + 1) (Metric.closedBall (0 : Space) 1)
    ∃ (σ : ℕ → ℕ) (μ : Measure X), StrictMono σ ∧ IsFiniteMeasure μ ∧ μ.Regular ∧
      μ.real univ = 1 ∧ (∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) ∧
      ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q phase
          (H (σ n)) (N (σ n)) (Z (σ n))) atTop (𝓝 (∫ x : X, q x ∂μ)) := by
  intro phase H N Z χ ρ X
  obtain ⟨σ, μ, hσ, hfin, hreg, _, htr, hpair⟩ :=
    exists_graph_join_basic_unit_trace_of_displacement hr hv hb hz (δ := δ) hh rate L₁ L₂ hk hB hEll
  let : ∀ j, IsFiniteMeasure (μ j) := hfin
  have hzero : (μ 1).real univ = 0 := by
    have hlim := hpair 1 (q := fun _ ↦ 1) contDiff_const
    have he (f : ST → ℂ) : weylLpPolarization f (0 : ST → ℂ) 1 = 0 := rfl
    simp only [he, evaluatedWeylPairing, Pi.zero_apply, map_zero, mul_zero, integral_zero,
      Complex.zero_re, integral_const, smul_eq_mul, mul_one] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  rw [trace_re_weylMatrixMeasure, measureReal_add_apply, hzero, add_zero] at htr
  have hlim {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q phase
        (H (σ n)) (N (σ n)) (Z (σ n))) atTop (𝓝 (∫ x : X, q x ∂μ 0)) := hpair 0 hq
  refine ⟨σ, μ 0, hσ, hfin 0, hreg 0, htr, ?_, hlim⟩
  let H' (n : ℕ) (a : ℝ) := H (σ n) (max 0 a)
  have hHp (n : ℕ) (a : ℝ) : 0 < H' n a := mul_pos (hh _) (Real.exp_pos _)
  have hN (D : ℝ) : ∀ᶠ n in atTop, ∀ a, D ≤ max 1 (Real.log (1 / H' n a)) := by
    filter_upwards [(hh₀.comp hσ.tendsto_atTop).eventually_lt_const (Real.exp_pos (-D))] with n hn a
    have ha := (carrierScale_mem_Icc (hh (σ n)).le hδ (le_max_left 0 a)).2
    have hl := Real.log_le_log (hHp n a) (ha.trans hn.le)
    rw [Real.log_exp] at hl
    rw [one_div, Real.log_inv]
    exact le_max_of_le_right (by linarith only [hl])
  apply ae_two_scale_faces_of_evaluatedWeylPairing_limits (B := B) (χ := χ) (ρ := ρ)
    (p := fun _ ↦ phase) (u := fun n ↦ Z (σ n)) (μ 0) (fun n a ↦ (hHp n a).le) hN
  intro q hq
  refine (hlim hq).congr fun n ↦ ?_
  unfold evaluatedWeylPairing
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x ↦ ?_
  simp only [timeWeylShiftIntegral]
  by_cases hx : 0 ≤ x.1
  · simp only [H', max_eq_right hx, N]
  · have hslice : v (σ n) ∘ scalarSliceMap x.1 = 0 := by
      funext y
      change v (σ n) (scalarSliceMap x.1 y) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hy
      have ha := ((hv (σ n)).2.2 (scalarSliceMap x.1 y) hy).1
      exact hx (le_of_lt ha)
    have hZ : Z (σ n) x = 0 := by
      rcases x with ⟨a, ξ⟩
      change scalarBracketFrequency ξ • FourierTransform.fourier (v (σ n) ∘ scalarSliceMap a) ξ = 0
      rw [hslice, Real.fourier_eq']
      simp only [Pi.zero_apply, smul_zero, integral_zero]
    rw [hZ]
    simp only [map_zero, mul_zero]

/-- In a pairing as in (8.21), with the ramp of the formal proof: an inverse-length squared norm
estimate for an error row makes its pairing against uniformly bounded tests vanish. In the ramp
calculation the input squared norm budget is supplied by the cutoff time velocity and the
displacement, not by the full time velocity. -/
theorem tendsto_integral_mul_of_lpNorm_sq_le_inv_length
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f w : ℕ → X → ℂ}
    {N : ℕ → ℝ} {C D : ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hw : ∀ n, MemLp (w n) 2 μ)
    (hN : Tendsto N atTop atTop)
    (hsmall : ∀ᶠ n in atTop, lpNorm (f n) 2 μ ^ 2 ≤ C / N n)
    (hbound : ∀ᶠ n in atTop, lpNorm (w n) 2 μ ≤ D) :
    Tendsto (fun n ↦ ∫ x, f n x * w n x ∂μ) atTop (𝓝 0) := by
  have hf₀ : Tendsto (fun n ↦ lpNorm (f n) 2 μ) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop hN :
      Tendsto (fun n ↦ C / N n) atTop (𝓝 0))
    have hs₀ : Tendsto (fun n ↦ Real.sqrt (C / N n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs₀
      (.of_forall fun n ↦ lpNorm_nonneg) ?_
    filter_upwards [hsmall] with n hn
    simpa only [Real.sqrt_sq lpNorm_nonneg] using Real.sqrt_le_sqrt hn
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_mul] using hf₀.mul_const D) (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hbound] with n hn
  have hnorm := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := f n) (g := w n) (by simpa using hf n) (by simpa using hw n)
  have hCS : (∫ x, ‖f n x‖ * ‖w n x‖ ∂μ) ≤ lpNorm (f n) 2 μ * lpNorm (w n) 2 μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (hf n).aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (hw n).aestronglyMeasurable]
    simpa only [one_div, ENNReal.toReal_ofNat] using hnorm
  exact (norm_integral_le_integral_norm _).trans (by
    simpa only [norm_mul] using hCS.trans (mul_le_mul_of_nonneg_left hn lpNorm_nonneg))

end NLW
