module

public import NLW.Acoustic.GraphAdjointSlabEnergy
public import NLW.Acoustic.GraphMetricFourthMoments
public import NLW.Scalar.AdjointJointSchwartz
public import NLW.Scalar.AdjointMetricCommutator
import all NLW.Scalar.CarrierCutoff
public import NLW.Scalar.AdjointPhysicalDouble
import NLW.Scalar.AdjointWindowNorms
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointWeightedPairing
import all NLW.Scalar.AdjointCarrierBounds
public import NLW.Scalar.AdjointDriftMoments
import all NLW.Scalar.AdjointDriftMoments
import all NLW.Scalar.AdjointGraphConvergence
import NLW.Scalar.FourierField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Graph approximation and energy of the saturated physical adjoint test -/

public section

noncomputable section

open Filter FourierTransform Function MeasureTheory Set
open scoped BigOperators ContDiff FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "F" => graphTrialProductChart.symm

/-- The actual saturated test is in the graph closure of compact tests for the
extended physical graph adjoint. The approximations preserve its time support
and converge for the weighted transport, gradients, and full shifted operator. -/
theorem exists_compact_graph_adjoint_carrier_graph_approximation
    {t₀ r R K h δ : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) {ψ V : ST → ℝ} {P : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hP : ContDiffOn ℝ ∞ P (Ioi t₀))
    (hs : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < physicalGraphRadicand ψ z)
    (hK : 1 ≤ K)
    (hbK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (hWK : ∀ z : ST, t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ V (carrierScale h δ) P z| ≤ K)
    (hPK : ∀ a > t₀, |(p : ℝ) * P a ^ (p - 1)| ≤ K)
    (hh : 0 < h) (c : ℝ) {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hwt : ∀ x ∈ tsupport w, t₀ < x.1) :
    let J := Prod.fst '' tsupport w
    let H := carrierScale h δ
    let B i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
    let b i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
    let T := fun z : CT → ℂ ↦ scalarTimeWeight H (scalarTransport B z)
    let Q := fun z : CT → ℂ ↦ scalarTimeWeight (fun a ↦ H a ^ 2)
      (scalarShiftedOperator B b (fun x ↦ graphTrialOscillatorPotential p H P (F x) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (F x)) c z)
    let S := fun i z ↦ scalarSpatialDeriv i (scalarTimeWeight H z)
    let u := adjointCarrierQPhysical hw hc H
    ∃ v : ℕ → 𝓢(CT, ℂ),
      (∀ k, HasCompactSupport (v k : CT → ℂ) ∧ tsupport (v k) ⊆ J ×ˢ univ) ∧
      (∀ z : CT → ℂ, (z = u ∨ ∃ k, z = (v k : CT → ℂ)) →
        MemLp z 2 volume ∧ MemLp (T z) 2 volume ∧ MemLp (Q z) 2 volume ∧
        ∀ i, MemLp (S i z) 2 volume) ∧
      Tendsto (fun k ↦ scalarL2Norm ((v k : CT → ℂ) - u)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ scalarL2Norm (T (v k) - T u)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ scalarL2Norm (Q (v k) - Q u)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ scalarL2Norm (S i (v k) - S i u)) atTop (𝓝 0) := by
  intro J H B b T Q S u
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (((contDiff_const (c := -δ)).mul contDiff_id).exp)
  have hHne (a : ℝ) : H a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hJ : IsCompact J := hc.image continuous_fst
  have hJt : J ⊆ Ioi t₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hwt x hx
  let J' := insert (t₀ + 1) J
  have hJ' : IsCompact J' := hJ.insert _
  have hn : J'.Nonempty := insert_nonempty _ _
  obtain ⟨a₁, ha₁⟩ := hJ'.exists_isLeast hn
  obtain ⟨a₂, ha₂⟩ := hJ'.exists_isGreatest hn
  have ht : t₀ < a₁ := by
    rcases mem_insert_iff.mp ha₁.1 with he | hm
    · rw [he]
      exact lt_add_of_pos_right _ one_pos
    · exact hJt hm
  obtain ⟨U, B', b', W', V₀, hU, hJU, hBt, hbt, hWt, hV₀, _, _, _, hB', hb', hW', hV₀'⟩ :=
    exists_temperate_graph_adjoint_coefficients_on_slab hr hrR ht (ha₂.2 ha₁.1)
      p hψ hV hH.contDiffOn hP (fun a _ ↦ hHne a) hs hd hK hbK hWK hPK
  have hsub : J ×ˢ (univ : Set (Fin 3 → ℝ)) ⊆ U ×ˢ univ := by
    intro x hx
    have hm : x.1 ∈ J' := mem_insert_of_mem _ hx.1
    exact ⟨hJU ⟨ha₁.2 hm, ha₂.2 hm⟩, mem_univ _⟩
  let V' (x : CT) := (H x.1)⁻¹ ^ 2 * V₀ x.1 + W' x
  have hpot : EqOn V' (fun x : CT ↦ graphTrialOscillatorPotential p H P (F x) +
      graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (F x)) (U ×ˢ univ) := by
    intro x hx
    have he : (F x).1 = x.1 := rfl
    simp only [V', hV₀' hx.1, hW' hx, graphTrialOscillatorPotential, Function.comp_apply,
      he, div_eq_mul_inv, inv_pow, mul_comm ((H x.1 ^ 2)⁻¹)]
  obtain ⟨v, hv, hm, h0, hT, hQ, hS⟩ :=
    exists_compact_adjointCarrierQPhysical_graph_approximation hw hc hBt hbt hV₀ hWt hh δ c
  have hu : tsupport u ⊆ J ×ˢ univ :=
    tsupport_adjointCarrierQPhysical_subset hw hc H hJ.isClosed
      (fun x hx ↦ ⟨mem_image_of_mem _ hx, mem_univ _⟩)
  have himages (z : CT → ℂ) (hz : tsupport z ⊆ J ×ˢ univ) :
      scalarTimeWeight (carrierScale h δ) (scalarTransport B' z) = T z ∧
      scalarTimeWeight (fun a ↦ carrierScale h δ a ^ 2)
        (scalarShiftedOperator B' b'
          (fun x ↦ (carrierScale h δ x.1)⁻¹ ^ 2 * V₀ x.1 + W' x) c z) = Q z := by
    obtain ⟨hDz, hPz⟩ :=
      scalar_adjoint_images_eq_of_eqOn_tsupport (hU.prod isOpen_univ) (hz.trans hsub) c hB' hb' hpot
    exact ⟨congrArg (scalarTimeWeight H) hDz, congrArg (scalarTimeWeight (fun a ↦ H a ^ 2)) hPz⟩
  have hTu := (himages u hu).1
  have hQu := (himages u hu).2
  have hTv (k : ℕ) := (himages (v k) (hv k).2).1
  have hQv (k : ℕ) := (himages (v k) (hv k).2).2
  change scalarTimeWeight (carrierScale h δ)
      (scalarTransport B' (adjointCarrierQPhysical hw hc (carrierScale h δ))) = T u at hTu
  change scalarTimeWeight (fun a ↦ carrierScale h δ a ^ 2)
      (scalarShiftedOperator B' b' (fun x ↦ (carrierScale h δ x.1)⁻¹ ^ 2 * V₀ x.1 + W' x)
        c (adjointCarrierQPhysical hw hc (carrierScale h δ))) = Q u at hQu
  refine ⟨v, hv, ?_, h0, ?_, ?_, hS⟩
  · intro z hz
    have hzs : tsupport z ⊆ J ×ˢ univ := by
      rcases hz with rfl | ⟨k, rfl⟩
      · exact hu
      · exact (hv k).2
    obtain ⟨hDz, hPz⟩ := himages z hzs
    simpa only [hDz, hPz] using hm z hz
  · simpa only [hTu, hTv] using hT
  · simpa only [hQu, hQv] using hQ

/-- Strong convergence measured by the physical square norm implies convergence
of the square norms themselves. -/
theorem tendsto_scalarL2Norm_of_sub {n : ℕ} {u : ScalarCoordinates n → ℂ}
    {v : ℕ → ScalarCoordinates n → ℂ} (hu : MemLp u 2 volume)
    (hv : ∀ k, MemLp (v k) 2 volume)
    (h : Tendsto (fun k ↦ scalarL2Norm (v k - u)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ scalarL2Norm (v k)) atTop (𝓝 (scalarL2Norm u)) := by
  let V (k : ℕ) := (hv k).toLp (v k)
  let U := hu.toLp u
  have hdist (k : ℕ) : dist (V k) U = scalarL2Norm (v k - u) := by
    dsimp only [V, U]
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm,
      scalarL2Norm_eq_lpNorm ((hv k).sub hu).aestronglyMeasurable]
  have ht : Tendsto V atTop (𝓝 U) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [hdist] using h)
  have hnv (k : ℕ) : ‖V k‖ = scalarL2Norm (v k) := by
    dsimp only [V]
    rw [Lp.norm_toLp, toReal_eLpNorm, scalarL2Norm_eq_lpNorm (hv k).aestronglyMeasurable]
  have hnu : ‖U‖ = scalarL2Norm u := by
    dsimp only [U]
    rw [Lp.norm_toLp, toReal_eLpNorm, scalarL2Norm_eq_lpNorm hu.aestronglyMeasurable]
  simpa only [hnv, hnu] using ht.norm

/-- Apply graph slab energy to the compact approximants of the actual
saturated test and pass to the limit in its physical operator graph. -/
theorem graph_adjoint_carrierQ_transport_sq_le_weighted_residual
    {t₀ r R K h δ : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) {ψ V : ST → ℝ} {P : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hP : ContDiffOn ℝ ∞ P (Ioi t₀))
    (hs : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < physicalGraphRadicand ψ z)
    (hK : 1 ≤ K)
    (hbK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (hWK : ∀ z : ST, t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ V (carrierScale h δ) P z| ≤ K)
    (hPK : ∀ a > t₀, |(p : ℝ) * P a ^ (p - 1)| ≤ K)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (c : ℝ) {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hwt : ∀ x ∈ tsupport w, t₀ < x.1) (hw₀ : ∀ x ∈ tsupport w, 0 ≤ x.1) :
    let H := carrierScale h δ
    let B i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
    let b i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
    let T := fun z : CT → ℂ ↦ scalarTimeWeight H (scalarTransport B z)
    let Q := fun z : CT → ℂ ↦ scalarTimeWeight (fun a ↦ H a ^ 2)
      (scalarShiftedOperator B b (fun x ↦ graphTrialOscillatorPotential p H P (F x) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (F x)) c z)
    let S := fun i z ↦ scalarSpatialDeriv i (scalarTimeWeight H z)
    let u := adjointCarrierQPhysical hw hc H
    scalarL2Norm (T u) ^ 2 ≤
      2 * (3 * K * (∑ i, scalarL2Norm (S i u) ^ 2) +
        (c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) * scalarL2Norm u ^ 2 +
        scalarL2Norm (Q u) * scalarL2Norm u) := by
  intro H B b T Q S u
  let J := Prod.fst '' tsupport w
  obtain ⟨v, hv, hm, h0, hT, hQ, hS⟩ :=
    exists_compact_graph_adjoint_carrier_graph_approximation hr hrR p hψ hV hP hs hd
      hK hbK hWK hPK hh c hw hc hwt
  have hu := hm u (Or.inl rfl)
  have hvm (k : ℕ) := hm (v k) (Or.inr ⟨k, rfl⟩)
  have h0' := tendsto_scalarL2Norm_of_sub hu.1 (fun k ↦ (hvm k).1) h0
  have hT' := tendsto_scalarL2Norm_of_sub hu.2.1 (fun k ↦ (hvm k).2.1) hT
  have hQ' := tendsto_scalarL2Norm_of_sub hu.2.2.1 (fun k ↦ (hvm k).2.2.1) hQ
  have hS' (i : Fin 3) := tendsto_scalarL2Norm_of_sub (hu.2.2.2 i)
    (fun k ↦ (hvm k).2.2.2 i) (hS i)
  have hJ : IsCompact J := hc.image continuous_fst
  have hJt : J ⊆ Ioi t₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hwt x hx
  have hJ₀ : J ⊆ Ici (0 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hw₀ x hx
  have hle (k : ℕ) : scalarL2Norm (T (v k)) ^ 2 ≤
      2 * (3 * K * (∑ i, scalarL2Norm (S i (v k)) ^ 2) +
        (c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) * scalarL2Norm (v k : CT → ℂ) ^ 2 +
        scalarL2Norm (Q (v k)) * scalarL2Norm (v k : CT → ℂ)) :=
    graph_adjoint_carrier_transport_sq_le_weighted_residual_on_slab hr hrR p hψ hV hP hs hd
      hK hbK hWK hPK hh hh₁ hδ c (v k) hJ hJ₀ hJt (hv k).2
  have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ (hS' i).pow 2)
  exact le_of_tendsto_of_tendsto (hT'.pow 2)
    ((((hsum.const_mul (3 * K)).add ((h0'.pow 2).const_mul (c ^ 2 + 2 * K + 2 * (δ + c) ^ 2))).add
      (hQ'.mul h0')).const_mul 2) (Eventually.of_forall hle)

/-- An integrable spatial majorant works for every time slice of a joint
Schwartz field in the physical product chart. -/
theorem exists_integrable_bound_schwartz_scalarSlice (u : 𝓢(CT, ℂ)) :
    ∃ g : Space → ℝ, Integrable g ∧ ∀ a y, ‖u (scalarSliceMap a y)‖ ≤ g y := by
  let e := graphTrialProductChart
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e u
  let A := SchwartzMap.seminorm ℂ 0 0 f
  let B := SchwartzMap.seminorm ℂ 4 0 f
  refine ⟨fun y ↦ (2 * (A + B)) * japaneseBracket y ^ (-4 : ℤ),
    ?_, fun a y ↦ ?_⟩
  · exact integrable_japaneseBracket_neg_four.const_mul _
  · change ‖f (a, y)‖ ≤ (2 * (A + B)) * japaneseBracket y ^ (-4 : ℤ)
    have h0 : ‖f (a, y)‖ ≤ A := by
      simpa only [pow_zero, one_mul] using SchwartzMap.norm_pow_mul_le_seminorm ℂ f 0 (a, y)
    have h4 : ‖y‖ ^ 4 * ‖f (a, y)‖ ≤ B :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (a, y)) 4)
        (norm_nonneg _)).trans (SchwartzMap.norm_pow_mul_le_seminorm ℂ f 4 (a, y))
    have hj (z : Space) : japaneseBracket z ^ (4 : ℝ) = (1 + ‖z‖ ^ 2) ^ 2 := by
      norm_cast
      change Real.sqrt (1 + ‖z‖ ^ 2) ^ 4 = _
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
    rw [← Real.rpow_intCast, show ((-4 : ℤ) : ℝ) = -4 by norm_num,
      Real.rpow_neg (japaneseBracket_pos y).le, hj, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      ‖f (a, y)‖ * (1 + ‖y‖ ^ 2) ^ 2 ≤ ‖f (a, y)‖ * (2 * (1 + ‖y‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖y‖ ^ 2 - 1)]) (norm_nonneg _)
      _ = 2 * (‖f (a, y)‖ + ‖y‖ ^ 4 * ‖f (a, y)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h0 h4) zero_le_two

/-- The differentiated saturated field has integrable slice majorants for both
classical time derivatives, uniform over the time variable. -/
theorem exists_integrable_time_jet_bounds_adjointCarrierQPhysical
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
    let u := adjointCarrierQPhysical hw hc H
    ContDiff ℝ ∞ u ∧
    ∃ g₁ g₂ : Space → ℝ, Integrable g₁ ∧ Integrable g₂ ∧
      (∀ a y, ‖scalarTimeDeriv u (scalarSliceMap a y)‖ ≤ g₁ y) ∧
      (∀ a y, ‖scalarTimeDeriv (scalarTimeDeriv u) (scalarSliceMap a y)‖ ≤ g₂ y) := by
  intro u
  obtain ⟨f, hf, _⟩ := exists_schwartz_adjointCarrierQPhysical hw hc hH
  change (f : CT → ℂ) = u at hf
  let d : CT := (1, 0)
  let f₁ := graphDeriv d f
  let f₂ := graphDeriv d f₁
  have h₁ : (f₁ : CT → ℂ) = scalarTimeDeriv u := by
    rw [← hf]
    exact funext (graphDeriv_apply d f)
  have h₂ : (f₂ : CT → ℂ) = scalarTimeDeriv (scalarTimeDeriv u) := by
    rw [← h₁]
    exact funext (graphDeriv_apply d f₁)
  obtain ⟨g₁, hg₁, hb₁⟩ := exists_integrable_bound_schwartz_scalarSlice f₁
  obtain ⟨g₂, hg₂, hb₂⟩ := exists_integrable_bound_schwartz_scalarSlice f₂
  exact ⟨hf ▸ f.smooth ⊤, g₁, g₂, hg₁, hg₂, fun a y ↦ h₁ ▸ hb₁ a y,
    fun a y ↦ h₂ ▸ hb₂ a y⟩

/-- Young's inequality closes a quadratic energy estimate with a mixed
linear term and nonnegative comparison norm. -/
theorem sq_le_of_le_mul_add_mul {x A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : x ^ 2 ≤ A * B ^ 2 + C * B * x) :
    x ≤ (Real.sqrt (2 * A + C ^ 2)) * B := by
  have hy := sq_nonneg (x - C * B)
  have hs : x ^ 2 ≤ (2 * A + C ^ 2) * B ^ 2 := by nlinarith only [h, hy]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hB)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hs

/-- On the actual saturated test, spatial Fourier transformation commutes with
the first two classical time derivatives. The majorants follow from joint
Schwartz regularity of the saturated field. -/
theorem scalarSpatialFourier_time_jets_adjointCarrierQPhysical_of_compact
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h δ a : ℝ) (x : Space) :
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let Q := fun t ↦ carrierQ (H t) (adjointAngularFrequency x)
    scalarSpatialFourier (scalarTimeDeriv u) (a, x) =
        Q a • scalarSpatialFourier (scalarTimeDeriv w) (a, x) +
          deriv Q a • scalarSpatialFourier w (a, x) ∧
      scalarSpatialFourier (scalarTimeDeriv (scalarTimeDeriv u)) (a, x) =
        Q a • scalarSpatialFourier (scalarTimeDeriv (scalarTimeDeriv w)) (a, x) +
          (2 * deriv Q a) • scalarSpatialFourier (scalarTimeDeriv w) (a, x) +
          deriv (deriv Q) a • scalarSpatialFourier w (a, x) := by
  have hH : ContDiff ℝ ∞ (carrierScale h δ) :=
    contDiff_const.mul (((contDiff_const (c := -δ)).mul contDiff_id).exp)
  obtain ⟨hu, g₁, g₂, hg₁, hg₂, hb₁, hb₂⟩ :=
    exists_integrable_time_jet_bounds_adjointCarrierQPhysical hw hc hH
  exact scalarSpatialFourier_time_jets_adjointCarrierQPhysical hw hc h δ a x
    (s := univ) univ_mem hg₁ hg₂ (hu.of_le (by norm_num))
    (.of_forall fun y t _ ↦ hb₁ t y) (.of_forall fun y t _ ↦ hb₂ t y)

/-- The actual saturated test and each carrier-weighted Cartesian derivative
cost at most the first-order spatial norm of the original test. -/
theorem scalarL2Norm_adjointCarrierQPhysical_and_weighted_spatialDeriv_le
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hH₀ : ∀ a, 0 ≤ H a) :
    let u := adjointCarrierQPhysical hw hc H
    let W := fun p : ST ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p
    scalarL2Norm u ≤ scalarL2Norm W ∧
      ∀ i, scalarL2Norm (scalarSpatialDeriv i (scalarTimeWeight H u)) ≤ scalarL2Norm W := by
  intro u W
  have hHm := hH.continuous.measurable
  refine ⟨(adjointCarrierQPhysical_plancherel hw hc hHm).2.trans_le
    (memLp_adjoint_carrierQ_of_test H hHm hw hc).2, ?_⟩
  obtain ⟨f, hf, _⟩ := exists_schwartz_adjointCarrierQPhysical hw hc hH
  have hu : ContDiff ℝ ∞ u := by
    change (f : CT → ℂ) = u at hf
    rw [← hf]
    exact f.smooth ⊤
  let v := scalarTimeWeight H u
  have hv : ContDiff ℝ ∞ v := (hH.comp contDiff_fst).smul hu
  intro i
  let d := EuclideanSpace.single i (1 : ℝ)
  let L := (0 : Space →L[ℝ] ℝ).prod
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hd : L d = scalarSpatialDirection i := by
    change (0, WithLp.ofLp (EuclideanSpace.single i 1)) = _
    rw [scalarSpatialDirection, EuclideanSpace.single, PiLp.ofLp_single]
  let U (a : ℝ) := H a • adjointCarrierQTest hw hc H a
  let G (a : ℝ) := LineDeriv.lineDerivOp d (U a)
  have hU (a : ℝ) : (U a : Space → ℂ) = v ∘ scalarSliceMap a := by
    funext y
    change H a • adjointCarrierQTest hw hc H a y =
      H a • adjointCarrierQTest hw hc H a (WithLp.toLp 2 (WithLp.ofLp y))
    rfl
  have hG (a : ℝ) : (G a : Space → ℂ) = scalarSpatialDeriv i v ∘ scalarSliceMap a := by
    funext y
    have hs : HasFDerivAt (scalarSliceMap a) L y :=
      (hasFDerivAt_const a y).prodMk
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).hasFDerivAt
    change LineDeriv.lineDerivOp d (U a) y = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hU]
    change fderiv ℝ (v ∘ scalarSliceMap a) y d =
      fderiv ℝ v (scalarSliceMap a y) (scalarSpatialDirection i)
    rw [((hv.differentiable (by simp) _).hasFDerivAt.comp y hs).fderiv,
      ContinuousLinearMap.comp_apply, hd]
  let R (p : ST) := carrierR (H p.1) (adjointAngularFrequency p.2) • scalarSpatialFourier w p
  let m (x : Space) : ℂ := (2 * Real.pi * x i : ℝ) * Complex.I
  have hF (p : ST) : scalarSpatialFourier (scalarSpatialDeriv i v) p = m p.2 * R p := by
    obtain ⟨a, x⟩ := p
    have ht : (inner ℝ · d).HasTemperateGrowth := ((innerSL ℝ).flip d).hasTemperateGrowth
    change 𝓕 (scalarSpatialDeriv i v ∘ scalarSliceMap a) x = m x * R (a, x)
    rw [← hG, ← SchwartzMap.fourier_coe]
    change (𝓕 (LineDeriv.lineDerivOp d (U a)) : 𝓢(Space, ℂ)) x = _
    rw [SchwartzMap.fourier_lineDerivOp_eq, _root_.smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht]
    simp only [d, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
      U, FourierSMul.fourier_smul, _root_.smul_apply, fourier_adjointCarrierQTest_apply,
      carrierR, R, m, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, smul_eq_mul]
    ring
  have hRm : Measurable R := by
    have hm := measurable_carrierR (E := Space) hHm
    exact (hm.comp (measurable_fst.prodMk
      ((adjointAngularFrequency (n := 3)).measurable.comp measurable_snd))).smul
      (measurable_scalarSpatialFourier hw.continuous)
  have hFm : Measurable (scalarSpatialFourier (scalarSpatialDeriv i v)) := by
    rw [funext hF]
    exact ((by fun_prop : Continuous m).measurable.comp measurable_snd).mul hRm
  have hbr₀ (x : Space) : 0 ≤ scalarBracketFrequency x := Real.sqrt_nonneg _
  have hbd (p : ST) : ‖scalarSpatialFourier (scalarSpatialDeriv i v) p‖ ≤ ‖W p‖ := by
    have hbr : 2 * Real.pi * |p.2 i| ≤ scalarBracketFrequency p.2 := by
      rw [← japaneseBracket_adjointAngularFrequency]
      have hi := norm_le_japaneseBracket (adjointAngularFrequency p.2)
      have he : ‖(adjointAngularFrequency p.2) i‖ = 2 * Real.pi * |p.2 i| := by
        simp only [adjointAngularFrequency_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) * Real.pi by positivity)]
      rw [← he]
      exact (PiLp.norm_apply_le _ _).trans hi
    obtain ⟨hR₀, hR₁⟩ := carrierR_nonneg_le_one (hH₀ p.1) (adjointAngularFrequency p.2)
    have hm : ‖m p.2‖ = 2 * Real.pi * |p.2 i| := by
      simp only [m, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num), abs_of_pos Real.pi_pos]
    rw [hF, norm_mul, hm]
    change _ * ‖carrierR (H p.1) (adjointAngularFrequency p.2) • scalarSpatialFourier w p‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hR₀, show W p =
      scalarBracketFrequency p.2 • scalarSpatialFourier w p from rfl, norm_smul,
      Real.norm_of_nonneg (hbr₀ _)]
    exact mul_le_mul hbr
      (mul_le_of_le_one_left (norm_nonneg _) hR₁) (mul_nonneg hR₀ (norm_nonneg _)) (hbr₀ _)
  have hW := (scalarBracketFrequency_plancherel hw hc).1
  have hF₂ := hW.norm.mono' hFm.aestronglyMeasurable (.of_forall hbd)
  have hvd : ContDiff ℝ ∞ (scalarSpatialDeriv i v) :=
    (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hm := (memLp_and_scalarL2Norm_eq_of_schwartz_spatial_slices
    hvd.continuous.measurable
    (fun a ↦ ⟨G a, hG a⟩) hF₂).2
  rw [hm, scalarL2Norm_eq_lpNorm hFm.aestronglyMeasurable,
    scalarL2Norm_eq_lpNorm hW.aestronglyMeasurable, ← lpNorm_norm hW.aestronglyMeasurable]
  exact lpNorm_mono_real hW.norm hbd

local notation "S" => 𝓢(Space, ℂ)

/-- Restriction to a Cartesian time slice preserves spatial Schwartz decay. -/
noncomputable def scalarSchwartzSlice (u : 𝓢(CT, ℂ)) (a : ℝ) : S :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun y : Space ↦ (a, y))
    (by
      have hp : (fun y : Space ↦ (a, y)) =
          (fun _ : Space ↦ (a, (0 : Space))) +
            (ContinuousLinearMap.inr ℝ ℝ Space : Space → ℝ × Space) := by
        ext y <;> simp
      rw [hp]
      exact (Function.HasTemperateGrowth.const _).add
        (ContinuousLinearMap.inr ℝ ℝ Space).hasTemperateGrowth)
    (K := 1) (by
      intro x y
      simpa only [ENNReal.coe_one, one_mul, Prod.edist_eq, edist_self, zero_max] using
        (le_rfl : edist x y ≤ edist x y))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ graphTrialProductChart u)

/-- Evaluation of the Cartesian Schwartz restriction. -/
theorem scalarSchwartzSlice_apply (u : 𝓢(CT, ℂ)) (a : ℝ) (y : Space) :
    scalarSchwartzSlice u a y = u (scalarSliceMap a y) := by
  unfold scalarSchwartzSlice
  rfl

private theorem fourier_eq_of_slice {u : CT → ℂ} {f : S} {a : ℝ}
    (hf : ∀ y, f y = u (scalarSliceMap a y)) (x : Space) :
    (𝓕 f : S) x = scalarSpatialFourier u (a, x) := by
  rw [SchwartzMap.fourier_coe, scalarSpatialFourier,
    show (f : Space → ℂ) = u ∘ scalarSliceMap a from funext hf]

private theorem angularProfile_eq_of_slice {u : CT → ℂ} {f : S} {a : ℝ}
    (hf : ∀ y, f y = u (scalarSliceMap a y)) (η : Space) :
    adjointAngularProfile (scalarSpatialFourier u) (a, η) =
      (𝓕 f : S) (adjointAngularFrequency.symm η) :=
  (fourier_eq_of_slice hf _).symm

/-- The spatial transform of physical transport is the sum of its time
derivative and its symmetrized Weyl drift on a Schwartz slice. -/
theorem scalarSpatialFourier_scalarTransport_eq_weyl_of_slice
    {B : Fin 3 → CT → ℝ} {u : CT → ℂ} {a : ℝ}
    (hB : ∀ i y, DifferentiableAt ℝ (B i) (scalarSliceMap a y))
    (hu : ∀ y, DifferentiableAt ℝ u (scalarSliceMap a y))
    (b : Fin 3 → S) (s st : S)
    (hb : ∀ i y, b i y = (B i (scalarSliceMap a y) : ℂ))
    (hs : ∀ y, s y = u (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv u (scalarSliceMap a y))
    (x : Space) :
    scalarSpatialFourier (scalarTransport B u) (a, x) =
      scalarSpatialFourier (scalarTimeDeriv u) (a, x) +
        weylFourierOp (Measure.map (adjointAngularFrequency (n := 3)) volume)
          (adjointSpatialDriftAmplitude b)
          (fun η ↦ adjointAngularProfile (scalarSpatialFourier u) (a, η))
          (adjointAngularFrequency x) := by
  have ht (y : Space) :
      (st + adjointSpatialDriftSlice b s : S) y = scalarTransport B u (scalarSliceMap a y) := by
    rw [_root_.add_apply, hst,
      adjointSpatialDriftSlice_eq_adjointSpatialDrift a y (fun i ↦ hB i y) (hu y) hb hs]
    rfl
  rw [← fourier_eq_of_slice ht, FourierAdd.fourier_add, _root_.add_apply,
    fourier_eq_of_slice hst, fourier_adjointSpatialDriftSlice]
  simp_rw [angularProfile_eq_of_slice hs]

private theorem integrable_adjointSpatialDriftAmplitude_apply (b : Fin 3 → S) (u : S)
    (x : Space) :
    Integrable (fun z ↦ adjointSpatialDriftAmplitude b z
      (adjointAngularFrequency x - (1 / 2 : ℝ) • z) *
        (𝓕 u : S) (adjointAngularFrequency.symm (adjointAngularFrequency x - z)))
      (Measure.map (adjointAngularFrequency (n := 3)) volume) := by
  simp only [adjointSpatialDriftAmplitude, Finset.sum_mul]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_adjointSpatialSkewAmplitude i (b i) u x

/-- The first weighted commutator recovers the saturated transport profile
from the transport of the actual saturated physical test. All the time and
drift Fourier integrals are justified by their Schwartz representatives. -/
theorem scalarSpatialFourier_weighted_transport_adjointCarrierQPhysical
    {B : Fin 3 → CT → ℝ} {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h δ a : ℝ) (x : Space) (b : Fin 3 → S)
    (hB : ∀ i y, DifferentiableAt ℝ (B i) (scalarSliceMap a y))
    (hb : ∀ i y, b i y = (B i (scalarSliceMap a y) : ℂ)) :
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let q := fun _ : ℝ ↦ adjointSpatialDriftAmplitude b
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    scalarSpatialFourier (scalarTimeWeight H (scalarTransport B u)) (a, x) =
      carrierR (H a) (adjointAngularFrequency x) • scalarSpatialFourier (scalarTransport B w) (a, x) +
        adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier w) (a, x) := by
  intro H u q σ
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (((contDiff_const (c := -δ)).mul contDiff_id).exp)
  obtain ⟨f, hf, _⟩ := exists_schwartz_adjointCarrierQPhysical hw hc hH
  obtain ⟨hu, g₁, g₂, hg₁, hg₂, hg, hg'⟩ :=
    exists_integrable_time_jet_bounds_adjointCarrierQPhysical hw hc hH
  let s := scalarSchwartzSlice (hc.toSchwartzMap hw) a
  let st := scalarSchwartzSlice (graphDeriv (1, 0) (hc.toSchwartzMap hw)) a
  let v := adjointCarrierQTest hw hc H a
  let vt := scalarSchwartzSlice (graphDeriv (1, 0) f) a
  have hs (y : Space) : s y = w (scalarSliceMap a y) :=
    scalarSchwartzSlice_apply _ _ _
  have hst (y : Space) : st y = scalarTimeDeriv w (scalarSliceMap a y) := by
    rw [scalarSchwartzSlice_apply, graphDeriv_apply]
    rfl
  have hv (y : Space) : v y = u (scalarSliceMap a y) := rfl
  have hvt (y : Space) : vt y = scalarTimeDeriv u (scalarSliceMap a y) := by
    rw [scalarSchwartzSlice_apply, graphDeriv_apply, hf]
    rfl
  have hDw := scalarSpatialFourier_scalarTransport_eq_weyl_of_slice hB
    (fun y ↦ hw.differentiable (by simp) _) b s st hb hs hst x
  have hDu := scalarSpatialFourier_scalarTransport_eq_weyl_of_slice hB
    (fun y ↦ hu.differentiable (by simp) _) b v vt hb hv hvt x
  have hq₁ := integrable_adjointSpatialDriftAmplitude_apply b s x
  have hq₂ := integrable_adjointSpatialDriftAmplitude_apply b v x
  simp_rw [← angularProfile_eq_of_slice hs] at hq₁
  have hprofile (η : Space) :
      (𝓕 v : S) (adjointAngularFrequency.symm η) =
        (carrierQ (H a) η : ℂ) * adjointAngularProfile (scalarSpatialFourier w) (a, η) := by
    change 𝓕 (adjointCarrierQTest hw hc H a) (adjointAngularFrequency.symm η) = _
    rw [fourier_adjointCarrierQTest_apply hw hc H, MeasurableEquiv.apply_symm_apply]
    rfl
  simp_rw [hprofile] at hq₂
  have hcomm := adjointCarrierQWeightedDrift_eq hw hc h δ (a, x) (q := q) hDw hq₁ hq₂
  have htime := hasDerivAt_scalarSpatialFourier_time_of_dominated (hu.of_le (by norm_num))
    (s := univ) (a := a) univ_mem x
    (by
      rw [← show (v : Space → ℂ) = u ∘ scalarSliceMap a from funext hv]
      exact v.integrable)
    hg₁ (.of_forall fun y t _ ↦ hg t y)
  have hF (t : ℝ) :
      scalarSpatialFourier u (t, x) = 𝓕 (adjointCarrierQTest hw hc H t) x := by
    rw [scalarSpatialFourier_adjointCarrierQPhysical hw hc H, fourier_adjointCarrierQTest_apply]
  change HasDerivAt (fun t ↦ scalarSpatialFourier u (t, x)) _ a at htime
  simp_rw [hF] at htime
  have hp (η : Space) : adjointAngularProfile (scalarSpatialFourier u) (a, η) =
      adjointAngularProfile (fun p : ST ↦ 𝓕 (adjointCarrierQTest hw hc H p.1) p.2)
        (a, η) := by
    change scalarSpatialFourier u (a, adjointAngularFrequency.symm η) =
      𝓕 (adjointCarrierQTest hw hc H a) (adjointAngularFrequency.symm η)
    rw [scalarSpatialFourier_adjointCarrierQPhysical hw hc H, fourier_adjointCarrierQTest_apply]
  rw [← hcomm]
  change scalarSpatialFourier (fun z ↦ H z.1 • scalarTransport B u z) (a, x) = _
  rw [scalarSpatialFourier_time_smul, hDu]
  unfold adjointCarrierQWeightedDrift
  dsimp only [u, H] at hp
  simp only [← htime.deriv, hp, q, H]

/-- The metric commutator on the actual saturated slices is bounded by the
original first-order physical Fourier norm. Its only quantitative coefficient
inputs are fourth absolute moments of the compact metric entries. -/
theorem lpNorm_adjointMetricDivergenceCommutator_le_of_compact_test
    {H : ℝ → ℝ} (hH : Measurable H) (hH₀ : ∀ a, 0 ≤ H a)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (c : Fin 3 × Fin 3 → ℂ) (b : (Fin 3 × Fin 3) → ℝ → S)
    (K : Fin 3 × Fin 3 → ℝ) (hK : ∀ k, 0 ≤ K k)
    (hb : ∀ k, Measurable (fun p : ST ↦ b k p.1 p.2))
    (hMoment : ∀ k, ∀ᵐ a ∂(volume : Measure ℝ),
      Integrable (adjointMetricFourthMoment (b k a)) volume ∧
        (∫ z : Space, adjointMetricFourthMoment (b k a) z) ≤ K k) :
    let u := fun a ↦ scalarSchwartzSlice (hc.toSchwartzMap hw) a
    let E := fun p : ST ↦ (H p.1 •
      (adjointMetricDivergenceSlice c (fun k ↦ b k p.1) (adjointCarrierQTest hw hc H p.1) -
        adjointCarrierQSchwartz (H p.1)
          (adjointMetricDivergenceSlice c (fun k ↦ b k p.1) (u p.1)))) p.2
    MemLp E 2 volume ∧ lpNorm E 2 volume ≤
      ((4 * ((2 * Real.pi) ^ (3 : ℕ))⁻¹) * ∑ k, K k) *
        scalarL2Norm (fun p : ST ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p) := by
  intro u E
  have hus (a : ℝ) (y : Space) : u a y = w (scalarSliceMap a y) :=
    scalarSchwartzSlice_apply _ _ _
  have hu : Measurable (fun p : ST ↦ u p.1 p.2) := by
    simp_rw [hus]
    exact (hw.continuous.comp graphTrialProductChart.continuous).measurable
  have hp : adjointMetricOrderOneProfile u =
      fun p : ST ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p := by
    funext p
    rw [adjointMetricOrderOneProfile, japaneseBracket_adjointAngularFrequency,
      fourier_eq_of_slice (hus p.1)]
  have h₂ := (scalarBracketFrequency_plancherel hw hc).1
  have h₂' : MemLp (adjointMetricOrderOneProfile u) 2 volume := hp.symm ▸ h₂
  have he (a : ℝ) : adjointCarrierQSchwartz (H a) (u a) =
      adjointCarrierQTest hw hc H a := by
    unfold adjointCarrierQTest
    congr 1
  have hbnd := memLp_adjointMetricDivergenceCommutator_le H hH hH₀ c b u K hK hb hu hMoment h₂'
  rw [← hp, scalarL2Norm_eq_lpNorm h₂'.aestronglyMeasurable]
  simpa only [he] using hbnd

/-- Two order-one Weyl amplitudes with second absolute shift moments have
an absolutely integrable ordered product on any bounded Fourier input. -/
theorem integrable_weylComposeAmplitude_of_second_moments
    {σ : Measure Space} [SFinite σ]
    {q r : Space → Space → ℂ} {A B : Space → ℝ} {v : Space → ℂ}
    (hq : Measurable (Function.uncurry q)) (hr : Measurable (Function.uncurry r))
    (hv : Measurable v) {C : ℝ} (hvC : ∀ η, ‖v η‖ ≤ C)
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z)
    (hqA : ∀ z η, ‖q z η‖ ≤ A z * japaneseBracket η)
    (hrB : ∀ z η, ‖r z η‖ ≤ B z * japaneseBracket η)
    (hAi : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 2) σ)
    (hBi : Integrable (fun z ↦ B z * (2 * japaneseBracket z) ^ 2) σ)
    (ξ : Space) :
    Integrable (fun p : Space × Space ↦
      weylComposeAmplitude q r p.1 p.2 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) *
        v (ξ - (p.1 + p.2))) (σ.prod σ) := by
  have hshift (x z : Space) {s : ℝ} (hs : |s| ≤ 1) :
      japaneseBracket (x + s • z) ≤ (2 * japaneseBracket z) * japaneseBracket x := by
    have hn : ‖s • z‖ ≤ japaneseBracket z := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (norm_le_japaneseBracket _)
    have hj := le_mul_of_one_le_left (japaneseBracket_pos x).le (one_le_japaneseBracket z)
    have hj' := le_mul_of_one_le_right (japaneseBracket_pos z).le (one_le_japaneseBracket x)
    calc
      _ ≤ japaneseBracket x + ‖s • z‖ := japaneseBracket_add_le _ _
      _ ≤ japaneseBracket z * japaneseBracket x + japaneseBracket z * japaneseBracket x :=
        add_le_add hj (hn.trans hj')
      _ = _ := by ring
  have hshift₂ (z z' : Space) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
      japaneseBracket (ξ + s • z + t • z') ≤
        ((2 * japaneseBracket z) * (2 * japaneseBracket z')) * japaneseBracket ξ := by
    calc
      _ ≤ (2 * japaneseBracket z') * japaneseBracket (ξ + s • z) := hshift _ _ ht
      _ ≤ (2 * japaneseBracket z') * ((2 * japaneseBracket z) * japaneseBracket ξ) :=
        mul_le_mul_of_nonneg_left (hshift _ _ hs) (mul_nonneg zero_le_two (japaneseBracket_pos _).le)
      _ = _ := by ring
  have hqmeas : Measurable (fun p : Space × Space ↦
      q p.1 (ξ - (1 / 2 : ℝ) • (p.1 + p.2) + (1 / 2 : ℝ) • p.2)) :=
    hq.comp (by fun_prop : Measurable (fun p : Space × Space ↦
      (p.1, ξ - (1 / 2 : ℝ) • (p.1 + p.2) + (1 / 2 : ℝ) • p.2)))
  have hrmeas : Measurable (fun p : Space × Space ↦
      r p.2 (ξ - (1 / 2 : ℝ) • (p.1 + p.2) - (1 / 2 : ℝ) • p.1)) :=
    hr.comp (by fun_prop : Measurable (fun p : Space × Space ↦
      (p.2, ξ - (1 / 2 : ℝ) • (p.1 + p.2) - (1 / 2 : ℝ) • p.1)))
  have hvm : Measurable (fun p : Space × Space ↦ v (ξ - (p.1 + p.2))) :=
    hv.comp (by fun_prop)
  refine ((hAi.mul_prod hBi).const_mul (japaneseBracket ξ ^ 2 * C)).mono'
    ((hqmeas.mul hrmeas).mul hvm).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  obtain ⟨z, z'⟩ := p
  have heq : ξ - (1 / 2 : ℝ) • (z + z') + (1 / 2 : ℝ) • z' =
      ξ + (-(1 / 2) : ℝ) • z + (0 : ℝ) • z' := by module
  have her : ξ - (1 / 2 : ℝ) • (z + z') - (1 / 2 : ℝ) • z =
      ξ + (-1 : ℝ) • z + (-(1 / 2) : ℝ) • z' := by module
  simp only [weylComposeAmplitude, norm_mul, heq, her]
  let J := ((2 * japaneseBracket z) * (2 * japaneseBracket z')) * japaneseBracket ξ
  have hJ₀ : 0 ≤ J := mul_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (japaneseBracket_pos z).le)
      (mul_nonneg zero_le_two (japaneseBracket_pos z').le)) (japaneseBracket_pos ξ).le
  calc
    _ ≤ (A z * J) * (B z' * J) * C := by
      apply mul_le_mul _ (hvC _) (by positivity) (mul_nonneg (mul_nonneg (hA _) hJ₀) (mul_nonneg (hB _) hJ₀))
      apply mul_le_mul _ _ (norm_nonneg _) (mul_nonneg (hA _) hJ₀)
      · exact (hqA _ _).trans (mul_le_mul_of_nonneg_left
          (hshift₂ _ _ (by norm_num) (by norm_num)) (hA z))
      · exact (hrB _ _).trans (mul_le_mul_of_nonneg_left
          (hshift₂ _ _ (by norm_num) (by norm_num)) (hB z'))
    _ = _ := by dsimp [J]; ring

/-- Cauchy–Schwarz and Young's inequality bound the two differentiated drift
terms in the graph adjoint pairing by the original bracket and transport
norms. The coefficient multiplying the spatial norm is independent of the
scale and of the support of the test. -/
theorem exists_graph_adjoint_carrier_drift_pairing_bound
    {t₀ r R δ : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    let B := graphAdjointExtendedDrift t₀ hr hrR ψ
    let q := adjointGraphDriftAmplitude B
    let qt := adjointGraphDriftAmplitude (fun i ↦ graphAdjointTimeJet 1 (B i))
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    ∃ C₁ C₂ : ℝ, ∀ {h : ℝ}, 0 ≤ h → ∀ {w : CT → ℂ},
      ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ {x : CT | t₀ < x.1} →
      let H := carrierScale h δ
      let D := scalarTimeWeight H (scalarTransport (fun i ↦ B i ∘ F) w)
      let W := fun p : ST ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p
      let U := fun p : ST ↦ carrierQ (H p.1) (adjointAngularFrequency p.2) •
        scalarSpatialFourier w p
      let J₁ := adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier D)
      let J₂ := adjointSecondWeightedCommutator σ q qt h δ (scalarSpatialFourier w)
      2 * |∫ p : ST, (J₁ p * star (U p)).re| +
        |∫ p : ST, (((H p.1) • J₂ p) * star (U p)).re| ≤
        scalarL2Norm D ^ 2 + (C₁ * scalarL2Norm W) ^ 2 + C₂ * scalarL2Norm w ^ 2 := by
  intro B q qt σ
  obtain ⟨C, hC, hAm, hA, hqm, hqtm, hq, hq₀, hq₁, hqt₀, hI⟩ :=
    exists_adjoint_graph_drift_envelope hr hrR hn hψ hs hd hslo hdlo
  let A := fun z : Space ↦ C * japaneseBracket z ^ (-8 : ℤ)
  let N (k : ℕ) := ∫ z, A z * (2 * japaneseBracket z) ^ k ∂σ
  let C₁ := |δ| + N 3
  let C₂ := 5 * δ ^ 2 + (1 + 6 * |δ|) * N 3 + 12 * (N 2 * N 4)
  let : SFinite σ := inferInstanceAs
    (SFinite (Measure.map (adjointAngularFrequency (n := 3)) volume))
  refine ⟨C₁, C₂, ?_⟩
  intro h hh w hw hc hwt H D W U J₁ J₂
  have hs' z hz := hs.trans_le (hslo z hz)
  have hd' z hz := hd.trans_le (hdlo z hz)
  obtain ⟨hD, hDc⟩ := graph_scaled_transport_test hr hrR (graph_fixed_smooth hψ)
    hs' hd' h δ hw hc hwt
  have h₁ := abs_adjoint_first_commutator_pairing_le hqm hA hq₀ (hI 3 (by decide))
    hh δ hD hDc hw hc
  have h₂ := abs_adjointSecondWeightedCommutator_pairing_le hh δ hqm hqtm hAm hA
    hq hq₀ hq₁ hqt₀ (hI 2 (by decide)) (hI 3 (by decide)) (hI 4 (by decide)) hw hc
  change |∫ p : ST, (J₁ p * star (U p)).re| ≤ C₁ * scalarL2Norm D * scalarL2Norm W at h₁
  simp_rw [fourier_adjointCarrierQTest_apply] at h₂
  change |∫ p : ST, (((H p.1) • J₂ p) * star (U p)).re| ≤ C₂ * scalarL2Norm w ^ 2 at h₂
  nlinarith only [h₁, h₂, sq_nonneg (scalarL2Norm D - C₁ * scalarL2Norm W)]

/-- The physical double-transport commutator on a compact test needs spatial
moments of the drift envelope. Joint Schwartz regularity supplies the actual
time jets, and the second absolute moments justify both ordered integrals. -/
theorem adjointSecondWeightedCommutator_eq_physicalCarrierQ_twice_of_moments
    {B : Fin 3 → CT → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {h : ℝ} (hh : 0 ≤ h) (δ a : ℝ) (x : Space) (b bt : ℝ → Fin 3 → S)
    (hb : ∀ i y, b a i y = (B i (scalarSliceMap a y) : ℂ))
    (hbt : ∀ i y, bt a i y = (fderiv ℝ (B i) (scalarSliceMap a y) (1, 0) : ℝ))
    {A₀ : Space → ℝ} (hA₀ : ∀ z, 0 ≤ A₀ z)
    (hqm : Measurable (Function.uncurry (adjointSpatialDriftAmplitude (b a))))
    (hqA : ∀ z η, ‖adjointSpatialDriftAmplitude (b a) z η‖ ≤ A₀ z * japaneseBracket η)
    (hI : Integrable (fun z ↦ A₀ z * (2 * japaneseBracket z) ^ 2)
      (Measure.map (adjointAngularFrequency (n := 3)) volume)) :
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let f := (carrier_slice_compact hc a).toSchwartzMap (hw.comp (carrier_slice_smooth a))
    let ft := scalarSchwartzSlice (LineDeriv.lineDerivOp ((1, 0) : CT) (hc.toSchwartzMap hw)) a
    let ftt := scalarSchwartzSlice (LineDeriv.lineDerivOp ((1, 0) : CT)
      (LineDeriv.lineDerivOp ((1, 0) : CT) (hc.toSchwartzMap hw))) a
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    let q := fun t ↦ adjointSpatialDriftAmplitude (b t)
    let qt := fun t ↦ adjointSpatialDriftAmplitude (bt t)
    let R := fun y : Space ↦ carrierR (H a) y
    let Rt := fun y : Space ↦ deriv (fun t ↦ carrierR (H t) y) a
    let M := adjointAngularMultiplierSlice R
    let Mt := adjointAngularMultiplierSlice Rt
    let A := adjointSpatialDriftSlice (b a)
    let L := fun v vt vtt ↦ vtt + adjointSpatialDriftSlice (bt a) v +
      (2 : ℝ) • A vt + A (A v)
    let Df := ft + A f
    H a • scalarSpatialFourier (scalarTransport B (scalarTransport B u)) (a, x) -
      (𝓕 (M (L f ft ftt)) : S) x -
      (2 : ℝ) • (𝓕 (Mt Df + (A (M Df) - M (A Df)) + δ • M Df) : S) x =
        adjointSecondWeightedCommutator σ q qt h δ (scalarSpatialFourier w) (a, x) := by
  intro H u f ft ftt σ q qt R Rt M Mt A L Df
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (((contDiff_const (c := -δ)).mul contDiff_id).exp)
  have hH₀ : 0 ≤ H a := mul_nonneg hh (Real.exp_pos _).le
  obtain ⟨g, hg, _⟩ := exists_schwartz_adjointCarrierQPhysical hw hc hH
  obtain ⟨hu, g₁, g₂, hg₁, hg₂, h₁, h₂⟩ :=
    exists_integrable_time_jet_bounds_adjointCarrierQPhysical hw hc hH
  let gt := graphDeriv (1, 0) g
  let gtt := graphDeriv (1, 0) gt
  have hgt : (gt : CT → ℂ) = scalarTimeDeriv u := by
    funext z
    change graphDeriv (1, 0) g z = _
    rw [graphDeriv_apply, hg]
    rfl
  have hgtt : (gtt : CT → ℂ) = scalarTimeDeriv (scalarTimeDeriv u) := by
    funext z
    change graphDeriv (1, 0) gt z = _
    rw [graphDeriv_apply, hgt]
    rfl
  have hft (y : Space) : ft y = scalarTimeDeriv w (scalarSliceMap a y) := by
    rw [scalarSchwartzSlice_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rfl
  have hdf : ((LineDeriv.lineDerivOp ((1, 0) : CT) (hc.toSchwartzMap hw) : 𝓢(CT, ℂ)) : CT → ℂ) = scalarTimeDeriv w :=
    funext (graphDeriv_apply (1, 0) (hc.toSchwartzMap hw))
  have hftt (y : Space) : ftt y = scalarTimeDeriv (scalarTimeDeriv w) (scalarSliceMap a y) := by
    rw [scalarSchwartzSlice_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hdf]
    rfl
  let J := adjointMultiplierCommutatorAmplitude (q a) R
  have hRm : Continuous R :=
    (show Differentiable ℝ R from fun y ↦ (hasFDerivAt_carrierR (H a) y).differentiableAt).continuous
  have hJm : Measurable (Function.uncurry J) := by
    apply hqm.mul
    exact Complex.continuous_ofReal.measurable.comp
      ((hRm.measurable.comp (by fun_prop : Measurable (fun p : Space × Space ↦
        p.2 - (1 / 2 : ℝ) • p.1))).sub
      (hRm.measurable.comp (by fun_prop : Measurable (fun p : Space × Space ↦
        p.2 + (1 / 2 : ℝ) • p.1))))
  have hJ (z η : Space) : ‖J z η‖ ≤ (2 * A₀ z) * japaneseBracket η := by
    have hR (y : Space) : |R y| ≤ 1 := by
      obtain ⟨hp, hle⟩ := carrierR_nonneg_le_one hH₀ y
      exact (abs_of_nonneg hp).symm ▸ hle
    have hdif := (abs_sub _ _).trans
      (add_le_add (hR (η - (1 / 2 : ℝ) • z)) (hR (η + (1 / 2 : ℝ) • z)))
    change ‖q a z η * ((R (η - (1 / 2 : ℝ) • z) - R (η + (1 / 2 : ℝ) • z) : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (A₀ z * japaneseBracket η) * (1 + 1) :=
        mul_le_mul (hqA z η) hdif (abs_nonneg _)
          (mul_nonneg (hA₀ z) (japaneseBracket_pos _).le)
      _ = _ := by ring
  have hI' : Integrable (fun z ↦ (2 * A₀ z) * (2 * japaneseBracket z) ^ 2) σ := by
    simpa only [mul_assoc] using hI.const_mul 2
  let U (η : Space) := (𝓕 f : S) (adjointAngularFrequency.symm η)
  have hUm : Measurable U :=
    (𝓕 f : S).continuous.measurable.comp adjointAngularFrequency.symm.measurable
  have hU (η : Space) : ‖U η‖ ≤ SchwartzMap.seminorm ℂ 0 0 (𝓕 f : S) := by
    simpa only [pow_zero, one_mul] using
      SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 f : S) 0 (adjointAngularFrequency.symm η)
  have h₂₁ := integrable_weylComposeAmplitude_of_second_moments hqm hJm hUm hU hA₀
    (fun z ↦ mul_nonneg zero_le_two (hA₀ z)) hqA hJ hI hI' (adjointAngularFrequency x)
  have h₁₂ := integrable_weylComposeAmplitude_of_second_moments hJm hqm hUm hU
    (fun z ↦ mul_nonneg zero_le_two (hA₀ z)) hA₀ hJ hqA hI' hI (adjointAngularFrequency x)
  exact adjointSecondWeightedCommutator_eq_physicalCarrierQ_twice hB hw hc h δ a x
    (s := univ) univ_mem hg₁ hg₂ b bt ft ftt (scalarSchwartzSlice gt a)
    (scalarSchwartzSlice gtt a) hb hbt hft hftt hu
    (.of_forall fun y t _ ↦ h₁ t y) (.of_forall fun y t _ ↦ h₂ t y)
    (fun y ↦ (scalarSchwartzSlice_apply _ _ _).trans (congrFun hgt _))
    (fun y ↦ (scalarSchwartzSlice_apply _ _ _).trans (congrFun hgtt _)) h₂₁ h₁₂

/-- A support-independent second-pairing estimate for transport of the
actual saturated graph test, expressed in terms of the original spatial norm
and the weighted residual of the saturated test. -/
theorem graph_adjoint_carrierQ_transport_le_bracket_and_residual
    {t₀ r R K h δ : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) {ψ V : ST → ℝ} {P : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hP : ContDiffOn ℝ ∞ P (Ioi t₀))
    (hs : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < physicalGraphRadicand ψ z)
    (hK : 1 ≤ K)
    (hbK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (hWK : ∀ z : ST, t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ V (carrierScale h δ) P z| ≤ K)
    (hPK : ∀ a > t₀, |(p : ℝ) * P a ^ (p - 1)| ≤ K)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (c : ℝ) {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hwt : ∀ x ∈ tsupport w, t₀ < x.1) (hw₀ : ∀ x ∈ tsupport w, 0 ≤ x.1) :
    let H := carrierScale h δ
    let B i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
    let b i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
    let T := fun z : CT → ℂ ↦ scalarTimeWeight H (scalarTransport B z)
    let Q := fun z : CT → ℂ ↦ scalarTimeWeight (fun a ↦ H a ^ 2)
      (scalarShiftedOperator B b (fun x ↦ graphTrialOscillatorPotential p H P (F x) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (F x)) c z)
    let u := adjointCarrierQPhysical hw hc H
    let W := scalarL2Norm (fun p : ST ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p)
    scalarL2Norm (T u) ≤
      Real.sqrt (2 * (9 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1) * W +
        scalarL2Norm (Q u) := by
  intro H B b T Q u W
  have henergy := graph_adjoint_carrierQ_transport_sq_le_weighted_residual hr hrR p
    hψ hV hP hs hd hK hbK hWK hPK hh hh₁ hδ c hw hc hwt hw₀
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (((contDiff_const (c := -δ)).mul contDiff_id).exp)
  obtain ⟨hu, hgrad⟩ := scalarL2Norm_adjointCarrierQPhysical_and_weighted_spatialDeriv_le hw hc
    hH (fun a ↦ mul_nonneg hh.le (Real.exp_pos _).le)
  change scalarL2Norm u ≤ W at hu
  change ∀ i, scalarL2Norm (scalarSpatialDeriv i (scalarTimeWeight H u)) ≤ W at hgrad
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hu₂ : scalarL2Norm u ^ 2 ≤ W ^ 2 :=
    pow_le_pow_left₀ (scalarL2Norm_nonneg _) hu 2
  have hsum : (∑ i, scalarL2Norm (scalarSpatialDeriv i (scalarTimeWeight H u)) ^ 2) ≤
      3 * W ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 3, W ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (scalarL2Norm_nonneg _) (hgrad i) 2
      _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul]
  have hx : scalarL2Norm (T u) ^ 2 ≤
      (2 * (9 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1) * W ^ 2 +
        scalarL2Norm (Q u) ^ 2 := by
    change scalarL2Norm (T u) ^ 2 ≤
      2 * (3 * K * (∑ i, scalarL2Norm (scalarSpatialDeriv i (scalarTimeWeight H u)) ^ 2) +
        (c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) * scalarL2Norm u ^ 2 +
        scalarL2Norm (Q u) * scalarL2Norm u) at henergy
    have hspace := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 3 * K by positivity)
    have htime := mul_le_mul_of_nonneg_left hu₂
      (show 0 ≤ c ^ 2 + 2 * K + 2 * (δ + c) ^ 2 by positivity)
    have hres := mul_le_mul_of_nonneg_left hu (scalarL2Norm_nonneg (Q u))
    nlinarith only [henergy, hspace, htime, hres, sq_nonneg (scalarL2Norm (Q u) - W)]
  let C := Real.sqrt (2 * (9 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  change scalarL2Norm (T u) ≤ C * W + scalarL2Norm (Q u)
  have hW : 0 ≤ W := scalarL2Norm_nonneg _
  have hQ : 0 ≤ scalarL2Norm (Q u) := scalarL2Norm_nonneg _
  have hC₂ : C ^ 2 = 2 * (9 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1 :=
    Real.sq_sqrt (by positivity)
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hC hW) hQ)
  rw [add_sq, mul_pow, hC₂]
  nlinarith only [hx, mul_nonneg (mul_nonneg hC hW) hQ]

/-- The actual graph metric gives a weighted metric commutator estimate on
the saturated slices of every compact physical test. The fourth moments
follow uniformly from the fixed graph jets. -/
theorem exists_lpNorm_graph_adjoint_metric_commutator_le_of_compact_test
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    ∃ C ≥ (0 : ℝ), ∃ b : Fin 3 × Fin 3 → ℝ → S,
      (∀ k a y, b k a y =
        ((graphAdjointExtendedMatrix t₀ hr hrR ψ k.1 k.2 (a, y) - (if k.1 = k.2 then (1 : ℝ) else 0) : ℝ) : ℂ)) ∧
      ∀ {H : ℝ → ℝ}, Measurable H → (∀ a, 0 ≤ H a) →
        ∀ {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
          let u := fun a ↦ scalarSchwartzSlice (hc.toSchwartzMap hw) a
          let E := graphAdjointMetricCommutator H b u
          MemLp E 2 volume ∧ lpNorm E 2 volume ≤
            C * scalarL2Norm (fun p : ST ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p) := by
  obtain ⟨K, hK, b, hb, hbmeas, hMoment⟩ :=
    exists_graph_adjoint_metric_fourth_moments hr hrR hn hψ hs hd hslo hdlo
  let C := (4 * ((2 * Real.pi) ^ (3 : ℕ))⁻¹) * ∑ _ : Fin 3 × Fin 3, K
  refine ⟨C, by positivity, b, hb, ?_⟩
  intro H hH hH₀ w hw hc u E
  have hu (a : ℝ) : adjointCarrierQSchwartz (H a) (u a) = adjointCarrierQTest hw hc H a := by
    unfold adjointCarrierQTest
    congr 1
  have hm := lpNorm_adjointMetricDivergenceCommutator_le_of_compact_test hH hH₀ hw hc
    (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ)) b (fun _ ↦ K) (fun _ ↦ hK) hbmeas
    (fun k ↦ Eventually.of_forall (hMoment k))
  dsimp only [E, C]
  unfold graphAdjointMetricCommutator
  simp_rw [hu]
  exact hm

private theorem exists_schwartz_graph_adjoint_drift_slice
    {t₀ r R a : ℝ} (hr : 0 < r) (hrR : r < R) (ha : t₀ < a)
    {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hs : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < physicalGraphRadicand ψ z) :
    let B := graphAdjointExtendedDrift t₀ hr hrR ψ
    ∃ b : Fin 3 → S, (∀ i y, b i y = (B i (a, y) : ℂ)) ∧
      ∀ i y, DifferentiableAt ℝ (B i ∘ F) (scalarSliceMap a y) := by
  intro B
  have hB := (contDiffOn_graph_adjoint_extended_metric hr hrR hψ hs hd).1
  have hopen : IsOpen (Ioi t₀ ×ˢ (univ : Set Space)) := isOpen_Ioi.prod isOpen_univ
  have hBa (i : Fin 3) : ContDiff ℝ ∞ (fun y : Space ↦ B i (a, y)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    have hy : (a, y) ∈ Ioi t₀ ×ˢ (univ : Set Space) := ⟨ha, mem_univ _⟩
    exact ((hB i).contDiffAt (hopen.mem_nhds hy)).comp y
      (contDiff_const.prodMk contDiff_id).contDiffAt
  have hBc (i : Fin 3) : HasCompactSupport (fun y : Space ↦ B i (a, y)) :=
    (graph_source_cutoff_spec hr hrR).2.1.of_isClosed_subset isClosed_closure
      (graph_extended_drift_time_jet_support hr hrR ψ i a 0)
  let b (i : Fin 3) : S :=
    ((hBc i).comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hBa i))
  have hBd (i : Fin 3) (y : Space) : DifferentiableAt ℝ (B i ∘ F) (scalarSliceMap a y) := by
    have hy : F (scalarSliceMap a y) = (a, y) := rfl
    have hmem : F (scalarSliceMap a y) ∈ Ioi t₀ ×ˢ (univ : Set Space) := by
      rw [hy]
      exact ⟨ha, mem_univ _⟩
    have hdiff : DifferentiableAt ℝ (B i) (F (scalarSliceMap a y)) :=
      ((hB i).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    exact hdiff.comp (scalarSliceMap a y) graphTrialProductChart.symm.differentiableAt
  exact ⟨b, fun _ _ ↦ rfl, hBd⟩

/-- The first weighted Fourier commutator on a graph time slice uses the
actual extended half-divergence drift. -/
theorem scalarSpatialFourier_weighted_transport_graph_adjointCarrierQPhysical
    {t₀ r R a : ℝ} (hr : 0 < r) (hrR : r < R) (ha : t₀ < a)
    {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hs : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < physicalGraphRadicand ψ z)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h δ : ℝ) (x : Space) :
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let B := graphAdjointExtendedDrift t₀ hr hrR ψ
    let q := adjointGraphDriftAmplitude B
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    let D := scalarTransport (fun i ↦ B i ∘ F)
    scalarSpatialFourier (scalarTimeWeight H (D u)) (a, x) =
      carrierR (H a) (adjointAngularFrequency x) • scalarSpatialFourier (D w) (a, x) +
        adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier w) (a, x) := by
  intro H u B q σ D
  obtain ⟨b, hb, hBd⟩ := exists_schwartz_graph_adjoint_drift_slice hr hrR ha hψ hs hd
  have he := scalarSpatialFourier_weighted_transport_adjointCarrierQPhysical hw hc h δ a x b hBd
    (fun i y ↦ hb i y)
  have hq : adjointGraphDriftAmplitude B a = adjointSpatialDriftAmplitude b :=
    funext fun z ↦ funext fun η ↦
      adjointGraphDriftAmplitude_eq_adjointSpatialDriftAmplitude B a b
        (fun i ↦ funext (hb i)) z η
  simp only [adjointFirstWeightedCommutator, q, hq] at he ⊢
  exact he

private theorem scalarSpatialFourier_eq_zero_of_slice_eq_zero
    {u : CT → ℂ} {a : ℝ} (hu : ∀ y : Space, u (scalarSliceMap a y) = 0) (x : Space) :
    scalarSpatialFourier u (a, x) = 0 := by
  change 𝓕 (u ∘ scalarSliceMap a) x = 0
  rw [show u ∘ scalarSliceMap a = 0 from funext hu, Real.fourier_eq']
  simp only [Pi.zero_apply, smul_zero, integral_zero]

/-- Commuting back from the actual saturated graph test costs only the
original square norm, with a coefficient independent of the test support
and of the scale. -/
theorem exists_graph_adjoint_carrierQ_transport_compare
    {t₀ r R δ : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    let B := graphAdjointExtendedDrift t₀ hr hrR ψ
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 ≤ h → ∀ {w : CT → ℂ}
      (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      (∀ x ∈ tsupport w, t₀ < x.1) →
      let H := carrierScale h δ
      let u := adjointCarrierQPhysical hw hc H
      let D := scalarTransport (fun i ↦ B i ∘ F)
      let Z := fun p : ST ↦ carrierQ (H p.1) (adjointAngularFrequency p.2) •
        scalarSpatialFourier (scalarTimeWeight H (D w)) p
      MemLp Z 2 volume ∧
        lpNorm Z 2 volume ≤ scalarL2Norm (scalarTimeWeight H (D u)) + C * scalarL2Norm w := by
  intro B
  let q := adjointGraphDriftAmplitude B
  let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
  obtain ⟨C, _, _, hA, hqm, _, _, hqA, _, _, hI⟩ :=
    exists_adjoint_graph_drift_envelope hr hrR hn hψ hs hd hslo hdlo
  let A := fun z : Space ↦ C * japaneseBracket z ^ (-8 : ℤ)
  let C' := |δ| + ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ
  have hC' : 0 ≤ C' := add_nonneg (abs_nonneg _) (integral_nonneg fun z ↦
    mul_nonneg (hA z) (pow_nonneg (mul_nonneg zero_le_two (japaneseBracket_pos z).le) _))
  refine ⟨C', hC', ?_⟩
  intro h hh w hw hc hwt H u D Z
  have hψ' := graph_fixed_smooth hψ
  have hs' z hz := hs.trans_le (hslo z hz)
  have hd' z hz := hd.trans_le (hdlo z hz)
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (((contDiff_const (c := -δ)).mul contDiff_id).exp)
  have hH₀ (a : ℝ) : 0 ≤ H a := mul_nonneg hh (Real.exp_pos _).le
  let Z' (p : ST) := carrierR (H p.1) (adjointAngularFrequency p.2) • scalarSpatialFourier (D w) p
  have hZ : Z = Z' := by
    funext p
    change carrierQ (H p.1) (adjointAngularFrequency p.2) •
      scalarSpatialFourier (fun x ↦ H x.1 • D w x) p = _
    rw [scalarSpatialFourier_time_smul, smul_smul, mul_comm]
    rfl
  have hwts : tsupport w ⊆ {x : CT | t₀ < x.1} := fun x hx ↦ hwt x hx
  obtain ⟨hDw, hDwc⟩ := graph_scaled_transport_test hr hrR hψ' hs' hd'
    1 0 hw hc hwts
  have hD (z : CT) : carrierScale 1 0 z.1 • D w z = D w z := by
    simp [carrierScale]
  rw [show (fun z : CT ↦ carrierScale 1 0 z.1 • D w z) = D w from funext hD] at hDw hDwc
  have hZ₂ : MemLp Z' 2 volume :=
    (memLp_adjoint_carrierR_physical hH.continuous.measurable hH₀
      (memLp_scalarSpatialFourier_test hDw hDwc)).1
  have hW := memLp_scalarSpatialFourier hw hc
  let J := adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier w)
  obtain ⟨hJ, hJb⟩ := memLp_adjointFirstWeightedCommutator hqm hA hqA (hI 3 (by decide))
    hh δ (measurable_scalarSpatialFourier hw.continuous) hW.1
  let T := scalarTimeWeight H (D u)
  let U := Ioi t₀ ×ˢ (univ : Set (Fin 3 → ℝ))
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  obtain ⟨f, hf, hfJ⟩ := exists_schwartz_adjointCarrierQPhysical hw hc hH
  change (f : CT → ℂ) = u at hf
  have hUt : tsupport u ⊆ U := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := (hfJ (hf.symm ▸ hz)).1
    exact ⟨hzy ▸ hwt y hy, mem_univ _⟩
  have hTu : tsupport T ⊆ U :=
    ((tsupport_smul_subset_right (fun x : CT ↦ H x.1) _).trans
      (tsupport_scalarTransport_subset _ _)).trans hUt
  have hT₀ (a : ℝ) (ha : ¬t₀ < a) (y : Space) : T (scalarSliceMap a y) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz ↦ ha (hTu hz).1)
  have hEq : scalarSpatialFourier T = Z' + J := by
    funext p
    obtain ⟨a, x⟩ := p
    by_cases ha : t₀ < a
    · exact scalarSpatialFourier_weighted_transport_graph_adjointCarrierQPhysical hr hrR ha
        hψ' hs' hd' hw hc h δ x
    · have hw₀ (y : Space) : w (scalarSliceMap a y) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz ↦ ha (hwt _ hz))
      have hDw₀ (y : Space) : D w (scalarSliceMap a y) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz ↦ ha (hwt _ (tsupport_scalarTransport_subset _ _ hz)))
      have hAngular (η : Space) : adjointAngularProfile (scalarSpatialFourier w) (a, η) = 0 :=
        scalarSpatialFourier_eq_zero_of_slice_eq_zero hw₀ (adjointAngularFrequency.symm η)
      have hJ₀ : J (a, x) = 0 := by
        simp only [J, adjointFirstWeightedCommutator, hAngular, weylFourierOp,
          scalarSpatialFourier_eq_zero_of_slice_eq_zero hw₀, smul_zero, mul_zero, integral_zero,
          add_zero]
      rw [scalarSpatialFourier_eq_zero_of_slice_eq_zero (hT₀ a ha), Pi.add_apply, hJ₀]
      simp only [Z', scalarSpatialFourier_eq_zero_of_slice_eq_zero hDw₀, smul_zero, add_zero]
  have hTcont : ContDiff ℝ ∞ T := by
    have hUc (i : Fin 3) : ContDiffOn ℝ ∞ (B i ∘ F) U :=
      ((contDiffOn_graph_adjoint_extended_metric hr hrR hψ' hs' hd').1 i).comp
        graphTrialProductChart.symm.contDiff.contDiffOn (fun z hz ↦ ⟨hz.1, mem_univ _⟩)
    have hloc : ContDiffOn ℝ ∞ T U :=
      ((hH.comp contDiff_fst).contDiffOn).smul
        (scalarTransport_contDiffOn hU hUc ((hf ▸ f.smooth ⊤ : ContDiff ℝ ∞ u).contDiffOn))
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact hloc.contDiffAt (hU.mem_nhds hz)
    · have he : T =ᶠ[𝓝 z] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ hz (hTu hm))
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq he
  have hslice (a : ℝ) : ∃ s : S, (s : Space → ℂ) = T ∘ scalarSliceMap a := by
    by_cases ha : t₀ < a
    · obtain ⟨b, hb, hBd⟩ := exists_schwartz_graph_adjoint_drift_slice hr hrR ha hψ' hs' hd'
      let s := scalarSchwartzSlice f a
      let st := scalarSchwartzSlice (graphDeriv (1, 0) f) a
      have hs (y : Space) : s y = u (scalarSliceMap a y) := by
        rw [scalarSchwartzSlice_apply, hf]
      have hst (y : Space) : st y = scalarTimeDeriv u (scalarSliceMap a y) := by
        rw [scalarSchwartzSlice_apply, graphDeriv_apply, hf]
        rfl
      have hsm (y : Space) : (st + adjointSpatialDriftSlice b s : S) y =
          D u (scalarSliceMap a y) := by
        rw [_root_.add_apply, hst,
          adjointSpatialDriftSlice_eq_adjointSpatialDrift a y (fun i ↦ hBd i y)
            ((hf ▸ f.smooth ⊤ : ContDiff ℝ ∞ u).differentiable (by simp) _)
            (fun i y ↦ hb i y) hs]
        rfl
      exact ⟨H a • (st + adjointSpatialDriftSlice b s), funext fun y ↦
        congrArg (H a • ·) (hsm y)⟩
    · exact ⟨0, funext fun y ↦ (hT₀ a ha y).symm⟩
  have hTF : MemLp (scalarSpatialFourier T) 2 volume := by
    rw [hEq]
    exact hZ₂.add hJ
  have hparseval := (memLp_and_scalarL2Norm_eq_of_schwartz_spatial_slices
    hTcont.continuous.measurable hslice hTF).2
  rw [hZ]
  refine ⟨hZ₂, ?_⟩
  have hsub : Z' = scalarSpatialFourier T - J := by rw [hEq, add_sub_cancel_right]
  rw [hsub, hparseval, scalarL2Norm_eq_lpNorm hTF.aestronglyMeasurable]
  exact (lpNorm_sub_le hTF (by norm_num)).trans
    (add_le_add le_rfl (hJb.trans_eq (congrArg (C' * ·) hW.2)))

/-- The saturated graph transport profile is controlled by the original
spatial bracket and the graph residual of the actual saturated test. The
coefficient of the bracket is fixed before choosing the scale or the support. -/
theorem exists_graph_adjoint_saturated_transport_le_bracket_and_residual
    {t₀ r R K δ c : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (p : ℕ) {V : ST → ℝ} {P : ℝ → ℝ}
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hP : ContDiffOn ℝ ∞ P (Ioi t₀)) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hbK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (hPK : ∀ a > t₀, |(p : ℝ) * P a ^ (p - 1)| ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ z : ST, t₀ < z.1 →
        |graphAdjointExtendedPotential t₀ hr hrR p ψ V (carrierScale h δ) P z| ≤ K) →
      ∀ {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
        (∀ x ∈ tsupport w, t₀ < x.1) → (∀ x ∈ tsupport w, 0 ≤ x.1) →
        let H := carrierScale h δ
        let B i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
        let b i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
        let u := adjointCarrierQPhysical hw hc H
        let Z := fun p : ST ↦ carrierQ (H p.1) (adjointAngularFrequency p.2) •
          scalarSpatialFourier (scalarTimeWeight H (scalarTransport B w)) p
        let W := fun p : ST ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p
        let Q := scalarTimeWeight (fun a ↦ H a ^ 2)
          (scalarShiftedOperator B b (fun x ↦ graphTrialOscillatorPotential p H P (F x) +
            graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (F x)) c u)
        MemLp Z 2 volume ∧ lpNorm Z 2 volume ≤ C * scalarL2Norm W + scalarL2Norm Q := by
  obtain ⟨C, hC, hcompare⟩ :=
    exists_graph_adjoint_carrierQ_transport_compare (δ := δ) hr hrR hn hψ hs hd hslo hdlo
  let A := Real.sqrt (2 * (9 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1)
  refine ⟨A + C, add_nonneg (Real.sqrt_nonneg _) hC, ?_⟩
  intro h hh hh₁ hWK w hw hc hwt hw₀ H B b u Z W Q
  obtain ⟨hZ, hZbd⟩ := hcompare hh.le hw hc hwt
  have hE := graph_adjoint_carrierQ_transport_le_bracket_and_residual hr hrR p
    (graph_fixed_smooth hψ) hV hP (fun z hz ↦ hs.trans_le (hslo z hz))
    (fun z hz ↦ hd.trans_le (hdlo z hz)) hK hbK hWK hPK hh hh₁ hδ c hw hc hwt hw₀
  have hW : scalarL2Norm w ≤ scalarL2Norm W := by
    apply le_of_sq_le_sq _ (scalarL2Norm_nonneg _)
    change scalarL2Norm w ^ 2 ≤
      scalarL2Norm (fun p : ST ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p) ^ 2
    rw [(scalarBracketFrequency_plancherel hw hc).2]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  change scalarL2Norm (scalarTimeWeight H (scalarTransport B u)) ≤
    A * scalarL2Norm W + scalarL2Norm Q at hE
  refine ⟨hZ, hZbd.trans ?_⟩
  calc
    _ ≤ (A * scalarL2Norm W + scalarL2Norm Q) + C * scalarL2Norm W :=
      add_le_add hE (mul_le_mul_of_nonneg_left hW hC)
    _ = _ := by ring

end NLW
