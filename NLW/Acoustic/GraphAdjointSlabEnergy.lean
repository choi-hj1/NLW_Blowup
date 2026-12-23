module

public import NLW.Acoustic.GraphCoefficientTimeExtension
public import NLW.Scalar.AdjointGraphConvergence

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Schwartz carrier energy on graph time slabs -/

public section

noncomputable section

open Filter Function Set
open scoped BigOperators ContDiff SchwartzMap Topology

namespace NLW

private theorem scalarTransport_congr_nhds {n : ℕ} {x : ScalarCoordinates n}
    {B B' : Fin n → ScalarCoordinates n → ℝ} {u u' : ScalarCoordinates n → ℂ}
    (hB : ∀ i, B i =ᶠ[𝓝 x] B' i) (hu : u =ᶠ[𝓝 x] u') :
    scalarTransport B u =ᶠ[𝓝 x] scalarTransport B' u' := by
  have hprod (i : Fin n) : B i • u =ᶠ[𝓝 x] B' i • u' := (hB i).smul hu
  filter_upwards [eventually_all.2 hB, hu.fderiv (𝕜 := ℝ), eventually_all.2 fun i ↦ (hprod i).fderiv (𝕜 := ℝ)]
    with y hBy huy hpy
  simp only [scalarTransport, scalarSkewDirection, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, Pi.smul_apply', hBy, huy, hpy]

private theorem scalarDivergenceOperator_congr_nhds {n : ℕ} {x : ScalarCoordinates n}
    {b b' : Fin n → Fin n → ScalarCoordinates n → ℝ} {u u' : ScalarCoordinates n → ℂ}
    (hb : ∀ i j, b i j =ᶠ[𝓝 x] b' i j) (hu : u =ᶠ[𝓝 x] u') :
    scalarDivergenceOperator b u =ᶠ[𝓝 x] scalarDivergenceOperator b' u' := by
  have hflux (i : Fin n) :
      (∑ j, b i j • fun y ↦ fderiv ℝ u y (scalarSpatialDirection j)) =ᶠ[𝓝 x]
        ∑ j, b' i j • fun y ↦ fderiv ℝ u' y (scalarSpatialDirection j) := by
    filter_upwards [eventually_all.2 (hb i), hu.fderiv (𝕜 := ℝ)] with y hby huy
    simp only [Finset.sum_apply, Pi.smul_apply', hby, huy]
  filter_upwards [eventually_all.2 fun i ↦ (hflux i).fderiv (𝕜 := ℝ)] with y hy
  simp only [scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply, hy]

private theorem scalarShiftedOperator_congr_nhds {n : ℕ} {x : ScalarCoordinates n}
    {B B' : Fin n → ScalarCoordinates n → ℝ} {b b' : Fin n → Fin n → ScalarCoordinates n → ℝ}
    {V V' : ScalarCoordinates n → ℝ} {u u' : ScalarCoordinates n → ℂ} (c : ℝ)
    (hB : ∀ i, B i =ᶠ[𝓝 x] B' i) (hb : ∀ i j, b i j =ᶠ[𝓝 x] b' i j)
    (hV : V =ᶠ[𝓝 x] V') (hu : u =ᶠ[𝓝 x] u') :
    scalarShiftedOperator B b V c u =ᶠ[𝓝 x] scalarShiftedOperator B' b' V' c u' := by
  have hc {f g : ScalarCoordinates n → ℂ} (he : f =ᶠ[𝓝 x] g) :
      c • f =ᶠ[𝓝 x] c • g := he.fun_comp (c • ·)
  have hinner := (scalarTransport_congr_nhds hB hu).add (hc hu)
  exact (((scalarTransport_congr_nhds hB hinner).add (hc hinner)).add
    (scalarDivergenceOperator_congr_nhds hb hu)).add (hV.smul hu)

/-- Both physical operator images depend only on coefficient values on an open
neighborhood of the field's topological support. -/
theorem scalar_adjoint_images_eq_of_eqOn_tsupport {n : ℕ} {U : Set (ScalarCoordinates n)}
    (hU : IsOpen U) {u : ScalarCoordinates n → ℂ} (hu : tsupport u ⊆ U)
    {B B' : Fin n → ScalarCoordinates n → ℝ} {b b' : Fin n → Fin n → ScalarCoordinates n → ℝ}
    {V V' : ScalarCoordinates n → ℝ} (c : ℝ)
    (hB : ∀ i, EqOn (B i) (B' i) U) (hb : ∀ i j, EqOn (b i j) (b' i j) U)
    (hV : EqOn V V' U) :
    scalarTransport B u = scalarTransport B' u ∧
      scalarShiftedOperator B b V c u = scalarShiftedOperator B' b' V' c u := by
  have h (x : ScalarCoordinates n) :
      scalarTransport B u x = scalarTransport B' u x ∧
        scalarShiftedOperator B b V c u x = scalarShiftedOperator B' b' V' c u x := by
    by_cases hx : x ∈ U
    · have hloc {f g : ScalarCoordinates n → ℝ} (he : EqOn f g U) :
          f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hU.mem_nhds hx) he
      exact ⟨(scalarTransport_congr_nhds (fun i ↦ hloc (hB i)) .rfl).eq_of_nhds,
        (scalarShiftedOperator_congr_nhds c (fun i ↦ hloc (hB i))
          (fun i j ↦ hloc (hb i j)) (hloc hV) .rfl).eq_of_nhds⟩
    · have hz : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hs ↦ hx (hu hs))
      have hdiff {D : Fin n → ScalarCoordinates n → ℝ} :
          scalarTransport D u x = 0 := by
        rw [(scalarTransport_congr_nhds (B := D) (fun _ ↦ .rfl) hz).eq_of_nhds]
        simp [scalarTransport, scalarSkewDirection]
      have hshift {D : Fin n → ScalarCoordinates n → ℝ}
          {g : Fin n → Fin n → ScalarCoordinates n → ℝ} {W : ScalarCoordinates n → ℝ} :
          scalarShiftedOperator D g W c u x = 0 := by
        rw [(scalarShiftedOperator_congr_nhds (B := D) (b := g) (V := W) c
          (fun _ ↦ .rfl) (fun _ _ ↦ .rfl) .rfl hz).eq_of_nhds]
        have hT : scalarTransport D (0 : ScalarCoordinates n → ℂ) = 0 := by
          funext y
          simp [scalarTransport, scalarSkewDirection]
        have hM : scalarDivergenceOperator g (0 : ScalarCoordinates n → ℂ) = 0 := by
          have hflux (i : Fin n) :
              (∑ j, g i j • (fun y ↦ fderiv ℝ (0 : ScalarCoordinates n → ℂ) y
                (scalarSpatialDirection j))) = 0 := by
            ext y
            simp
          funext y
          simp only [scalarDivergenceOperator, hflux]
          simp
        simp [scalarShiftedOperator, hT, hM]
      exact ⟨hdiff.trans hdiff.symm, hshift.trans hshift.symm⟩
  exact ⟨funext fun x ↦ (h x).1, funext fun x ↦ (h x).2⟩

private theorem hasCompactSupport_time_mul {χ : ℝ → ℝ} {f : ℝ × Space → ℝ}
    (hχ : HasCompactSupport χ) {S : Set Space} (hS : IsCompact S)
    (hf : ∀ z, z.2 ∉ S → f z = 0) :
    HasCompactSupport (fun z ↦ χ z.1 * f z) := by
  apply HasCompactSupport.of_support_subset_isCompact (hχ.prod hS)
  intro z hz
  refine ⟨subset_tsupport χ ?_, ?_⟩
  · exact fun h ↦ hz (by simp only [h, zero_mul])
  · by_contra h
    exact hz (by simp only [hf z h, mul_zero])

private theorem abs_blend_le {K t a d : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (ha : |a| ≤ K) (hd : |d| ≤ K) : |d + t * (a - d)| ≤ K := by
  rw [show d + t * (a - d) = (1 - t) * d + t * a by ring]
  calc
    _ ≤ |(1 - t) * d| + |t * a| := abs_add_le _ _
    _ = (1 - t) * |d| + t * |a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg ht₀]
    _ ≤ (1 - t) * K + t * K :=
      add_le_add (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left ha ht₀)
    _ = K := by ring

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "F" => graphTrialProductChart.symm

/-- A single smooth time cutoff makes the compact parts of the graph coefficients
temperate. The cutoff preserves the identity exterior and the coefficient bounds
on any closed interval strictly inside the original time domain. -/
theorem exists_temperate_graph_adjoint_coefficients_on_slab
    {t₀ r R a₁ a₂ K : ℝ} (hr : 0 < r) (hrR : r < R) (ha₁ : t₀ < a₁) (ha₂ : a₁ ≤ a₂)
    (p : ℕ) {ψ V : ST → ℝ} {H P : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hH : ContDiffOn ℝ ∞ H (Ioi t₀)) (hP : ContDiffOn ℝ ∞ P (Ioi t₀))
    (hHne : ∀ a > t₀, H a ≠ 0)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < physicalGraphRadicand ψ z)
    (hK : 1 ≤ K)
    (hb : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (hW : ∀ z : ST, t₀ < z.1 → |graphAdjointExtendedPotential t₀ hr hrR p ψ V H P z| ≤ K)
    (hP₀ : ∀ a > t₀, |(p : ℝ) * P a ^ (p - 1)| ≤ K) :
    ∃ (U : Set ℝ) (B : Fin 3 → CT → ℝ) (b : Fin 3 → Fin 3 → CT → ℝ)
      (W : CT → ℝ) (V₀ : ℝ → ℝ),
      IsOpen U ∧ Icc a₁ a₂ ⊆ U ∧
      (∀ i, (B i).HasTemperateGrowth) ∧ (∀ i j, (b i j).HasTemperateGrowth) ∧
      W.HasTemperateGrowth ∧ ContDiff ℝ ∞ V₀ ∧
      (∀ i j x, |b i j x| ≤ K) ∧ (∀ x, |W x| ≤ K) ∧ (∀ a, |V₀ a| ≤ K) ∧
      (∀ i, EqOn (B i) (graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F) (U ×ˢ univ)) ∧
      (∀ i j, EqOn (b i j) (graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F) (U ×ˢ univ)) ∧
      EqOn W (graphAdjointExtendedPotential t₀ hr hrR p ψ V H P ∘ F) (U ×ˢ univ) ∧
      EqOn V₀ (fun a ↦ (p : ℝ) * P a ^ (p - 1)) U := by
  let η := (a₁ - t₀) / 4
  have hη : 0 < η := div_pos (sub_pos.mpr ha₁) (by norm_num)
  let l := (t₀ + 2 * η + a₁) / 2
  have hl : t₀ + 2 * η < l := by dsimp [l, η]; linarith only [ha₁]
  have hla : l < a₁ := by dsimp [l, η]; linarith only [ha₁]
  obtain ⟨χ, hχ, hχc, _, hχlo, hχhi, _⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo hl
      (show l ≤ a₂ + 1 by linarith only [hla, ha₂])
      (show a₂ + 1 < a₂ + 2 by linarith)
  let U := Ioo l (a₂ + 1)
  have hχrange (a : ℝ) : χ a ∈ Icc 0 1 := by
    refine ⟨?_, ?_⟩
    · exact (indicator_nonneg (fun _ _ ↦ zero_le_one) a).trans (hχlo a)
    · exact (hχhi a).trans (indicator_le_self' (fun _ _ ↦ zero_le_one) a)
  have hχone {a : ℝ} (ha : a ∈ U) : χ a = 1 := by
    have hlow := hχlo a
    rw [indicator_of_mem (show a ∈ Icc l (a₂ + 1) from ⟨ha.1.le, ha.2.le⟩), Pi.one_apply]
      at hlow
    exact le_antisymm (hχrange a).2 hlow
  have hsame {a : ℝ} (ha : a ∈ U) : graphCoefficientTime t₀ η a = a :=
    graph_coefficient_time_eq hη (hl.trans ha.1).le
  let D := graphGlobalDrift t₀ η hr hrR ψ
  let g := graphGlobalMatrix t₀ η hr hrR ψ
  let Wg := graphGlobalPotential t₀ η hr hrR p ψ V H P
  let I (i j : Fin 3) : ℝ := if i = j then 1 else 0
  let B (i : Fin 3) (z : ST) := χ z.1 * D z i
  let b (i j : Fin 3) (z : ST) := I i j + χ z.1 * (g i j z - I i j)
  let W (z : ST) := χ z.1 * Wg z
  let V₀ (a : ℝ) := (p : ℝ) * P (graphCoefficientTime t₀ η a) ^ (p - 1)
  obtain ⟨hD, hg⟩ := contDiff_graph_global_metric hη hr hrR hψ hw hd
  have hWg := contDiff_graph_global_potential hη hr hrR p hψ hV hH hP hHne hw hd
  have hcut := (graph_source_cutoff_spec hr hrR).2.1
  have hext (z : ST) (hz : z.2 ∉ tsupport (graphSourceCutoff hr hrR)) :
      D z = 0 ∧ (∀ i j, g i j z = I i j) ∧ Wg z = 0 :=
    graph_global_coefficients_eq_exterior hr hrR p ψ V H P hz
  have hmul {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
      (hs : ∀ z, z.2 ∉ tsupport (graphSourceCutoff hr hrR) → f z = 0) :
      (fun z ↦ χ z.1 * f z).HasTemperateGrowth :=
    (hasCompactSupport_time_mul hχc hcut hs).hasTemperateGrowth
      ((hχ.comp contDiff_fst).mul hf)
  have hBt (i : Fin 3) : (B i).HasTemperateGrowth := by
    have hcoord : ContDiff ℝ ∞ (fun x : Space ↦ x i) :=
      ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff)
    exact hmul (hcoord.comp hD) (fun z hz ↦ by rw [(hext z hz).1]; rfl)
  have hbt (i j : Fin 3) : (b i j).HasTemperateGrowth :=
    (HasTemperateGrowth.const (I i j)).add
      (hmul ((hg i j).sub contDiff_const) fun z hz ↦ sub_eq_zero.mpr ((hext z hz).2.1 i j))
  have hWt : W.HasTemperateGrowth := hmul hWg (fun z hz ↦ (hext z hz).2.2)
  have hV₀ : ContDiff ℝ ∞ V₀ :=
    contDiff_const.mul ((hP.comp_contDiff (contDiff_graph_coefficient_time t₀ η)
      (lt_graph_coefficient_time hη)).pow (p - 1))
  have hFt := graphTrialProductChart.symm.toContinuousLinearMap.hasTemperateGrowth
  have hfst (x : CT) : (F x).1 = x.1 := rfl
  refine ⟨U, fun i ↦ B i ∘ F, fun i j ↦ b i j ∘ F, W ∘ F, V₀, isOpen_Ioo,
    fun a ha ↦ ⟨hla.trans_le ha.1, by linarith only [ha.2]⟩,
    fun i ↦ (hBt i).comp hFt, fun i j ↦ (hbt i j).comp hFt, hWt.comp hFt, hV₀,
    ?_, ?_, fun a ↦ hP₀ _ (lt_graph_coefficient_time hη a), ?_, ?_, ?_, ?_⟩
  · intro i j x
    have hi : |I i j| ≤ K := by
      by_cases hij : i = j
      · simpa [I, hij] using hK
      · simpa [I, hij] using (zero_le_one.trans hK)
    exact abs_blend_le (hχrange (F x).1).1 (hχrange (F x).1).2
      (hb i j _ (lt_graph_coefficient_time hη (F x).1)) hi
  · intro x
    change |χ (F x).1 * Wg (F x)| ≤ K
    rw [abs_mul, abs_of_nonneg (hχrange (F x).1).1]
    refine (mul_le_mul_of_nonneg_right (hχrange (F x).1).2 (abs_nonneg _)).trans ?_
    rw [one_mul]
    exact hW _ (lt_graph_coefficient_time hη (F x).1)
  · intro i x hx
    have ha : (F x).1 ∈ U := (hfst x).symm ▸ hx.1
    change χ (F x).1 * D (F x) i = _
    simp only [D, hχone ha, one_mul, graph_global_drift_apply, graphCoefficientTimeExtend,
      hsame ha, Function.comp_apply]
  · intro i j x hx
    have ha : (F x).1 ∈ U := (hfst x).symm ▸ hx.1
    change I i j + χ (F x).1 * (g i j (F x) - I i j) = _
    simp only [hχone ha, one_mul, add_sub_cancel, g, graphGlobalMatrix,
      graphCoefficientTimeExtend, hsame ha, Function.comp_apply]
  · intro x hx
    have ha : (F x).1 ∈ U := (hfst x).symm ▸ hx.1
    change χ (F x).1 * Wg (F x) = _
    simp only [hχone ha, one_mul, Wg, graphGlobalPotential, graphCoefficientTimeExtend,
      hsame ha, Function.comp_apply]
  · intro a ha
    change (p : ℝ) * P (graphCoefficientTime t₀ η a) ^ (p - 1) = _
    rw [hsame ha]

/-- The Schwartz carrier transport estimate for the actual all-space graph
adjoint on a compact forward time set. The estimate uses the uniform
coefficient bound from the original time domain. -/
theorem graph_adjoint_carrier_transport_sq_le_weighted_residual_on_slab
    {t₀ r R K h δ : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) {ψ V : ST → ℝ} {P : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hP : ContDiffOn ℝ ∞ P (Ioi t₀))
    (hw : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < physicalGraphRadicand ψ z)
    (hK : 1 ≤ K)
    (hb : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (hW : ∀ z : ST, t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ V (carrierScale h δ) P z| ≤ K)
    (hP₀ : ∀ a > t₀, |(p : ℝ) * P a ^ (p - 1)| ≤ K)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (c : ℝ)
    (u : 𝓢(CT, ℂ)) {J : Set ℝ} (hJ : IsCompact J) (hJ₀ : J ⊆ Ici 0)
    (hJt : J ⊆ Ioi t₀) (hu : tsupport u ⊆ J ×ˢ univ) :
    let H := carrierScale h δ
    let B i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
    let b i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
    let Q := scalarShiftedOperator B b
      (fun x ↦ graphTrialOscillatorPotential p H P (F x) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (F x)) c u
    scalarL2Norm (scalarTimeWeight H (scalarTransport B u)) ^ 2 ≤
      2 * (3 * K * (∑ i, scalarL2Norm (scalarSpatialDeriv i (scalarTimeWeight H u)) ^ 2) +
        (c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) * scalarL2Norm u ^ 2 +
        scalarL2Norm (scalarTimeWeight (fun a ↦ H a ^ 2) Q) * scalarL2Norm u) := by
  intro H B b Q
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (((contDiff_const (c := -δ)).mul contDiff_id).exp)
  have hHne (a : ℝ) : H a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  let a₀ := max (t₀ + 1) 0
  have ha₀ : t₀ < a₀ := (lt_add_of_pos_right t₀ one_pos).trans_le (le_max_left _ _)
  have hJ' : IsCompact (insert a₀ J) := hJ.insert _
  obtain ⟨a₁, ha₁⟩ := hJ'.exists_isLeast (insert_nonempty _ _)
  obtain ⟨a₂, ha₂⟩ := hJ'.exists_isGreatest (insert_nonempty _ _)
  have ht : t₀ < a₁ := by
    rcases mem_insert_iff.mp ha₁.1 with he | hm
    · exact he.symm ▸ ha₀
    · exact hJt hm
  obtain ⟨U, B', b', W', V₀, hU, hJU, hBt, hbt, hWt, hV₀, hbK, hWK, hV₀K,
      hB', hb', hW', hV₀'⟩ :=
    exists_temperate_graph_adjoint_coefficients_on_slab hr hrR ht (ha₂.2 ha₁.1)
      p hψ hV hH.contDiffOn hP (fun a _ ↦ hHne a) hw hd hK hb hW hP₀
  have hsu : tsupport u ⊆ U ×ˢ univ := by
    intro x hx
    have hmem := mem_insert_of_mem a₀ (hu hx).1
    exact ⟨hJU ⟨ha₁.2 hmem, ha₂.2 hmem⟩, mem_univ _⟩
  have hpot : EqOn (fun x : CT ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W' x)
      (fun x ↦ graphTrialOscillatorPotential p H P (F x) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (F x)) (U ×ˢ univ) := by
    intro x hx
    have ht' : x.1 ∈ U := hx.1
    change (H x.1)⁻¹ ^ 2 * V₀ x.1 + W' x = _
    have hfst : (F x).1 = x.1 := rfl
    simp only [hV₀' ht', hW' hx, graphTrialOscillatorPotential, Function.comp_apply,
      hfst, div_eq_mul_inv, inv_pow, mul_comm ((H x.1 ^ 2)⁻¹)]
  obtain ⟨hD, hQ⟩ :=
    scalar_adjoint_images_eq_of_eqOn_tsupport (hU.prod isOpen_univ) hsu c hB' hb' hpot
  have hestimate := scalarShiftedOperator_carrier_transport_sq_le_weighted_residual_schwartz
    hBt hbt hV₀ hWt (zero_le_one.trans hK) hbK hV₀K hWK hh hh₁ hδ c u hJ hJ₀ hu
  simpa only [H, B, b, Q, hD, hQ, Nat.cast_ofNat] using hestimate

end NLW
