module

public import NLW.Acoustic.GraphJoinSignedRapidLimit
public import NLW.Scalar.LogBandPhysicalDrift
public import NLW.Scalar.LevelRampSpacetime
public import NLW.Scalar.LevelGapTruncation

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import all NLW.Acoustic.GraphJoinSignedRapidLimit
import all NLW.Scalar.LevelPhysicalTests

/-! # Physical logarithmic-band commutator contributions -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace NLW

local notation "FT" => ℝ × Space

private def scaleWeylAmplitudeBounds {p : Space → Space → ℂ} {j : ℝ}
    (hp : WeylAmplitudeBounds p j) (c : ℝ) : WeylAmplitudeBounds (c • p) j where
  measurable := hp.measurable.const_smul c
  contDiff z := (hp.contDiff z).const_smul c
  C₀ := |c| * hp.C₀
  C₁ := |c| * hp.C₁
  C₂ := |c| * hp.C₂
  norm_le z x := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hp.norm_le z x) (abs_nonneg c)
  norm_fderiv_le z x := by
    rw [Pi.smul_apply, fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hp.norm_fderiv_le z x) (abs_nonneg c)
  norm_second_fderiv_le z x := by
    rw [Pi.smul_apply, fderiv_const_smul_field, fderiv_const_smul_field,
      Pi.smul_apply, ← Real.norm_eq_abs, mul_assoc]
    exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hp.norm_second_fderiv_le z x) (norm_nonneg c))

/-- Uniform Fourier budgets for the physical displacement root and the
unnormalized rapid numerator, on the same family of slices. -/
theorem exists_graph_join_logBand_root_rapid_budgets
    {I : Type*} {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (b : I → Fin 3 → Fin 3 → Space → ℝ) {M κ V₀ : ℝ}
    (hM : 0 < M) (hκ : 0 < κ) (hV₀ : 0 ≤ V₀)
    (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j))
    (hext : ∀ a i j y, y ∉ K → b a i j y = if i = j then 1 else 0)
    (hj : ∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (b a i j) y‖ ≤ M)
    (hell : ∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b a i j y * (ξ i * ξ j)) :
    ∃ A ≥ (0 : ℝ), ∃ S ≥ (0 : ℝ), ∀ a,
      (∀ z ξ, ‖graphJoinMetricSignedAmplitude (b a) false z ξ‖ ≤ A * japaneseBracket ξ) ∧
      ∀ v : ℝ, |v| ≤ V₀ → ∃ p : WeylAmplitudeBounds
        (fun z ξ ↦ ((v / 2 : ℝ) : ℂ) * graphJoinMetricSignedAmplitude (b a) true z ξ) (-1),
        p.C₀ ≤ S ∧ p.C₁ ≤ S ∧ p.C₂ ≤ S := by
  have h := exists_graph_join_metric_angular_amplitude_bounds b hK hy₀ hM hκ hb hext hj hell
  obtain ⟨A, hA, hroot⟩ := h false
  obtain ⟨S, hS, hinv⟩ := h true
  refine ⟨A, hA, (V₀ / 2) * S, by positivity, fun a ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨J, hJ, _, _⟩ := hroot a
    intro z ξ
    simpa only [hJ, Bool.false_eq_true, ite_false, Real.rpow_one] using J.norm_le z ξ
  · intro v hv
    have hi : ∃ J : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b a) true) (-1),
        J.C₀ = S ∧ J.C₁ = S ∧ J.C₂ = S := hinv a
    obtain ⟨J, h₀, h₁, h₂⟩ := hi
    let p : WeylAmplitudeBounds
        (fun z ξ ↦ ((v / 2 : ℝ) : ℂ) * graphJoinMetricSignedAmplitude (b a) true z ξ) (-1) :=
      scaleWeylAmplitudeBounds J (v / 2)
    have hs : |v / 2| * S ≤ (V₀ / 2) * S := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv (by norm_num)) hS
    refine ⟨p, ?_, ?_, ?_⟩
    · change |v / 2| * J.C₀ ≤ _
      rwa [h₀]
    · change |v / 2| * J.C₁ ≤ _
      rwa [h₁]
    · change |v / 2| * J.C₂ ≤ _
      rwa [h₂]

/-- In a pairing as in (8.21), with the ramp of the formal proof: separate the spatial and ramp
terms of the physical midpoint commutator before freezing either input. In particular the first ramp
derivative acts on the cutoff of the actual time derivative of `w`. -/
theorem physicalLevelOperator_ramped_midpoint_commutator
    {r A R lo hi c b : ℝ} {H : ℝ → ℝ}
    {B : Fin 3 → FT → ℝ} {g : Fin 3 → Fin 3 → FT → ℝ} {V w : FT → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hell : ∀ (z : FT) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (z : FT) :
    let e := levelPhysicalCoordinates
    let P := physicalLevelOperator B g V b
    let Q := levelMidpointHighCutoff r H g lo hi
    let θ := levelRamp A R
    let k₁ := physicalLevelWeylKernel (levelMidpointDiagonal r)
      (levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi))
    P (fun x ↦ θ x.1 * Q w x) z - θ z.1 * Q (P w) z =
      θ z.1 * (P (Q w) z - Q (P w) z) +
        (2 * deriv θ z.1) * (Q (physicalLevelTimeDerivative w) z - physicalLevelKernelTest k₁ w z +
          (∑ j, scalarSkewDirection (scalarSpatialDirection j) (B j ∘ e) (Q w ∘ e) (e.symm z)) +
          b * Q w z) + deriv (deriv θ) z.1 * Q w z := by
  intro e P Q θ k₁
  have he (x : ScalarCoordinates 3) : (e x).1 = x.1 := rfl
  have ht : (e.symm z).1 = z.1 := (he _).symm.trans (congrArg Prod.fst (e.apply_symm_apply z))
  have hr := scalarShiftedOperator_ramp_midpoint_commutator
    (r := r) (A := A) (R := R) (c := b) (V := V ∘ e) hH hHp hg hc hell hlo hhi hw hwc
    (fun j ↦ (hB j).comp e.contDiff) (e.symm z)
  have hr' : P (fun x ↦ θ x.1 * Q w x) z - θ z.1 * P (Q w) z =
        (2 * deriv θ z.1) * (Q (physicalLevelTimeDerivative w) z - physicalLevelKernelTest k₁ w z +
          (∑ j, scalarSkewDirection (scalarSpatialDirection j) (B j ∘ e) (Q w ∘ e) (e.symm z)) +
          b * Q w z) + deriv (deriv θ) z.1 * Q w z := by
    have hf (x : ScalarCoordinates 3) : (levelPhysicalCoordinates x).1 = x.1 := rfl
    dsimp only [e] at hr ht ⊢
    simpa only [e, P, Q, θ, k₁, physicalLevelOperator, Function.comp_def, hf, ht,
      ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul] using hr
  rw [add_assoc, ← hr']
  ring

private theorem rpow_le_inv_logBand_length {h N α : ℝ} (hh : 0 < h) (hN : 0 < N)
    (hNlog : N ≤ Real.log (1 / h)) (hα : 0 < α) : h ^ α ≤ α⁻¹ / N := by
  have hp : 0 < h ^ α := Real.rpow_pos_of_pos hh _
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, Real.log_rpow hh] at hl
  have he := mul_le_mul_of_nonneg_right hl hp.le
  rw [show ((h ^ α)⁻¹ - 1) * h ^ α = 1 - h ^ α by
    rw [sub_mul, inv_mul_cancel₀ hp.ne', one_mul]] at he
  apply (le_div_iff₀ hN).2
  apply (mul_le_mul_iff_right₀ hα).mp
  rw [mul_inv_cancel₀ hα.ne']
  calc
    α * (h ^ α * N) ≤ α * (h ^ α * Real.log (1 / h)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNlog hp.le) hα.le
    _ = -(α * Real.log h) * h ^ α := by rw [one_div, Real.log_inv]; ring
    _ ≤ 1 - h ^ α := he
    _ ≤ 1 := sub_le_self _ hp.le

/-- The full (uncut-drift) weighted commutator bound of the logarithmic bands
integrates with an inverse length, whenever the band length is no larger
than the reference log. The bound does not require a fixed lower bound on
any local carrier scale. -/
theorem norm_integral_logBand_full_weighted_drift_le_inv_length
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {τ : Measure ℝ} {u : ℝ → E} {D : ℝ → E →L[ℂ] E} {H : ℝ → ℝ} {h C N : ℝ}
    (hC : 0 ≤ C) (hh : 0 < h) (hN : 0 < N) (hNlog : N ≤ Real.log (1 / h))
    (hH : ∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ h)
    (hD : ∀ᵐ t ∂τ, ‖D t‖ ≤ C * H t ^ (1 - 2 / 100 : ℝ))
    (hu : Integrable (fun t ↦ ‖u t‖ ^ 2) τ)
    (hm : AEStronglyMeasurable (fun t ↦ (⟪u t, D t (u t)⟫_ℂ).re) τ) :
    ‖∫ t, (⟪u t, D t (u t)⟫_ℂ).re ∂τ‖ ≤
      (C * (1 - 2 / 100 : ℝ)⁻¹) / N * ∫ t, ‖u t‖ ^ 2 ∂τ := by
  have hb := rpow_le_inv_logBand_length hh hN hNlog
    (show 0 < (1 - 2 / 100 : ℝ) by norm_num)
  refine (norm_integral_logBand_weighted_drift_le hC hH hD hu hm).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC)
    (integral_nonneg fun _ ↦ sq_nonneg _)

/-- A real relative cutoff on a measurable time slab preserves the shift
adjoint relation and vanishes below the lower carrier threshold. -/
theorem graphJoinFixedLogBandAmplitude_properties
    {s : Set ℝ} (hs : MeasurableSet s) {H : ℝ → ℝ} (hH : Measurable H)
    {N a d : ℝ} (hN : 0 < N) (ha : 0 < a) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hχs : ∀ r ∉ Icc (Real.exp a) (Real.exp d), χ r = 0)
    {g : ℝ → Space → Space → ℂ}
    (hgm : Measurable (fun x : ℝ × Space × Space ↦ g x.1 x.2.1 x.2.2))
    (hgr : ∀ t z ξ, conj (g t (-z) ξ) = g t z ξ) :
    let q := graphJoinFixedLogBandAmplitude (fun _ ↦ s) χ (fun _ ↦ H)
      (fun _ _ ↦ N) (fun _ ↦ g) 0
    Measurable (fun x : ℝ × Space × Space ↦ q x.1 x.2.1 x.2.2) ∧
      (∀ t z ξ, conj (q t (-z) ξ) = q t z ξ) ∧
      (∀ t ∉ s, q t = 0) ∧
      (∀ t z ξ, H t * japaneseBracket ξ < N → q t z ξ = 0) := by
  intro q
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurable_fst hs)
      ((Complex.continuous_ofReal.measurable.comp (hχ.comp
        (((hH.comp measurable_fst).mul (lipschitzWith_japaneseBracket.continuous.measurable.comp
          measurable_snd.snd)).div_const N))).mul hgm) measurable_const
  · intro t z ξ
    by_cases ht : t ∈ s <;> simp [q, graphJoinFixedLogBandAmplitude, ht, hgr]
  · intro t ht
    funext z ξ
    simp [q, graphJoinFixedLogBandAmplitude, ht]
  · intro t z ξ hlt
    have hr : H t * japaneseBracket ξ / N < 1 :=
      (div_lt_iff₀ hN).2 (by rwa [one_mul])
    have he : 1 < Real.exp a := by simpa only [Real.exp_zero] using Real.exp_strictMono ha
    have hn : H t * japaneseBracket ξ / N ∉ Icc (Real.exp a) (Real.exp d) :=
      fun hm ↦ (not_le_of_gt (hr.trans he)) hm.1
    simp [q, graphJoinFixedLogBandAmplitude, hχs _ hn]

/-- The differentiated-test part of the physical ramp commutator costs
one inverse band length in squared norm if the ramp width squared is at
least the band length. The input norm here is that of the *cutoff time
velocity*, not a spatial bracket norm. -/
theorem exists_lpNorm_sq_ramp_midpoint_velocity_le_inv_length :
    ∃ C ≥ (0 : ℝ), ∀ {μ : Measure FT} {A R N r lo hi : ℝ} (_hR : 0 < R)
      (_ : 0 < N) (_ : N ≤ R ^ 2) {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → FT → ℝ} {w : FT → ℝ},
      let v := levelMidpointHighCutoff r H g lo hi (physicalLevelTimeDerivative w)
      MemLp v 2 μ →
      let f := fun z : FT ↦ (2 * deriv (levelRamp A R) z.1) * v z
      MemLp f 2 μ ∧ lpNorm f 2 μ ^ 2 ≤ C / N * lpNorm v 2 μ ^ 2 := by
  obtain ⟨M, hM, hderiv⟩ := level_ramp_deriv_bounds
  refine ⟨(2 * M) ^ 2, sq_nonneg _, ?_⟩
  intro μ A R N r lo hi hR hN hNR H g w v hv f
  have hf : AEStronglyMeasurable f μ :=
    (((measurable_deriv (levelRamp A R)).comp measurable_fst).const_mul 2).aestronglyMeasurable.mul
      hv.aestronglyMeasurable
  have hC : 0 ≤ 2 * M / R := by positivity
  have hb (z : FT) : ‖f z‖ ≤ ‖(2 * M / R) • v z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hC]
    change |2 * deriv (levelRamp A R) z.1 * v z| ≤ _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hderiv A R z.1 hR).1 (by norm_num)) (abs_nonneg _)
  have hv' := hv.const_smul (2 * M / R)
  have hle := lpNorm_mono_real hv'.norm hb
  rw [lpNorm_norm hv'.aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC] at hle
  refine ⟨hv'.mono hf (.of_forall hb), (pow_le_pow_left₀ lpNorm_nonneg hle 2).trans ?_⟩
  rw [mul_pow, div_pow]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (sq_nonneg _) hN hNR) (sq_nonneg _)

/-- A first absolute moment of the scaled spatial kernel controls the
commutator with the full potential. A purely temporal part may be arbitrarily
large: only the Lipschitz variation within the slice is used. -/
theorem lpNorm_physicalLevelKernelTest_potential_commutator_le
    {k : FT × Space → ℝ} {w V : FT → ℝ} (hk : Continuous k)
    (hw : Continuous w) (hwc : HasCompactSupport w) (hV : Continuous V)
    {a H L : ℝ} (hH : 0 < H) (hL : 0 ≤ L)
    (hLip : ∀ x y : Space, |V (a, x) - V (a, y)| ≤ L * ‖x - y‖)
    {W : Space → ℝ} (hW : ∀ z, 0 ≤ W z) (hWi : Integrable (fun z ↦ ‖z‖ * W z))
    (hdom : ∀ x y : Space, ‖k ((a, x), y)‖ ≤ (H ^ 3)⁻¹ * W (H⁻¹ • (x - y)))
    (hu : MemLp (fun y ↦ (w (a, y) : ℂ)) 2 volume) :
    let f := fun x ↦ ((V (a, x) * physicalLevelKernelTest k w (a, x) -
      physicalLevelKernelTest k (V * w) (a, x) : ℝ) : ℂ)
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤
      (L * H * ∫ z : Space, ‖z‖ * W z) * lpNorm (fun y ↦ (w (a, y) : ℂ)) 2 volume := by
  intro f
  let m (z : Space) := ‖z‖ * W z
  let B (z : Space) := (L * H * (H ^ 3)⁻¹) * m (H⁻¹ • z)
  let K (x z : Space) : ℂ :=
    ((V (a, x) - V (a, x - z)) * k ((a, x), x - z) * w (a, x - z) : ℝ)
  have hB : Integrable B := (hWi.comp_smul (inv_ne_zero hH.ne')).const_mul _
  have hK : Continuous (Function.uncurry K) := by
    dsimp only [Function.uncurry, K]
    fun_prop
  have hb (x z : Space) : ‖K x z‖ ≤ B z * ‖(w (a, x - z) : ℂ)‖ := by
    have hnorm : H * ‖H⁻¹ • z‖ = ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le), ← mul_assoc,
        mul_inv_cancel₀ hH.ne', one_mul]
    have hv := hLip x (x - z)
    have hk' := hdom x (x - z)
    rw [sub_sub_cancel] at hv hk'
    simp only [K, Complex.norm_real, norm_mul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      _ ≤ (L * ‖z‖) * ((H ^ 3)⁻¹ * W (H⁻¹ • z)) :=
        mul_le_mul hv hk' (abs_nonneg _) (mul_nonneg hL (norm_nonneg _))
      _ = B z := by
        dsimp only [B, m]
        rw [← hnorm]
        ring
  obtain ⟨_, hf, hn⟩ := memLp_integral_of_norm_le_shift hK.aestronglyMeasurable hB
    (.of_forall fun z ↦ by dsimp only [B, m]; positivity [hW (H⁻¹ • z)])
    hu (.of_forall fun x ↦ .of_forall (hb x))
  have he : (fun x ↦ ∫ z, K x z) = f := by
    funext x
    dsimp only [f]
    rw [physicalLevelKernelTest_potential_commutator hk hw hwc hV (a, x),
      ← integral_complex_ofReal]
    exact integral_sub_left_eq_self
      (fun y ↦ (((V (a, x) - V (a, y)) * k ((a, x), y) * w (a, y) : ℝ) : ℂ)) volume x
  have hmass : ∫ z, B z = L * H * ∫ z : Space, m z := by
    unfold B
    rw [integral_const_mul, Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg hH.le 3), smul_eq_mul]
    field_simp [hH.ne']
  rw [he, hmass] at hn
  exact ⟨he ▸ hf, hn⟩

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The two unretained drift products, combined by the adjoint relation,
have an inverse band-length bound even after division by the carrier scale.
The representative is for the midpoint product, not a new cutoff error. -/
theorem exists_logBand_divided_drift_tail_inv_length
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a c R Q A : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    ∃ C ≥ (0 : ℝ), ∀ {H N : ℝ} {U : Set Space} {q d : Space → Space → ℂ} {χ : Space → ℝ},
      0 < H → H ≤ 1 → 0 < N → N ≤ Real.log (1 / H) →
      Measurable (Function.uncurry q) → Measurable (Function.uncurry d) →
      Measurable χ → (∀ z, χ z ∈ Icc (0 : ℝ) 1) →
      (∀ l x, ‖q l x‖ ≤ Q * H ^ (-(1 / 100 : ℝ))) →
      (∀ l x, ‖d l x‖ ≤ A * (1 + ‖H • x‖)) →
      (∀ l x, q l x ≠ 0 → H • x ∈ U) →
      (∀ z ∈ U, ‖z‖ ≤ R * (1 + Real.log (1 / H) / a)) →
      (∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖) →
      ∃ E : L² →L[ℂ] L²,
        (∀ u : L², E u =ᵐ[volume] weylPairIntegral μ ν
          (fun p y ↦ weylComposeAmplitude q
            (fun l x ↦ ((1 - χ (H • x) : ℝ) : ℂ) * d l x) p.1 p.2 y) u) ∧
        ∀ u : L², ‖⟪u, (H⁻¹ • (E.adjoint + E)) u⟫_ℂ‖ ≤ C / N * ‖u‖ ^ 2 := by
  obtain ⟨C₀, hC₀, htail⟩ := exists_logBand_divided_drift_tail_bound ha hc hR hQ hA hμ hν
  let α : ℝ := 1 - 2 / 100
  have hα : 0 < α := by norm_num [α]
  refine ⟨C₀ * α⁻¹, mul_nonneg hC₀ (inv_nonneg.mpr hα.le), ?_⟩
  intro H N U q d χ hH hH₁ hN hNlog hqm hdm hχm hχ hq hd hs hU hsep
  obtain ⟨E, hE, he, _⟩ := htail hH hH₁ hqm hdm hχm hχ hq hd hs hU hsep
  have hbound : ‖H⁻¹ • (E.adjoint + E)‖ ≤ (C₀ * α⁻¹) / N :=
    he.trans ((mul_le_mul_of_nonneg_left (rpow_le_inv_logBand_length hH hN hNlog hα) hC₀).trans_eq
      (mul_div_assoc _ _ _).symm)
  refine ⟨E, hE, fun u ↦ ?_⟩
  calc
    _ ≤ ‖u‖ * ‖(H⁻¹ • (E.adjoint + E)) u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * ((C₀ * α⁻¹ / N) * ‖u‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((H⁻¹ • (E.adjoint + E)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
    _ = _ := by ring

end NLW
