module

public import NLW.Acoustic.GraphJoinRealizedSigned
public import NLW.Scalar.GraphMetricGradientSaturation

import all NLW.Scalar.GraphMetricGradientSaturation
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.HighSignedGenerator
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.LevelPhysicalTests
import NLW.Scalar.WeylGradientMeasure
import NLW.Scalar.LevelAdjointNormComparison

/-! # Variable-metric displacement of the realized large-shift obstruction -/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal FourierTransform Topology ComplexOrder ComplexConjugate

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "N₂" => scalarL2Norm

private theorem graph_join_metric_quadratic_nonneg (b : Fin 3 → Fin 3 → Space → ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j y * (ξ i * ξ j)) :
    ∀ y ξ, 0 ≤ graphMetricQuadratic b y ξ := fun y ξ ↦
  mul_nonneg (sq_nonneg _) ((mul_nonneg hκ (sq_nonneg _)).trans (hell y ξ))

/-- The translated metric on a rebased carrier is the evaluation of the original
frozen profile at the new scale. -/
theorem graph_join_signed_metric_evaluated
    {h δ s : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (B : Fin 3 → ST → ℝ) (d : Fin 3 → Fin 3 → ST → ℝ) (W : ST → ℝ) (V : ℝ → ℝ)
    (Ω : Fin 2 → ℝ) (ε : ℝ) (θ : Fin 2 → AddCircle (2 * Real.pi))
    (a : ℝ) (y : Space) (i j : Fin 3) :
    (graphJoinFrozenProfiles δ h B d W V).b δ Ω ε (carrierScale h δ s) θ i j
      (levelPhysicalCoordinates.symm (a, y)) = d i j (a + s, y) := by
  have hk : 0 < carrierScale h δ s := mul_pos hh (Real.exp_pos _)
  have hs : Real.log (h / carrierScale h δ s) / δ = s := by
    calc
      Real.log (h / carrierScale h δ s) / δ =
          (Real.log h - (Real.log h + -δ * s)) / δ := by
        rw [carrierScale, Real.log_div hh.ne' (mul_ne_zero hh.ne' (Real.exp_ne_zero _)),
          Real.log_mul hh.ne' (Real.exp_ne_zero _), Real.log_exp]
      _ = s := by field_simp; ring
  simpa only [levelPhysicalCoordinates.apply_symm_apply, hs, Prod.mk_add_mk, add_zero] using
    (graph_join_frozen_profiles_translate (B := B) (d := d) (W := W) (V := V)
      Ω ε θ hh hk hδ.ne').2.1 (levelPhysicalCoordinates.symm (a, y)) i j

/-- The Weyl amplitude for the physical metric root and its reciprocal
in angular covectors. -/
@[expose] def graphJoinMetricSignedAmplitude
    (b : Fin 3 → Fin 3 → Space → ℝ) (reciprocal : Bool) (z ξ : Space) : ℂ :=
  let m (q : ℝ) : ℂ := if reciprocal then (q : ℂ)⁻¹ else q
  let c (ξ : Space) := (2 * Real.pi : ℝ)⁻¹ • ξ
  highSignedShiftAmplitude (fun ξ ↦ m (graphMetricExteriorRoot (c ξ)))
    (fun y ξ ↦ m (graphMetricRoot b y (c ξ)) - m (graphMetricExteriorRoot (c ξ))) z ξ

/-- The angular root and reciprocal synthesize exactly and multiply to one
pointwise on phase space. -/
theorem graph_join_metric_signed_symbol
    (b : Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hext : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j y * (ξ i * ξ j))
    (y ξ : Space) :
    let root := (graphMetricRoot b y ((2 * Real.pi : ℝ)⁻¹ • ξ) : ℂ)
    (∀ q, Integrable (fun z ↦ graphJoinMetricSignedAmplitude b q z ξ) highSignedShiftMeasure ∧
      weylShiftSymbol highSignedShiftMeasure (graphJoinMetricSignedAmplitude b q) y ξ =
        if q then root⁻¹ else root) ∧
    weylShiftSymbol highSignedShiftMeasure (graphJoinMetricSignedAmplitude b false) y ξ *
      weylShiftSymbol highSignedShiftMeasure (graphJoinMetricSignedAmplitude b true) y ξ = 1 := by
  let c := (2 * Real.pi : ℝ)⁻¹ • ξ
  let root (x : Space) : ℂ := ↑(graphMetricRoot b x c)
  let p : ℂ := ↑(graphMetricExteriorRoot c)
  have hroot (x : Space) : root x ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (graph_join_metric_quadratic_nonneg b hκ hell x c))).ne'
  have hdiff : ContDiff ℝ ∞ root := Complex.ofRealCLM.contDiff.comp
    ((contDiff_graphMetricRoot b hb (graph_join_metric_quadratic_nonneg b hκ hell)).comp
      (contDiff_id.prodMk contDiff_const))
  have he (x : Space) (hx : x ∉ K) : root x = p := by
    have hsum : (∑ i, ∑ j, b i j x * (c i * c j)) = ∑ i : Fin 3, (c i) ^ 2 := by
      simp [hext _ _ _ hx, ite_mul, pow_two]
    change (graphMetricRoot b x c : ℂ) = (graphMetricExteriorRoot c : ℂ)
    simp only [graphMetricRoot, graphMetricExteriorRoot, graphMetricQuadratic, hsum]
  have hcompact (f : ℂ → ℂ) :
      HasCompactSupport (fun x ↦ f (root x) - f p) := by
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun {x} hx ↦ by by_contra hnx; exact hx (show f (root x) - f p = 0 by rw [he x hnx, sub_self])) hK.isClosed)
  let A := graphJoinMetricSignedAmplitude b
  have hs (q : Bool) : Integrable (fun z ↦ A q z ξ) highSignedShiftMeasure ∧
      weylShiftSymbol highSignedShiftMeasure (A q) y ξ = if q then (root y)⁻¹ else root y := by
    cases q with
    | false =>
      unfold A graphJoinMetricSignedAmplitude
      simpa [A, graphJoinMetricSignedAmplitude, root, p, c] using
        (weylShiftSymbol_highSignedShiftAmplitude
          (a := fun x η ↦ (graphMetricRoot b x ((2 * Real.pi : ℝ)⁻¹ • η) : ℂ) -
            (graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • η) : ℂ))
          (fun η ↦ (graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • η) : ℂ)) y ξ
          ((hdiff.sub contDiff_const).of_le (by simp)) (hcompact id))
    | true =>
      unfold A graphJoinMetricSignedAmplitude
      simpa [A, graphJoinMetricSignedAmplitude, root, p, c] using
        (weylShiftSymbol_highSignedShiftAmplitude
          (a := fun x η ↦ (graphMetricRoot b x ((2 * Real.pi : ℝ)⁻¹ • η) : ℂ)⁻¹ -
            (graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • η) : ℂ)⁻¹)
          (fun η ↦ (graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • η) : ℂ)⁻¹) y ξ
          (((hdiff.inv hroot).sub contDiff_const).of_le (by simp)) (hcompact Inv.inv))
  refine ⟨hs, ?_⟩
  rw [(hs false).2, (hs true).2]
  exact mul_inv_cancel₀ (hroot y)

/-- A uniformly elliptic compact family of metric slices has a single
order-one Weyl amplitude bound. -/
theorem exists_graph_join_metric_root_amplitude_bounds
    {I : Type*} (b : I → Fin 3 → Fin 3 → Space → ℝ)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j))
    (hext : ∀ a i j y, y ∉ K → b a i j y = if i = j then 1 else 0)
    (hj : ∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (b a i j) y‖ ≤ B)
    (hell : ∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b a i j y * (ξ i * ξ j)) :
    ∃ C ≥ (0 : ℝ), ∀ a,
      ∃ H : WeylAmplitudeBounds
        (fun z ξ ↦ graphMetricRootShift (b a) z ξ / (graphMetricShiftWeight z : ℂ)) 1,
        H.C₀ = C ∧ H.C₁ = C ∧ H.C₂ = C := by
  obtain ⟨C, hC, hjet⟩ := exists_graphMetricRoot_normalized_joint_jet_bound b hB hκ
    (fun a i j ↦ (hb a i j).of_le (by simp)) hj hell
  obtain ⟨A, hA, hshift⟩ := exists_highSignedShiftAmplitude_bounds hK
  refine ⟨A * (2 * C), mul_nonneg hA (by positivity), fun a ↦ ?_⟩
  let F (y ξ : Space) : ℂ := ↑(graphMetricRoot (b a) y ξ)
  have hroot : ContDiff ℝ ∞ (fun p : Space × Space ↦ graphMetricRoot (b a) p.1 p.2) :=
    contDiff_graphMetricRoot (b a) (hb a)
      (graph_join_metric_quadratic_nonneg (b a) hκ.le (hell a))
  have hF : ContDiff ℝ ∞ (fun p : Space × Space ↦ F p.1 p.2) :=
    Complex.ofRealCLM.contDiff.comp hroot
  refine graphMetric_amplitude_bounds_of_slice_jets (b a) (hext a) hC hshift hK.isClosed hy₀ hF
    (fun n hn y ξ ↦ ?_)
  let J := japaneseBracket ξ
  have hJ : 0 < J := japaneseBracket_pos ξ
  have hcancel : J • (J⁻¹ • ξ) = ξ := smul_inv_smul₀ hJ.ne' ξ
  have hComplex (l : ℕ) (_ : n ≤ l) (hl : l ≤ n + 2) :
      ‖iteratedFDeriv ℝ l (fun p : Space × Space ↦ F p.1 (J • p.2))
        (y, J⁻¹ • ξ)‖ ≤ C * J := by
    let f (p : Space × Space) := graphMetricRoot (b a) p.1 (J • p.2)
    change ‖iteratedFDeriv ℝ l (Complex.ofRealLI ∘ f) (y, J⁻¹ • ξ)‖ ≤ _
    have hf : ContDiff ℝ ∞ f :=
      hroot.comp (contDiff_fst.prodMk ((contDiff_const (c := J)).fun_smul contDiff_snd))
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
    exact hjet a y ξ l (by omega)
  obtain ⟨h₀, h₁, h₂⟩ := high_riccati_physical_slice_jet_bounds hF hJ n y (J⁻¹ • ξ) hComplex
  simp only [hcancel, Real.rpow_neg_one] at h₀ h₁ h₂
  have he₁ : C * J * J⁻¹ = C := by rw [mul_assoc, mul_inv_cancel₀ hJ.ne', mul_one]
  have he₂ : C * J * J ^ (-2 : ℝ) = C * J⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hJ.le, Real.rpow_natCast]
    field_simp [hJ.ne']
  rw [he₁] at h₁
  rw [he₂] at h₂
  exact ⟨h₀, h₁, h₂⟩


private theorem exists_graph_join_metric_entry_envelope
    {I : Type*} (b : I → Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    {B : ℝ} (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j))
    (hj : ∀ a i j n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (b a i j) y‖ ≤ B)
    (hext : ∀ a i j y, y ∉ K → b a i j y = if i = j then 1 else 0) :
    ∃ A : Space → ℝ,
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 : ℕ)) (volume + Measure.dirac 0) ∧
      ∀ a z i j, ‖graphMetricEntryShift (b a) i j z‖ ≤ A z := by
  let A₀ := max 1 (compactFourierDecayConstant 4 K * (B + 1))
  let A (z : Space) := A₀ * japaneseBracket z ^ (-8 : ℤ)
  have hA₀ : 0 ≤ A₀ := zero_le_one.trans (le_max_left _ _)
  have hA (z : Space) : 0 ≤ A z :=
    mul_nonneg hA₀ (zpow_nonneg (japaneseBracket_pos _).le _)
  have hAm : Continuous A := continuous_const.mul
    (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
      (fun z ↦ Or.inl (japaneseBracket_pos z).ne'))
  refine ⟨A, Integrable.add_measure ?_ (integrable_dirac eNorm_lt_top), ?_⟩
  · refine (integrable_japaneseBracket_neg_four.const_mul (4 * A₀)).mono'
      ((hAm.mul ((continuous_const.add continuous_norm).pow 2)).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hA z) (sq_nonneg _))]
    have hbr : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
      rw [two_mul]
      exact add_le_add (one_le_japaneseBracket z) (norm_le_japaneseBracket z)
    calc
      _ ≤ A z * (2 * japaneseBracket z) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbr _) (hA z)
      _ = (4 * A₀) * japaneseBracket z ^ (-6 : ℤ) := by
        have hp := (japaneseBracket_pos z).ne'
        dsimp only [A]
        rw [mul_pow, ← zpow_natCast (japaneseBracket z) 2]
        calc
          _ = (4 * A₀) * (japaneseBracket z ^ (-8 : ℤ) * japaneseBracket z ^ (2 : ℤ)) := by
            norm_num
            ring
          _ = _ := by rw [← zpow_add₀ hp]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by norm_num)) (by positivity)
  · intro a z i j
    let δ : ℝ := if i = j then 1 else 0
    have hδ : ‖δ‖ ≤ 1 := by dsimp [δ]; split <;> simp
    let g (x : Space) : ℂ := ↑(b a i j x - δ)
    have hg : ContDiff ℝ 8 g := Complex.ofRealCLM.contDiff.comp
      (((hb a i j).of_le (by simp : (8 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).sub contDiff_const)
    have hgK : tsupport g ⊆ K := by
      apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra hn
      have he : b a i j x = δ := hext a i j x hn
      exact hx (by change (↑(b a i j x - δ) : ℂ) = 0; rw [he, sub_self, Complex.ofReal_zero])
    have hjet (l : ℕ) (hl : l ≤ 8) (x : Space) : ‖iteratedFDeriv ℝ l g x‖ ≤ B + 1 := by
      change ‖iteratedFDeriv ℝ l (Complex.ofRealLI ∘ fun x ↦ b a i j x - δ) x‖ ≤ _
      rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
        (((hb a i j).sub (contDiff_const (c := δ))).contDiffAt) (by simp)]
      cases l with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        have hx := hj a i j 0 (by decide) x
        rw [norm_iteratedFDeriv_zero] at hx
        exact (norm_sub_le _ _).trans (add_le_add hx hδ)
      | succ l =>
        rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le l))]
        exact (hj a i j _ hl x).trans (le_add_of_nonneg_right zero_le_one)
    change ‖graphMetricEntryShift (b a) i j z‖ ≤ A z
    by_cases hz : z = 0
    · subst z
      change ‖(if (0 : Space) = 0 then (δ : ℂ) else 𝓕 g 0)‖ ≤ A 0
      simpa only [ite_true, Complex.norm_real, A, japaneseBracket, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one, one_zpow, mul_one]
        using hδ.trans (le_max_left 1 (compactFourierDecayConstant 4 K * (B + 1)))
    · have hd := norm_fourier_le_compact_derivative_bound (n := 4) hK hg hgK hjet z
      change ‖(if z = 0 then (δ : ℂ) else 𝓕 g z)‖ ≤ A z
      rw [ite_eq_right hz]
      exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (zpow_nonneg (japaneseBracket_pos _).le _))

/-- The quantized root has the actual metric energy up to a zeroth-order
error with a single constant over all members of the family. -/
theorem exists_graph_join_metric_root_energy_comparison
    {I : Type*} (b : I → Fin 3 → Fin 3 → Space → ℝ)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j))
    (hext : ∀ a i j y, y ∉ K → b a i j y = if i = j then 1 else 0)
    (hs : ∀ a i j y, b a i j y = b a j i y)
    (hj : ∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (b a i j) y‖ ≤ B)
    (hell : ∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b a i j y * (ξ i * ξ j)) :
    ∃ C ≥ (0 : ℝ), ∀ a (f : SchwartzMap Space ℂ),
      let e := EuclideanSpace.basisFun (Fin 3) ℝ
      let W := weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift (b a))
        (𝓕 f : SchwartzMap Space ℂ)
      ‖(lpNorm W 2 volume ^ 2 : ℝ) -
        ((lpNorm f 2 volume ^ 2 : ℝ) + ∫ y, ∑ i, ∑ j,
          (b a i j y : ℂ) * fderiv ℝ f y (e i) * conj (fderiv ℝ f y (e j)))‖ ≤
        C * lpNorm f 2 volume ^ 2 := by
  obtain ⟨D, _, hD⟩ := exists_graph_join_metric_root_amplitude_bounds b hK hy₀
    hB hκ hb hext hj hell
  obtain ⟨A, hAi, hA⟩ := exists_graph_join_metric_entry_envelope b hK hb
    (fun a i j n hn ↦ hj a i j n (by omega)) hext
  let C := (((D * D + D * D) / 8 + D * D / 4) *
    (∫ z, weylPairMoment 0 0 z ∂graphMetricShiftMeasure) ^ 2) +
    (∫ z : Space, (1 / 4 : ℝ) * (((2 * Real.pi) ^ 2 * 9 * A z) * ‖z‖ ^ 2)
      ∂(volume + Measure.dirac 0))
  refine ⟨max 0 C, le_max_left _ _, fun a f ↦ ?_⟩
  obtain ⟨hq, h₀, h₁, h₂⟩ := hD a
  have h := norm_graphMetric_weyl_square_sub_physical_energy_le (b a) hK
    (fun i j ↦ (hb a i j).of_le (by simp)) (hext a) (hs a)
    (fun y ξ ↦ add_pos_of_pos_of_nonneg zero_lt_one
      (graph_join_metric_quadratic_nonneg (b a) hκ.le (hell a) y ξ)) hq (hA a) hAi f
  dsimp only at h
  rw [h₀, h₁, h₂, lpNorm_fourier_schwartz_graphMetric f] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (sq_nonneg _))


/-- Time integration of the uniform slice comparison for varying metric
families and arbitrary compact tests. -/
theorem exists_graph_join_metric_displacement_energy_comparison
    {I : Type*} (g : I → ℝ → Fin 3 → Fin 3 → Space → ℝ)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hg : ∀ i a j k, ContDiff ℝ ∞ (g i a j k))
    (hgm : ∀ i j k, Measurable (fun p : ST ↦ g i p.1 j k p.2))
    (hext : ∀ i a j k y, y ∉ K → g i a j k y = if j = k then 1 else 0)
    (hs : ∀ i a j k y, g i a j k y = g i a k j y)
    (hj : ∀ i a j k n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g i a j k) y‖ ≤ B)
    (hell : ∀ i a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g i a j k y * (ξ j * ξ k)) :
    ∃ C ≥ (0 : ℝ), ∀ {μ : Measure ℝ} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
      (i : I) {u : ST → ℂ}, ContDiff ℝ ∞ u → HasCompactSupport u →
      let b := g i
      ‖(↑(∫ a, lpNorm (fun ξ ↦ graphMetricDisplacement b u (a, ξ)) 2 volume ^ 2 ∂μ) : ℂ) -
        ((lpNorm u 2 (μ.prod volume) ^ 2 : ℝ) +
          ∫ p, graphMetricGradientDensity b u p ∂(μ.prod volume))‖ ≤
        C * lpNorm u 2 (μ.prod volume) ^ 2 := by
  obtain ⟨C, hC, hslice⟩ := exists_graph_join_metric_root_energy_comparison
    (fun p : I × ℝ ↦ g p.1 p.2) hK hy₀ hB hκ
    (fun p ↦ hg p.1 p.2) (fun p ↦ hext p.1 p.2) (fun p ↦ hs p.1 p.2)
    (fun p ↦ hj p.1 p.2) (fun p ↦ hell p.1 p.2)
  refine ⟨C, hC, ?_⟩
  intro μ _ _ i u hu huc b
  let := isFiniteMeasureOnCompacts_graphMetric_prod μ
  have hb (j k : Fin 3) : Measurable (fun p : ST ↦ b p.1 j k p.2) := hgm i j k
  have hB₀ : ∀ᵐ a ∂μ, ∀ y j k, ‖b a j k y‖ ≤ B := .of_forall fun a y j k ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hj i a j k 0 (by decide) y
  let D (a : ℝ) := lpNorm (fun ξ ↦ graphMetricDisplacement b u (a, ξ)) 2 volume ^ 2
  let M (a : ℝ) := ∫ y, ‖u (a, y)‖ ^ 2
  let E (a : ℝ) := (M a : ℂ) + ∫ y, graphMetricGradientDensity b u (a, y)
  have hDmeas : Measurable D :=
    (measurable_lpNorm_slice (f := fun a ξ ↦ graphMetricDisplacement b u (a, ξ))
      (measurable_graphMetricDisplacement b hb hu.continuous.measurable) 2).pow_const 2
  have hmass : Integrable (fun p : ST ↦ ‖u p‖ ^ 2) (μ.prod volume) :=
    (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq_norm_graphMetric huc)
  have hM : Integrable M μ := hmass.integral_prod_left
  have hgrad := integrable_graphMetricGradientDensity b hb hB₀ hu huc
  have hE : Integrable E μ := hM.ofReal.add hgrad.integral_prod_left
  have hbound : ∀ᵐ a ∂μ, ‖(D a : ℂ) - E a‖ ≤ C * M a := by
    apply Filter.Eventually.of_forall
    intro a
    let f := (hasCompactSupport_graphMetric_test_slice huc a).toSchwartzMap
      (hu.comp (contDiff_const.prodMk contDiff_id))
    have hf (y : Space) : f y = u (a, y) := rfl
    have hgrad (y : Space) (v : Space) :
        fderiv ℝ f y v = fderiv ℝ u (a, y) (0, v) := by
      let L := ContinuousLinearMap.inr ℝ ℝ Space
      have hL : HasFDerivAt (fun y : Space ↦ (a, y)) L y :=
        (hasFDerivAt_const a y).prodMk (hasFDerivAt_id y)
      exact congrArg (fun T : Space →L[ℝ] ℂ ↦ T v)
        (((hu.differentiable (by simp) (a, y)).hasFDerivAt.comp y hL).fderiv)
    have h := hslice (i, a) f
    have hM₀ : lpNorm f 2 volume ^ 2 = M a := by
      rw [lpNorm_two_sq_graphMetric f.continuous.aestronglyMeasurable]
      rfl
    dsimp only at h
    rw [hM₀] at h
    simp only [hgrad] at h
    exact h
  have hDint : Integrable D μ := by
    refine ((hM.const_mul C).add hE.norm).mono' hDmeas.aestronglyMeasurable ?_
    filter_upwards [hbound] with a ha
    change ‖D a‖ ≤ C * M a + ‖E a‖
    rw [← Complex.norm_real, ← sub_add_cancel (↑(D a) : ℂ) (E a)]
    exact (norm_add_le _ _).trans (add_le_add ha le_rfl)
  have h := norm_integral_sub_le_of_slice_mass hDint.ofReal hE hM hbound
  have hm : (∫ a, M a ∂μ) = lpNorm u 2 (μ.prod volume) ^ 2 := by
    rw [lpNorm_two_sq_graphMetric hu.continuous.aestronglyMeasurable, integral_prod _ hmass]
  have hDc : (∫ a, (D a : ℂ) ∂μ) = ↑(∫ a, D a ∂μ) :=
    integral_complex_ofReal (μ := μ) (f := D)
  have hMc : (∫ a, (M a : ℂ) ∂μ) = ↑(∫ a, M a ∂μ) :=
    integral_complex_ofReal (μ := μ) (f := M)
  have hEc : (∫ a, E a ∂μ) =
      (∫ a, (M a : ℂ) ∂μ) + ∫ p, graphMetricGradientDensity b u p ∂(μ.prod volume) := by
    change (∫ a, (M a : ℂ) + (∫ y : Space, graphMetricGradientDensity b u (a, y)) ∂μ) = _
    calc
      _ = (∫ a, (M a : ℂ) ∂μ) +
          ∫ a, (∫ y : Space, graphMetricGradientDensity b u (a, y)) ∂μ :=
        integral_add (hM.ofReal : Integrable (fun a ↦ (M a : ℂ)) μ) hgrad.integral_prod_left
      _ = _ := congrArg (fun z : ℂ ↦ (∫ a, (M a : ℂ) ∂μ) + z) (integral_prod _ hgrad).symm
  change ‖(↑(∫ a, D a ∂μ) : ℂ) - ((lpNorm u 2 (μ.prod volume) ^ 2 : ℝ) +
    ∫ p, graphMetricGradientDensity b u p ∂(μ.prod volume))‖ ≤ C * lpNorm u 2 (μ.prod volume) ^ 2
  rw [← hDc, ← hm, ← hMc, ← hEc]

  exact h

/-- Evaluation of the actual realized metric gives one uniform ellipticity
constant and one spatial jet bound, on the whole time axis. -/
theorem exists_graph_join_realized_rebased_metric_data
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space)
    (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η r₀ : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ}
    {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave t₀ h₀ b μ)
    (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hw : 0 < w) (hε : 0 < ε) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let g (h s a : ℝ) (i j : Fin 3) (y : Space) :=
      graphGlobalMatrix t₀ η hr₀ hr₀r (ψ h) i j (a + s, y)
    let K := tsupport (graphSourceCutoff hr₀ hr₀r)
    ∃ (κ B : ℝ), 0 < κ ∧ 0 < B ∧ IsCompact K ∧ (∃ y₀, y₀ ∉ K) ∧
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s,
      (∀ a i j, ContDiff ℝ ∞ (g h s a i j)) ∧
      (∀ i j, Measurable (fun q : ST ↦ g h s q.1 i j q.2)) ∧
      (∀ a i j y, y ∉ K → g h s a i j y = if i = j then 1 else 0) ∧
      (∀ a i j y, g h s a i j y = g h s a j i y) ∧
      (∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g h s a i j) y‖ ≤ B) ∧
      (∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g h s a i j y * (ξ i * ξ j)) := by
  intro L Bext Fext ψ g K
  rcases hData with ⟨hPC, _, _, _, _, _, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, hU200, hU200bd, _, _, hangle, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hrealize⟩
  let hscale (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) h₀) := (hrealize h hh).2.1
  obtain ⟨κ, hκ, B, hB, hmet⟩ := exists_graph_trial_uniform_metric_bounds rate L
    hη hr₀ hr₀r (half_pos hw) (half_pos hε) hscale hG103 hG103bd
  let y₀ := (r + 1) • (EuclideanSpace.basisFun (Fin 3) ℝ 0)
  have hy₀ : y₀ ∉ K := by
    intro hy
    have h := mem_ball_zero_iff.mp ((graph_source_cutoff_spec hr₀ hr₀r).2.2.1 hy)
    have hr : 0 < r := hr₀.trans hr₀r
    rw [show ‖y₀‖ = r + 1 by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), OrthonormalBasis.norm_eq_one, mul_one]] at h
    linarith only [h]
  refine ⟨κ, B, hκ, zero_lt_one.trans_le hB, (graph_source_cutoff_spec hr₀ hr₀r).2.1,
    ⟨y₀, hy₀⟩, fun h hh s ↦ ?_⟩
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _, _⟩ := hrealize h hh
  obtain ⟨_, hdm, hsym, hell, _, _, _, hjet⟩ :=
    hmet h hh graph hrad hmin.ge hgap.ge hψ
  have hψeq : graph.ψ = ψ h := hψ
  rw [hψeq] at hdm hsym hell hjet
  refine ⟨fun a i j ↦ (hdm i j).comp (contDiff_const.prodMk contDiff_id),
    fun i j ↦ ((hdm i j).continuous.comp (by fun_prop :
      Continuous (fun q : ST ↦ (q.1 + s, q.2)))).measurable, ?_,
    fun a i j y ↦ hsym (a + s, y) i j, ?_, fun a y ξ ↦ (hell (a + s, y) ξ).1⟩
  · intro a i j y hy
    exact (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hr₀ hr₀r
      p (ψ h) (fun _ ↦ 0) (sourceScheduleScale h δ) (fun _ ↦ 0)
      (z := (a + s, y)) hy).2.1 i j
  · intro a i j n hn y
    exact hjet n 0 (by omega) i j (a + s) y

local notation "ν" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

private theorem graph_join_metric_bracket_eq {u : CT → ℂ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    graphMetricBracketEnergy volume (fun p : ST ↦ u (levelPhysicalCoordinates.symm p)) =
      adjointBracketNorm u ^ 2 := by
  have hν : (volume : Measure ST) = ν := Measure.volume_eq_prod ℝ Space
  let Z (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier u z
  have hbr : Continuous (fun z : ST ↦ scalarBracketFrequency z.2) := by
    unfold scalarBracketFrequency
    fun_prop
  have hm : Measurable Z := hbr.measurable.smul (measurable_scalarSpatialFourier hu.continuous)
  have hp : MemLp Z 2 ν := hν ▸ (scalarBracketFrequency_plancherel hu hc).1
  change graphMetricBracketEnergy volume (u ∘ levelPhysicalCoordinates.symm) = scalarL2Norm Z ^ 2
  rw [scalarL2Norm_eq_lpNorm hm.aestronglyMeasurable, hν,
    lpNorm_sq_eq_integral hm.aestronglyMeasurable,
    integral_prod _ (hp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)),
    graphMetricBracketEnergy_eq_integral_fourier volume (hu.comp levelPhysicalCoordinates.symm.contDiff)
      (hc.comp_homeomorph levelPhysicalCoordinates.symm.toHomeomorph)]
  apply integral_congr_ae
  exact .of_forall fun a ↦ integral_congr_ae (.of_forall fun ξ ↦ by
    change _ = ‖scalarBracketFrequency ξ • (𝓕 (fun y : Space ↦
      u (levelPhysicalCoordinates.symm (a, y)))) ξ‖ ^ 2
    simp only [norm_smul, scalarBracketFrequency, Real.norm_eq_abs, mul_pow, sq_abs, comp_apply]
    rw [Real.sq_sqrt (by positivity)])

private theorem graph_join_metric_full_displacement_mass
    (g : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hg : ∀ i a j k, ContDiff ℝ ∞ (g i a j k))
    (hgm : ∀ i j k, Measurable (fun p : ST ↦ g i p.1 j k p.2))
    (hext : ∀ i a j k y, y ∉ K → g i a j k y = if j = k then 1 else 0)
    (hs : ∀ i a j k y, g i a j k y = g i a k j y)
    (hj : ∀ i a j k n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g i a j k) y‖ ≤ B)
    (hell : ∀ i a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g i a j k y * (ξ j * ξ k))
    (u : ℕ → ST → ℂ) (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hc : ∀ n, HasCompactSupport (u n))
    {e : ℝ} (he : 0 < e) (hbr : ∀ n, e ≤ graphMetricBracketEnergy volume (u n))
    (hm : Tendsto (fun n ↦ lpNorm (u n) 2 ν) atTop (𝓝 0))
    (hLp : ∀ n, MemLp (graphMetricDisplacement (g n) (u n)) 2 ν) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ lpNorm (graphMetricDisplacement (g n) (u n)) 2 ν := by
  obtain ⟨C, _, hC⟩ := exists_graph_join_metric_displacement_energy_comparison
    g hK hy₀ hB hκ hg hgm hext hs hj hell
  let E (n : ℕ) := lpNorm (u n) 2 ν ^ 2 +
    (∫ p, graphMetricGradientDensity (g n) (u n) p ∂ν).re
  let D (n : ℕ) := lpNorm (graphMetricDisplacement (g n) (u n)) 2 ν ^ 2
  let M (n : ℕ) := lpNorm (u n) 2 ν ^ 2
  have hE (n : ℕ) : min 1 κ * e ≤ E n := by
    have hB₀ : ∀ᵐ a ∂(volume : Measure ℝ), ∀ y j k, ‖g n a j k y‖ ≤ B :=
      .of_forall fun a y j k ↦ by
        simpa only [norm_iteratedFDeriv_zero] using hj n a j k 0 (by decide) y
    have hell' : ∀ᵐ a ∂(volume : Measure ℝ), ∀ y (v : Fin 3 → ℝ),
        κ * (∑ j, v j ^ 2) ≤ ∑ j, ∑ k, g n a j k y * (v j * v k) :=
      .of_forall fun a y v ↦ by
        let ξ : Space := WithLp.toLp 2 v
        have hx : (∑ j, v j ^ 2) = ‖ξ‖ ^ 2 := by
          simpa only [EuclideanSpace.inner_basisFun_real] using
            (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left ξ
        rw [hx]
        exact hell n a y ξ
    exact (mul_le_mul_of_nonneg_left (hbr n) (le_min zero_le_one hκ.le)).trans
      (graphMetric_bracket_energy_le_physical (g n) (hgm n) hB₀ hell' (hu n) (hc n))
  have hDE (n : ℕ) : |D n - E n| ≤ C * M n := by
    let f := graphMetricDisplacement (g n) (u n)
    have hD : D n = ∫ a : ℝ, lpNorm (fun ξ : Space ↦ f (a, ξ)) 2 volume ^ 2 := by
      have hf := measurable_graphMetricDisplacement (g n) (hgm n) (hu n).continuous.measurable
      change lpNorm f 2 ν ^ 2 = _
      rw [lpNorm_sq_eq_integral hf.aestronglyMeasurable,
        integral_prod _ ((hLp n).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))]
      exact integral_congr_ae (.of_forall fun a ↦
        (lpNorm_sq_eq_integral (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm)
    let z : ℂ := ↑(D n) - (↑(M n) + ∫ p, graphMetricGradientDensity (g n) (u n) p ∂ν)
    have hz : z.re = D n - E n := by
      simp only [z, E, M, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    rw [← hz]
    have hh := hC (μ := (volume : Measure ℝ)) n (hu n) (hc n)
    have hn : ‖z‖ ≤ C * M n := by
      simp only [z, hD, M]
      exact hh
    exact (Complex.abs_re_le_norm z).trans hn
  have hpos : 0 < min 1 κ * e := mul_pos (lt_min zero_lt_one hκ) he
  have hsmall : Tendsto M atTop (𝓝 0) := by
    simpa only [M, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hm.pow 2
  have hD := eventually_displacement_energy_ge_half hpos hE hsmall hDE
  refine ⟨Real.sqrt (min 1 κ * e / 2), Real.sqrt_pos.2 (by positivity), ?_⟩
  filter_upwards [hD] with n hn
  exact Real.sqrt_le_iff.mpr ⟨lpNorm_nonneg, hn⟩

private theorem integrable_graph_join_metric_linear_moment :
    Integrable (fun z : Space ↦ 2 * japaneseBracket z) graphMetricShiftMeasure :=
  (integrable_graphMetricShiftMeasure_shift_square.const_mul 2).mono'
    ((lipschitzWith_japaneseBracket.continuous.const_mul 2).aestronglyMeasurable)
    (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity [japaneseBracket_pos z])]
      have h := japaneseBracket_le_one_add_norm z
      nlinarith only [h, sq_nonneg ‖z‖, norm_nonneg z])

/-- The moving high cutoff is applied before the variable-metric root.
The velocity is the same physical transport field as for the bracket pair. -/
@[expose] def graphJoinMetricSignedPair
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) (F : AdjointProfiles 3 (2 * Real.pi))
    (δ k : ℝ) (v : CT → ℂ) : (ST → ℂ) × (ST → ℂ) :=
  (fun z ↦ weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift (b z.1))
      (fun ξ ↦ graphJoinSignedCutoff (carrierScale k δ z.1) ξ • scalarSpatialFourier v (z.1, ξ)) z.2,
    (graphJoinSignedBracketPair F δ k v).2)

/-- The first field of the signed pair has strictly positive mass on the
same sequence, and both its norm and its bounded-frequency escape come
from the normalized physical displacement. -/
theorem graph_join_metric_signed_displacement_mass
    (g : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hg : ∀ i a j k, ContDiff ℝ ∞ (g i a j k))
    (hgm : ∀ i j k, Measurable (fun p : ST ↦ g i p.1 j k p.2))
    (hext : ∀ i a j k y, y ∉ K → g i a j k y = if j = k then 1 else 0)
    (hs : ∀ i a j k y, g i a j k y = g i a k j y)
    (hj : ∀ i a j k n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g i a j k) y‖ ≤ B)
    (hell : ∀ i a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g i a j k y * (ξ j * ξ k))
    (F : ℕ → AdjointProfiles 3 (2 * Real.pi)) {δ : ℝ} (k : ℕ → ℝ)
    (hk : ∀ n, 0 < k n) (v : ℕ → CT → ℂ)
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hc : ∀ n, HasCompactSupport (v n))
    {e : ℝ} (he : 0 < e) (hbr : ∀ n, e ≤ adjointBracketNorm (v n) ∧ adjointBracketNorm (v n) ≤ 1)
    (hm : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    (hlow : Tendsto (fun n ↦ adjointLowNorm (carrierScale (k n) δ) (v n)) atTop (𝓝 0)) :
    let X := fun n ↦ (graphJoinMetricSignedPair (g n) (F n) δ (k n) (v n)).1
    (∀ n, Measurable (X n)) ∧ free_of_bounded_frequencies ν X ∧
      Tendsto (fun n ↦ lpNorm (graphMetricDisplacement (g n)
        (v n ∘ levelPhysicalCoordinates.symm) - X n) 2 ν) atTop (𝓝 0) ∧
      ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ lpNorm (X n) 2 ν := by
  intro X
  obtain ⟨A, hA, hamp⟩ := exists_graph_join_metric_root_amplitude_bounds
    (fun q : ℕ × ℝ ↦ g q.1 q.2) hK hy₀ hB hκ
    (fun q ↦ hg q.1 q.2) (fun q ↦ hext q.1 q.2) (fun q ↦ hj q.1 q.2) (fun q ↦ hell q.1 q.2)
  let w n := v n ∘ levelPhysicalCoordinates.symm
  have hw (n) : ContDiff ℝ ∞ (w n) := (hv n).comp levelPhysicalCoordinates.symm.contDiff
  have hwc (n) : HasCompactSupport (w n) :=
    (hc n).comp_homeomorph levelPhysicalCoordinates.symm.toHomeomorph
  let U n := scalarSpatialFourier (v n)
  let χ n (z : ST) := graphJoinSignedCutoff (carrierScale (k n) δ z.1) z.2
  let P n := fun z : ST ↦ χ n z • U n z
  let R n := U n - P n
  let q n (p : ℝ × Space × Space) :=
    graphMetricRootShift (g n p.1) p.2.1 p.2.2 / (graphMetricShiftWeight p.2.1 : ℂ)
  let W n := timeWeylShiftIntegral graphMetricShiftMeasure (q n)
  have hν : (volume : Measure ST) = ν := Measure.volume_eq_prod ℝ Space
  have hqm (n) : Measurable (q n) :=
    (measurable_graphMetricRootShift_family (g n) (hgm n)).div
      (Complex.continuous_ofReal.measurable.comp
        (measurable_graphMetricShiftWeight.comp measurable_snd.fst))
  have hqA (n a z ξ) : ‖q n (a, z, ξ)‖ ≤ A * japaneseBracket ξ := by
    obtain ⟨hq, h₀, _, _⟩ := hamp (n, a)
    simpa only [q, Real.rpow_one, h₀] using hq.norm_le z ξ
  let C := ∫ z, A * (2 * japaneseBracket z) ∂graphMetricShiftMeasure
  have hC : 0 ≤ C := integral_nonneg fun z ↦ by positivity [japaneseBracket_pos z]
  have hoperator (n : ℕ) {f : ST → ℂ} (hf : Measurable f)
      (hLp : MemLp (spatialFourierWeight 1 f) 2 ν) :
      MemLp (W n f) 2 ν ∧ lpNorm (W n f) 2 ν ≤ C * lpNorm (spatialFourierWeight 1 f) 2 ν := by
    have h := memLp_timeWeylShiftIntegral (τ := (volume : Measure ℝ))
      (q := q n) (A := fun _ ↦ A) 1 1 (hqm n) hf
      (.of_forall fun a ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_one] using hqA n a z ξ)
      (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using
        integrable_graph_join_metric_linear_moment.const_mul A)
      hC (by simp only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one, C, le_refl]) hLp
    simpa only [sub_self, spatialFourierWeight_zero, W] using h
  have hU (n) : Measurable (U n) := measurable_scalarSpatialFourier (hv n).continuous
  have hP (n) : Measurable (P n) :=
    (continuous_graph_join_signed_cutoff.comp
      (((scale_continuous (k n) δ).comp continuous_fst).prodMk continuous_snd)).measurable.smul (hU n)
  have hZ (n) : MemLp (fun z : ST ↦ scalarBracketFrequency z.2 • U n z) 2 ν :=
    hν ▸ (scalarBracketFrequency_plancherel (hv n) (hc n)).1
  have hZn (n) :
      lpNorm (fun z : ST ↦ scalarBracketFrequency z.2 • U n z) 2 ν = adjointBracketNorm (v n) := by
    rw [← hν, ← scalarL2Norm_eq_lpNorm (hZ n).aestronglyMeasurable]
    rfl
  have hweight {f : ST → ℂ} (hf : Measurable f)
      (hLp : MemLp (fun z : ST ↦ scalarBracketFrequency z.2 • f z) 2 ν) :
      MemLp (spatialFourierWeight 1 f) 2 ν ∧
        lpNorm (spatialFourierWeight 1 f) 2 ν ≤ lpNorm
          (fun z : ST ↦ scalarBracketFrequency z.2 • f z) 2 ν := by
    have hn (z : ST) : ‖spatialFourierWeight 1 f z‖ ≤
        (1 : ℝ) * ‖scalarBracketFrequency z.2 • f z‖ := by
      simp only [spatialFourierWeight, Real.rpow_one, norm_smul, one_mul,
        Real.norm_of_nonneg (japaneseBracket_pos _).le,
        Real.norm_of_nonneg (show 0 ≤ scalarBracketFrequency z.2 from Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (japaneseBracket_le_scalarBracketFrequency z.2) (norm_nonneg _)
    have hm : AEStronglyMeasurable (spatialFourierWeight 1 f) ν :=
      (((continuous_japaneseBracket_rpow 1).measurable.comp measurable_snd).smul hf).aestronglyMeasurable
    simpa only [one_mul] using memLp_and_lpNorm_le_of_bound (C := 1) hm hLp zero_le_one hn
  have hZp (n) : MemLp (fun z : ST ↦ scalarBracketFrequency z.2 • P n z) 2 ν ∧
      lpNorm (fun z : ST ↦ scalarBracketFrequency z.2 • P n z) 2 ν ≤ adjointBracketNorm (v n) := by
    simpa only [P, χ, smul_comm (scalarBracketFrequency _)] using
      (let h := graph_join_signed_high_error (δ := δ) (hk n) (hv n) (hc n); ⟨h.1, h.2.1⟩)
  have hZr (n) : MemLp (fun z : ST ↦ scalarBracketFrequency z.2 • R n z) 2 ν ∧
      lpNorm (fun z : ST ↦ scalarBracketFrequency z.2 • R n z) 2 ν ≤
        2 * adjointLowNorm (carrierScale (k n) δ) (v n) := by
    have hR : (fun z : ST ↦ scalarBracketFrequency z.2 • R n z) =
        (fun z : ST ↦ scalarBracketFrequency z.2 • U n z) -
          (fun z : ST ↦ scalarBracketFrequency z.2 • P n z) := by
      funext z
      simp only [R, Pi.sub_apply, smul_sub]
    refine ⟨hR ▸ (hZ n).sub (hZp n).1, ?_⟩
    rw [hR]
    simpa only [P, χ, smul_comm (scalarBracketFrequency _)] using
      (graph_join_signed_high_error (δ := δ) (hk n) (hv n) (hc n)).2.2
  have hX (n) : X n = W n (P n) := by
    funext z
    exact (congrFun (weylFourierOp_weighted_graphMetricRootShift (g n z.1) (fun ξ ↦ P n (z.1, ξ))) z.2).symm
  have hW (n) : graphMetricDisplacement (g n) (w n) = W n (U n) := by
    funext z
    exact (congrFun (weylFourierOp_weighted_graphMetricRootShift (g n z.1) (fun ξ ↦ U n (z.1, ξ))) z.2).symm
  have hPm (n : ℕ) : MemLp (P n) 2 ν ∧ lpNorm (P n) 2 ν ≤ scalarL2Norm (v n) := by
    have hn := memLp_and_lpNorm_le_of_bound (C := 1) (hP n).aestronglyMeasurable
      (hν ▸ memLp_scalarSpatialFourier_test (hv n) (hc n)) zero_le_one (fun z ↦ by
        change ‖χ n _ • U n _‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (graph_join_signed_cutoff_mem _ _).1, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (graph_join_signed_cutoff_mem _ _).2)
    refine ⟨hn.1, ?_⟩
    refine hn.2.trans_eq ?_
    rw [one_mul, ← hν]
    exact carrier_plancherel_lpNorm (hv n) (hc n)
  have hfree := free_of_bounded_frequencies_timeWeylShiftIntegral_order_one
    (q := q) (u := P) (A := fun _ _ ↦ A) (C := C) (B := 1) hqm hP
    (fun n ↦ .of_forall fun t ↦ .of_forall fun z ↦ hqA n t z)
    (fun _ ↦ integrable_graph_join_metric_linear_moment.const_mul A)
    hC (fun _ ↦ le_rfl) (fun n ↦ (hPm n).1)
    (fun n ↦ (hweight (hP n) (hZp n).1).1)
    (fun n ↦ (hweight (hP n) (hZp n).1).2.trans ((hZp n).2.trans (hbr n).2))
    (squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hPm n).2) hm)
  change free_of_bounded_frequencies ν (fun n ↦ W n (P n)) at hfree
  simp_rw [← hX] at hfree
  refine ⟨fun n ↦ hX n ▸ measurable_timeWeylShiftIntegral (hqm n) (hP n), hfree, ?_⟩
  have hmass_eq (n : ℕ) : lpNorm (w n) 2 ν = scalarL2Norm (v n) := by
    rw [← hν, scalarL2Norm_eq_lpNorm (hv n).continuous.aestronglyMeasurable]
    change (eLpNorm (w n) 2 volume).toReal = (eLpNorm (v n) 2 volume).toReal
    exact congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving (hv n).continuous.aestronglyMeasurable
        (levelPhysicalCoordinates_measurePreserving.symm levelPhysicalCoordinates.toHomeomorph.toMeasurableEquiv))
  obtain ⟨c, hc₀, hcX⟩ := graph_join_metric_full_displacement_mass g hK hy₀ hB hκ hg hgm hext hs hj hell
    w hw hwc (sq_pos_of_pos he) (fun n ↦ by
      rw [show graphMetricBracketEnergy volume (w n) = adjointBracketNorm (v n) ^ 2 from
        graph_join_metric_bracket_eq (hv n) (hc n)]
      exact pow_le_pow_left₀ he.le (hbr n).1 2)
    (by simpa only [hmass_eq] using hm)
    (fun n ↦ hW n ▸ (hoperator n (hU n) (hweight (hU n) (hZ n)).1).1)
  have hdiff (n : ℕ) : W n (U n) - X n = W n (R n) := by
    rw [hX]
    funext z
    let f := (hasCompactSupport_graphMetric_test_slice (hwc n) z.1).toSchwartzMap
      ((hw n).comp (contDiff_const.prodMk contDiff_id))
    let S : SchwartzMap Space ℂ := 𝓕 f
    have hz (ξ : Space) : U n (z.1, ξ) = S ξ := by
      rw [SchwartzMap.fourier_coe]
      rfl
    let L := SchwartzMap.seminorm ℝ 0 0 S
    have hU₀ (ξ : Space) : ‖U n (z.1, ξ)‖ ≤ L := hz ξ ▸ SchwartzMap.norm_le_seminorm ℝ S ξ
    have hP₀ (ξ : Space) : ‖P n (z.1, ξ)‖ ≤ L := by
      change ‖χ n _ • U n _‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (graph_join_signed_cutoff_mem _ _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (graph_join_signed_cutoff_mem _ _).2).trans (hU₀ ξ)
    have hi (qf : ST → ℂ) (hqf : Measurable qf) (hb : ∀ ξ, ‖qf (z.1, ξ)‖ ≤ L) :
        Integrable (fun y ↦ q n (z.1, y, z.2 - (1 / 2 : ℝ) • y) * qf (z.1, z.2 - y))
          graphMetricShiftMeasure := by
      refine (integrable_graph_join_metric_linear_moment.const_mul (A * japaneseBracket z.2 * L)).mono'
        (((hqm n).comp (by fun_prop)).mul (hqf.comp (by fun_prop))).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      have hmid : japaneseBracket (z.2 - (1 / 2 : ℝ) • y) ≤
          (2 * japaneseBracket y) * japaneseBracket z.2 := by
        simpa only [neg_smul, ← sub_eq_add_neg, abs_one, Real.rpow_one] using
          japaneseBracket_add_smul_rpow_le z.2 y (s := -(1 / 2 : ℝ)) (by norm_num) 1
      rw [norm_mul]
      calc
        _ ≤ (A * japaneseBracket (z.2 - (1 / 2 : ℝ) • y)) * L :=
          mul_le_mul (hqA n _ _ _) (hb _) (norm_nonneg _) (mul_nonneg hA (japaneseBracket_pos (z.2 - (1 / 2 : ℝ) • y)).le)
        _ ≤ (A * ((2 * japaneseBracket y) * japaneseBracket z.2)) * L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hA) (show 0 ≤ L from apply_nonneg (SchwartzMap.seminorm ℝ 0 0) S)
        _ = _ := by ring
    change (∫ y, q n (z.1, y, z.2 - (1 / 2 : ℝ) • y) * U n (z.1, z.2 - y) ∂graphMetricShiftMeasure) -
      (∫ y, q n (z.1, y, z.2 - (1 / 2 : ℝ) • y) * P n (z.1, z.2 - y) ∂graphMetricShiftMeasure) = _
    rw [← integral_sub (hi (U n) (hU n) hU₀) (hi (P n) (hP n) hP₀)]
    simp only [W, R, timeWeylShiftIntegral, weylShiftIntegral, Pi.sub_apply, mul_sub]
  have hsmall (n) : lpNorm (W n (R n)) 2 ν ≤ C * (2 * adjointLowNorm (carrierScale (k n) δ) (v n)) :=
    (hoperator n ((hU n).sub (hP n)) (hweight ((hU n).sub (hP n)) (hZr n).1).1).2.trans
      (mul_le_mul_of_nonneg_left
        ((hweight ((hU n).sub (hP n)) (hZr n).1).2.trans (hZr n).2) hC)
  have hdiff₀ : Tendsto (fun n ↦ lpNorm (W n (R n)) 2 ν) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg) hsmall
      (by simpa only [mul_zero] using (hlow.const_mul 2).const_mul C)
  refine ⟨?_, c / 2, half_pos hc₀, ?_⟩
  · simpa only [← hdiff, ← hW, w] using hdiff₀
  filter_upwards [hcX, hdiff₀.eventually (gt_mem_nhds (half_pos hc₀))] with n hn hsmall
  have htri := lpNorm_add_le (f := W n (R n)) (g := X n)
    (hoperator n ((hU n).sub (hP n)) (hweight ((hU n).sub (hP n)) (hZr n).1).1).1 (by norm_num)
  rw [← hdiff n, sub_add_cancel, ← hW n] at htri
  have hdiffn := hdiff n
  rw [← hW n] at hdiffn
  rw [hdiffn] at htri
  linarith only [htri, hsmall, hn]


private theorem graph_join_signed_measure_map :
    highSignedShiftMeasure =
      ((volume + Measure.dirac (0 : Space)).map (fun x : Space ↦ (2 * Real.pi : ℝ) • x)).withDensity
        (fun x ↦ signedShiftWeight x) := by
  classical
  unfold highSignedShiftMeasure radianShiftMeasure
  rw [Measure.map_add _ _ measurableEmbedding_radianShift.measurable, Measure.map_dirac,
    smul_zero, withDensity_add_measure, add_comm]
  congr 1
  ext1 S hS
  rw [withDensity_apply _ hS]
  by_cases h : (0 : Space) ∈ S
  · rw [restrict_dirac' (a := (0 : Space)) hS, ite_eq_left h, lintegral_dirac _ _,
      Measure.dirac_apply' _ hS, indicator_of_mem h]
    have hweight : signedShiftWeight 0 = 1 := by
      apply NNReal.eq
      change (japaneseBracket (0 : Space) ^ (12 : ℕ))⁻¹ = (1 : ℝ)
      simp [japaneseBracket]
    change (1 : ℝ≥0∞) = ↑(signedShiftWeight 0)
    rw [hweight, ENNReal.coe_one]
  · rw [restrict_dirac' (a := (0 : Space)) hS, ite_eq_right h, lintegral_zero_measure,
      Measure.dirac_apply' _ hS, indicator_of_notMem h]

/-- The angular Weyl quantization of the reconstructed root is exactly the
cycle-frequency Weyl action under covector dilation. -/
theorem graph_join_metric_signed_weyl_dilate
    (b : Fin 3 → Fin 3 → Space → ℝ) (u : Space → ℂ) (ξ : Space) :
    weylFourierOp highSignedShiftMeasure (graphJoinMetricSignedAmplitude b false)
      (fun ζ ↦ u ((2 * Real.pi : ℝ)⁻¹ • ζ)) ((2 * Real.pi : ℝ) • ξ) =
      weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift b) u ξ := by
  let c := (2 * Real.pi : ℝ)
  have hc : c ≠ 0 := Real.two_pi_pos.ne'
  rw [weylFourierOp, weylFourierOp, graph_join_signed_measure_map,
    integral_withDensity_eq_integral_smul measurable_signedShiftWeight,
    measurableEmbedding_radianShift.integral_map]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  change (signedShiftWeight (c • z) : ℝ≥0) •
    (graphJoinMetricSignedAmplitude b false (c • z) (c • ξ - (1 / 2 : ℝ) • (c • z)) *
      u (c⁻¹ • (c • ξ - c • z))) =
    graphMetricRootShift b z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)
  have hmid : c • ξ - (1 / 2 : ℝ) • (c • z) = c • (ξ - (1 / 2 : ℝ) • z) := by
    rw [smul_sub, smul_comm c (1 / 2 : ℝ)]
  rw [hmid, ← smul_sub, inv_smul_smul₀ hc, ← smul_mul_assoc]
  congr 1

  let ζ := ξ - (1 / 2 : ℝ) • z
  unfold graphJoinMetricSignedAmplitude
  simp only [Bool.false_eq_true, ite_false, highSignedShiftAmplitude]
  change (japaneseBracket (c • z) ^ (12 : ℕ))⁻¹ •
    (japaneseBracket (c • z) ^ (12 : ℕ) •
      signedAtomShiftAmplitude
        (fun η ↦ (graphMetricExteriorRoot (c⁻¹ • η) : ℂ))
        (fun y η ↦ (graphMetricRoot b y (c⁻¹ • η) : ℂ) - graphMetricExteriorRoot (c⁻¹ • η))
        (c • z) (c • ζ)) = graphMetricRootShift b z ζ
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (japaneseBracket_pos _).ne'), one_smul]
  unfold signedAtomShiftAmplitude
  simp only [smul_eq_zero_iff_right hc, inv_smul_smul₀ hc]
  unfold windowSpatialFourier graphMetricRootShift compactWeylShiftAmplitude
  simp only [Complex.ofReal_sub, show (2 * Real.pi : ℝ)⁻¹ = c⁻¹ from rfl, inv_smul_smul₀ hc]


/-- Failure of the realized estimate gives the original normalized tests
with the genuine translated metric-root displacement. The moving high
frequency projection still leaves positive mass. -/
theorem exists_graph_join_realized_metric_signed_of_failure
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space)
    (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ}
    {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε) (i : ℕ)
    (hp : 7 ≤ p) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Pwave := P ∘ graphTrialBallFastAngle eW
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
    let r₀ := r - (r - 1) / 8
    let hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith only [hr]
    let hr₀r : r₀ < r := by dsimp only [r₀]; linarith only [hr]
    let B := fun h i q ↦ graphGlobalDrift t₀ η hr₀ hr₀r (ψ h) q i
    let d := fun h ↦ graphGlobalMatrix t₀ η hr₀ hr₀r (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hr₀ hr₀r p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun a ↦ (p : ℝ) * P a ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    let g (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
    let a := t₀ + 2 * η
    let outer := 1 + 9 * (r - 1) / 10
    let c₀ := graphTrialDensityRate p δ + 100 * δ
    let c₁ := c₀ + (i + 1 : ℕ) * (δ / 32)
    (¬ ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ c ∈ Icc c₀ c₁,
      ∀ u : weightedLevelCompactTests
        ((Ioi a ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ}),
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ C *
          (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
            (graphJoinPhysicalPotential h δ (W h) V) c u)) +
            adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) →
    ∃ cStar ∈ Icc c₀ c₁, ∃ e > (0 : ℝ),
    ∃ (h s : ℕ → ℝ) (u : ℕ → weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) outer)),
      let k n := carrierScale (h n) δ (s n)
      let v n := levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ 0 < k n ∧
        IsAdjointTest (graphJoinTestBall outer) (v n) ∧
        adjointLargeNorm (carrierScale (k n) δ) (v n) = 1 ∧
        e ≤ adjointBracketNorm (v n) ∧ adjointBracketNorm (v n) ≤ 1) ∧
      Tendsto k atTop (𝓝 0) ∧ Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ N₂ ((F (h n)).operator δ 0 1 (k n) 0 cStar (v n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ adjointLowNorm (carrierScale (k n) δ) (v n)) atTop (𝓝 0) ∧
      (∀ n a y i j, (F (h n)).b δ 0 1 (k n) 0 i j (levelPhysicalCoordinates.symm (a, y)) =
        g (h n) (s n) a i j y) ∧
      let X := fun n ↦ (graphJoinMetricSignedPair (g (h n) (s n)) (F (h n)) δ (k n) (v n)).1
      (∀ n, Measurable (X n)) ∧ free_of_bounded_frequencies ν X ∧
        Tendsto (fun n ↦ lpNorm (graphMetricDisplacement (g (h n) (s n))
          (v n ∘ levelPhysicalCoordinates.symm) - X n) 2 ν) atTop (𝓝 0) ∧
        ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ lpNorm (X n) 2 ν := by
  intro L Q Pwave Bext Fext Uext ψ Φ r₀ hr₀ hr₀r B d W V F g a outer c₀ c₁ hfail
  obtain ⟨cStar, hcStar, e, he, h, s, u, hseq, hk, hm, hres, hlow⟩ :=
    exists_graph_join_realized_large_fixed_shift_of_failure rate eG eW base hData hδ hη hr hw hε i hp hfail
  let k n := carrierScale (h n) δ (s n)
  let v n := levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)
  refine ⟨cStar, hcStar, e, he, h, s, u, hseq, hk, hm, hres, hlow, ?_, ?_⟩
  · intro n a y i j
    exact graph_join_signed_metric_evaluated (hseq n).1.1 hδ (B (h n)) (d (h n)) (W (h n)) V
      0 1 0 a y i j
  · obtain ⟨κ, D, hκ, hD, hK, ⟨y₀, hy₀⟩, hmetric⟩ :=
      exists_graph_join_realized_rebased_metric_data rate eG eW base hData hη hr₀ hr₀r hw hε
    have hg (n : ℕ) := hmetric (h n) (hseq n).1 (s n)
    exact graph_join_metric_signed_displacement_mass (fun n ↦ g (h n) (s n)) hK hy₀ hD hκ
      (fun n ↦ (hg n).1) (fun n ↦ (hg n).2.1) (fun n ↦ (hg n).2.2.1)
      (fun n ↦ (hg n).2.2.2.1) (fun n ↦ (hg n).2.2.2.2.1) (fun n ↦ (hg n).2.2.2.2.2)
      (fun n ↦ F (h n)) k (fun n ↦ (hseq n).2.1) v (fun n ↦ (hseq n).2.2.1.1)
      (fun n ↦ (hseq n).2.2.1.2.1) he (fun n ↦ (hseq n).2.2.2.2) hm hlow


/-- In angular frequency the two physical fields are the two entries of the
positive-frequency state, with the same cutoff profile on both entries. -/
theorem graph_join_metric_signed_pair_angular
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) (F : AdjointProfiles 3 (2 * Real.pi))
    (δ k : ℝ) (v : CT → ℂ) (a : ℝ) (ξ : Space) :
    let X := graphJoinMetricSignedPair b F δ k v
    let c := 2 * Real.pi
    let w := fun ζ : Space ↦ scalarSpatialFourier v (a, c⁻¹ • ζ)
    let d := fun ζ : Space ↦ scalarSpatialFourier (scalarTransport (F.B δ 0 1 k 0) v) (a, c⁻¹ • ζ)
    let Z := positiveFrequencyState highSignedShiftMeasure (graphJoinMetricSignedAmplitude (b a) false)
      (fun s ↦ Real.smoothTransition (s - 1)) (carrierScale k δ a) w d
    (Z.1 (c • ξ), Z.2 (c • ξ)) = (X.1 (a, ξ), X.2 (a, ξ)) := by
  intro X c w d Z
  have hc : c ≠ 0 := Real.two_pi_pos.ne'
  have hcut (ζ : Space) :
      carrierP (fun s ↦ Real.smoothTransition (s - 1)) (carrierScale k δ a) ζ =
        graphJoinSignedCutoff (carrierScale k δ a) (c⁻¹ • ζ) := by
    have h := japaneseBracket_adjointAngularFrequency (c⁻¹ • ζ)
    rw [adjointAngularFrequency_apply, show (2 * Real.pi : ℝ) = c from rfl,
      smul_inv_smul₀ hc] at h
    simp only [carrierP, graphJoinSignedCutoff, h]
  apply Prod.ext
  · change weylFourierOp highSignedShiftMeasure (graphJoinMetricSignedAmplitude (b a) false)
      (fun ζ ↦ carrierP (fun s ↦ Real.smoothTransition (s - 1)) (carrierScale k δ a) ζ • w ζ)
      (c • ξ) = X.1 (a, ξ)
    simp_rw [hcut]
    exact graph_join_metric_signed_weyl_dilate (b a)
      (fun ζ ↦ graphJoinSignedCutoff (carrierScale k δ a) ζ • scalarSpatialFourier v (a, ζ)) ξ
  · change carrierP (fun s ↦ Real.smoothTransition (s - 1)) (carrierScale k δ a) (c • ξ) •
      d (c • ξ) = X.2 (a, ξ)
    simp only [hcut, d, inv_smul_smul₀ hc]
    rfl


/-- The first Weyl bracket term of the reciprocal and the metric root
vanishes after synthesis. The two amplitude bounds are the usual
orders needed to differentiate the synthesis integrals. -/
theorem graph_join_metric_signed_reciprocal_poisson
    (b : Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hext : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j y * (ξ i * ξ j))
    (hp : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude b true) (-1))
    (hq : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude b false) 1)
    (y ξ : Space) :
    weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
      (weylPairPoissonAmplitude (graphJoinMetricSignedAmplitude b true)
        (graphJoinMetricSignedAmplitude b false)) y ξ = 0 := by
  let F (p : Space × Space) : ℂ := ↑(graphMetricRoot b p.1 ((2 * Real.pi : ℝ)⁻¹ • p.2))
  let P (p : Space × Space) := (F p)⁻¹
  have hF₀ (p : Space × Space) : F p ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (graph_join_metric_quadratic_nonneg b hκ hell p.1 ((2 * Real.pi : ℝ)⁻¹ • p.2)))).ne'
  have hF : Differentiable ℝ F := (Complex.ofRealCLM.contDiff.comp
    ((contDiff_graphMetricRoot b hb (graph_join_metric_quadratic_nonneg b hκ hell)).comp
      (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd)))).differentiable (by simp)
  have hP : Differentiable ℝ P := hF.inv hF₀
  have hqrec (a ζ : Space) :
      weylShiftSymbol highSignedShiftMeasure (graphJoinMetricSignedAmplitude b false) a ζ = F (a, ζ) :=
    ((graph_join_metric_signed_symbol b hK hb hext hκ hell a ζ).1 false).2
  have hprec (a ζ : Space) :
      weylShiftSymbol highSignedShiftMeasure (graphJoinMetricSignedAmplitude b true) a ζ = P (a, ζ) :=
    ((graph_join_metric_signed_symbol b hK hb hext hκ hell a ζ).1 true).2
  have hM := integrable_highSignedShiftMeasure_moment
  have hjp e := signed_synthesis_jets hp (by norm_num) hM hP hprec y ξ e
  have hjq e := signed_synthesis_jets hq le_rfl hM hF hqrec y ξ e
  rw [weyl_pair_poisson_eq_neg_highSignedHamilton y ξ
    (fun e ↦ (hjp e).1) (fun e ↦ (hjp e).2.1)
    (fun e ↦ (hjq e).1) (fun e ↦ (hjq e).2.1)
    (fun e ↦ (hjp e).2.2.1) (fun e ↦ (hjp e).2.2.2)
    (fun e ↦ (hjq e).2.2.1) (fun e ↦ (hjq e).2.2.2), neg_eq_zero]
  have hd (e : Space × Space) :
      fderiv ℝ P (y, ξ) e = -((F (y, ξ))⁻¹ * fderiv ℝ F (y, ξ) e * (F (y, ξ))⁻¹) := by
    change fderiv ℝ (Inv.inv ∘ F) (y, ξ) e = _
    rw [((hasFDerivAt_inv' (𝕜 := ℝ) (hF₀ (y, ξ))).comp (y, ξ)
      (hF (y, ξ)).hasFDerivAt).fderiv]
    rfl
  unfold highSignedHamilton
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hd, hd]; ring

end NLW
