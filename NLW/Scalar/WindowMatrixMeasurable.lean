module

public import NLW.Scalar.WindowMatrixPositive
public import NLW.Scalar.WindowFourierDecay

import all NLW.Scalar.WindowMatrixPositive
import NLW.Scalar.FourierField
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum

/-! # Measurability of frozen window matrices

An integrable frequency envelope gives continuity of the Fourier amplitudes in
the spatial L¹ norm. Fourier inversion identifies the corresponding frozen
operator with multiplication by the prescribed physical matrix.
-/

public section

noncomputable section

namespace NLW

open Filter MeasureTheory FourierTransform Set WithLp
open scoped ENNReal FourierTransform Topology

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Dominated convergence for a family of integrable functions valued in L¹. -/
theorem continuous_toL1_of_dominated {Z X E : Type*} [TopologicalSpace Z]
    [FirstCountableTopology Z] [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {q : Z → X → E} {A : X → ℝ}
    (hq : ∀ z, Integrable (q z) μ) (hA : Integrable A μ)
    (hbound : ∀ z, ∀ᵐ x ∂μ, ‖q z x‖ ≤ A x)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun z ↦ q z x)) :
    Continuous (fun z ↦ (hq z).toL1 (q z)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm (z : Z) : ‖(hq z).toL1 (q z) - (hq z₀).toL1 (q z₀)‖ =
      ∫ x, ‖q z x - q z₀ x‖ ∂μ := by
    rw [← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
    rfl
  simp_rw [hnorm]
  have h : ContinuousAt (fun z ↦ ∫ x, ‖q z x - q z₀ x‖ ∂μ) z₀ := by
    apply continuousAt_of_dominated (bound := fun x ↦ A x + A x)
    · exact Eventually.of_forall fun z ↦ ((hq z).sub (hq z₀)).aestronglyMeasurable.norm
    · exact Eventually.of_forall fun z ↦ by
        filter_upwards [hbound z, hbound z₀] with x hx hx₀
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add hx hx₀)
    · exact hA.add hA
    · exact hcont.mono fun x hx ↦ (hx.sub continuous_const).norm.continuousAt
  simpa only [ContinuousAt, sub_self, norm_zero, integral_zero] using h

/-- Every entry of a jointly continuous, dominated Fourier matrix is integrable
in the spatial frequency for each window center. -/
theorem integrable_window_matrix_density
    {q : Space → Fin 2 → Fin 2 → Space → ℂ} {A : Space → ℝ}
    (hq : ∀ i j, Continuous (fun t : Space × Space ↦ q t.2 i j t.1))
    (hA : Integrable A) (hbound : ∀ z i j l, ‖q z i j l‖ ≤ A l) :
    ∀ z i j, Integrable (q z i j) :=
  fun z i j ↦ by
    have hc : Continuous (q z i j) :=
      (hq i j).comp (continuous_id.prodMk continuous_const)
    exact hA.mono' hc.aestronglyMeasurable (Eventually.of_forall (hbound z i j))

/-- Under a common integrable envelope, every entry is continuous into L¹
as the window center varies. -/
theorem continuous_window_matrix_toL1
    {q : Space → Fin 2 → Fin 2 → Space → ℂ} {A : Space → ℝ}
    (hq : ∀ i j, Continuous (fun t : Space × Space ↦ q t.2 i j t.1))
    (hA : Integrable A) (hbound : ∀ z i j l, ‖q z i j l‖ ≤ A l)
    (hqInt : ∀ z i j, Integrable (q z i j)) (i j : Fin 2) :
    Continuous (fun z ↦ (hqInt z i j).toL1 (q z i j)) :=
  continuous_toL1_of_dominated (fun z ↦ hqInt z i j) hA
    (fun z ↦ Eventually.of_forall (hbound z i j))
    (Eventually.of_forall fun l ↦ by
      have hc := (hq i j).comp (continuous_const (y := l) |>.prodMk continuous_id)
      exact hc)

/-- The measurability premises of the integrated window form follow from joint
continuity of the Fourier entries, an integrable envelope, and continuity of
the spatially constant entries. -/
theorem aestronglyMeasurable_window_matrix_entries {δ : ℝ}
    {q : Space → Fin 2 → Fin 2 → Space → ℂ} {p : Space → Mat₂} {A : Space → ℝ}
    (hq : ∀ i j, Continuous (fun t : Space × Space ↦ q t.2 i j t.1))
    (hA : Integrable A) (hbound : ∀ z i j l, ‖q z i j l‖ ≤ A l)
    (hqInt : ∀ z i j, Integrable (q z i j))
    (hp : ∀ i j, Continuous (fun z ↦ p z i j)) :
    (∀ i j, AEStronglyMeasurable (fun z ↦ (hqInt z i j).toL1 (q z i j))
      (windowCenterMeasure δ)) ∧
    (∀ i j, AEStronglyMeasurable (fun z ↦ p z i j) (windowCenterMeasure δ)) :=
  ⟨fun i j ↦ (continuous_window_matrix_toL1 hq hA hbound hqInt i j).aestronglyMeasurable,
    fun i j ↦ (hp i j).aestronglyMeasurable⟩

/-- The frozen matrix multiplier is pointwise matrix multiplication on L²
representatives, simultaneously in both output coordinates. -/
theorem ae_windowMatrixMultiplier_eq_mulVec
    (q : Fin 2 → Fin 2 → Space → ℂ) (hq : ∀ i j, Integrable (q i j))
    (p : Mat₂) (u : PairL²) :
    ∀ᵐ x ∂(volume : Measure Space),
      (fun i ↦ windowMatrixMultiplier q hq p u i x) =
        (windowMatrixSymbol q p x).mulVec (fun j ↦ u j x) := by
  have h (i : Fin 2) : ∀ᵐ x ∂(volume : Measure Space),
      windowMatrixMultiplier q hq p u i x = ∑ j, windowMatrixSymbol q p x i j * u j x := by
    rw [windowMatrixMultiplier_apply]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hterm (j : Fin 2) : ∀ᵐ x ∂(volume : Measure Space),
        (windowMultiplier (q i j) (hq i j) (u j) + p i j • u j) x =
          windowMatrixSymbol q p x i j * u j x := by
      filter_upwards [Lp.coeFn_add (windowMultiplier (q i j) (hq i j) (u j)) (p i j • u j),
        coeFn_windowMultiplier (q i j) (hq i j) (u j), Lp.coeFn_smul (p i j) (u j)] with x ha hm hs
      rw [ha, Pi.add_apply, hm, hs, Pi.smul_apply, smul_eq_mul]
      unfold windowMatrixSymbol
      rw [add_mul]
    filter_upwards [ae_all_iff.2 hterm] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hx j
  filter_upwards [ae_all_iff.2 h] with x hx
  funext i
  exact hx i

/-- The Fourier density of a continuous coefficient with common compact spatial
support is jointly continuous in the spatial frequency and window center. -/
theorem continuous_window_spatial_fourier_of_compact_support
    {a : Space → Space → ℂ} {K : Set Space} (hK : IsCompact K)
    (ha : Continuous (Function.uncurry a))
    (hs : ∀ z, tsupport (fun x ↦ a x z) ⊆ K) :
    Continuous (fun t : Space × Space ↦ windowSpatialFourier a t.1 t.2) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let F (t : Space × Space) (x : Space) :=
    Complex.exp (↑(-2 * Real.pi * inner ℝ x t.1) * Complex.I) • a x t.2
  have hF (t : Space × Space) (x : Space) : ‖F t x‖ = ‖a x t.2‖ := by
    simp only [F, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have heq (t : Space × Space) :
      windowSpatialFourier a t.1 t.2 = ∫ x in K, F t x := by
    rw [windowSpatialFourier, Real.fourier_eq',
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have hzero := image_eq_zero_of_notMem_tsupport (f := fun y ↦ a y t.2)
      (fun h ↦ hx (hs t.2 h))
    simp only [F, hzero, smul_zero]
  simp_rw [heq]
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall t₀.2 1)).exists_bound_of_continuousOn
    ha.continuousOn
  have hkernel : Continuous (fun w : Space × Space ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ w.1 w.2) * Complex.I)) := by fun_prop
  apply continuousAt_of_dominated (bound := fun _ ↦ C)
  · exact Eventually.of_forall fun t ↦
      ((hkernel.comp (continuous_id.prodMk continuous_const)).smul
        (ha.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · have hnear : ∀ᶠ t : Space × Space in 𝓝 t₀, t.2 ∈ Metric.closedBall t₀.2 1 :=
      continuous_snd.continuousAt (Metric.closedBall_mem_nhds _ zero_lt_one)
    filter_upwards [hnear] with t ht
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [hF]
    exact hC (x, t.2) ⟨hx, ht⟩
  · exact integrableOn_const (hK.measure_ne_top (μ := volume))
  · exact Eventually.of_forall fun x ↦
      ((hkernel.comp (continuous_const.prodMk continuous_fst)).smul
        (ha.comp (continuous_const.prodMk continuous_snd))).continuousAt

/-- Spatial Fourier density obtained from the compact part of a physical matrix. -/
@[expose] def windowMatrixSpatialFourier (a : Space → Space → Mat₂)
    (z : Space) (i j : Fin 2) (l : Space) : ℂ :=
  windowSpatialFourier (fun x w ↦ a x w i j) l z

/-- For a jointly continuous physical matrix with common compact spatial support
and a common integrable Fourier envelope, its actual Fourier amplitudes are
continuous into L¹ and the recovered frozen symbol is the given matrix plus its
spatially constant part. -/
theorem window_matrix_fourier_of_compact_support
    {a : Space → Space → Mat₂} {K : Set Space} {A : Space → ℝ}
    (hK : IsCompact K) (ha : ∀ i j, Continuous (fun t : Space × Space ↦ a t.1 t.2 i j))
    (hs : ∀ z i j, tsupport (fun x ↦ a x z i j) ⊆ K)
    (hA : Integrable A) (hbound : ∀ z i j l, ‖windowMatrixSpatialFourier a z i j l‖ ≤ A l)
    (p : Space → Mat₂) :
    ∃ hq : ∀ z i j, Integrable (windowMatrixSpatialFourier a z i j),
      (∀ i j, Continuous (fun z ↦ (hq z i j).toL1 (windowMatrixSpatialFourier a z i j))) ∧
      (∀ z x, windowMatrixSymbol (windowMatrixSpatialFourier a z) (p z) x = a x z + p z) := by
  have hcont (i j : Fin 2) :
      Continuous (fun t : Space × Space ↦ windowMatrixSpatialFourier a t.2 i j t.1) :=
    continuous_window_spatial_fourier_of_compact_support hK (ha i j) (fun z ↦ hs z i j)
  let hq := integrable_window_matrix_density hcont hA hbound
  refine ⟨hq, fun i j ↦ continuous_window_matrix_toL1 hcont hA hbound hq i j, ?_⟩
  intro z x
  ext i j
  have hc : Continuous (fun y ↦ a y z i j) :=
    (ha i j).comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun y ↦ a y z i j) :=
    hc.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure (hs z i j))
  have hinv := congrFun (hc.fourierInv_fourier_eq hi (hq z i j)) x
  unfold windowMatrixSymbol
  exact congrArg (fun c ↦ c + p z i j) hinv

/-- A uniform bound on the sum of the spatial L¹ derivative norms through order
eight gives a common inverse eighth-power Fourier envelope. -/
theorem exists_window_matrix_fourier_envelope
    {a : Space → Space → Mat₂} {K : Set Space} {D : ℝ}
    (hK : IsCompact K)
    (ha : ∀ z i j, ContDiff ℝ 8 (fun x ↦ a x z i j))
    (hs : ∀ z i j, tsupport (fun x ↦ a x z i j) ⊆ K)
    (hD : ∀ z i j,
      (∑ n ∈ Finset.range 9, ∫ x, ‖iteratedFDeriv ℝ n (fun y ↦ a y z i j) x‖) ≤ D) :
    ∃ A : Space → ℝ, (∀ l, A l = (4112 * D) * japaneseBracket l ^ (-8 : ℤ)) ∧
      Integrable A ∧ ∀ z i j l, ‖windowMatrixSpatialFourier a z i j l‖ ≤ A l := by
  have hw : Integrable (fun l : Space ↦ japaneseBracket l ^ (-8 : ℤ)) := by
    refine integrable_japaneseBracket_neg_four.mono'
      (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
        (fun l ↦ Or.inl (japaneseBracket_pos l).ne')).aestronglyMeasurable ?_
    exact Eventually.of_forall fun l ↦ by
      rw [Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos l).le _)]
      exact zpow_le_zpow_right₀ (one_le_japaneseBracket l) (by norm_num)
  refine ⟨fun l ↦ (4112 * D) * japaneseBracket l ^ (-8 : ℤ), fun _ ↦ rfl, hw.const_mul _, ?_⟩
  intro z i j l
  have hcs := hK.of_isClosed_subset isClosed_closure (hs z i j)
  have hdecay := (japaneseBracket_pow_eight_mul_norm_fourier_le (ha z i j) hcs l).trans
    (mul_le_mul_of_nonneg_left (hD z i j) (by norm_num))
  change ‖𝓕 (fun x ↦ a x z i j) l‖ ≤ 4112 * D * japaneseBracket l ^ (-8 : ℤ)
  rw [zpow_neg]
  change ‖𝓕 (fun x ↦ a x z i j) l‖ ≤ 4112 * D * (japaneseBracket l ^ (8 : ℕ))⁻¹
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (japaneseBracket_pos l) _)).2 (by rwa [mul_comm])

/-- Uniform pointwise bounds on spatial derivatives through order eight give
the spatial L¹ derivative sum needed for the Fourier envelope. -/
theorem window_matrix_integral_spatial_derivatives_le
    {a : Space → Space → Mat₂} {K : Set Space} {L : ℝ}
    (hK : IsCompact K) (ha : ∀ z i j, ContDiff ℝ 8 (fun x ↦ a x z i j))
    (hs : ∀ z i j, tsupport (fun x ↦ a x z i j) ⊆ K)
    (hL : ∀ n ≤ 8, ∀ x z i j, ‖iteratedFDeriv ℝ n (fun y ↦ a y z i j) x‖ ≤ L)
    (z : Space) (i j : Fin 2) :
    (∑ n ∈ Finset.range 9, ∫ x, ‖iteratedFDeriv ℝ n (fun y ↦ a y z i j) x‖) ≤
      9 * (volume.real K * L) := by
  have hcs : HasCompactSupport (fun x ↦ a x z i j) :=
    hK.of_isClosed_subset isClosed_closure (hs z i j)
  calc
    _ ≤ ∑ _n ∈ Finset.range 9, volume.real K * L := by
      apply Finset.sum_le_sum
      intro n hn
      have hn8 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      have hi : Integrable (iteratedFDeriv ℝ n (fun x ↦ a x z i j)) :=
        ((ha z i j).continuous_iteratedFDeriv (by exact_mod_cast hn8)).integrable_of_hasCompactSupport
          (hcs.iteratedFDeriv n)
      have hz (x : Space) (hx : x ∉ K) :
          ‖iteratedFDeriv ℝ n (fun y ↦ a y z i j) x‖ = 0 := by
        have hzero : iteratedFDeriv ℝ n (fun y ↦ a y z i j) x = 0 := by
          by_contra hne
          exact hx (hs z i j (support_iteratedFDeriv_subset n hne))
        rw [hzero, norm_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      simpa only [setIntegral_const, smul_eq_mul] using
        setIntegral_mono_on hi.norm.integrableOn
          (integrableOn_const (hK.measure_ne_top (μ := volume))) hK.measurableSet
          (fun x _ ↦ hL n hn8 x z i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]

/-- A jointly C⁸ matrix with common compact spatial support and uniformly
bounded spatial L¹ derivatives through order eight supplies the measurability
premises of the integrated window form. Its frozen operator acts by the given
physical matrix plus the spatially constant part. -/
theorem window_matrix_multiplier_of_contDiff
    {a : Space → Space → Mat₂} {K : Set Space} {D δ : ℝ}
    (hK : IsCompact K)
    (ha : ∀ i j, ContDiff ℝ 8 (fun t : Space × Space ↦ a t.1 t.2 i j))
    (hs : ∀ z i j, tsupport (fun x ↦ a x z i j) ⊆ K)
    (hD : ∀ z i j,
      (∑ n ∈ Finset.range 9, ∫ x, ‖iteratedFDeriv ℝ n (fun y ↦ a y z i j) x‖) ≤ D)
    (p : Space → Mat₂) (hp : ∀ i j, Continuous (fun z ↦ p z i j)) :
    ∃ hq : ∀ z i j, Integrable (windowMatrixSpatialFourier a z i j),
      (∀ i j, AEStronglyMeasurable (fun z ↦ (hq z i j).toL1 (windowMatrixSpatialFourier a z i j))
        (windowCenterMeasure δ)) ∧
      (∀ i j, AEStronglyMeasurable (fun z ↦ p z i j) (windowCenterMeasure δ)) ∧
      (∀ z x, windowMatrixSymbol (windowMatrixSpatialFourier a z) (p z) x = a x z + p z) ∧
      (∀ z (u : PairL²), ∀ᵐ x ∂(volume : Measure Space),
        (fun i ↦ windowMatrixMultiplier (windowMatrixSpatialFourier a z) (hq z) (p z) u i x) =
          (a x z + p z).mulVec (fun j ↦ u j x)) := by
  have hslice (z : Space) (i j : Fin 2) : ContDiff ℝ 8 (fun x ↦ a x z i j) :=
    (ha i j).comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨A, _, hA, hbound⟩ := exists_window_matrix_fourier_envelope hK hslice hs hD
  obtain ⟨hq, hc, hsymbol⟩ :=
    window_matrix_fourier_of_compact_support hK (fun i j ↦ (ha i j).continuous) hs hA hbound p
  refine ⟨hq, fun i j ↦ (hc i j).aestronglyMeasurable,
    fun i j ↦ (hp i j).aestronglyMeasurable, hsymbol, ?_⟩
  intro z u
  filter_upwards [ae_windowMatrixMultiplier_eq_mulVec _ (hq z) (p z) u] with x hx
  rwa [hsymbol z x] at hx

end NLW

end
