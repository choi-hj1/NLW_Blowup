module

public import NLW.Scalar.FrozenWeylPairings

import all NLW.Scalar.FrozenWeylPairings

/-! # The frozen pairing on moving time intervals

Lemma 8.9. In the adjoint problem the carrier scale is small on time intervals whose length tends to
infinity along the sequence, so the integration by parts in its proof is needed on intervals which
depend on the member of the sequence. `tendsto_frozen_weyl_pairing_moving` is
`tendsto_frozen_weyl_pairing` for such intervals, with the fields measured on the whole time line.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace NLW

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "E" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => E →L[ℂ] E
local notation "⟪" u ", " v "⟫" => inner ℂ u v
local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)

private theorem vanishCloseGap_lpNorm_indicator_le {X F : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup F] {f : X → F} (hf : MemLp f 2 μ) {s : Set X}
    (hs : MeasurableSet s) : lpNorm (s.indicator f) 2 μ ≤ lpNorm f 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_indicator_le f hs.nullMeasurableSet)

/-- Row errors on the whole time line control a vector error on moving intervals. -/
private theorem vanishCloseGap_moving_rows {a b : ℕ → ℝ} {e : ℕ → ℝ → E}
    {r : Fin 2 → ℕ → ℝ × Space → ℂ} (he : ∀ n, AEStronglyMeasurable (e n) (μ[a n,b n]))
    (hr : ∀ i n, MemLp (r i n) 2 ((volume : Measure ℝ).prod volume))
    (hlim : ∀ i, Tendsto (fun n ↦ lpNorm (r i n) 2 ((volume : Measure ℝ).prod volume))
      atTop (𝓝 0))
    (h : ∀ n i, ∀ᵐ t ∂μ[a n,b n], ∀ᵐ x ∂(volume : Measure Space), (e n t i) x = r i n (t, x)) :
    (∀ n, MemLp (e n) 2 (μ[a n,b n])) ∧
      Tendsto (fun n ↦ lpNorm (e n) 2 (μ[a n,b n])) atTop (𝓝 0) := by
  let S (n : ℕ) : Set (ℝ × Space) := Prod.fst ⁻¹' Ioc (a n) (b n)
  have hS n : MeasurableSet (S n) := measurable_fst measurableSet_Ioc
  have hd := tendsto_lpNorm_frozen_matrix_of_rows (τ := (volume : Measure ℝ))
    (e := fun n ↦ (Ioc (a n) (b n)).indicator (e n)) (r := fun i n ↦ (S n).indicator (r i n))
    (fun n ↦ (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr (he n))
    (fun i n ↦ (hr i n).indicator (hS n).nullMeasurableSet)
    (fun i ↦ squeeze_zero (fun _ ↦ lpNorm_nonneg)
      (fun n ↦ vanishCloseGap_lpNorm_indicator_le (hr i n) (hS n)) (hlim i))
    (fun n i ↦ by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (h n i)] with t ht
      by_cases hm : t ∈ Ioc (a n) (b n)
      · filter_upwards [ht hm] with x hx
        have hmx : (t, x) ∈ S n := hm
        rw [indicator_of_mem hm, indicator_of_mem hmx]
        exact hx
      · rw [indicator_of_notMem hm]
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with x hx
        have hmx : (t, x) ∉ S n := hm
        rw [indicator_of_notMem hmx, PiLp.zero_apply, hx, Pi.zero_apply])
  have hn n : eLpNorm ((Ioc (a n) (b n)).indicator (e n)) 2 volume =
      eLpNorm (e n) 2 (μ[a n,b n]) :=
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet
  have hl n : lpNorm (e n) 2 (μ[a n,b n]) =
      lpNorm ((Ioc (a n) (b n)).indicator (e n)) 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, hn]
  refine ⟨fun n ↦ (memLp_indicator_iff_restrict
    (measurableSet_Ioc (a := a n) (b := b n)).nullMeasurableSet).mp (hd.1 n), ?_⟩
  simp only [hl]
  exact hd.2

/-- Lemma 8.9: the frozen pairing tends to zero for a localized evolution on time intervals `[a n, b
n]` on which the scale `H n` is uniformly small. The length of the intervals is not bounded. -/
theorem tendsto_frozen_weyl_pairing_moving
    {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n) {H H' θ : ℕ → ℝ → ℝ} {Y F : ℕ → ℝ → E}
    {δ : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hδ : ∀ n, 0 ≤ δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (hH : ∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (H n) (H' n t) t)
    (hH₀ : ∀ n t, t ∈ uIcc (a n) (b n) → H n t ≠ 0)
    (hweight : ∀ n t, t ∈ Ioc (a n) (b n) → |H n t| ≤ δ n ∧ |H' n t| ≤ δ n)
    (hHm : ∀ n, Measurable (H n))
    (hH'm : ∀ n, AEStronglyMeasurable (H' n) (μ[a n,b n]))
    (hY : ∀ n, MemLp (Y n) 2 (μ[a n,b n])) (hF : ∀ n, MemLp (F n) 2 (μ[a n,b n]))
    (hsize : ∀ n, lpNorm (Y n) 2 (μ[a n,b n]) ≤ K ∧ lpNorm (F n) 2 (μ[a n,b n]) ≤ K)
    {L : ℕ → ℝ → Op} {v w : ℕ → ℝ → E}
    (hevol : ∀ n t, t ∈ uIcc (a n) (b n) →
      HasDerivAt (Y n) ((H n t)⁻¹ • v n t + F n t) t)
    (W : ℕ → V →L[ℝ] Op) (q : ℕ → ℝ × ℝ → V)
    (hcompat : ∀ n t, t ∈ uIcc (a n) (b n) →
      ⟪W n (q n (t, θ n t)) (Y n t), v n t⟫ = ⟪w n t, Y n t⟫ ∧
        (Y n t = 0 → v n t = 0) ∧ (W n (q n (t, θ n t)) (Y n t) = 0 → w n t = 0))
    (D : ℕ → ℝ → (ℝ × ℝ) →L[ℝ] V)
    (hq : ∀ n t, t ∈ uIcc (a n) (b n) → HasFDerivAt (q n) (D n t) (t, θ n t))
    (hθ : ∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (θ n) (H n t)⁻¹ t)
    (hs : ∀ n, tsupport (fun t ↦ q n (t, θ n t)) ⊆ Ioo (a n) (b n))
    {M N J B : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hJ : 0 ≤ J)
    (hW : ∀ n, ‖W n‖ ≤ M)
    (hqm : ∀ n, AEStronglyMeasurable (fun t ↦ q n (t, θ n t)) (μ[a n,b n]))
    (hqBound : ∀ n t, t ∈ Ioc (a n) (b n) → ‖q n (t, θ n t)‖ ≤ J)
    (hslow : ∀ n, AEStronglyMeasurable (fun t ↦ D n t (1, 0)) (μ[a n,b n]))
    (hslowBound : ∀ n t, t ∈ Ioc (a n) (b n) → ‖D n t (1, 0)‖ ≤ N)
    (hLm : ∀ n, AEStronglyMeasurable (L n) (μ[a n,b n]))
    (hLBound : ∀ n t, t ∈ Ioc (a n) (b n) → ‖L n t‖ ≤ B)
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (qAmp AAmp AstarAmp : ℕ → ℝ → Space → Space → Matrix (Fin 2) (Fin 2) ℂ)
    (u : Fin 2 → ℕ → ℝ × Space → ℂ) {c : Fin 2 → ℕ → ℝ × Space → ℂ}
    (hqAmp : ∀ n t i j, WeylAmplitudeBounds (fun z ξ ↦ qAmp n t z ξ i j) 0)
    (hAAmp : ∀ n t i j, WeylAmplitudeBounds (fun z ξ ↦ AAmp n t z ξ i j) 0)
    (hAstarAmp : ∀ n t i j, WeylAmplitudeBounds (fun z ξ ↦ AstarAmp n t z ξ i j) 0)
    {Cprod Cdrift : ℝ} (hCprod : 0 ≤ Cprod)
    (h₁ : ∀ n t i j l, (hqAmp n t i j).C₀ * (hAAmp n t j l).C₁ ≤ Cprod)
    (h₂ : ∀ n t i j l, (hqAmp n t i j).C₁ * (hAAmp n t j l).C₀ ≤ Cprod)
    (h₃ : ∀ n t i j l, (hAstarAmp n t i j).C₀ * (hqAmp n t j l).C₁ ≤ Cprod)
    (h₄ : ∀ n t i j l, (hAstarAmp n t i j).C₁ * (hqAmp n t j l).C₀ ≤ Cprod)
    (hqmAmp : ∀ n i j, Measurable (fun p : ℝ × Space × Space ↦ qAmp n p.1 p.2.1 p.2.2 i j))
    (hAmAmp : ∀ n i j, Measurable (fun p : ℝ × Space × Space ↦ AAmp n p.1 p.2.1 p.2.2 i j))
    (hAstarmAmp : ∀ n i j,
      Measurable (fun p : ℝ × Space × Space ↦ AstarAmp n p.1 p.2.1 p.2.2 i j))
    (hu : ∀ i, free_of_bounded_frequencies ((volume : Measure ℝ).prod volume) (u i))
    (hum : ∀ n i, Measurable (u i n))
    (hub : ∀ n t i, ∃ B : ℝ, ∀ x, ‖u i n (t, x)‖ ≤ B)
    (hshift : Integrable (fun z : Space × Space ↦
      ((2 * japaneseBracket z.1) * ‖z.1‖ + (2 * japaneseBracket z.2) * ‖z.2‖) *
        (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hc : ∀ i n, MemLp (c i n) 2 ((volume : Measure ℝ).prod volume))
    (hcBound : ∀ i n, lpNorm (c i n) 2 ((volume : Measure ℝ).prod volume) ≤ Cdrift)
    (hrows :
      let e := fun n t ↦ W n (D n t (0, 1)) (Y n t) + w n t +
        W n (q n (t, θ n t)) (v n t) - L n t (Y n t)
      (∀ n, AEStronglyMeasurable (e n) (μ[a n,b n])) ∧
        ∀ n i, ∀ᵐ t ∂μ[a n,b n], ∀ᵐ x ∂(volume : Measure Space),
          (e n t i) x = frozenWeylCovarianceDefect μ ν (qAmp n t) (AAmp n t) (AstarAmp n t)
            (fun l x ↦ u l n (t, x)) (H n t) (fun x ↦ c i n (t, x)) i x) :
    Tendsto (fun n ↦ ∫ t in (a n)..(b n), ⟪Y n t, L n t (Y n t)⟫) atTop (𝓝 0) := by
  let Q n t := W n (q n (t, θ n t))
  let T n t := W n (D n t (0, 1))
  let e := fun n t ↦ T n t (Y n t) + w n t + Q n t (v n t) - L n t (Y n t)
  obtain ⟨G, hG⟩ := exists_bounded_substitute_on (s := fun n ↦ uIcc (a n) (b n)) hcompat
  have hevolG n t (ht : t ∈ uIcc (a n) (b n)) :
      HasDerivAt (Y n) ((H n t)⁻¹ • G n t (Y n t) + F n t) t := by
    rw [(hG n t ht).1]
    exact hevol n t ht
  let eG := fun n t ↦ T n t (Y n t) + (G n t).adjoint (Q n t (Y n t)) +
    Q n t (G n t (Y n t)) - L n t (Y n t)
  have heG n : eG n =ᵐ[μ[a n,b n]] e n := (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
    obtain ⟨hv, hw⟩ := hG n t (Icc_subset_uIcc (Ioc_subset_Icc_self ht))
    simp only [eG, e, hv, show (G n t).adjoint (Q n t (Y n t)) = w n t from hw]
  let endpoint := fun n ↦ ‖⟪Y n (b n), H n (b n) • Q n (b n) (Y n (b n))⟫ -
    ⟪Y n (a n), H n (a n) • Q n (a n) (Y n (a n))⟫‖
  obtain ⟨R, C, hC, hRm, hRb, hQderiv, hend⟩ :=
    frozen_weyl_time_test_of_quantization (Y := Y) (a := a) (b := b)
      W q D hq hθ hs hM hN hW hslow hslowBound
  let Hc n : ℝ → ℝ := (Ioc (a n) (b n)).indicator (H n)
  have hHc n t : |Hc n t| ≤ δ n := by
    by_cases ht : t ∈ Ioc (a n) (b n)
    · simp only [Hc, indicator_of_mem ht]
      exact (hweight n t ht).1
    · simp only [Hc, indicator_of_notMem ht, abs_zero]
      exact hδ n
  have hrow i := tendsto_lpNorm_frozen_weyl_covariance_row (τ := (volume : Measure ℝ))
    qAmp AAmp AstarAmp u i hqAmp hAAmp (fun n t j ↦ hAstarAmp n t i j) hCprod
    (fun n t j l ↦ h₁ n t i j l) (fun n t j l ↦ h₂ n t i j l)
    (fun n t j l ↦ h₃ n t i j l) (fun n t j l ↦ h₄ n t i j l)
    hqmAmp hAmAmp (fun n j ↦ hAstarmAmp n i j) hu hum hub hshift hδ hδlim
    (fun n ↦ (hHm n).indicator measurableSet_Ioc) (fun n ↦ .of_forall fun t ↦ hHc n t.1)
    (hc i) (hcBound i)
  let r (i : Fin 2) (n : ℕ) (p : ℝ × Space) : ℂ :=
    frozenWeylCovarianceDefect μ ν (qAmp n p.1) (AAmp n p.1) (AstarAmp n p.1)
      (fun l x ↦ u l n (p.1, x)) (Hc n p.1) (fun x ↦ c i n (p.1, x)) i p.2
  obtain ⟨hdm, hdl⟩ := vanishCloseGap_moving_rows (e := e) (r := r) hrows.1
    (fun i ↦ (hrow i).1) (fun i ↦ (hrow i).2) fun n i ↦ by
      filter_upwards [hrows.2 n i, ae_restrict_mem measurableSet_Ioc] with t ht hm
      have hHt : Hc n t = H n t := indicator_of_mem hm _
      filter_upwards [ht] with x hx
      refine hx.trans ?_
      change _ = frozenWeylCovarianceDefect μ ν (qAmp n t) (AAmp n t) (AstarAmp n t)
        (fun l x ↦ u l n (t, x)) (Hc n t) (fun x ↦ c i n (t, x)) i x
      rw [hHt]
  have hQb n t (ht : t ∈ Ioc (a n) (b n)) : ‖Q n t‖ ≤ M * J :=
    ((W n).le_opNorm _).trans (mul_le_mul (hW n) (hqBound n t ht) (norm_nonneg _) hM)
  have hQm n : AEStronglyMeasurable (Q n) (μ[a n,b n]) :=
    (W n).continuous.comp_aestronglyMeasurable (hqm n)
  have hLY n : MemLp (fun t ↦ L n t (Y n t)) 2 (μ[a n,b n]) := by
    refine ((hY n).norm.const_smul B).mono' ?_ ?_
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hLm n).prodMk (hY n).aestronglyMeasurable)
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        ((L n t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hLBound n t ht) (norm_nonneg _))
  have hb n : ‖∫ t in (a n)..(b n), ⟪Y n t, L n t (Y n t)⟫‖ ≤
      endpoint n + K * (lpNorm (e n) 2 (μ[a n,b n]) +
        δ n * (((M * J + C) + 2 * (M * J)) * K)) := by
    have hb₁ := norm_integral_frozen_principal_le (hab n) (hδ n) (mul_nonneg hM hJ) hC
      (hH n) (hH₀ n) (hevolG n) (hQderiv n) (hweight n)
      (fun t ht ↦ ⟨hQb n t ht, hRb n t ht⟩)
      (hHm n).aestronglyMeasurable (hH'm n) (hQm n) (hRm n) (hY n) (hF n) (hLY n)
      ((memLp_congr_ae (heG n)).2 (hdm n))
    change _ ≤ endpoint n + lpNorm (Y n) 2 (μ[a n,b n]) * (lpNorm (eG n) 2 (μ[a n,b n]) +
      δ n * (M * J + C) * lpNorm (Y n) 2 (μ[a n,b n]) +
      2 * δ n * (M * J) * lpNorm (F n) 2 (μ[a n,b n])) at hb₁
    have hnorm : lpNorm (eG n) 2 (μ[a n,b n]) = lpNorm (e n) 2 (μ[a n,b n]) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae (heG n)]
    rw [hnorm] at hb₁
    refine hb₁.trans (add_le_add_right ?_ (endpoint n))
    have h₀ : 0 ≤ δ n * (M * J + C) := mul_nonneg (hδ n) (add_nonneg (mul_nonneg hM hJ) hC)
    have h₁ : 0 ≤ 2 * δ n * (M * J) :=
      mul_nonneg (mul_nonneg (by norm_num) (hδ n)) (mul_nonneg hM hJ)
    refine (mul_le_mul (hsize n).1 (add_le_add (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (hsize n).1 h₀))
      (mul_le_mul_of_nonneg_left (hsize n).2 h₁)) ?_ hK).trans_eq (by ring)
    exact add_nonneg (add_nonneg lpNorm_nonneg (mul_nonneg h₀ lpNorm_nonneg))
      (mul_nonneg h₁ lpNorm_nonneg)
  have hlimit : Tendsto (fun n ↦ endpoint n + K * (lpNorm (e n) 2 (μ[a n,b n]) +
      δ n * (((M * J + C) + 2 * (M * J)) * K))) atTop (𝓝 0) := by
    change Tendsto endpoint atTop (𝓝 0) at hend
    simpa only [zero_mul, add_zero, mul_zero] using
      hend.add ((hdl.add (hδlim.mul_const (((M * J + C) + 2 * (M * J)) * K))).const_mul K)
  exact squeeze_zero_norm hb hlimit

end NLW
