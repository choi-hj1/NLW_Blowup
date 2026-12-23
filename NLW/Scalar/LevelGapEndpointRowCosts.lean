module

public import NLW.Scalar.LevelGapUniformCosts

import NLW.Scalar.LevelGapHillMoments
import NLW.Scalar.LevelGapRealizedRows
import NLW.Scalar.LevelGapActualAnnulus
import NLW.Scalar.LevelGapDriftPairing
import NLW.Scalar.LevelGapTransportMoments
import all NLW.Scalar.LevelPhysicalTests

/-! # Signed endpoint row costs for the scalar level gap

We use spatial slice estimates at a fixed reference tail so that the costs
can be selected before the delay schedule and test. -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- Proof of Lemma 9.4: the endpoint density equals the annular-tail density on the actual
displacement, time derivative and adjoint source slices. -/
theorem level_gap_endpoint_density_eq_annular_tail
    {A t K : ℕ → ℝ} (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    {h δ a C b : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (kernels : ℕ → ST × Space → ℝ) (s st U : Sc)
    (hsa : ∀ y, s y = (w (a, y) : ℂ))
    (hst : ∀ y, st y = (physicalLevelTimeDerivative w (a, y) : ℂ))
    (hU : ∀ y, U y = (physicalLevelOperator B g V b w (a, y) : ℂ)) :
    let H := sourceScheduleScale h δ
    let levels := sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs a
    let Δ := fun k ↦ smoothStageIncrement A t δ k a
    let pairs := physicalLevelTestPairs H A kernels w
    H a ^ (1 / 4 : ℝ) *
      (lpNorm (levelWeightedOutput (levelDelayLog h δ a)
        (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹ (a, ξ)))
          (pairs 0 a)) 2 volume ^ 2 +
        lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C (a, ξ))⁻¹ •
          weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume ^ 2) =
      H a ^ (1 / 4 : ℝ) *
        (annularTailX levels K Δ (100 * δ * a) C (H a) (T (s.toLp 2 volume))
          (T (st.toLp 2 volume)) ^ 2 +
        annularTailY levels K Δ (100 * δ * a) C (H a) (T (U.toLp 2 volume)) ^ 2) := by
  intro H levels Δ pairs
  obtain ⟨hX, hY⟩ := level_gap_density_norms_eq_annular_tail (K := K) (γ := 100 * δ)
    (C := C) hs ht hA hh hh₁ hδ ha hB hg hV hw hwc kernels s st U hsa hst hU
  rw [hX, hY]

/-- (9.4), for Lemma 9.4: the angular cutoff window fits the smaller annulus used by the signed row
costs. The reciprocal lower metric bound and the upper metric bound can use the same geometric
margin. -/
theorem level_gap_endpoint_window_mem_annularBand
    {H K w c M C : ℝ} {g : LevelMetric} {ξ : Space}
    (hH : H ∈ Ioc (0 : ℝ) 1) (hc : 0 < c) (hM : 1 ≤ M)
    (hcM : 1 ≤ M * Real.sqrt c) (hC : 100 * M ≤ C) (hK : 2 < K / C)
    (hw : w ≤ K / 2)
    (hell : ∀ η, c * ‖η‖ ^ 2 ≤ levelMetricSq g η ∧ levelMetricSq g η ≤ M ^ 2 * ‖η‖ ^ 2)
    (hξ : levelGapAngularRadius g H ξ ∈
      Icc ((2 * Real.pi) * K - (2 * Real.pi) * w) ((2 * Real.pi) * K + (2 * Real.pi) * w)) :
    ξ ∈ annularBand H K (C / 2) := by
  have hκ := Real.two_pi_pos
  have hMp := zero_lt_one.trans_le hM
  have hCp : 0 < C := (mul_pos (by norm_num) hMp).trans_le hC
  have hKp : 0 < K := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans hK)
  have hK₁ : 1 ≤ K := by
    have h₁ := (lt_div_iff₀ hCp).mp hK
    linarith only [h₁, hC, hM]
  have hs := Real.sqrt_pos.mpr hc
  have hξ' : Real.sqrt (levelMetricSq g (H • ξ)) ∈ Icc (K - w) (K + w) := by
    rcases hξ with ⟨h₁, h₂⟩
    dsimp only [levelGapAngularRadius] at h₁ h₂
    rw [← mul_sub] at h₁
    rw [← mul_add] at h₂
    exact ⟨le_of_mul_le_mul_left h₁ hκ, le_of_mul_le_mul_left h₂ hκ⟩
  obtain ⟨hlo, hhi⟩ := hell (H • ξ)
  have hl := Real.sqrt_le_sqrt hlo
  have hu := Real.sqrt_le_sqrt hhi
  rw [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _), norm_smul,
    Real.norm_of_nonneg hH.1.le] at hl
  rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hMp.le, Real.sqrt_sq (norm_nonneg _),
    norm_smul, Real.norm_of_nonneg hH.1.le] at hu
  refine mem_annularBand_of_metric_radius hH.1.le hs hMp ?_ ?_ hl hu hξ'
  · have hMC : M ≤ (C / 2) / 2 := by linarith only [hC, hM]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (half_pos hCp)).2
    calc
      M * K ≤ ((C / 2) / 2) * K := mul_le_mul_of_nonneg_right hMC hKp.le
      _ = K / 2 * (C / 2) := by ring
      _ ≤ (K - w) * (C / 2) := mul_le_mul_of_nonneg_right (by linarith only [hw]) (half_pos hCp).le
  · have hb : (K + w) / Real.sqrt c ≤ 2 * K * M := by
      apply (div_le_iff₀ hs).2
      calc
        K + w ≤ 2 * K := by linarith only [hw, hKp]
        _ ≤ 2 * K * (M * Real.sqrt c) := le_mul_of_one_le_right (by positivity) hcM
        _ = _ := by ring
    calc
      H + (K + w) / Real.sqrt c ≤ K + 2 * K * M := add_le_add (hH.2.trans hK₁) hb
      _ = (1 + 2 * M) * K := by ring
      _ ≤ (C / 2) * K := mul_le_mul_of_nonneg_right (by linarith only [hC, hM]) hKp.le

/-- Proof of Lemma 9.4: the cost of the differentiated weight for the endpoint's order-zero Weyl
block, on the actual spacetime Schwartz pair and with the scheduled `lpNorm` density. The metric jet
inputs may come from any coefficient plateau, and the constant is independent of the delay centers
and test. -/
theorem exists_level_gap_endpoint_weight_row_cost
    {aRef h δ C c l u : ℝ} {S : Set Space} (hS : IsCompact S)
    {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hBout : ∀ k a x, x ∉ S → B k (a, x) = 0)
    (hgout : ∀ a x, x ∉ S → ∀ k l, g k l (a, x) = g₀ k l)
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hg : ∀ k l, ContDiff ℝ ∞ (g k l))
    (hBl : ∀ k, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 3 (B k))
    (hBh : ∀ k, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (B k))
    (hgl : ∀ (j : Fin 3) k l,
      GraphAdjointGlobalJets aRef (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g k l)))
    (hgh : ∀ (j : Fin 3) k l, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (g k l)))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    (hH : ∀ a > aRef, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    (hc : 0 < c) (hell : ∀ a > aRef, ∀ x ξ, c * ‖ξ‖ ^ 2 ≤
      levelMetricSq (levelScheduleMetric g a x) ξ)
    {K : ℕ → ℝ} (i : ℕ) (hC : 2 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    {V₀ : ℝ → ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hl : 0 < l) (hlu : l ≤ u)
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V₀ P χ 0))
    (hper : ∀ v, Function.Periodic (fun θ ↦ levelGapProfiles V₀ P χ 0 (v, θ)) Real.pi)
    (hχ : ∀ v ∉ Icc l u, χ v = 0)
    (hband : ∀ a > aRef, ∀ y ξ,
      levelGapAngularRadius (levelScheduleMetric g a y) (sourceScheduleScale h δ a) ξ ∈ Icc l u →
      ξ ∈ annularBand (sourceScheduleScale h δ a) (K i) (C / 2)) :
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
      ∀ {A t : ℕ → ℝ}, (∀ j, 0 < t j) → (∀ j, 0 ≤ A j) → 1 ≤ A i →
      ∀ (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
      (a : ℝ), aRef < a → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (kernels : ℕ → ST × Space → ℝ) (b : ℝ) {V w : ST → ℝ},
      ContDiff ℝ ∞ V → ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)),
      (∀ y, p₁ (a, y) = ((sourceScheduleScale h δ a)⁻¹ * w (a, y) : ℝ)) →
      (∀ y, p₂ (a, y) = (scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) →
      ∀ Q : Blocks,
      let H := sourceScheduleScale h δ
      (∀ k l v, Q k l v =ᵐ[volume] weylFourierOp Σ
        (levelGapPhysicalAmplitude V₀ P χ 0 (fun z : ST ↦ levelScheduleMetric g z.1 z.2)
          H (levelGapFastPhase h δ) y₀ k l a) v) →
      let N := delayedLevelCount A hs a
      let F := smoothLevel (100 * δ) (δ / 32) A t i
      let rr := levelRamp (A i) (Real.sqrt (A i))
      let z := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
      let pairs := physicalLevelTestPairs H A kernels w
      let density := H a ^ (1 / 4 : ℝ) *
        (lpNorm (levelWeightedOutput (levelDelayLog h δ a)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹ (a, ξ)))
            (pairs 0 a)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C (a, ξ))⁻¹ •
            weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume ^ 2)
      |((2 * rr a * deriv rr a - rr a ^ 2 * (2 * deriv F a + δ / 2)) *
        (Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ))) * inner ℝ z (levelGapWeylBlock Q z)| ≤
        D N * density := by
  have hC₁ : 1 ≤ C := one_le_two.trans hC
  have hC₂ : 1 ≤ C / 2 := by linarith only [hC]
  have hKp (j : ℕ) : 0 < K j :=
    (div_pos_iff_of_pos_right (zero_lt_one.trans_le hC₁)).mp (two_pos.trans (hK j))
  obtain ⟨Loc, Far, hLoc, hFar, hmass⟩ := exists_realized_level_gap_insertion_remainder_costs
    hS hBout hBl hBh hH hB hh hh₁ hδ hC₁ hK hsep
  have hsupport (v : ℝ) (hv : v ∉ Icc l u) (θ : ℝ) :
      levelGapProfiles V₀ P χ 0 (v, θ) = 0 :=
    levelGapProfiles_eq_zero_of_cutoff_zero (hχ v hv) 0 θ
  have hen (m : ℕ) (e : Fin 2 × Fin 2) :=
    exists_scheduled_physical_hill_amplitude_bounds hh hc hl hlu 0 hprof hper hsupport
      hS hy₀ hg hgout hell (fun a ha ↦ (hH a ha).2) hgl hgh e.1 e.2 m
  choose L D hL hD hb using hen
  let LL m := ∑ e, L m e
  let DD m := ∑ e, D m e
  have hLL m : 0 ≤ LL m := Finset.sum_nonneg fun e _ ↦ hL m e
  have hDD m : 0 ≤ DD m := Finset.sum_nonneg fun e _ ↦ hD m e
  let m (n : ℕ) := 2 * (2 * n + 20)
  have hcost (n : ℕ) := exists_uniform_level_gap_differentiated_weight_cost
    (γ := 100 * δ) (c := DD) hKp hC₂ hδ (hLL (m n))
    (mul_nonneg two_pos.le hFar) hDD hLoc
  choose Cost hCost hcost using hcost
  refine ⟨fun n ↦ Cost n i n, fun n ↦ hCost n i n, ?_⟩
  intro A t ht hA hAi hs a ha ha₀ hlog kernels b V w hV hw hwc p₁ p₂ hp₁ hp₂ Q H hQ
    N F rr z pairs density
  obtain ⟨hm₀, hm₁⟩ := hmass ht hA hs a ha ha₀ hlog (100 * δ) b i i le_rfl kernels
    hg hV hw hwc p₁ p₂ hp₁ hp₂
  have hf := level_gap_rows_separated_sq_le (z := z) (N := 2 * N + 20) (hH a ha).1 hm₁
  let q := fun k l ↦ levelGapPhysicalAmplitude V₀ P χ 0
    (fun z : ST ↦ levelScheduleMetric g z.1 z.2) H (levelGapFastPhase h δ) y₀ k l a
  have hqm k l : Measurable (Function.uncurry (q k l)) :=
    measurable_physical_hill_profile_amplitude hl 0 hprof hsupport hg a H _ y₀ k l
  have hqb k l x ξ : q k l x ξ ≠ 0 → ξ ∈ annularBand (H a) (K i) (C / 2) := by
    intro hq
    by_contra hx
    exact hq (levelGapPhysicalAmplitude_eq_zero (V := V₀) (S := P) (j := 0)
      (B := fun z : ST ↦ levelScheduleMetric g z.1 z.2)
      (H := H) (θ := levelGapFastPhase h δ) (t := a) (ξ := ξ) hχ
      (fun y hy ↦ hx (hband a ha y ξ hy)) y₀ k l x)
  have henv (e : Fin 2 × Fin 2) := hb (m N) e a ha
  dsimp only at henv
  choose E hEm hE0 hEb _ hEi hEL hEn hED using henv
  let Es x := ∑ e, E e x
  have hEs : Measurable Es := Finset.measurable_fun_sum _ fun e _ ↦ hEm e
  have hqE k l x ξ : ‖q k l x ξ‖ ≤ Es x :=
    (hEb (k, l) x ξ).trans (Finset.single_le_sum (fun e _ ↦ hE0 e x) (Finset.mem_univ _))
  have hsum (d : ℕ) (hd : ∀ e, Integrable (fun x ↦ E e x * (1 + ‖x‖) ^ d) Σ) :
      Integrable (fun x ↦ Es x * (1 + ‖x‖) ^ d) Σ ∧
      (∫ x, Es x * (1 + ‖x‖) ^ d ∂Σ) = ∑ e, ∫ x, E e x * (1 + ‖x‖) ^ d ∂Σ := by
    simp only [Es, Finset.sum_mul]
    exact ⟨integrable_finsetSum _ fun e _ ↦ hd e, integral_finsetSum _ fun e _ ↦ hd e⟩
  obtain ⟨hi₀, he₀⟩ := hsum 5 hEi
  obtain ⟨hi₁, he₁⟩ := hsum (2 * m N + 5) hEn
  have hEpos x : 0 ≤ Es x := Finset.sum_nonneg fun e _ ↦ hE0 e x
  have hle₀ x : Es x ≤ Es x * (1 + ‖x‖) ^ 5 :=
    le_mul_of_one_le_right (hEpos x) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
  have hle₁ x : ‖x‖ ^ (2 * m N + 5) * Es x ≤ Es x * (1 + ‖x‖) ^ (2 * m N + 5) := by
    rw [mul_comm _ (Es x)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x)
      (le_add_of_nonneg_left zero_le_one) _) (hEpos x)
  have hI₀ : Integrable Es Σ := hi₀.mono' hEs.aestronglyMeasurable
    (.of_forall fun x ↦ (Real.norm_of_nonneg (hEpos x)).symm ▸ hle₀ x)
  have hI₁ : Integrable (fun x ↦ ‖x‖ ^ (2 * m N + 5) * Es x) Σ :=
    hi₁.mono' ((continuous_norm.measurable.pow_const _).mul hEs).aestronglyMeasurable
      (.of_forall fun x ↦ (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) _) (hEpos x))).symm ▸ hle₁ x)
  have hB₀ : (∫ x, Es x ∂Σ) ≤ LL (m N) := by
    rw [show LL (m N) = ∑ e, L (m N) e from rfl]
    exact (integral_mono hI₀ hi₀ hle₀).trans (he₀ ▸ Finset.sum_le_sum fun e _ ↦ hEL e)
  have hB₁ : (∫ x, ‖x‖ ^ (2 * m N + 5) * Es x ∂Σ) ≤ DD (m N) * (H a)⁻¹ ^ (m N + 5) := by
    rw [show DD (m N) = ∑ e, D (m N) e from rfl, Finset.sum_mul]
    exact (integral_mono hI₁ hi₁ hle₁).trans (he₁ ▸ Finset.sum_le_sum fun e _ ↦ hED e)
  exact hcost N A t i N a (H a) hAi (hH a ha).1 (hH a ha).2 Q q Es z density
    hQ hqm hqb hEs hqE hI₀ hB₀ hI₁ hB₁ hm₀ hf

local notation "GapL²" => WithLp 2 (L² × L²)
local notation "sh" => (fun p : Space × Space ↦ ‖Prod.fst p‖ + ‖Prod.snd p‖)

private theorem endpoint_transport_bound
    {H I₀ I₁ d₀ d₁ F r ρ Loc Far e P k : ℝ} {n : ℕ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hr : r ^ 2 ≤ 1)
    (hP : 0 ≤ P) (hk : 0 ≤ k) (hI₀ : 0 ≤ I₀) (hI₁ : 0 ≤ I₁) (hd₁ : 0 ≤ d₁)
    (h₀ : I₀ ≤ d₀) (h₁ : I₁ ≤ d₁ * H⁻¹ ^ ((4 * n + 45 : ℕ) + 5))
    {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hloc : Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * (x + y) ^ 2 ≤ Loc * ρ)
    (hfar : Real.exp (-F) ^ 2 * (H ^ (2 * n + 20)) ^ 2 * (X ^ 2 + Y ^ 2) ≤ Far * ρ)
    (he : |e| ≤ 4 * (P * I₀) * (x ^ 2 + y ^ 2) +
      4 * (k * P * I₁) * H ^ (2 * (4 * n + 45)) * (X ^ 2 + Y ^ 2)) :
    |(r ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)) * e| ≤
      (4 * (P * d₀) * Loc + 4 * (k * P * d₁) * Far) * ρ := by
  let m : ℕ := 4 * n + 45
  have hpow : H ^ (2 * m) * H⁻¹ ^ (m + 5) = (H ^ (2 * n + 20)) ^ 2 := by
    rw [show 2 * m = (2 * n + 20) * 2 + (m + 5) by dsimp [m]; omega, pow_add,
      mul_assoc, ← mul_pow, mul_inv_cancel₀ hH.ne', one_pow, mul_one, pow_mul]
  have hhi : k * P * I₁ * H ^ (2 * m) ≤ (k * P * d₁) * (H ^ (2 * n + 20)) ^ 2 := by
    rw [← hpow]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
      (mul_nonneg hk hP)) (pow_nonneg hH.le _)).trans_eq (by ring)
  have hfin := level_gap_projected_separated_cost_le (E := Real.exp (-F) ^ 2)
    (B₀ := P * I₀) (B₁ := k * P * I₁ * H ^ (2 * m))
    (by positivity) (Real.rpow_nonneg hH.le _) (Real.rpow_le_one hH.le hH₁ (by norm_num))
    hx hy (mul_nonneg hP hI₀) (mul_le_mul_of_nonneg_left h₀ hP)
    (mul_nonneg (mul_nonneg (mul_nonneg hk hP) hI₁) (pow_nonneg hH.le _))
    (mul_nonneg (mul_nonneg hk hP) hd₁) hhi
    (he.trans_eq (by dsimp [m]; ring)) hloc
    (hfar.trans_eq (show Far * ρ = 2 * (Far / 2) * ρ by ring))
  have hexp : Real.exp (-2 * F) = Real.exp (-F) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 * Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ))]
  refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg e)).trans (hfin.trans_eq (by ring))
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hr

private theorem endpoint_drift_product_moments
    {B : Fin 3 → ST → ℝ} {a H L D U V : ℝ}
    (b : Fin 3 → Sc) (hb : ∀ i y, b i y = (B i (a, y) : ℂ))
    (hH : 0 < H) (hH₁ : H ≤ 1) (hL : 0 ≤ L) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (m : ℕ) {E : Space → ℝ} (hEm : Measurable E) (hE0 : ∀ z, 0 ≤ E z)
    (hElo : Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ)
    (hEhi : Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * m + 5)) Σ)
    (hEL : (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L)
    (hED : (∫ z, E z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5))
    (hDL : (∫ z, levelGapDriftDensity B a z * (1 + ‖z‖) ^ 5) ≤ U)
    (hDD : (∫ z, levelGapDriftDensity B a z * (1 + ‖z‖) ^ (2 * m + 5)) ≤
      V * H ^ (-(((2 * m + 5 + 2 : ℕ) : ℝ) / 2))) :
    let M := fun p : Space × Space ↦ E p.1 * levelGapDriftDensity B a p.2 * (1 + sh p) ^ 5
    Integrable M (Σ.prod volume) ∧ (∫ p, M p ∂(Σ.prod volume)) ≤ L * U ∧
    Integrable (fun p ↦ sh p ^ (2 * m) * M p) (Σ.prod volume) ∧
    (∫ p, sh p ^ (2 * m) * M p ∂(Σ.prod volume)) ≤
      (2 ^ (2 * m) * (D * U + L * V)) * H⁻¹ ^ (m + 5) := by
  intro M
  have hD0 (z : Space) : 0 ≤ levelGapDriftDensity B a z := by
    unfold levelGapDriftDensity
    positivity
  obtain ⟨hi₀, hb₀⟩ := level_gap_physical_drift_product_moment_le b hb hEm hE0
    (k := 0) (n := 5) (by norm_num) hElo
  simp only [pow_zero, one_mul] at hi₀ hb₀
  have hnon (j : ℕ) : 0 ≤ ∫ z, levelGapDriftDensity B a z * (1 + ‖z‖) ^ j :=
    integral_nonneg fun z ↦ mul_nonneg (hD0 z) (by positivity)
  obtain ⟨hi₁, hb₁⟩ := level_gap_drift_pair_moment_le hEm
    (measurable_level_gap_physical_drift (H := 1) b hb).2 hE0 hD0 (2 * m)
    hElo hEhi (integrable_levelGapDriftDensity_one_add_pow b hb 5)
    (integrable_levelGapDriftDensity_one_add_pow b hb (2 * m + 5))
  refine ⟨hi₀, hb₀.trans (mul_le_mul hEL hDL (hnon 5) hL), hi₁, hb₁.trans ?_⟩
  have hpow : H ^ (-(((2 * m + 5 + 2 : ℕ) : ℝ) / 2)) ≤ H⁻¹ ^ (m + 5) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hH.le]
    refine Real.rpow_le_rpow_of_exponent_ge hH hH₁ ?_
    push_cast
    linarith
  have hbound := hDD.trans (mul_le_mul_of_nonneg_left hpow hV)
  calc
    _ ≤ 2 ^ (2 * m) * ((D * H⁻¹ ^ (m + 5)) * U + L * (V * H⁻¹ ^ (m + 5))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hED hDL (hnon 5) (by positivity))
        (mul_le_mul hEL hbound (hnon _) hL)) (by positivity)
    _ = _ := by ring

private theorem endpoint_transport_envelope_sum
    {H : ℝ} (hH : 0 ≤ H) (m : ℕ) (q : Fin 2 → Fin 2 → Space → Space → ℂ)
    (L D : Fin 2 × Fin 2 → ℝ)
    (h : ∀ e : Fin 2 × Fin 2, ∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∀ x ξ, ‖q e.1 e.2 x ξ‖ ≤ E x) ∧
      (∀ x ξ η, ‖q e.1 e.2 x ξ - q e.1 e.2 x η‖ ≤ H * E x * ‖ξ - η‖) ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ L e ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (2 * m + 5)) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ (2 * m + 5) ∂Σ) ≤ D e * H⁻¹ ^ (m + 5)) :
    ∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∀ k l x ξ, ‖q k l x ξ‖ ≤ E x) ∧
      (∀ k l x ξ η, ‖q k l x ξ - q k l x η‖ ≤ H * E x * ‖ξ - η‖) ∧
      Integrable E Σ ∧ Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ ∑ e, L e ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (2 * m + 5)) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ (2 * m + 5) ∂Σ) ≤ (∑ e, D e) * H⁻¹ ^ (m + 5) := by
  choose E hEm hE hq hl hi hb hi' hb' using h
  let F x := ∑ e, E e x
  have hF : Measurable F := Finset.measurable_fun_sum _ fun e _ ↦ hEm e
  have hF₀ x : 0 ≤ F x := Finset.sum_nonneg fun e _ ↦ hE e x
  have he e x : E e x ≤ F x := Finset.single_le_sum (fun e _ ↦ hE e x) (Finset.mem_univ e)
  have hsum (j : ℕ) (hj : ∀ e, Integrable (fun x ↦ E e x * (1 + ‖x‖) ^ j) Σ) :
      Integrable (fun x ↦ F x * (1 + ‖x‖) ^ j) Σ ∧
      (∫ x, F x * (1 + ‖x‖) ^ j ∂Σ) = ∑ e, ∫ x, E e x * (1 + ‖x‖) ^ j ∂Σ := by
    simp only [F, Finset.sum_mul]
    exact ⟨integrable_finsetSum _ fun e _ ↦ hj e, integral_finsetSum _ fun e _ ↦ hj e⟩
  obtain ⟨hI, hEq⟩ := hsum 5 hi
  obtain ⟨hI', hEq'⟩ := hsum _ hi'
  refine ⟨F, hF, hF₀, fun k l x ξ ↦ (hq (k, l) x ξ).trans (he (k, l) x), ?_, ?_,
    hI, hEq ▸ Finset.sum_le_sum (fun e _ ↦ hb e), hI', ?_⟩
  · intro k l x ξ η
    exact (hl (k, l) x ξ η).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (he (k, l) x) hH) (norm_nonneg _))
  · refine hI.mono' hF.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hF₀ x)]
    exact le_mul_of_one_le_right (hF₀ x) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
  · rw [hEq', Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ ↦ hb' e

private theorem endpoint_differentiable_transport {B : Fin 3 → ScalarCoordinates 3 → ℝ}
    {v : ScalarCoordinates 3 → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hv : ContDiff ℝ ∞ v) :
    Differentiable ℝ (scalarTransport B v) := by
  have aux {f : ScalarCoordinates 3 → ℝ} (hf : ContDiff ℝ ∞ f) (d : ScalarCoordinates 3) :
      Differentiable ℝ (fun x ↦ fderiv ℝ f x d) :=
    by
      have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
      exact (hd.clm_apply (contDiff_const (c := d))).differentiable (by simp)
  unfold scalarTransport scalarSkewDirection
  exact (aux hv _).add (Differentiable.sum fun i _ ↦
    (((hB i).differentiable (by simp)).smul (aux hv _)
      |>.add (aux ((hB i).smul hv) _)).const_smul _)

/-- Proof of Lemma 9.4: the signed transport row on the physical endpoint slices. The
schedule-independent budget is chosen using a split product moment of the cutoff envelope and the
drift density. The drift rows are identified with the divided commutator before taking absolute
values. -/
theorem exists_level_gap_endpoint_transport_row_cost
    {aRef h δ C c l u : ℝ} {S : Set Space} (hS : IsCompact S)
    {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hBout : ∀ k a x, x ∉ S → B k (a, x) = 0)
    (hgout : ∀ a x, x ∉ S → ∀ k l, g k l (a, x) = g₀ k l)
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hg : ∀ k l, ContDiff ℝ ∞ (g k l))
    (hBl : ∀ k, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 7 (B k))
    (hBh : ∀ k, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (B k))
    (hgl : ∀ (j : Fin 3) k l,
      GraphAdjointGlobalJets aRef (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g k l)))
    (hgh : ∀ (j : Fin 3) k l, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (g k l)))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    (hH : ∀ a > aRef, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    (hc : 0 < c) (hell : ∀ a > aRef, ∀ x ξ, c * ‖ξ‖ ^ 2 ≤
      levelMetricSq (levelScheduleMetric g a x) ξ)
    {K : ℕ → ℝ} (i : ℕ) (hC : 2 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    {V₀ : ℝ → ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hl : 0 < l) (hlu : l ≤ u)
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V₀ P χ 0))
    (hper : ∀ v, Function.Periodic (fun θ ↦ levelGapProfiles V₀ P χ 0 (v, θ)) Real.pi)
    (hχ : ∀ v ∉ Icc l u, χ v = 0)
    (hband : ∀ a > aRef, ∀ y ξ,
      levelGapAngularRadius (levelScheduleMetric g a y) (sourceScheduleScale h δ a) ξ ∈ Icc l u →
      ξ ∈ annularBand (sourceScheduleScale h δ a) (K i) (C / 2)) :
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
      ∀ {A t : ℕ → ℝ}, (∀ j, 0 < t j) → (∀ j, 0 ≤ A j) →
      ∀ (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
      (a : ℝ), aRef < a → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (kernels : ℕ → ST × Space → ℝ) (b : ℝ) {V w : ST → ℝ},
      ContDiff ℝ ∞ V → ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)),
      (∀ y, p₁ (a, y) = ((sourceScheduleScale h δ a)⁻¹ * w (a, y) : ℝ)) →
      (∀ y, p₂ (a, y) = (scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) →
      ∀ (Q : Blocks) (d : L² × L²) (BQz : GapL²),
      let H := sourceScheduleScale h δ
      let metric := fun z : ST ↦ levelScheduleMetric g z.1 z.2
      let θ := levelGapFastPhase h δ
      let Z₁ := fun x : ScalarCoordinates 3 ↦ (H x.1)⁻¹ * w (levelPhysicalCoordinates x)
      let Z₂ := scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates) (w ∘ levelPhysicalCoordinates)
      let W := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V₀ P χ 0 metric H θ a) y₀
      let f : Fin 2 → Sc := ![𝓕 (physicalGapSchwartzSlice p₁ a), 𝓕 (physicalGapSchwartzSlice p₂ a)]
      (∀ k l v, Q k l v =ᵐ[volume] weylFourierOp Σ
        (levelGapPhysicalAmplitude V₀ P χ 0 metric H θ y₀ k l a) v) →
      ((d.1 : Space → ℂ) =ᵐ[volume] fun y ↦ (annularPhysicalDrift
        (fun k ↦ B k ∘ levelPhysicalCoordinates) Z₁ (scalarSliceMap a y) : ℝ)) →
      ((d.2 : Space → ℂ) =ᵐ[volume] fun y ↦ (annularPhysicalDrift
        (fun k ↦ B k ∘ levelPhysicalCoordinates) Z₂ (scalarSliceMap a y) : ℝ)) →
      (∀ k, (T (physicalGapRow BQz k) : L²) =ᵐ[volume]
        (levelGapTransportKernel B a).action (W.action (fun l ↦ f l)) k) →
      let N := delayedLevelCount A hs a
      let F := smoothLevel (100 * δ) (δ / 32) A t i
      let rr := levelRamp (A i) (Real.sqrt (A i))
      let z := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
      let pairs := physicalLevelTestPairs H A kernels w
      let density := H a ^ (1 / 4 : ℝ) *
        (lpNorm (levelWeightedOutput (levelDelayLog h δ a)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹ (a, ξ)))
            (pairs 0 a)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C (a, ξ))⁻¹ •
            weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume ^ 2)
      |(rr a ^ 2 * Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ)) *
        inner ℝ z (BQz - levelGapWeylBlock Q (WithLp.toLp 2 d))| ≤ D N * density := by
  have hC₁ : 1 ≤ C := one_le_two.trans hC
  have hC₂ : 1 ≤ C / 2 := by linarith only [hC]
  have hKp : 0 < K i :=
    (div_pos_iff_of_pos_right (zero_lt_one.trans_le hC₁)).mp (two_pos.trans (hK i))
  obtain ⟨Loc, Far, hLoc, hFar, hmass⟩ := exists_realized_level_gap_insertion_remainder_costs
    hS hBout (fun k ↦ (hBl k).of_le (by decide)) hBh hH hB hh hh₁ hδ hC₁ hK hsep
  obtain ⟨U, Vd, hU, hVd, hdrift⟩ := exists_levelGapDriftDensity_moment_bounds hS hBout hBl hBh hH hB
  obtain ⟨bs, hbs, -⟩ := exists_levelGapDriftDensity_slices hB
    (fun k a ↦ HasCompactSupport.intro hS (hBout k a))
  have hsupport (v : ℝ) (hv : v ∉ Icc l u) (θ : ℝ) :
      levelGapProfiles V₀ P χ 0 (v, θ) = 0 :=
    levelGapProfiles_eq_zero_of_cutoff_zero (hχ v hv) 0 θ
  have hen (m : ℕ) (e : Fin 2 × Fin 2) :=
    exists_scheduled_physical_hill_amplitude_bounds hh hc hl hlu 0 hprof hper hsupport
      hS hy₀ hg hgout hell (fun a ha ↦ (hH a ha).2) hgl hgh e.1 e.2 m
  choose L D hL hD henv using hen
  let m (n : ℕ) := 4 * n + 45
  let P4 := (2 + 2 * (C / 2) * K i) ^ 4
  let k n := (K i / (2 * (C / 2)))⁻¹ ^ (2 * m n)
  let d₀ n := (∑ e, L (m n) e) * U
  let d₁ n := 2 ^ (2 * m n) * ((∑ e, D (m n) e) * U + (∑ e, L (m n) e) * Vd (2 * m n + 5))
  have hP4 : 0 ≤ P4 := by dsimp [P4]; positivity
  have hk n : 0 ≤ k n := by dsimp [k]; positivity
  have hd₀ n : 0 ≤ d₀ n := mul_nonneg (Finset.sum_nonneg fun e _ ↦ hL (m n) e) hU
  have hd₁ n : 0 ≤ d₁ n := mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg (Finset.sum_nonneg fun e _ ↦ hD (m n) e) hU)
    (mul_nonneg (Finset.sum_nonneg fun e _ ↦ hL (m n) e) (hVd _)))
  refine ⟨fun n ↦ 4 * (P4 * d₀ n) * Loc i n + 4 * (k n * P4 * d₁ n) * (2 * Far),
    fun n ↦ by have := hk n; have := hd₀ n; have := hd₁ n; have := hLoc i n; positivity, ?_⟩
  intro A t ht hA hs a ha ha₀ hlog kernels b V w hV hw hwc p₁ p₂ hp₁ hp₂ Q d BQz
    H metric θ Z₁ Z₂ W f hQ hd₁' hd₂' hBQz N F rr z pairs density
  obtain ⟨hm₀, hm₁⟩ := hmass ht hA hs a ha ha₀ hlog (100 * δ) b i i le_rfl kernels
    hg hV hw hwc p₁ p₂ hp₁ hp₂
  have hf := level_gap_rows_separated_sq_le (z := z) (N := 2 * N + 20) (hH a ha).1 hm₁
  let q := fun k l ↦ levelGapPhysicalAmplitude V₀ P χ 0 metric H θ y₀ k l a
  have hqm k l : Measurable (Function.uncurry (q k l)) :=
    measurable_physical_hill_profile_amplitude hl 0 hprof hsupport hg a H θ y₀ k l
  have hqb k l x ξ : q k l x ξ ≠ 0 → ξ ∈ annularBand (H a) (K i) (C / 2) := by
    intro hq
    by_contra hx
    exact hq (levelGapPhysicalAmplitude_eq_zero (V := V₀) (S := P) (j := 0)
      (B := metric) (H := H) (θ := θ) (t := a) (ξ := ξ) hχ
      (fun y hy ↦ hx (hband a ha y ξ hy)) y₀ k l x)
  obtain ⟨E, hEm, hE0, hEb, hElip, hEi, hElo, hEL, hEhi, hED⟩ :=
    endpoint_transport_envelope_sum (hH a ha).1.le (m N) q (L (m N)) (D (m N))
      (fun e ↦ henv (m N) e a ha)
  obtain ⟨hM₀, hb₀, hM₁, hb₁⟩ := endpoint_drift_product_moments (bs a) (hbs a)
    (hH a ha).1 (hH a ha).2 (Finset.sum_nonneg fun e _ ↦ hL (m N) e)
    (Finset.sum_nonneg fun e _ ↦ hD (m N) e) (hVd _) (m N) hEm hE0 hElo hEhi hEL hED
    (hdrift a ha).1 ((hdrift a ha).2 (2 * m N + 5))
  obtain ⟨J, hJ, hJb⟩ := exists_level_gap_actual_drift_block_quadratic_bound
    (V := V₀) (S₀ := P) (χ := χ) (g := metric) (H := H) (θ := θ)
    (hH a ha).1 (hH a ha).2 hKp hC₂ (bs a) (hbs a) y₀ hEm hE0 (2 * m N)
    hqm hEb hElip hqb hM₀ hM₁
  have hB' k : ContDiff ℝ ∞ (B k ∘ levelPhysicalCoordinates) :=
    (hB k).comp levelPhysicalCoordinates.contDiff
  have hZ₁ : Differentiable ℝ Z₁ := by
    have hsH : ContDiff ℝ ∞ H :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hp a' : H a' ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
    exact (((hsH.inv hp).comp contDiff_fst).mul (hw.comp levelPhysicalCoordinates.contDiff)).differentiable (by simp)
  have hZ₂ : Differentiable ℝ Z₂ := endpoint_differentiable_transport hB'
    (hw.comp levelPhysicalCoordinates.contDiff)
  have he := inner_physical_gap_transport_row_eq (V₀ := V₀) (P := P) (χ := χ)
    (m := metric) (H := H) (θ := θ) (y₀ := y₀) (Z₁ := Z₁) (Z₂ := Z₂)
    (hH a ha).1.ne' (bs a) (hbs a) p₁ p₂ (fun y ↦ by
      have hs : levelPhysicalCoordinates (scalarSliceMap a y) = (a, y) := by
        change levelPhysicalCoordinates (levelPhysicalCoordinates.symm (a, y)) = _
        exact levelPhysicalCoordinates.apply_symm_apply _
      change p₁ (a, y) = ((H a)⁻¹ * w (levelPhysicalCoordinates (scalarSliceMap a y)) : ℝ)
      rw [hs]
      exact hp₁ y) hp₂
    (fun k ↦ (hB' k).differentiable (by simp)) hZ₁ hZ₂ d hd₁' hd₂' Q J
    hqm hEi hEb hQ hJ BQz hBQz
  let M := fun p : Space × Space ↦ E p.1 * levelGapDriftDensity B a p.2 * (1 + sh p) ^ 5
  have hM (p : Space × Space) : 0 ≤ M p := by
    have := hE0 p.1
    unfold M levelGapDriftDensity
    positivity
  rw [he, abs_mul, abs_neg, ← abs_mul]
  exact endpoint_transport_bound (n := N) (hH a ha).1 (hH a ha).2
    (levelRamp_sq_le_one (A i) (Real.sqrt (A i)) a).2 hP4 (hk N)
    (integral_nonneg hM) (integral_nonneg fun p ↦ mul_nonneg (by positivity) (hM p)) (hd₁ N)
    hb₀ hb₁ (norm_nonneg _) (norm_nonneg _) hm₀ hf (hJb z)

/-- Proof of Lemma 9.4: the endpoint slow-Hill row with the spatial slow-entry jet bounds as inputs.
Using an increased moment order allows the same separated mass estimate as for the transport row. -/
theorem exists_level_gap_endpoint_slow_row_cost_of_jets
    {aRef h δ C l u : ℝ} {S : Set Space} (hS : IsCompact S) (y₀ : Space)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hBout : ∀ k a x, x ∉ S → B k (a, x) = 0)
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hg : ∀ k l, ContDiff ℝ ∞ (g k l))
    (hBl : ∀ k, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 3 (B k))
    (hBh : ∀ k, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (B k))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    (hH : ∀ a > aRef, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    {K : ℕ → ℝ} (i : ℕ) (hC : 2 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hχ : ∀ v ∉ Icc l u, χ v = 0)
    (hband : ∀ a > aRef, ∀ y ξ,
      levelGapAngularRadius (levelScheduleMetric g a y) (sourceScheduleScale h δ a) ξ ∈ Icc l u →
      ξ ∈ annularBand (sourceScheduleScale h δ a) (K i) (C / 2))
    {Ls : ℝ} {Ds : ℕ → ℝ} (hLs : 0 ≤ Ls) :
    let H := sourceScheduleScale h δ
    let m := fun z : ST ↦ levelScheduleMetric g z.1 z.2
    let θ := levelGapFastPhase h δ
    let f := fun a (e : Fin 2 × Fin 2) ↦ levelGapSlowEntry P χ m H θ a e.1 e.2
    (∀ a > aRef, ∀ e, ContDiff ℝ ∞ (Function.uncurry (f a e))) →
    (∀ a > aRef, ∀ e ξ, tsupport (fun y ↦ f a e y ξ - f a e y₀ ξ) ⊆ S) →
    (∀ a > aRef, ∀ e j, j ≤ 10 → ∀ y ξ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f a e x ξ - f a e y₀ ξ) y‖ ≤ Ls) →
    (∀ a > aRef, ∀ e n j, j ≤ 2 * (2 * (n + 3) + 5 + 5) → ∀ y ξ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f a e x ξ - f a e y₀ ξ) y‖ ≤
        Ds n * (H a)⁻¹ ^ (2 * (n + 3) + 5 + 5)) →
    (∀ a > aRef, ∀ e ξ, ‖f a e y₀ ξ‖ ≤ Ls) →
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
      ∀ {A t : ℕ → ℝ}, (∀ j, 0 < t j) → (∀ j, 0 ≤ A j) →
      ∀ (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
      (a : ℝ), aRef < a → 0 ≤ a → 1 ≤ Real.log (H a)⁻¹ →
      ∀ (kernels : ℕ → ST × Space → ℝ) (b : ℝ) {V w : ST → ℝ},
      ContDiff ℝ ∞ V → ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)),
      (∀ y, p₁ (a, y) = ((H a)⁻¹ * w (a, y) : ℝ)) →
      (∀ y, p₂ (a, y) = (scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) →
      ∀ Q : Blocks,
      (∀ k l v, Q k l v =ᵐ[volume] weylFourierOp Σ
        (levelGapShiftAmplitude (f a (k, l)) (f a (k, l) y₀)) v) →
      let N := delayedLevelCount A hs a
      let F := smoothLevel (100 * δ) (δ / 32) A t i
      let rr := levelRamp (A i) (Real.sqrt (A i))
      let z := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
      let pairs := physicalLevelTestPairs H A kernels w
      let density := H a ^ (1 / 4 : ℝ) *
        (lpNorm (levelWeightedOutput (levelDelayLog h δ a)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹ (a, ξ)))
            (pairs 0 a)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C (a, ξ))⁻¹ •
            weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume ^ 2)
      |(rr a ^ 2 * Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ)) *
        inner ℝ z (levelGapWeylBlock Q z)| ≤ D N * density := by
  intro H m θ f hfs hfsupp hflo hfhi hfl
  have hC₁ : 1 ≤ C := one_le_two.trans hC
  have hC₂ : 1 ≤ C / 2 := by linarith only [hC]
  have hKp j : 0 < K j :=
    (div_pos_iff_of_pos_right (zero_lt_one.trans_le hC₁)).mp (two_pos.trans (hK j))
  obtain ⟨Loc, Far, hLoc, hFar, hmass⟩ := exists_realized_level_gap_insertion_remainder_costs
    hS hBout hBl hBh hH hB hh hh₁ hδ hC₁ hK hsep
  let stage (n : ℕ) := 2 * n + 17
  let Ld n := max Ls (Ds n)
  have hLd n : 0 ≤ Ld n := hLs.trans (le_max_left _ _)
  have hshift (n : ℕ) : (stage n - 17) / 2 = n := by dsimp [stage]; omega
  obtain ⟨Cost, hCost, hcost⟩ := exists_uniform_level_gap_slow_hill_cost
    (L := fun _ ↦ Ls) (D := fun _ ↦ Ld) (Loc := fun i n ↦ Loc i ((n - 17) / 2))
    (Far := fun _ _ ↦ 2 * Far) hKp hC₂ hS (fun _ ↦ hLs) (fun _ ↦ hLd)
    (fun i n ↦ hLoc i _) (fun _ _ ↦ mul_nonneg two_pos.le hFar)
  refine ⟨fun n ↦ Cost i (stage n), fun n ↦ hCost i (stage n), ?_⟩
  intro A t ht hA hs a ha ha₀ hlog kernels b V w hV hw hwc p₁ p₂ hp₁ hp₂ Q hQ
    N F rr z pairs density
  obtain ⟨hm₀, hm₁⟩ := hmass ht hA hs a ha ha₀ hlog (100 * δ) b i i le_rfl kernels
    hg hV hw hwc p₁ p₂ hp₁ hp₂
  have hf := level_gap_rows_separated_sq_le (z := z) (N := 2 * N + 20) (hH a ha).1 hm₁
  let G := enlargedThresholdProjection (C / 2) (H a) (K i)
  have hloc : Real.exp (-F a) ^ 2 * H a ^ (1 / 2 : ℝ) * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) ≤
      Loc i ((stage N - 17) / 2) * density := by
    rw [hshift]
    refine (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hH a ha).1.le _))).trans hm₀
    nlinarith only [mul_nonneg (norm_nonneg (G z.fst)) (norm_nonneg (G z.snd))]
  have hfar : Real.exp (-F a) ^ 2 * H a ^ (1 / 2 : ℝ) * H a ^ (2 * (stage N + 3)) *
      (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ (2 * Far) * density := by
    rw [show 2 * (stage N + 3) = (2 * N + 20) * 2 by dsimp [stage]; omega, pow_mul]
    calc
      _ ≤ Real.exp (-F a) ^ 2 * 1 * (H a ^ (2 * N + 20)) ^ 2 *
          (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
        gcongr
        exact Real.rpow_le_one (hH a ha).1.le (hH a ha).2 (by norm_num)
      _ ≤ _ := by rw [mul_one]; exact hf
  have hpow : 1 ≤ (H a)⁻¹ ^ (2 * (stage N + 3) + 5 + 5) :=
    one_le_pow₀ ((one_le_inv₀ (hH a ha).1).2 (hH a ha).2)
  exact hcost i (stage N) (S := P) (χ := χ) (g := m) (H := H) (θ := θ)
    (F := F a) (r := rr a) (hH a ha).1 (hH a ha).2 (levelRamp_sq_le_one _ _ _).2 hχ
    (hband a ha) y₀ Q z (hfs a ha) (hfsupp a ha) (hflo a ha)
    (fun e j hj y ξ ↦ (hfhi a ha e (stage N) j hj y ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hpow)))
    (hfl a ha) (fun e ξ ↦ (hfl a ha e ξ).trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (hLd _) hpow))) hQ hloc hfar

/-- Proof of Lemma 9.4: the ordered Hill row on the endpoint's actual Hill action and ordered
products, given normalized moments of the generator. The three cutoff moments are constructed from
the physical metric jets. -/
theorem exists_level_gap_endpoint_ordered_row_cost_of_generator_moments
    {aRef h δ C c l u : ℝ} {S : Set Space} (hS : IsCompact S)
    {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hBout : ∀ k a x, x ∉ S → B k (a, x) = 0)
    (hgout : ∀ a x, x ∉ S → ∀ k l, g k l (a, x) = g₀ k l)
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hg : ∀ k l, ContDiff ℝ ∞ (g k l))
    (hBl : ∀ k, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 3 (B k))
    (hBh : ∀ k, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (B k))
    (hgl : ∀ (j : Fin 3) k l,
      GraphAdjointGlobalJets aRef (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g k l)))
    (hgh : ∀ (j : Fin 3) k l, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (g k l)))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    (hH : ∀ a > aRef, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    (hc : 0 < c) (hell : ∀ a > aRef, ∀ x ξ, c * ‖ξ‖ ^ 2 ≤
      levelMetricSq (levelScheduleMetric g a x) ξ)
    {K : ℕ → ℝ} (i : ℕ) (hC : 2 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    {V₀ : ℝ → ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hl : 0 < l) (hlu : l ≤ u)
    (hprof : ∀ k, ContDiff ℝ ∞ (levelGapProfiles V₀ P χ k))
    (hper : ∀ k v, Function.Periodic (fun θ ↦ levelGapProfiles V₀ P χ k (v, θ)) Real.pi)
    (hχ : ∀ v ∉ Icc l u, χ v = 0)
    (hband : ∀ a > aRef, ∀ y ξ,
      levelGapAngularRadius (levelScheduleMetric g a y) (sourceScheduleScale h δ a) ξ ∈ Icc l u →
      ξ ∈ annularBand (sourceScheduleScale h δ a) (K i) (C / 2))
    {Lg Dg : ℕ → ℝ} (hLg : ∀ n, 0 ≤ Lg n) (hDg : ∀ n, 0 ≤ Dg n) :
    let H := sourceScheduleScale h δ
    let θ := levelGapFastPhase h δ
    let m := fun z : ST ↦ levelScheduleMetric g z.1 z.2
    let W := fun a k ↦ levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V₀ P χ k m H θ a) y₀
    let gext := fun a k l ↦ (g k l (a, y₀) : ℂ)
    let ah := fun a ↦ annularHillMatrixKernel (H a) (V₀ (θ a)) (gext a)
    (∀ a > aRef, ∀ (g₁ : Fin 3 → Fin 3 → Sc),
      (∀ k l y, (g k l (a, y) : ℂ) = gext a k l + g₁ k l y) → ∀ n,
      let j : ℕ := 4 * (n + 3) + 10
      ∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
        (∀ k l x ξ, ‖(ah a g₁).amplitude x ξ k l‖ ≤ E x * (1 + H a * ‖ξ‖) ^ 2) ∧
        (∀ k l x ξ η, ‖(ah a g₁).amplitude x ξ k l - (ah a g₁).amplitude x η k l‖ ≤
          H a * E x * (1 + H a * ‖ξ‖ + H a * ‖η‖) ^ 2 * ‖ξ - η‖) ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ Lg n ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (j + 5)) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ (j + 5) ∂Σ) ≤ Dg n * H a ^ (-((j : ℝ) + 10) / 2)) →
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
      ∀ {A t : ℕ → ℝ}, (∀ j, 0 < t j) → (∀ j, 0 ≤ A j) →
      ∀ (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
      (a : ℝ), aRef < a → 0 ≤ a → 1 ≤ Real.log (H a)⁻¹ →
      ∀ (kernels : ℕ → ST × Space → ℝ) (b : ℝ) {V w : ST → ℝ},
      ContDiff ℝ ∞ V → ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)),
      (∀ y, p₁ (a, y) = ((H a)⁻¹ * w (a, y) : ℝ)) →
      (∀ y, p₂ (a, y) = (scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) →
      ∀ (g₁ : Fin 3 → Fin 3 → Sc), (∀ k l, g₁ l k = g₁ k l) →
      (∀ k l y, (g k l (a, y) : ℂ) = gext a k l + g₁ k l y) →
      ∀ (Q : Fin 3 → Blocks) (v₀ : GapL²) (p : Fin 4 → GapL²),
      let f : Fin 2 → Sc := ![𝓕 (physicalGapSchwartzSlice p₁ a), 𝓕 (physicalGapSchwartzSlice p₂ a)]
      (∀ j k l v, Q j k l v =ᵐ[volume] weylFourierOp Σ (fun x ξ ↦ (W a j).amplitude x ξ k l) v) →
      (∀ k, (T (physicalGapRow v₀ k) : L²) =ᵐ[volume]
        (ah a g₁).adjoint.action ((W a 0).action (fun l ↦ f l)) k) →
      (∀ j k, (T (physicalGapRow (p j) k) : L²) =ᵐ[volume]
        (gapOrderedFactors (ah a g₁) (W a 0) (W a 1) (W a 2) j).1.principalProductAction
          (gapOrderedFactors (ah a g₁) (W a 0) (W a 1) (W a 2) j).2 (fun l ↦ f l) k) →
      let N := delayedLevelCount A hs a
      let F := smoothLevel (100 * δ) (δ / 32) A t i
      let rr := levelRamp (A i) (Real.sqrt (A i))
      let z := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
      let M := annularPhysicalHillAction (H a) (V₀ (θ a)) (gext a) g₁
        (physicalGapSchwartzSlice p₁ a, physicalGapSchwartzSlice p₂ a)
      let Az := WithLp.toLp 2 ((annularRealSchwartzPart M.1).toLp 2 volume,
        (annularRealSchwartzPart M.2).toLp 2 volume)
      let pairs := physicalLevelTestPairs H A kernels w
      let density := H a ^ (1 / 4 : ℝ) *
        (lpNorm (levelWeightedOutput (levelDelayLog h δ a)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹ (a, ξ)))
            (pairs 0 a)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C (a, ξ))⁻¹ •
            weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume ^ 2)
      |(rr a ^ 2 * Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ)) * (H a)⁻¹ *
        (inner ℝ z (v₀ - p 0) + inner ℝ z (levelGapWeylBlock (Q 0) Az - p 1) -
          inner ℝ z ((levelGapWeylBlock (Q 1)).adjoint (levelGapWeylBlock (Q 1) z) - p 2) -
          inner ℝ z ((levelGapWeylBlock (Q 2)).adjoint (levelGapWeylBlock (Q 2) z) - p 3))| ≤
        D N * density := by
  intro H θ m W gext ah hgen
  have hC₁ : 1 ≤ C := one_le_two.trans hC
  have hC₂ : 1 ≤ C / 2 := by linarith only [hC]
  have hKp j : 0 < K j :=
    (div_pos_iff_of_pos_right (zero_lt_one.trans_le hC₁)).mp (two_pos.trans (hK j))
  obtain ⟨Loc, Far, hLoc, hFar, hmass⟩ := exists_realized_level_gap_insertion_remainder_costs
    hS hBout hBl hBh hH hB hh hh₁ hδ hC₁ hK hsep
  have hb n := exists_physical_gap_hill_cutoff_kernel_budgets hh hc hl hlu hprof hper hχ
    hS hy₀ hg hgout hell (fun a ha ↦ (hH a ha).2) hgl hgh n
  dsimp only at hb
  choose L D hL hD hcut using hb
  let stage (n : ℕ) := 2 * n + 17
  have hshift (n : ℕ) : (stage n - 17) / 2 = n := by dsimp [stage]; omega
  obtain ⟨Cost, hCost, hcost⟩ := exists_uniform_level_gap_ordered_hill_cost
    (L := fun _ n ↦ L n + Lg n) (D := fun _ n ↦ D n + Dg n)
    (Loc := fun i n ↦ Loc i ((n - 17) / 2)) (Far := fun _ _ ↦ 2 * Far) hKp hC₂
    (fun _ n ↦ add_nonneg (hL n) (hLg n)) (fun _ n ↦ add_nonneg (hD n) (hDg n))
    (fun i n ↦ hLoc i _) (fun _ _ ↦ mul_nonneg two_pos.le hFar) 10
  refine ⟨fun n ↦ Cost i (stage n), fun n ↦ hCost i (stage n), ?_⟩
  intro A t ht hA hs a ha ha₀ hlog kernels b V w hV hw hwc p₁ p₂ hp₁ hp₂ g₁ hsym hg₁ Q v₀ p
    f hQ hstar hp N F rr z M Az pairs density
  obtain ⟨hm₀, hm₁⟩ := hmass ht hA hs a ha ha₀ hlog (100 * δ) b i i le_rfl kernels
    hg hV hw hwc p₁ p₂ hp₁ hp₂
  have hf := level_gap_rows_separated_sq_le (z := z) (N := 2 * N + 20) (hH a ha).1 hm₁
  let G := enlargedThresholdProjection (C / 2) (H a) (K i)
  have hloc : Real.exp (-F a) ^ 2 * H a ^ (1 / 2 : ℝ) * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) ≤
      Loc i ((stage N - 17) / 2) * density := by
    rw [hshift]
    refine (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hH a ha).1.le _))).trans hm₀
    nlinarith only [mul_nonneg (norm_nonneg (G z.fst)) (norm_nonneg (G z.snd))]
  have hfar : Real.exp (-F a) ^ 2 * H a ^ (1 / 2 : ℝ) * H a ^ (2 * (stage N + 3)) *
      (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) ≤ (2 * Far) * density := by
    rw [show 2 * (stage N + 3) = (2 * N + 20) * 2 by dsimp [stage]; omega, pow_mul]
    calc
      _ ≤ Real.exp (-F a) ^ 2 * 1 * (H a ^ (2 * N + 20)) ^ 2 *
          (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
        gcongr
        exact Real.rpow_le_one (hH a ha).1.le (hH a ha).2 (by norm_num)
      _ ≤ _ := by rw [mul_one]; exact hf
  have hz j : (T (physicalGapRow z j) : L²) =ᵐ[volume] f j := by
    fin_cases j
    · change (T (spacetimeSchwartzSliceL2 p₁ a) : L²) =ᵐ[volume] ((𝓕 (physicalGapSchwartzSlice p₁ a) : Sc) : Space → ℂ)
      rw [spacetimeSchwartzSliceL2_eq_toLp]
      exact (show T ((physicalGapSchwartzSlice p₁ a).toLp 2 volume) =
        (𝓕 (physicalGapSchwartzSlice p₁ a) : Sc).toLp 2 volume from
          SchwartzMap.toLp_fourier_eq _).symm ▸
        (𝓕 (physicalGapSchwartzSlice p₁ a) : Sc).coeFn_toLp two_ne_zero volume
    · change (T (spacetimeSchwartzSliceL2 p₂ a) : L²) =ᵐ[volume] ((𝓕 (physicalGapSchwartzSlice p₂ a) : Sc) : Space → ℂ)
      rw [spacetimeSchwartzSliceL2_eq_toLp]
      exact (show T ((physicalGapSchwartzSlice p₂ a).toLp 2 volume) =
        (𝓕 (physicalGapSchwartzSlice p₂ a) : Sc).toLp 2 volume from
          SchwartzMap.toLp_fourier_eq _).symm ▸
        (𝓕 (physicalGapSchwartzSlice p₂ a) : Sc).coeFn_toLp two_ne_zero volume
  have hAz j : (T (physicalGapRow Az j) : L²) =ᵐ[volume] (ah a g₁).action (fun k ↦ f k) j := by
    refine fourier_physical_gap_fast_clock_hill_rows hg (w₁ := fun z ↦ (H a)⁻¹ * w z)
      (w₂ := fun z ↦ scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap z.1 z.2)) (contDiff_const.mul hw)
      h δ a V₀ y₀ g₁ hsym hg₁ (physicalGapSchwartzSlice p₁ a) (physicalGapSchwartzSlice p₂ a)
      (fun y ↦ (physicalGapSchwartzSlice_apply p₁ a y).trans (hp₁ y))
      (fun y ↦ (physicalGapSchwartzSlice_apply p₂ a y).trans (hp₂ y)) j
  have hpw : 0 ≤ H a ^ (-(((4 * (stage N + 3) + 10 : ℕ) : ℝ) + 10) / 2) :=
    Real.rpow_nonneg (hH a ha).1.le _
  refine hcost i (stage N) (V := V₀) (S := P) (χ := χ) (g := m) (H := H) (θ := θ)
    (F := F a) (r := rr a) (hH a ha).1 (hH a ha).2 (levelRamp_sq_le_one _ _ _).2 hχ
    (hband a ha) y₀ (gext a) g₁ (Q 0) (Q 1) (Q 2) f z Az v₀ p
    (hQ 0) (hQ 1) (hQ 2) (fun j k l ↦ (hcut (stage N) a ha j k l).1)
    ?_ ?_ hz hAz hstar hp hloc hfar
  · obtain ⟨E, hE, h0, hq, hlip, hi, hb₀, hi', hb₁⟩ := hgen a ha g₁ hg₁ (stage N)
    exact ⟨E, hE, h0, hq, hlip, hi, hb₀.trans (le_add_of_nonneg_left (hL _)), hi',
      hb₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hD _)) hpw)⟩
  · intro j k l
    obtain ⟨E, hE, h0, hq, hlip, hi, hb₀, hi', hb₁⟩ := (hcut (stage N) a ha j k l).2
    exact ⟨E, hE, h0, hq, hlip, hi, hb₀.trans (le_add_of_nonneg_right (hLg _)), hi',
      hb₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hDg _)) hpw)⟩

/-- Proof of Lemma 9.4: the ordered row's generator hypothesis follows from the metric deviation
jets. In the generator's envelope the exterior coefficient and the Hill potential are carried by the
atom at zero shift. -/
theorem exists_level_gap_endpoint_generator_moments
    {aRef h δ : ℝ} {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hgout : ∀ a x, x ∉ S → ∀ k l, g k l (a, x) = g₀ k l)
    (hgl : ∀ k l, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 7 (g k l))
    (hgh : ∀ k l, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (g k l))
    (hH : ∀ a > aRef, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    {V₀ : ℝ → ℝ} {M : ℝ} (hV : ∀ θ, |V₀ θ| ≤ M) :
    let H := sourceScheduleScale h δ
    let θ := levelGapFastPhase h δ
    let gext := fun a k l ↦ (g k l (a, y₀) : ℂ)
    let ah := fun a ↦ annularHillMatrixKernel (H a) (V₀ (θ a)) (gext a)
    ∃ Lg Dg : ℕ → ℝ, (∀ n, 0 ≤ Lg n) ∧ (∀ n, 0 ≤ Dg n) ∧
      ∀ a > aRef, ∀ (g₁ : Fin 3 → Fin 3 → Sc),
      (∀ k l y, (g k l (a, y) : ℂ) = gext a k l + g₁ k l y) → ∀ n,
      let j : ℕ := 4 * (n + 3) + 10
      ∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
        (∀ k l x ξ, ‖(ah a g₁).amplitude x ξ k l‖ ≤ E x * (1 + H a * ‖ξ‖) ^ 2) ∧
        (∀ k l x ξ η, ‖(ah a g₁).amplitude x ξ k l - (ah a g₁).amplitude x η k l‖ ≤
          H a * E x * (1 + H a * ‖ξ‖ + H a * ‖η‖) ^ 2 * ‖ξ - η‖) ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ Lg n ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (j + 5)) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ (j + 5) ∂Σ) ≤ Dg n * H a ^ (-((j : ℝ) + 10) / 2) := by
  intro H θ gext ah
  have hm (k l : Fin 3) := (hgl k l).exists_level_shift_moments_sub_const hS
    (fun a x hx ↦ hgout a x hx k l) (hgh k l) hH
  dsimp only at hm
  choose L D hL hD hlo hhi _ using hm
  let LL := 2 ^ (5 : ℕ) * ∑ k, ∑ l, L k l 5
  let DD (d : ℕ) := 2 ^ d * ∑ k, ∑ l, D k l d
  let A := 1 + M + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖(g₀ k l : ℂ)‖
  have hM : 0 ≤ M := (abs_nonneg _).trans (hV 0)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hLL : 0 ≤ LL := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hL k l 5)
  have hDD d : 0 ≤ DD d := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hD k l d)
  let j (n : ℕ) := 4 * (n + 3) + 10
  have hb n := exists_physical_gap_hill_generator_kernel_budget hA hLL (hDD (j n + 5)) (j n) 10
  choose Lg Dg hLg hDg hbudget using hb
  refine ⟨Lg, Dg, hLg, hDg, ?_⟩
  intro a ha g₁ hg₁ n
  have hed k l : gext a k l = (g₀ k l : ℂ) := congrArg Complex.ofReal (hgout a y₀ hy₀ k l)
  have he (k l : Fin 3) : (g₁ k l : Space → ℂ) = fun y ↦ ((g k l (a, y) - g₀ k l : ℝ) : ℂ) := by
    funext y
    rw [Complex.ofReal_sub, hg₁ k l y, hed k l]
    abel
  have hfour (k l : Fin 3) : ((𝓕 (g₁ k l) : Sc) : Space → ℂ) =
      𝓕 (fun y ↦ ((g k l (a, y) - g₀ k l : ℝ) : ℂ)) := by
    rw [SchwartzMap.fourier_coe, he]
  have hle (k l : Fin 3) (d : ℕ) :
      (∫ x, ‖𝓕 (g₁ k l) x‖ * (1 + ‖x‖) ^ d) ≤
      2 ^ d * ∫ x, japaneseBracket x ^ d * ‖𝓕 (g₁ k l) x‖ := by
    have hi := (hhi k l a ha d).1
    rw [← hfour] at hi
    have hp (x : Space) : (1 + ‖x‖) ^ d ≤ 2 ^ d * japaneseBracket x ^ d := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity) _ d
      rw [two_mul]
      exact add_le_add (one_le_japaneseBracket x) (norm_le_japaneseBracket x)
    have hdom (x : Space) : ‖𝓕 (g₁ k l) x‖ * (1 + ‖x‖) ^ d ≤
        2 ^ d * (japaneseBracket x ^ d * ‖𝓕 (g₁ k l) x‖) :=
      (mul_le_mul_of_nonneg_left (hp x) (norm_nonneg _)).trans_eq (by ring)
    have hsmooth : Measurable (fun x ↦ ‖𝓕 (g₁ k l) x‖ * (1 + ‖x‖) ^ d) :=
      (𝓕 (g₁ k l) : Sc).continuous.measurable.norm.mul
        ((measurable_const.add measurable_norm).pow_const _)
    have hi' := hi.const_mul (2 ^ d)
    have hleft := hi'.mono' hsmooth.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hdom x)
    exact (integral_mono hleft hi' hdom).trans_eq (integral_const_mul _ _)
  have hsum {F : Fin 3 → Fin 3 → ℝ} (hF : ∀ k l, 0 ≤ F k l) (k l : Fin 3) :
      F k l ≤ ∑ k, ∑ l, F k l :=
    (Finset.single_le_sum (fun l _ ↦ hF k l) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hF k l) (Finset.mem_univ k))
  have hpot : 1 + |V₀ (θ a)| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖gext a k l‖ ≤ A := by
    simp only [A, hed]
    gcongr
    exact hV _
  refine hbudget n (gext a) g₁ (hH a ha).1 (hH a ha).2 hpot ?_ ?_
  · intro k l
    have hb₀ := hlo k l 5 (by decide) a ha
    rw [← hfour] at hb₀
    exact (hle k l 5).trans (mul_le_mul_of_nonneg_left (hb₀.trans (hsum (fun k l ↦ hL k l 5) k l)) (by positivity))
  · intro k l
    have hb₁ := (hhi k l a ha (j n + 5)).2
    rw [← hfour] at hb₁
    have hpow : H a ^ (-(((j n + 5 + 2 : ℕ) : ℝ) / 2)) ≤ H a ^ (-((j n : ℝ) + 10) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2
      push_cast
      linarith
    have hprod := mul_le_mul (hsum (fun k l ↦ hD k l (j n + 5)) k l) hpow
      (Real.rpow_nonneg (hH a ha).1.le _) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hD k l (j n + 5))
    exact (hle k l (j n + 5)).trans ((mul_le_mul_of_nonneg_left (hb₁.trans hprod)
      (by positivity)).trans_eq (by simp only [DD, mul_assoc, Nat.cast_ofNat]))

end NLW
