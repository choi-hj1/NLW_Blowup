module

public import NLW.Scalar.LevelGapUniformSymbol

import all NLW.Scalar.LevelCutoffSymbol
import all NLW.Scalar.LevelLowerTimeJetEnvelopes
import all NLW.Scalar.LevelGapUniformSymbol
import all NLW.Scalar.LevelGapSymbolCurves
import all NLW.Scalar.LevelGapPhysicalFactors
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shift moments of the physical Hill profiles -/

public section

noncomputable section

open Function Filter Metric Set MeasureTheory
open scoped ContDiff FourierTransform Matrix Matrix.Norms.Elementwise SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Σ" => (volume + Measure.dirac (0 : Space))

/-- Periodicity controls the phase without placing any bound on the
physical fast clock. The derivative bound retains the spatial stretch
and is uniform in the phase and the scaled covector. -/
theorem exists_norm_iteratedFDeriv_hill_profile_stretched_le
    {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hper : ∀ v, Periodic (fun θ ↦ P (v, θ)) Real.pi)
    {u c R D : ℝ} (hzero : ∀ v > u, ∀ θ, P (v, θ) = 0)
    (hc : 0 < c) (hR : 0 ≤ R) (hu : u ≤ c * R ^ 2) (hD : 1 ≤ D) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Space → LevelMetric) (r θ : ℝ), 0 < r →
      ContDiff ℝ ∞ B →
      (∀ y z, c * ‖z‖ ^ 2 ≤ levelMetricSq (B y) z) →
      (∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i B y‖ ≤ D ^ i * D / r ^ i) →
      ∀ q : Space × Space,
        ‖iteratedFDeriv ℝ n ((fun w ↦ P (levelMetricSq (B w.1) w.2, θ)) ∘ levelJetStretch r) q‖ ≤ C := by
  let G := fun p : (LevelMetric × Space) × ℝ ↦ P (levelMetricSq p.1.1 p.1.2, p.2)
  have hG : ContDiff ℝ ∞ G := hP.comp ((contDiff_levelMetricSq.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨M, hM, hb⟩ := exists_iteratedFDeriv_bound_on_closedBall hG n (max (max D R) Real.pi)
  let L := D * D
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hD hD
  refine ⟨n.factorial * M * L ^ n, by positivity, fun B r θ hr hB hell hBj q ↦ ?_⟩
  let A : Space × Space →L[ℝ] Space := r • ContinuousLinearMap.fst ℝ Space Space
  let θ₀ := toIcoMod Real.pi_pos 0 θ
  have hθ₀ : θ₀ ∈ Ico (0 : ℝ) Real.pi := toIcoMod_mem_Ico' Real.pi_pos θ
  let F (w : Space × Space) := ((B (A w), w.2), θ₀)
  have hF : ContDiff ℝ ∞ F := ((hB.comp A.contDiff).prodMk contDiff_snd).prodMk contDiff_const
  have heq : ((fun w : Space × Space ↦ P (levelMetricSq (B w.1) w.2, θ)) ∘ levelJetStretch r) =
      G ∘ F := by
    funext w
    change P (levelMetricSq (B (A w)) w.2, θ) = P (levelMetricSq (B (A w)) w.2, θ₀)
    have he : θ₀ + toIcoDiv Real.pi_pos 0 θ • Real.pi = θ :=
      toIcoMod_add_toIcoDiv_zsmul Real.pi_pos 0 θ
    exact he ▸ ((hper (levelMetricSq (B (A w)) w.2)).zsmul (toIcoDiv Real.pi_pos 0 θ)) θ₀
  rw [heq]
  by_cases hq : ‖q.2‖ ≤ R
  · have hp : F q ∈ Metric.closedBall 0 (max (max D R) Real.pi) := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
      have h0 := hBj 0 (Nat.zero_le _) (A q)
      simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, div_one] at h0
      exact ⟨⟨h0.trans ((le_max_left _ _).trans (le_max_left _ _)),
        hq.trans ((le_max_right _ _).trans (le_max_left _ _))⟩,
        (by rw [Real.norm_of_nonneg hθ₀.1]; exact hθ₀.2.le.trans (le_max_right _ _))⟩
    apply norm_iteratedFDeriv_comp_le hG hF (by simp) q (fun i hi ↦ hb i hi _ hp)
    intro i hi hin
    have hAr : ‖A‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      apply mul_le_of_le_one_right hr.le
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w : Space × Space ↦ by
        change ‖w.1‖ ≤ 1 * ‖w‖
        rw [one_mul, Prod.norm_def]
        exact le_max_left _ _)
    have hinfty : (i : ℕ∞ω) ≤ ∞ := by simp
    change ‖iteratedFDeriv ℝ i (fun w ↦ (((B ∘ A) w, w.2), θ₀)) q‖ ≤ _
    rw [iteratedFDeriv_prodMk ((hB.comp A.contDiff).prodMk contDiff_snd).contDiffAt
        contDiff_const.contDiffAt hinfty, ContinuousMultilinearMap.opNorm_prod, max_le_iff,
      iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, norm_zero,
      iteratedFDeriv_prodMk (hB.comp A.contDiff).contDiffAt contDiff_snd.contDiffAt hinfty,
      ContinuousMultilinearMap.opNorm_prod, max_le_iff]
    refine ⟨⟨?_, (norm_iteratedFDeriv_snd_le i hi q).trans (one_le_pow₀ hL)⟩,
      zero_le_one.trans (one_le_pow₀ hL)⟩
    rw [A.iteratedFDeriv_comp_right hB q hinfty]
    calc
      _ ≤ ‖iteratedFDeriv ℝ i B (A q)‖ * ‖A‖ ^ i := by
        simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ i B (A q)) (fun _ ↦ A)
      _ ≤ (D ^ i * D / r ^ i) * r ^ i :=
        mul_le_mul (hBj i hin (A q)) (pow_le_pow_left₀ (norm_nonneg _) hAr _)
          (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = D ^ i * D := div_mul_cancel₀ _ (pow_pos hr i).ne'
      _ ≤ L ^ i := by
        rw [show L ^ i = D ^ i * D ^ i by exact mul_pow D D i]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hD (by omega)) (by positivity)
  · have he : G ∘ F =ᶠ[𝓝 q] (fun _ ↦ 0) := by
      have ho : IsOpen {w : Space × Space | R < ‖w.2‖} :=
        isOpen_lt continuous_const continuous_snd.norm
      filter_upwards [ho.mem_nhds (lt_of_not_ge hq)] with w hw
      have hq' : u < levelMetricSq (B (A w)) w.2 :=
        hu.trans_lt ((mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hw hR (by decide : (2 : ℕ) ≠ 0)) hc).trans_le (hell (A w) w.2))
      exact hzero _ hq' _
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] using
      (show 0 ≤ n.factorial * M * L ^ n by positivity)

private theorem exists_norm_iteratedFDeriv_hill_covector_le
    {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hper : ∀ v, Periodic (fun θ ↦ P (v, θ)) Real.pi)
    {u c R D : ℝ} (hzero : ∀ v > u, ∀ θ, P (v, θ) = 0)
    (hc : 0 < c) (hR : 0 ≤ R) (hu : u ≤ c * R ^ 2) (hD : 1 ≤ D) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Space → LevelMetric) (r θ : ℝ), 0 < r →
      ContDiff ℝ ∞ B →
      (∀ y z, c * ‖z‖ ^ 2 ≤ levelMetricSq (B y) z) →
      (∀ i ≤ n + k, ∀ y, ‖iteratedFDeriv ℝ i B y‖ ≤ D ^ i * D / r ^ i) →
      ∀ vs : List Space, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) →
      ∀ x ξ : Space,
        ‖iteratedFDeriv ℝ n (fun y ↦ (levelCutoffCovectorJet vs
          (fun q ↦ P (levelMetricSq (B q.1) q.2, θ)) (y, ξ) : ℂ)) x‖ ≤ C / r ^ n := by
  obtain ⟨C, hC, hb⟩ :=
    exists_norm_iteratedFDeriv_hill_profile_stretched_le hP hper hzero hc hR hu hD (n + k)
  refine ⟨C, hC, fun B r θ hr hB hell hBj vs hvs hv x ξ ↦ ?_⟩
  let f (q : Space × Space) := P (levelMetricSq (B q.1) q.2, θ)
  have hf : ContDiff ℝ ∞ f := hP.comp
    ((contDiff_levelMetricSq.comp ((hB.comp contDiff_fst).prodMk contDiff_snd)).prodMk contDiff_const)
  refine norm_cutoff_slice_from_stretch hr hC (smooth_levelCutoffCovectorJet hf vs) n
    (fun q ↦ ?_) x ξ
  rw [← levelCutoffCovectorJet_comp_stretch hf r vs]
  exact (norm_iteratedFDeriv_levelCutoffCovectorJet_le (hf.comp (levelJetStretch r).contDiff)
    vs hv n q).trans (by rw [hvs]; exact hb B r θ hr hB hell hBj q)

private theorem exists_hill_metric_slice_budgets
    {s₀ : ℝ} {r : ℝ → ℝ} {N : WithTop ℕ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hr : ∀ a > s₀, 0 < r a)
    (hjet : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) N (graphAdjointTimeJet j (g i k))) :
    ∃ D : ℕ → ℝ, (∀ n, 1 ≤ D n) ∧
      ∀ (n : ℕ) (a : ℝ), (n : WithTop ℕ) ≤ N → a > s₀ →
        ContDiff ℝ ∞ (levelScheduleMetric g a) ∧
        ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (levelScheduleMetric g a) x‖ ≤ D n ^ i * D n / r a ^ i := by
  obtain ⟨D, hD, hb⟩ := exists_level_gap_metric_time_jet_budget hg
    (fun a ha ↦ inv_nonneg.mpr (hr a ha).le) hjet
  refine ⟨D, hD, fun n a hn ha ↦ ?_⟩
  obtain ⟨hs, hb⟩ := hb n a hn ha
  let F (x : Space) (j : Fin 3) := iteratedDeriv (j : ℕ) (fun t ↦ levelScheduleMetric g t x) a
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ LevelMetric) 0
  have he : levelScheduleMetric g a = P ∘ F := by
    funext x
    change levelScheduleMetric g a x = iteratedDeriv 0 (fun t ↦ levelScheduleMetric g t x) a
    rw [iteratedDeriv_zero]
  have hp : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact norm_le_pi_norm f 0
  have hF : ContDiff ℝ ∞ F := hs
  refine ⟨he.symm ▸ P.contDiff.comp hF, fun i hi x ↦ ?_⟩
  rw [he]
  calc
    _ ≤ ‖P‖ * ‖iteratedFDeriv ℝ i F x‖ := P.norm_iteratedFDeriv_comp_left hF.contDiffAt (by simp)
    _ ≤ ‖iteratedFDeriv ℝ i F x‖ := mul_le_of_le_one_left (norm_nonneg _) hp
    _ ≤ D n ^ i * D n / r a ^ i := by simpa only [inv_pow, div_eq_mul_inv] using hb i hi x

private theorem exists_uniform_hill_covector_slice_bounds
    {s₀ h δ u c : ℝ} (hh : 0 < h) (hc : 0 < c)
    {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hper : ∀ v, Periodic (fun θ ↦ P (v, θ)) Real.pi)
    (hzero : ∀ v > u, ∀ θ, P (v, θ) = 0)
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ a > s₀, ∀ (x ξ : Space), c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (k m : ℕ) (hk : k ≤ 89) :
    ∃ C₀ C₁ : ℕ → ℝ, (∀ n, 0 ≤ C₀ n) ∧ (∀ n, 0 ≤ C₁ n) ∧ ∀ a > s₀, ∀ θ,
      let H := sourceScheduleScale h δ a
      let f : List Space → Space → Space → ℂ := fun vs x ξ ↦
        (levelCutoffCovectorJet vs
          (fun q ↦ P (levelMetricSq (levelScheduleMetric g a q.1) q.2, θ)) (x, ξ) : ℂ)
      (∀ vs, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) → ∀ (n : ℕ), n ≤ 10 →
        ∀ x ξ, ‖iteratedFDeriv ℝ n (fun y ↦ f vs y ξ) x‖ ≤ C₀ n) ∧
      (∀ vs, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) → ∀ (n : ℕ), n ≤ 2 * (m + 5) →
        ∀ x ξ, ‖iteratedFDeriv ℝ n (fun y ↦ f vs y ξ) x‖ ≤ C₁ n / Real.sqrt H ^ n) := by
  let H := sourceScheduleScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  let R := Real.sqrt (max u 0 / c)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hu : u ≤ c * R ^ 2 := by
    dsimp only [R]
    rw [Real.sq_sqrt (div_nonneg (le_max_right _ _) hc.le), mul_div_cancel₀ _ hc.ne']
    exact le_max_left _ _
  have hρ (a : ℝ) : H a ^ (-(1 / 2) : ℝ) = (Real.sqrt (H a))⁻¹ := by
    rw [Real.rpow_neg (hHp a).le, Real.sqrt_eq_rpow]
  have hhigh' : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ (Real.sqrt (H a))⁻¹) ⊤
        (graphAdjointTimeJet j (g i k)) := by
    intro j i k
    rw [show (fun a ↦ (Real.sqrt (H a))⁻¹) = (fun a ↦ H a ^ (-(1 / 2) : ℝ)) from funext fun a ↦ (hρ a).symm]
    exact hhigh j i k
  obtain ⟨D₀, hD₀, hb₀⟩ := exists_hill_metric_slice_budgets hg
    (r := fun _ ↦ 1) (fun _ _ ↦ one_pos) (by simpa only [inv_one] using hlow)
  obtain ⟨D₁, hD₁, hb₁⟩ := exists_hill_metric_slice_budgets hg
    (fun a _ ↦ Real.sqrt_pos.mpr (hHp a)) hhigh'
  let N := 2 * (m + 5)
  choose C₀ hC₀ h₀ using fun n ↦ exists_norm_iteratedFDeriv_hill_covector_le
    hP hper hzero hc hR hu (hD₀ (10 + k)) n k
  choose C₁ hC₁ h₁ using fun n ↦ exists_norm_iteratedFDeriv_hill_covector_le
    hP hper hzero hc hR hu (hD₁ (N + k)) n k
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  intro a ha θ _ f
  obtain ⟨hB, hBl⟩ := hb₀ (10 + k) a (by exact_mod_cast (show 10 + k ≤ 99 by omega)) ha
  obtain ⟨_, hBh⟩ := hb₁ (N + k) a le_top ha
  refine ⟨?_, ?_⟩
  · intro vs hvs hv n hn x ξ
    simpa only [one_pow, div_one] using
      h₀ n (levelScheduleMetric g a) 1 θ one_pos hB (hell a ha)
        (fun j hj ↦ hBl j (hj.trans (Nat.add_le_add_right hn k))) vs hvs hv x ξ
  · intro vs hvs hv n hn x ξ
    exact h₁ n (levelScheduleMetric g a) (Real.sqrt (H a)) θ (Real.sqrt_pos.mpr (hHp a)) hB (hell a ha)
      (fun j hj ↦ hBh j (hj.trans (Nat.add_le_add_right hn k))) vs hvs hv x ξ

private theorem contDiff_hill_schedule_metric_space
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (a : ℝ) :
    ContDiff ℝ ∞ (levelScheduleMetric g a) := by
  let L₀ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] LevelMetric :=
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap.comp
      (Matrix.ofLinearEquiv ℝ).toLinearMap
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] LevelMetric := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
  change ContDiff ℝ ∞ (L ∘ fun x ↦ fun i j ↦ g i j (a, x))
  exact L.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
    (hg i j).comp (contDiff_const.prodMk contDiff_id))

/-- The compactly localized Hill profile and its scaled covector jets
have low and high shift moments at the actual scheduled scale. The
angle may be the exact fast phase without increasing the constants. -/
theorem exists_scheduled_hill_covector_moments
    {s₀ h δ u c : ℝ} (hh : 0 < h) (hc : 0 < c)
    {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hper : ∀ v, Periodic (fun θ ↦ P (v, θ)) Real.pi)
    (hzero : ∀ v > u, ∀ θ, P (v, θ) = 0)
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hext : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hell : ∀ a > s₀, ∀ (x ξ : Space), c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (θ : ℝ → ℝ) (k m : ℕ) (hk : k ≤ 89) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ a > s₀,
      let H := sourceScheduleScale h δ a
      let f : List Space → Space → Space → ℂ := fun vs x ξ ↦
        (levelCutoffCovectorJet vs
          (fun q ↦ P (levelMetricSq (levelScheduleMetric g a q.1) q.2, θ a)) (x, H • ξ) : ℂ)
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ vs, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) →
          ∀ z ξ, ‖levelGapShiftAmplitude (f vs) (f vs x₀) z ξ‖ ≤ A z) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5) := by
  let H := sourceScheduleScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  obtain ⟨C₀, C₁, hC₀, hC₁, hJ⟩ :=
    exists_uniform_hill_covector_slice_bounds hh hc hP hper hzero hg hell hlow hhigh k m hk
  let Sdir := {vs : List Space | vs.length = k ∧ ∀ v ∈ vs, ‖v‖ ≤ 1}
  let f (a : ℝ) (q : Space × Space) := P (levelMetricSq (levelScheduleMetric g a q.1) q.2, θ a)
  let F (a : ℝ) (vs : Sdir) (x ξ : Space) : ℂ := levelCutoffCovectorJet vs (f a) (x, H a • ξ)
  have hf (a : ℝ) : ContDiff ℝ ∞ (f a) :=
    hP.comp ((contDiff_levelMetricSq.comp
      (((contDiff_hill_schedule_metric_space hg a).comp contDiff_fst).prodMk
        contDiff_snd)).prodMk contDiff_const)
  have hfe (a : ℝ) (x ξ : Space) (hx : x ∉ S) : f a (x, ξ) = f a (x₀, ξ) := by
    simp only [f, levelScheduleMetric_sq, hext a x hx, hext a x₀ hx₀]
  have hF (a : ℝ) (vs : Sdir) (ξ : Space) : ContDiff ℝ ∞ (fun x ↦ F a vs x ξ) :=
    Complex.ofRealCLM.contDiff.comp ((smooth_levelCutoffCovectorJet (hf a) vs).comp
      (contDiff_id.prodMk contDiff_const))
  have hSdir (a : ℝ) (vs : Sdir) (ξ : Space) :
      tsupport (fun x ↦ F a vs x ξ - F a vs x₀ ξ) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_contra ho
    exact hx (sub_eq_zero.mpr (congrArg Complex.ofReal
      (level_cutoff_covector_jet_eq_exterior_anchor hS.isClosed hx₀ (hf a)
        (fun x ξ hx ↦ hfe a x ξ hx) vs x (H a • ξ) ho)))
  obtain ⟨L, D, hL, hD, henv⟩ :=
    exists_uniform_gap_spatial_slice_moments hHp hH hS x₀ m hC₀ hC₁ F
      (fun a _ ↦ hF a) (fun a _ ↦ hSdir a)
      (fun a ha i n hn x ξ ↦ (hJ a ha (θ a)).1 i i.property.1 i.property.2 n hn x (H a • ξ))
      (fun a ha i n hn x ξ ↦ (hJ a ha (θ a)).2 i i.property.1 i.property.2 n hn x (H a • ξ))
  refine ⟨L, D, hL, hD, fun a ha ↦ ?_⟩
  obtain ⟨A, hAm, hA, hbound, hAi₀, hAL, hAi₁, hAD⟩ := henv a ha
  exact ⟨A, hAm, hA, fun vs hvs hv z ξ ↦ hbound ⟨vs, hvs, hv⟩ z ξ, hAi₀, hAL, hAi₁, hAD⟩

/-- The observability, identity-square and Cholesky-square profiles have
the projected fifth moment and arbitrarily high half-scale moments at
the exact oscillatory phase. The bound includes directional derivatives
in the scaled Mathlib covector. -/
theorem exists_scheduled_physical_hill_profile_moments
    {s₀ h δ l u c : ℝ} (hh : 0 < h) (hc : 0 < c) (hl : 0 < l) (hlu : l ≤ u)
    {V : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} (j : Fin 3)
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V M χ j))
    (hper : ∀ v, Periodic (fun θ ↦ levelGapProfiles V M χ j (v, θ)) Real.pi)
    (hs : ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V M χ j (v, θ) = 0)
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hext : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hell : ∀ a > s₀, ∀ (x ξ : Space), c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (i i' : Fin 2) (k m : ℕ) (hk : k ≤ 89) :
    let B := fun z : ST ↦ levelScheduleMetric g z.1 z.2
    let θ := levelGapFastPhase h δ
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ a > s₀,
      let H := sourceScheduleScale h δ a
      let f : List Space → Space → Space → ℂ := fun vs x ξ ↦
        (levelCutoffCovectorJet vs
          (fun q ↦ levelGapPhysicalProfile V M χ j B (fun _ ↦ 1) θ a q.1 q.2 i i')
          (x, H • ξ) : ℂ)
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ vs, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) →
          ∀ z ξ, ‖levelGapShiftAmplitude (f vs) (f vs x₀) z ξ‖ ≤ A z) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5) ∧
        ∀ ρ > 0, (∫ z in {z : Space | ρ / H ≤ ‖z‖}, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤
          D * ρ⁻¹ ^ (2 * m) * (H ^ m * H⁻¹ ^ 5) := by
  intro B θ
  let κ := 2 * Real.pi
  have hκ : 0 < κ := mul_pos zero_lt_two Real.pi_pos
  let F (p : ℝ × ℝ) := levelGapProfiles V M χ j (κ * Real.sqrt p.1, p.2) i i'
  have hF : ContDiff ℝ ∞ F := by
    have hsm := contDiff_levelGapProfiles_sqrt hl hprof
      (fun v hv ϑ ↦ hs v (fun h ↦ (not_le_of_gt hv) h.1) ϑ)
    exact (contDiff_pi.mp (contDiff_pi.mp hsm i)) i'
  have hFp (v : ℝ) : Periodic (fun ϑ ↦ F (v, ϑ)) Real.pi :=
    fun ϑ ↦ congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i i') (hper (κ * Real.sqrt v) ϑ)
  have hFz (v : ℝ) (hv : (u / κ) ^ 2 < v) (ϑ : ℝ) : F (v, ϑ) = 0 := by
    have hsqrt := (Real.lt_sqrt (div_nonneg (hl.le.trans hlu) hκ.le)).2 hv
    have huv : u < κ * Real.sqrt v := (div_lt_iff₀ hκ).1 hsqrt |>.trans_eq (mul_comm _ _)
    exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i i')
      (hs (κ * Real.sqrt v) (fun h ↦ (not_le_of_gt huv) h.2) ϑ)
  obtain ⟨L, D, hL, hD, henv⟩ :=
    exists_scheduled_hill_covector_moments hh hc hF hFp hFz hS hx₀ hg hext hell hH hlow hhigh θ k m hk
  refine ⟨L, D, hL, hD, fun a ha ↦ ?_⟩
  obtain ⟨A, hAm, hA, hbound, hAi₀, hAL, hAi₁, hAD⟩ := henv a ha
  refine ⟨A, hAm, hA, ?_, hAi₀, hAL, hAi₁, hAD, ?_⟩
  · intro vs hvs hv z ξ
    simpa only [levelGapPhysicalProfile, levelGapAngularRadius, one_smul, B, F, κ] using hbound vs hvs hv z ξ
  · exact fun ρ hρ ↦ level_gap_shift_fifth_moment_tail hA (mul_pos hh (Real.exp_pos _)) hρ m hAi₀ hAi₁ hAD

/-- The directional Fourier envelope yields a true Lipschitz estimate
in covector, including at the zero-shift atom. -/
theorem norm_level_gap_shift_amplitude_sub_le
    {K : Set Space} (hK : IsCompact K)
    {f : Space → Space → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x₀ : Space)
    (hext : ∀ x ξ, x ∉ K → f x ξ = f x₀ ξ)
    (D : Space → ℝ)
    (hD : ∀ v, ‖v‖ ≤ 1 → ∀ z ξ,
      ‖levelGapShiftAmplitude (fun x η ↦ fderiv ℝ (f x) η v)
        (fun η ↦ fderiv ℝ (f x₀) η v) z ξ‖ ≤ D z)
    (z ξ η : Space) :
    ‖levelGapShiftAmplitude f (f x₀) z η - levelGapShiftAmplitude f (f x₀) z ξ‖ ≤
      D z * ‖η - ξ‖ := by
  by_cases hz : η = ξ
  · simp [hz]
  let d := ‖η - ξ‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  let v := d⁻¹ • (η - ξ)
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    exact (inv_mul_cancel₀ hd.ne').le
  let U (t : ℝ) := levelGapShiftAmplitude f (f x₀) z (ξ + t • v)
  let D₁ (w : Space) := levelGapShiftAmplitude (fun x η ↦ fderiv ℝ (f x) η v)
    (fun η ↦ fderiv ℝ (f x₀) η v) z w
  have he : ContDiff ℝ ∞ (f x₀) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hU (t : ℝ) : HasDerivAt U (D₁ (ξ + t • v)) t := by
    have htr : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := (hasDerivAt_id' t).sub_const t
    have h := hasDerivAt_levelGapShiftAmplitude_frequency hK hf he hext 1 z (ξ + t • v) v
    have hc := h.scomp_of_eq t htr (sub_self t).symm
    have hfun : (fun s : ℝ ↦ levelGapShiftAmplitude f (f x₀) z
        ((ξ + t • v) + (s * (1 : ℝ)⁻¹) • v)) ∘ (fun u : ℝ ↦ u - t) = U := by
      funext u
      simp only [Function.comp_apply, inv_one, mul_one, U, sub_smul]
      congr 1
      abel
    rw [hfun] at hc
    simpa only [inv_one, one_smul, D₁] using hc
  have hLip := (convex_Icc (0 : ℝ) d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hU t).hasDerivWithinAt) (fun t _ ↦ hD v hv z (ξ + t • v))
    (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le)
  have h0 : U 0 = levelGapShiftAmplitude f (f x₀) z ξ := by simp only [U, zero_smul, add_zero]
  have h1 : U d = levelGapShiftAmplitude f (f x₀) z η := by
    dsimp only [U, v]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_sub_cancel]
  simpa only [h0, h1, sub_zero, Real.norm_of_nonneg hd.le] using hLip

/-- Scaled covector differentiation of the real symbol matches the
derivative of its complex entry used in the Fourier amplitude. -/
theorem fderiv_level_gap_ofReal_slice_apply
    {f : Space × Space → ℝ} (hf : ContDiff ℝ ∞ f) (x ξ v : Space) :
    fderiv ℝ (fun ν ↦ (f (x, ν) : ℂ)) ξ v =
      (levelCutoffCovectorJet [v] f (x, ξ) : ℂ) := by
  let A : Space →L[ℝ] Space × Space := (0 : Space →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ Space)
  have hA : HasFDerivAt (fun ν : Space ↦ (x, ν)) A ξ :=
    (hasFDerivAt_const x ξ).prodMk (hasFDerivAt_id ξ)
  have h := Complex.ofRealCLM.hasFDerivAt.comp ξ
    (((hf.differentiable (by simp) (x, ξ)).hasFDerivAt).comp ξ hA)
  exact congrFun (congrArg DFunLike.coe h.fderiv) v

/-- The high derivative budget in a two-factor midpoint product is
paid by one shift at a time. The other factor uses its uniform fifth
moment. This preserves the half-scale cost in an ordered composition. -/
theorem level_gap_composed_fifth_moment
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {A B : Space → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z) (n : ℕ)
    (ha₀ : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) μ)
    (hb₀ : Integrable (fun z ↦ B z * (1 + ‖z‖) ^ 5) ν)
    (ha₁ : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (n + 5)) μ)
    (hb₁ : Integrable (fun z ↦ B z * (1 + ‖z‖) ^ (n + 5)) ν) :
    let size (p : Space × Space) := ‖p.1‖ + ‖p.2‖
    let M (p : Space × Space) := size p ^ n * (A p.1 * B p.2 * (1 + size p) ^ 5)
    Integrable M (μ.prod ν) ∧
      (∫ p, M p ∂μ.prod ν) ≤ (2 : ℝ) ^ n *
        ((∫ z, A z * (1 + ‖z‖) ^ (n + 5) ∂μ) * (∫ z, B z * (1 + ‖z‖) ^ 5 ∂ν) +
          (∫ z, A z * (1 + ‖z‖) ^ 5 ∂μ) * (∫ z, B z * (1 + ‖z‖) ^ (n + 5) ∂ν)) := by
  intro size M
  let a (n : ℕ) (z : Space) := A z * (1 + ‖z‖) ^ n
  let b (n : ℕ) (z : Space) := B z * (1 + ‖z‖) ^ n
  let G (p : Space × Space) := a (n + 5) p.1 * b 5 p.2
  let D (p : Space × Space) := a 5 p.1 * b (n + 5) p.2
  have hGi : Integrable G (μ.prod ν) := ha₁.mul_prod hb₀
  have hDi : Integrable D (μ.prod ν) := ha₀.mul_prod hb₁
  have htot : Integrable (fun p ↦ (2 : ℝ) ^ n * (G p + D p)) (μ.prod ν) := (hGi.add hDi).const_mul _
  have hs : Measurable size := measurable_fst.norm.add measurable_snd.norm
  have hMm : Measurable M := (hs.pow_const n).mul
    (((hAm.comp measurable_fst).mul (hBm.comp measurable_snd)).mul
      ((measurable_const.add hs).pow_const 5))
  have hpt (p : Space × Space) : M p ≤ (2 : ℝ) ^ n * (G p + D p) := by
    let x := 1 + ‖p.1‖
    let y := 1 + ‖p.2‖
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have hy : 0 ≤ y := by dsimp only [y]; positivity
    have hs₀ : 0 ≤ size p := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hs₁ : 1 + size p ≤ x * y := by
      dsimp only [size, x, y]
      nlinarith only [mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]
    have hs₂ : size p ≤ 2 * max x y := by
      dsimp only [size, x, y]
      linarith only [le_max_left (1 + ‖p.1‖) (1 + ‖p.2‖), le_max_right (1 + ‖p.1‖) (1 + ‖p.2‖)]
    have hpow : max x y ^ n ≤ x ^ n + y ^ n := by
      rcases le_total x y with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg hx _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg hy _)
    have hA₀ := hA p.1
    have hB₀ := hB p.2
    calc
      M p ≤ (2 * max x y) ^ n * (A p.1 * B p.2 * (x * y) ^ 5) :=
        mul_le_mul (pow_le_pow_left₀ hs₀ hs₂ _) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hs₁ _) (mul_nonneg hA₀ hB₀))
          (by dsimp only [size]; positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ n * (x ^ n + y ^ n) * (A p.1 * B p.2 * (x * y) ^ 5) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = _ := by
        dsimp only [G, D, a, b]
        change _ = _ * (A p.1 * x ^ (n + 5) * (B p.2 * y ^ 5) +
          A p.1 * x ^ 5 * (B p.2 * y ^ (n + 5)))
        rw [pow_add x, pow_add y, mul_pow]
        ring
  have hMi : Integrable M (μ.prod ν) := htot.mono' hMm.aestronglyMeasurable (.of_forall fun p ↦ by
    have hA₀ := hA p.1
    have hB₀ := hB p.2
    rw [Real.norm_of_nonneg (show 0 ≤ M p by dsimp only [M, size]; positivity)]
    exact hpt p)
  refine ⟨hMi, (integral_mono hMi htot hpt).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hGi hDi]
  exact congrArg (fun s : ℝ ↦ (2 : ℝ) ^ n * s)
    (congrArg₂ (· + ·) (integral_prod_mul (a (n + 5)) (b 5)) (integral_prod_mul (a 5) (b (n + 5))))

/-- After returning from the scaled covector to physical frequency,
the directional envelope gives precisely one factor of the scale. -/
theorem norm_level_gap_scaled_real_shift_amplitude_sub_le
    {K : Set Space} (hK : IsCompact K)
    {f : Space × Space → ℝ} (hf : ContDiff ℝ ∞ f) (x₀ : Space)
    (hext : ∀ x ξ, x ∉ K → f (x, ξ) = f (x₀, ξ))
    {H : ℝ} (hH : 0 < H) (D : Space → ℝ)
    (hD : ∀ v, ‖v‖ ≤ 1 → ∀ z ξ,
      ‖levelGapShiftAmplitude
        (fun x η ↦ (levelCutoffCovectorJet [v] f (x, H • η) : ℂ))
        (fun η ↦ (levelCutoffCovectorJet [v] f (x₀, H • η) : ℂ)) z ξ‖ ≤ D z)
    (z ξ η : Space) :
    let q := fun x ν ↦ (f (x, H • ν) : ℂ)
    ‖levelGapShiftAmplitude q (q x₀) z η - levelGapShiftAmplitude q (q x₀) z ξ‖ ≤
      H * D z * ‖η - ξ‖ := by
  let q (x ν : Space) := (f (x, ν) : ℂ)
  have hq : ContDiff ℝ ∞ (Function.uncurry q) := Complex.ofRealCLM.contDiff.comp hf
  have hx (x ν : Space) (hx : x ∉ K) : q x ν = q x₀ ν := congrArg Complex.ofReal (hext x ν hx)
  have hb (v : Space) (hv : ‖v‖ ≤ 1) (z ν : Space) :
      ‖levelGapShiftAmplitude (fun x ξ ↦ fderiv ℝ (q x) ξ v)
        (fun ξ ↦ fderiv ℝ (q x₀) ξ v) z ν‖ ≤ D z := by
    simp only [q, fderiv_level_gap_ofReal_slice_apply hf]
    have hν : H • (H⁻¹ • ν) = ν := by rw [smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
    simpa only [levelGapShiftAmplitude, compactWeylShiftAmplitude, hν] using hD v hv z (H⁻¹ • ν)
  have hn := norm_level_gap_shift_amplitude_sub_le hK hq x₀ hx D hb z (H • ξ) (H • η)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hH.le, ← mul_assoc, mul_comm (D z) H] at hn
  exact hn

private theorem contDiff_physical_hill_profile_unit_slice
    {l u : ℝ} (hl : 0 < l)
    {V : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} (j : Fin 3)
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V M χ j))
    (hs : ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V M χ j (v, θ) = 0)
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (a : ℝ) (θ : ℝ → ℝ) (i i' : Fin 2) :
    ContDiff ℝ ∞ (fun s : Space × Space ↦ levelGapPhysicalProfile V M χ j
      (fun z ↦ levelScheduleMetric g z.1 z.2) (fun _ ↦ 1) θ a s.1 s.2 i i') := by
  have hsm := contDiff_levelGapProfiles_sqrt hl hprof
    (fun v hv ϑ ↦ hs v (fun h ↦ (not_le_of_gt hv) h.1) ϑ)
  have hentry := (contDiff_pi.mp (contDiff_pi.mp hsm i)) i'
  have hinner : ContDiff ℝ ∞ (fun s : Space × Space ↦
      (levelMetricSq (levelScheduleMetric g a s.1) s.2, θ a)) :=
    (contDiff_levelMetricSq.comp
      (((contDiff_hill_schedule_metric_space hg a).comp contDiff_fst).prodMk contDiff_snd)).prodMk contDiff_const
  simp only [levelGapPhysicalProfile, levelGapAngularRadius, one_smul]
  exact hentry.comp hinner

private theorem contDiff_physical_hill_profile_scaled_slice
    {l u : ℝ} (hl : 0 < l)
    {V : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} (j : Fin 3)
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V M χ j))
    (hs : ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V M χ j (v, θ) = 0)
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (a : ℝ) (H θ : ℝ → ℝ) (i i' : Fin 2) :
    ContDiff ℝ ∞ (fun s : Space × Space ↦ (levelGapPhysicalProfile V M χ j
      (fun z ↦ levelScheduleMetric g z.1 z.2) H θ a s.1 s.2 i i' : ℂ)) := by
  have hunit := contDiff_physical_hill_profile_unit_slice hl j hprof hs hg a θ i i'
  have hscale : ContDiff ℝ ∞ (fun p : Space × Space ↦ (p.1, H a • p.2)) :=
    contDiff_fst.prodMk (contDiff_snd.const_smul (H a))
  have hsm := Complex.ofRealCLM.contDiff.comp (hunit.comp hscale)
  simp only [levelGapPhysicalProfile, levelGapAngularRadius, one_smul] at hsm ⊢
  exact hsm

/-- Every actual physical Hill profile gives a jointly measurable shift
entry, including its exterior zero-shift atom. -/
theorem measurable_physical_hill_profile_amplitude
    {l u : ℝ} (hl : 0 < l)
    {V : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} (j : Fin 3)
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V M χ j))
    (hs : ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V M χ j (v, θ) = 0)
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (a : ℝ) (H θ : ℝ → ℝ) (x₀ : Space) (i i' : Fin 2) :
    Measurable (Function.uncurry
      (levelGapPhysicalAmplitude V M χ j (fun z ↦ levelScheduleMetric g z.1 z.2) H θ x₀ i i' a)) := by
  let f (x ξ : Space) : ℂ := levelGapPhysicalProfile V M χ j
    (fun z ↦ levelScheduleMetric g z.1 z.2) H θ a x ξ i i'
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    contDiff_physical_hill_profile_scaled_slice hl j hprof hs hg a H θ i i'
  have hm : Measurable (Function.uncurry f) := hf.continuous.measurable
  have ha : Measurable (fun ν : Space ↦ (x₀, ν)) := measurable_const.prodMk measurable_id
  have he : Measurable (f x₀) := by
    change Measurable ((Function.uncurry f) ∘ (fun ν : Space ↦ (x₀, ν)))
    exact hm.comp ha
  unfold levelGapPhysicalAmplitude
  exact measurable_levelGapShiftAmplitude (f := f) (e := f x₀) hm he

/-- A single shift envelope controls both the actual physical Hill
amplitude and its scaled Lipschitz constant. It is ready for the
ordered Hill product estimate on the selected transition. -/
theorem exists_scheduled_physical_hill_amplitude_bounds
    {s₀ h δ l u c : ℝ} (hh : 0 < h) (hc : 0 < c) (hl : 0 < l) (hlu : l ≤ u)
    {V : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} (j : Fin 3)
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V M χ j))
    (hper : ∀ v, Periodic (fun θ ↦ levelGapProfiles V M χ j (v, θ)) Real.pi)
    (hs : ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V M χ j (v, θ) = 0)
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hext : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hell : ∀ a > s₀, ∀ (x ξ : Space), c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (i i' : Fin 2) (m : ℕ) :
    let B := fun z : ST ↦ levelScheduleMetric g z.1 z.2
    let θ := levelGapFastPhase h δ
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ a > s₀,
      let H := sourceScheduleScale h δ a
      let q := levelGapPhysicalAmplitude V M χ j B (sourceScheduleScale h δ) θ x₀ i i' a
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ z ξ, ‖q z ξ‖ ≤ A z) ∧
        (∀ z ξ η, ‖q z ξ - q z η‖ ≤ H * A z * ‖ξ - η‖) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5) := by
  intro B θ
  obtain ⟨L₀, D₀, hL₀, hD₀, he₀⟩ := exists_scheduled_physical_hill_profile_moments
    hh hc hl hlu j hprof hper hs hS hx₀ hg hext hell hH hlow hhigh i i' 0 m (by decide)
  obtain ⟨L₁, D₁, hL₁, hD₁, he₁⟩ := exists_scheduled_physical_hill_profile_moments
    hh hc hl hlu j hprof hper hs hS hx₀ hg hext hell hH hlow hhigh i i' 1 m (by decide)
  refine ⟨L₀ + L₁, D₀ + D₁, add_nonneg hL₀ hL₁, add_nonneg hD₀ hD₁, ?_⟩
  intro a ha H q
  obtain ⟨A₀, hm₀, hA₀, hb₀, hi₀, hL₀a, hi₀', hD₀a, _⟩ := he₀ a ha
  obtain ⟨A₁, hm₁, hA₁, hb₁, hi₁, hL₁a, hi₁', hD₁a, _⟩ := he₁ a ha
  let A := fun z ↦ A₀ z + A₁ z
  have hHp : 0 < H := mul_pos hh (Real.exp_pos _)
  let f (s : Space × Space) := levelGapPhysicalProfile V M χ j B (fun _ ↦ 1) θ a s.1 s.2 i i'
  have hf : ContDiff ℝ ∞ f := contDiff_physical_hill_profile_unit_slice hl j hprof hs hg a θ i i'
  have hfe (x ξ : Space) (hx : x ∉ S) : f (x, ξ) = f (x₀, ξ) := by
    simp only [f, levelGapPhysicalProfile, levelGapAngularRadius, B, levelScheduleMetric_sq,
      hext a x hx, hext a x₀ hx₀]
  have ht (z ξ : Space) :
      q z ξ = levelGapShiftAmplitude (fun x ν ↦ (f (x, H • ν) : ℂ))
        (fun ν ↦ (f (x₀, H • ν) : ℂ)) z ξ := by
    simp only [q, levelGapPhysicalAmplitude, f, levelGapPhysicalProfile, levelGapAngularRadius, one_smul, H]
  have hb (z ξ : Space) : ‖q z ξ‖ ≤ A z := by
    rw [ht]
    exact (hb₀ [] rfl (by simp) z ξ).trans (le_add_of_nonneg_right (hA₁ z))
  have hLip (z ξ η : Space) : ‖q z ξ - q z η‖ ≤ H * A z * ‖ξ - η‖ := by
    rw [ht, ht]
    refine (norm_level_gap_scaled_real_shift_amplitude_sub_le hS hf x₀ hfe hHp A₁
      (fun v hv z ξ ↦ hb₁ [v] rfl (by simpa using hv) z ξ) z η ξ).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hA₀ z)) hHp.le) (norm_nonneg _)
  refine ⟨A, hm₀.add hm₁, fun z ↦ add_nonneg (hA₀ z) (hA₁ z), hb, hLip, ?_, ?_, ?_, ?_⟩
  · simpa only [A, add_mul, Pi.add_def] using hi₀.add hi₁
  · simpa only [A, add_mul, integral_add hi₀ hi₁] using add_le_add hL₀a hL₁a
  · simpa only [A, add_mul, Pi.add_def] using hi₀'.add hi₁'
  · simpa only [A, add_mul, integral_add hi₀' hi₁'] using add_le_add hD₀a hD₁a

/-- The generator's fast potential and exact metric decomposition give
the full fifth moment and the separated fifth moment at every selected
stage. The exterior identity is handled as the zero-shift atom. -/
theorem exists_scheduled_hill_generator_fifth_moments
    {s₀ h δ ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    {V : ℝ → ℝ} {M : ℝ} (hV : ∀ θ, |V θ| ≤ M)
    {S : Set Space} (hS : IsCompact S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hext : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (g₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (h₁ : ∀ a > s₀, ∀ i j x, ((g i j (a, x) - g₀ i j : ℝ) : ℂ) = g₁ a i j x)
    (n : ℕ) :
    ∃ L T : ℝ, 0 ≤ L ∧ 0 ≤ T ∧ ∀ a > s₀,
      let H := sourceScheduleScale h δ a
      let W := V (levelGapFastPhase h δ a)
      let B (z : Space) := if z = 0 then 1 + |W| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖(g₀ k l : ℂ)‖
        else (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖𝓕 (g₁ a k l) z‖
      Integrable (fun z ↦ B z * (1 + ‖z‖) ^ 5) Σ ∧
      (∫ z, B z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
      (∫ z in {z : Space | (ρ / 3) / H ≤ ‖z‖}, B z * (1 + ‖z‖) ^ 5 ∂Σ) ≤
        T * H ^ (2 * n + 20) := by
  let M' := max M (∑ i, ∑ j, ‖(g₀ i j : ℂ)‖)
  have hMc (i j : Fin 3) : ‖(g₀ i j : ℂ)‖ ≤ M' := by
    calc
      _ ≤ ∑ k, ‖(g₀ i k : ℂ)‖ :=
        Finset.single_le_sum (fun k _ ↦ norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ l, ∑ k, ‖(g₀ l k : ℂ)‖ :=
        Finset.single_le_sum (f := fun l : Fin 3 ↦ ∑ k : Fin 3, ‖(g₀ l k : ℂ)‖)
          (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := le_max_right _ _
  let f (i j : Fin 3) (z : ST) := g i j z - g₀ i j
  have hfl (i j : Fin 3) : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 7 (f i j) := by
    have ht : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (g i j) := by
      simpa only [graphAdjointTimeJet, ite_true] using hlow 0 i j
    have hf := level_global_jets_sub_const ht (g₀ i j)
    obtain ⟨C, hC, hb⟩ := hf.bounds
    refine ⟨hf.smooth, ⟨C, hC, fun k hk ↦ hb k (hk.trans (by decide))⟩⟩
  have hfh (i j : Fin 3) : GraphAdjointGlobalJets s₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (f i j) := by
    have ht : GraphAdjointGlobalJets s₀
        (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (g i j) := by
      simpa only [graphAdjointTimeJet, ite_true] using hhigh 0 i j
    exact level_global_jets_sub_const ht (g₀ i j)
  exact exists_level_gap_fast_clock_hill_moments hS hρ
    (fun θ ↦ (hV θ).trans (le_max_left _ _)) (fun _ i j ↦ (g₀ i j : ℂ)) g₁ f h₁
    (fun i j a x hx ↦ sub_eq_zero.mpr (hext a x hx i j)) (fun _ _ ↦ hMc)
    (fun a ha ↦ ⟨mul_pos hh (Real.exp_pos _), hH a ha⟩) hfl hfh n

/-- On either side of a neighboring transition, the exterior difference
of the ordered Hill action and its midpoint product gains the active
count power. Both orders use one budget chosen before activation. -/
theorem exists_scheduled_physical_ordered_hill_exterior_bound
    {s₀ h δ l u c ρ R : ℝ} (hh : 0 < h) (hc : 0 < c) (hl : 0 < l) (hlu : l ≤ u)
    (hρ : 0 < ρ) (hR : 0 ≤ R)
    {V : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} (j : Fin 3)
    (hprof : ContDiff ℝ ∞ (levelGapProfiles V M χ j))
    (hper : ∀ v, Periodic (fun θ ↦ levelGapProfiles V M χ j (v, θ)) Real.pi)
    (hs : ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V M χ j (v, θ) = 0)
    {V₀ : ℝ → ℝ} {MV : ℝ} (hV : ∀ θ, |V₀ θ| ≤ MV)
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hext : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hell : ∀ a > s₀, ∀ (x ξ : Space), c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    (hlow : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hhigh : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤
        (graphAdjointTimeJet j (g i k)))
    (g₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (h₁ : ∀ a > s₀, ∀ i j x, ((g i j (a, x) - g₀ i j : ℝ) : ℂ) = g₁ a i j x)
    (i i' k k' : Fin 2) :
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
      ∀ a > s₀, ∀ n : ℕ, ∀ {G : Set Space}, MeasurableSet G →
        let H := sourceScheduleScale h δ a
        let θ := levelGapFastPhase h δ
        let q := levelGapPhysicalAmplitude V M χ j (fun z : ST ↦ levelScheduleMetric g z.1 z.2)
          (sourceScheduleScale h δ) θ x₀ i i' a
        let f := fun z ξ ↦ (annularHillMatrixKernel H (V₀ (θ a))
          (fun i j ↦ (g₀ i j : ℂ)) (g₁ a)).amplitude z ξ k k'
        (∀ z ξ, q z ξ ≠ 0 → H * ‖ξ‖ ≤ R) →
        (∀ x ∉ G, ∀ z ξ, ‖ξ - x‖ ≤ ρ / H → q z ξ = 0) →
        ∀ {w : Space → ℂ}, Measurable w → MemLp w 2 volume → ∀ reverse : Bool,
          let b : Space × Space → Space → ℂ := fun p η ↦
            if reverse then weylComposeAmplitude f q p.2 p.1 η - f p.2 η * q p.1 η
            else weylComposeAmplitude q f p.1 p.2 η - q p.1 η * f p.2 η
          let s := fun p : Space × Space ↦ p.1 + p.2
          let e := levelMidpointShiftIntegral (Σ.prod Σ) s
            (fun p ↦ {η | η - (1 / 2 : ℝ) • s p ∉ G ∨
              η + (1 / 2 : ℝ) • s p ∉ G}.indicator (b p)) w
          MemLp e 2 volume ∧
          lpNorm e 2 volume ≤ D n * H ^ (2 * n + 20) * lpNorm w 2 volume ∧
          ∀ {levels : Finset ℕ}, levels.card = n → H ≤ Real.exp (-1) →
            ∀ {K Δ : ℕ → ℝ} {F₀ F C : ℝ}, F₀ ≤ F →
            (∀ k ∈ levels, Δ k ≤ Real.log H⁻¹ / 32) →
            ∀ {w₀ dw U : Space → ℂ}, lpNorm w 2 volume ≤ annularTailMass w₀ dw U →
            MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ • (japaneseBracket ξ • w₀ ξ)) 2 volume →
            MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume →
            MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume →
            (Real.exp (-F) * (H ^ 2)⁻¹ * lpNorm e 2 volume) ^ 2 ≤
              8 * D n ^ 2 * (H ^ (1 / 4 : ℝ) *
                (annularTailX levels K Δ F₀ C H w₀ dw ^ 2 + annularTailY levels K Δ F₀ C H U ^ 2)) := by
  choose L₁ D₁ hL₁ hD₁ hprofMom using fun n : ℕ ↦
    exists_scheduled_physical_hill_amplitude_bounds hh hc hl hlu j hprof hper hs hS hx₀ hg
      hext hell hH hlow hhigh i i' (2 * n + 25)
  choose L₂ T₂ hL₂ hT₂ hgenMom using fun n : ℕ ↦
    exists_scheduled_hill_generator_fifth_moments hh hρ hV hS hext hH hlow hhigh g₁ h₁ n
  let T₁ (n : ℕ) := D₁ n * (ρ / 3)⁻¹ ^ (2 * (2 * n + 25))
  have hT₁ (n : ℕ) : 0 ≤ T₁ n :=
    mul_nonneg (hD₁ n) (pow_nonneg (inv_nonneg.mpr (div_nonneg hρ.le (by norm_num))) _)
  let D (n : ℕ) := 2 * (1 + R) ^ 2 * (T₁ n * L₂ n + L₁ n * T₂ n)
  refine ⟨D, fun n ↦ mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _))
    (add_nonneg (mul_nonneg (hT₁ n) (hL₂ n)) (mul_nonneg (hL₁ n) (hT₂ n))), ?_⟩
  intro a ha n G hG H θ q f hsupport hbuffer w hw hwi reverse
  have hHp : 0 < H := mul_pos hh (Real.exp_pos _)
  obtain ⟨A, hAm, hA, hq, _, hAi, hAL, hAi', hAD⟩ := hprofMom n a ha
  obtain ⟨hBi, hBL, hBT⟩ := hgenMom n a ha
  have hAT := level_gap_shift_active_count_fifth_moment_tail hA hHp
    (div_pos hρ (by norm_num : 0 < (3 : ℝ))) n hAi hAi' hAD
  have hqM : Measurable (Function.uncurry q) :=
    measurable_physical_hill_profile_amplitude hl j hprof hs hg a
      (sourceScheduleScale h δ) θ x₀ i i'
  have hfM : Measurable (Function.uncurry f) :=
    measurable_level_gap_hill_kernel H (V₀ (θ a)) (fun i j ↦ (g₀ i j : ℂ)) (g₁ a) k k'
  obtain ⟨he, hEb⟩ := level_gap_ordered_hill_exterior hHp (hH a ha) hρ hR hG (V₀ (θ a))
    (fun i j ↦ (g₀ i j : ℂ)) (g₁ a) k k' reverse hqM hAm hA hq hsupport hbuffer hw hwi n
    hfM hAi hBi hAL hBL hAT hBT
  refine ⟨he, hEb, ?_⟩
  intro levels hcard hsmall K Δ F₀ F C hF hΔ w₀ dw U hmass hw₀ hdw hU
  have hD : 0 ≤ D n := mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _))
    (add_nonneg (mul_nonneg (hT₁ n) (hL₂ n)) (mul_nonneg (hL₁ n) (hT₂ n)))
  have hcost := level_gap_product_tail_reweight_square hcard hHp hsmall hF hD hΔ hw₀ hdw hU hmass hEb
  have hp : H ^ (2 : ℕ) ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hHp (hH a ha) (by norm_num)
  exact hcost.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity))

end NLW
