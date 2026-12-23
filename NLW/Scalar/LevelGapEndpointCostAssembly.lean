module

public import NLW.Scalar.LevelGapEndpointRowCosts

import NLW.Scalar.LevelGapEndpointAnnular
import all NLW.Scalar.LevelLowerTimeJetEnvelopes
import all NLW.Scalar.LevelGapSourceErrorBounds
import all NLW.Scalar.LevelGapPhysicalEvolution

import Mathlib.Algebra.Order.ToIntervalMod

/-! # Proof of Lemma 9.4: coefficient inputs for the last endpoint row costs -/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "κ" => (2 * Real.pi)

private def slowRadial (χ : ℝ → ℝ) (v : ℝ) : ℝ :=
  κ * χ (κ * Real.sqrt v) * deriv χ (κ * Real.sqrt v) / Real.sqrt v

private theorem slowRadial_zero {χ : ℝ → ℝ} {l u : ℝ}
    (hχ : ∀ v ∉ Icc l u, χ v = 0) {v : ℝ} (hv : κ * Real.sqrt v ∉ Icc l u) :
    slowRadial χ v = 0 := by simp [slowRadial, hχ _ hv]

private theorem contDiff_slowRadial {χ : ℝ → ℝ} {l u : ℝ} (hl : 0 < l)
    (hχs : ContDiff ℝ ∞ χ) (hχ : ∀ v ∉ Icc l u, χ v = 0) :
    ContDiff ℝ ∞ (slowRadial χ) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : 0 < v
  · have hs : ContDiffAt ℝ ∞ Real.sqrt v := contDiffAt_id.sqrt hv.ne'
    have ht : ContDiffAt ℝ ∞ (fun t ↦ κ * Real.sqrt t) v := contDiffAt_const.mul hs
    exact ((contDiffAt_const.mul (hχs.contDiffAt.comp v ht)).mul
      ((hχs.deriv' (n := ∞)).contDiffAt.comp v ht)).div hs (Real.sqrt_pos.mpr hv).ne'
  · have he : slowRadial χ =ᶠ[𝓝 v] (fun _ ↦ 0) := by
      have hv' : κ * Real.sqrt v < l := by rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hv), mul_zero]; exact hl
      filter_upwards [(isOpen_lt (continuous_const.mul Real.continuous_sqrt) continuous_const).mem_nhds hv'] with t ht
      exact slowRadial_zero hχ (fun hm ↦ (not_le_of_gt ht) hm.1)
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem hasDerivAt_slow_scale (h δ a : ℝ) :
    HasDerivAt (sourceScheduleScale h δ) (-δ * sourceScheduleScale h δ a) a := by
  change HasDerivAt (fun t ↦ h * Real.exp (-δ * t)) (-δ * (h * Real.exp (-δ * a))) a
  simpa only [id_eq, mul_one, mul_left_comm (-δ) h, mul_comm (Real.exp (-δ * a)) (-δ), mul_assoc] using
    (((hasDerivAt_id a).const_mul (-δ)).exp.const_mul h)

private theorem slowEntry_eq_radial {P : ℝ → Mat} {χ : ℝ → ℝ} {m : ST → LevelMetric}
    {θ : ℝ → ℝ} {h δ a l u : ℝ} (hl : 0 < l) (hχ : ∀ v ∉ Icc l u, χ v = 0)
    (hm : ∀ y, DifferentiableAt ℝ (fun t ↦ m (t, y)) a) (i j : Fin 2) (y ξ : Space) :
    let v := sourceScheduleScale h δ a • ξ
    let B := m (a, y)
    let D := deriv (fun t ↦ m (t, y)) a - (2 * δ) • B
    levelGapSlowEntry P χ m (sourceScheduleScale h δ) θ a i j y ξ =
      ((slowRadial χ (levelMetricSq B v) * levelMetricSq D v * P (θ a) i j : ℝ) : ℂ) := by
  intro v B D
  by_cases hp : 0 < levelMetricSq B v
  · have hd := (hasDerivAt_level_gap_angular_radius_slow (hm y).hasDerivAt
      (hasDerivAt_slow_scale h δ a) ξ hp).deriv
    unfold levelGapSlowEntry
    dsimp only
    rw [hd]
    simp only [levelGapAngularRadius, v, B, D, slowRadial,
      Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  · have hz : κ * Real.sqrt (levelMetricSq B v) = 0 := by
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hp), mul_zero]
    have hh : κ * Real.sqrt (levelMetricSq B v) ∉ Icc l u := by
      rw [hz]; exact fun hh ↦ (not_le_of_gt hl) hh.1
    have hr := slowRadial_zero hχ hh
    have hc := hχ _ hh
    unfold levelGapSlowEntry
    change (2 * χ (κ * Real.sqrt (levelMetricSq B v)) * _ * _) • _ = _
    rw [hc, hr]
    simp

/-- Proof of Lemma 9.4: the slow entry is smooth in position and covector, and its
exterior-subtracted slice is spatially supported on the coefficient plateau. -/
theorem level_gap_slow_entry_smooth_support
    {P : ℝ → Mat} {χ : ℝ → ℝ} {m : ST → LevelMetric} {θ : ℝ → ℝ}
    {h δ a l u : ℝ} (hl : 0 < l) (hχs : ContDiff ℝ ∞ χ)
    (hχ : ∀ v ∉ Icc l u, χ v = 0)
    (hm : ∀ y, DifferentiableAt ℝ (fun t ↦ m (t, y)) a)
    (hB : ContDiff ℝ ∞ (fun y ↦ m (a, y)))
    (hD : ContDiff ℝ ∞ (fun y ↦ deriv (fun t ↦ m (t, y)) a))
    {S : Set Space} (hS : IsClosed S) {y₀ : Space}
    (hext : ∀ t y, y ∉ S → m (t, y) = m (t, y₀)) (i j : Fin 2) :
    let f := levelGapSlowEntry P χ m (sourceScheduleScale h δ) θ a i j
    ContDiff ℝ ∞ (uncurry f) ∧
    ∀ ξ, tsupport (fun y ↦ f y ξ - f y₀ ξ) ⊆ S := by
  intro f
  constructor
  · let v (q : Space × Space) := sourceScheduleScale h δ a • q.2
    have hv : ContDiff ℝ ∞ v := contDiff_snd.const_smul _
    have hq := contDiff_levelMetricSq.comp ((hB.comp contDiff_fst).prodMk hv)
    have hd := contDiff_levelMetricSq.comp (((hD.sub (hB.const_smul (2 * δ))).comp contDiff_fst).prodMk hv)
    have hf : uncurry f = fun q ↦ ((slowRadial χ (levelMetricSq (m (a, q.1)) (v q)) *
        levelMetricSq (deriv (fun t ↦ m (t, q.1)) a - (2 * δ) • m (a, q.1)) (v q) *
        P (θ a) i j : ℝ) : ℂ) := funext fun q ↦ slowEntry_eq_radial hl hχ hm i j q.1 q.2
    rw [hf]
    exact Complex.ofRealCLM.contDiff.comp ((((contDiff_slowRadial hl hχs hχ).comp hq).mul hd).mul contDiff_const)
  · intro ξ
    apply closure_minimal _ hS
    intro y hy
    by_contra hy'
    have he : (fun t ↦ levelGapAngularRadius (m (t, y)) (sourceScheduleScale h δ t) ξ) =
        (fun t ↦ levelGapAngularRadius (m (t, y₀)) (sourceScheduleScale h δ t) ξ) :=
      funext fun t ↦ congrArg (fun M ↦ levelGapAngularRadius M (sourceScheduleScale h δ t) ξ) (hext t y hy')
    apply hy
    change _ - _ = (0 : ℂ)
    unfold f levelGapSlowEntry
    dsimp only
    rw [he, hext a y hy', sub_self]

private theorem exists_closedBall_jet_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {g : E → ℂ} (hg : ContDiff ℝ ∞ g)
    (N : ℕ) (R : ℝ) : ∃ C ≥ (0 : ℝ), ∀ k ≤ N, ∀ x ∈ Metric.closedBall (0 : E) R,
      ‖iteratedFDeriv ℝ k g x‖ ≤ C := by
  classical
  have hb (k : ℕ) : ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : E) R,
      ‖iteratedFDeriv ℝ k g x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image
      (hg.continuous_iteratedFDeriv (by simp : (k : ℕ∞ω) ≤ ∞)).norm.continuousOn
    exact ⟨C, fun x hx ↦ hC (mem_image_of_mem _ hx)⟩
  choose C hC using hb
  refine ⟨∑ k ∈ Finset.range (N + 1), max 0 (C k), Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _), ?_⟩
  intro k hk x hx
  exact (hC k x hx).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_range.mpr (by omega))))

private theorem exists_slow_entry_jet_bound
    {P : ℝ → Mat} {χ : ℝ → ℝ} {m : ST → LevelMetric} {θ ρ : ℝ → ℝ}
    {h δ aRef l u D M : ℝ} (hl : 0 < l) (hχs : ContDiff ℝ ∞ χ)
    (hχ : ∀ v ∉ Icc l u, χ v = 0) (hD : 1 ≤ D)
    (hM : ∀ a i j, ‖P (θ a) i j‖ ≤ M)
    (hm : ∀ a y, DifferentiableAt ℝ (fun t ↦ m (t, y)) a)
    {c : ℝ} (hc : 0 < c) (hell : ∀ a > aRef, ∀ y v, c * ‖v‖ ^ 2 ≤ levelMetricSq (m (a, y)) v)
    (N : ℕ)
    (hjet : ∀ a > aRef,
      let J := fun y (k : Fin 3) ↦ iteratedDeriv (k : ℕ) (fun t ↦ m (t, y)) a
      ContDiff ℝ ∞ J ∧ ∀ j ≤ N, ∀ y, ‖iteratedFDeriv ℝ j J y‖ ≤ D ^ j * D * ρ a ^ j)
    (hρ : ∀ a > aRef, 1 ≤ ρ a) :
    ∃ L ≥ (0 : ℝ), ∀ a > aRef, ∀ i j k, k ≤ N → ∀ y ξ,
      ‖iteratedFDeriv ℝ k (fun x ↦ levelGapSlowEntry P χ m (sourceScheduleScale h δ) θ a i j x ξ) y‖ ≤
        L * ρ a ^ k := by
  let R := Real.sqrt ((max u 0 / κ) ^ 2 / c)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR' : c * R ^ 2 = (max u 0 / κ) ^ 2 := by
    dsimp only [R]
    rw [Real.sq_sqrt (div_nonneg (sq_nonneg _) hc.le), mul_comm c, div_mul_cancel₀ _ hc.ne']
  let G (q : (Fin 3 → LevelMetric) × (Space × ℝ)) : ℂ :=
    (slowRadial χ (levelMetricSq (q.1 0) q.2.1) *
      levelMetricSq (q.1 1 - (2 * δ) • q.1 0) q.2.1 * q.2.2 : ℝ)
  have hπ (k : Fin 3) : ContDiff ℝ ∞ (fun q : (Fin 3 → LevelMetric) × (Space × ℝ) ↦ q.1 k) :=
    (contDiff_pi.mp (contDiff_fst : ContDiff ℝ ∞
      (Prod.fst : (Fin 3 → LevelMetric) × (Space × ℝ) → (Fin 3 → LevelMetric)))) k
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp
    ((((contDiff_slowRadial hl hχs hχ).comp (contDiff_levelMetricSq.comp
      ((hπ 0).prodMk (contDiff_fst.comp contDiff_snd)))).mul
      (contDiff_levelMetricSq.comp (((hπ 1).sub ((hπ 0).const_smul (2 * δ))).prodMk
        (contDiff_fst.comp contDiff_snd)))).mul (contDiff_snd.comp contDiff_snd))
  obtain ⟨C, hC, hb⟩ := exists_closedBall_jet_bound hG N (max D (max R M))
  refine ⟨N.factorial * C * (D * D) ^ N, by positivity, fun a ha i j k hk y ξ ↦ ?_⟩
  let J (x : Space) (r : Fin 3) := iteratedDeriv (r : ℕ) (fun t ↦ m (t, x)) a
  let v := sourceScheduleScale h δ a • ξ
  let F (x : Space) := (J x, (v, P (θ a) i j))
  obtain ⟨hJ, hJb⟩ := hjet a ha
  have hF : ContDiff ℝ ∞ F := hJ.prodMk contDiff_const
  have h0 (x : Space) : J x 0 = m (a, x) := rfl
  have h1 (x : Space) : J x 1 = deriv (fun t ↦ m (t, x)) a := by
    change iteratedDeriv 1 _ _ = _
    rw [iteratedDeriv_one]
  have he : (fun x ↦ levelGapSlowEntry P χ m (sourceScheduleScale h δ) θ a i j x ξ) = G ∘ F := by
    funext x
    rw [slowEntry_eq_radial hl hχ (hm a)]
    simp only [Function.comp_apply, G, F, h0, h1, v]
  rw [he]
  by_cases hv : ‖v‖ ≤ R
  · have hFy : F y ∈ Metric.closedBall 0 (max D (max R M)) := by
      have hJy := hJb 0 (Nat.zero_le _) y
      simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, mul_one] at hJy
      rw [Metric.mem_closedBall, dist_zero_right]
      exact max_le (hJy.trans (le_max_left _ _))
        ((max_le_max hv (hM a i j)).trans (le_max_right _ _))
    have hDD : 1 ≤ D * D := one_le_mul_of_one_le_of_one_le hD hD
    calc
      _ ≤ k.factorial * C * (D * D * ρ a) ^ k := by
        apply norm_iteratedFDeriv_comp_le hG hF (by simp) y (fun s hs ↦ hb s (hs.trans hk) _ hFy)
        intro s hs hs'
        rw [show F = fun x ↦ (J x, (v, P (θ a) i j)) from rfl,
          iteratedFDeriv_prodMk hJ.contDiffAt contDiffAt_const (by simp : (s : ℕ∞ω) ≤ ∞),
          ContinuousMultilinearMap.opNorm_prod, iteratedFDeriv_const_of_ne (by omega : s ≠ 0),
          Pi.zero_apply, norm_zero, max_eq_left (norm_nonneg _)]
        rw [mul_pow, mul_pow]
        exact (hJb s (hs'.trans hk) y).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_self_pow₀ hD (by omega)) (by positivity))
          (pow_nonneg (zero_le_one.trans (hρ a ha)) _))
      _ ≤ _ := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hC)
          (pow_le_pow_right₀ hDD hk) (by positivity) (by positivity))
          (pow_nonneg (zero_le_one.trans (hρ a ha)) _)
  · have hzero : G ∘ F = 0 := by
      funext x
      have hgt : (max u 0 / κ) ^ 2 < levelMetricSq (m (a, x)) v :=
        (hR'.symm.trans_lt (mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ (lt_of_not_ge hv) hR two_ne_zero) hc)).trans_le (hell a ha x v)
      have hg' : max u 0 / κ < Real.sqrt (levelMetricSq (m (a, x)) v) := by
        rw [← Real.sqrt_sq (div_nonneg (le_max_right _ _) Real.two_pi_pos.le)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
      have hg'' : u < κ * Real.sqrt (levelMetricSq (m (a, x)) v) :=
        (le_max_left _ _).trans_lt (((div_lt_iff₀ Real.two_pi_pos).mp hg').trans_eq (mul_comm _ _))
      simp only [Function.comp_apply, G, F, h0, slowRadial_zero hχ (fun ht ↦ (not_le_of_gt hg'') ht.2),
        zero_mul, Complex.ofReal_zero, Pi.zero_apply]
    rw [hzero]
    change ‖iteratedFDeriv ℝ k (fun _ : Space ↦ (0 : ℂ)) y‖ ≤ _
    simp only [iteratedFDeriv_fun_zero, norm_zero]
    exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (hρ a ha)) _)

private theorem norm_slow_sub_const_le {f : Space → ℂ} {v : ℂ} {D : ℝ} (n : ℕ) (y : Space)
    (hf : ‖iteratedFDeriv ℝ n f y‖ ≤ D) (hv : ‖v‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun x ↦ f x - v) y‖ ≤ 2 * D := by
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hf ⊢
    simpa only [two_mul] using (norm_sub_le (f y) v).trans (add_le_add hf hv)
  | succ n =>
    rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le n))]
    exact hf.trans (by linarith only [hv, norm_nonneg v])

/-- Proof of Lemma 9.4: the low and high metric time jets supply all five slow-entry inputs to
`exists_level_gap_endpoint_slow_row_cost_of_jets`. The bound is uniform in the fast phase, using
periodicity of the endpoint matrix. -/
theorem exists_level_gap_endpoint_slow_entry_jets
    {aRef h δ c l u : ℝ} {S : Set Space} (hS : IsClosed S) {y₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ k j, ContDiff ℝ ∞ (g k j)) (hy₀ : y₀ ∉ S)
    (hext : ∀ a y, y ∉ S → ∀ k j, g k j (a, y) = g₀ k j)
    (hlo : ∀ (k : Fin 3) i j, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 99 (graphAdjointTimeJet k (g i j)))
    (hhi : ∀ (k : Fin 3) i j, GraphAdjointGlobalJets aRef
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet k (g i j)))
    (hH : ∀ a > aRef, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    (hc : 0 < c) (hell : ∀ a > aRef, ∀ y v, c * ‖v‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a y) v)
    {P : ℝ → Mat} (hP : ContDiff ℝ ∞ P) (hPp : Periodic P Real.pi)
    {χ : ℝ → ℝ} (hl : 0 < l) (hχs : ContDiff ℝ ∞ χ) (hχ : ∀ v ∉ Icc l u, χ v = 0) :
    let H := sourceScheduleScale h δ
    let m := fun z : ST ↦ levelScheduleMetric g z.1 z.2
    let f := fun a (e : Fin 2 × Fin 2) ↦ levelGapSlowEntry P χ m H (levelGapFastPhase h δ) a e.1 e.2
    ∃ (Ls : ℝ) (Ds : ℕ → ℝ), 0 ≤ Ls ∧ (∀ n, 0 ≤ Ds n) ∧
      (∀ a > aRef, ∀ e, ContDiff ℝ ∞ (uncurry (f a e))) ∧
      (∀ a > aRef, ∀ e ξ, tsupport (fun y ↦ f a e y ξ - f a e y₀ ξ) ⊆ S) ∧
      (∀ a > aRef, ∀ e j, j ≤ 10 → ∀ y ξ,
        ‖iteratedFDeriv ℝ j (fun x ↦ f a e x ξ - f a e y₀ ξ) y‖ ≤ Ls) ∧
      (∀ a > aRef, ∀ e n j, j ≤ 2 * (2 * (n + 3) + 5 + 5) → ∀ y ξ,
        ‖iteratedFDeriv ℝ j (fun x ↦ f a e x ξ - f a e y₀ ξ) y‖ ≤
          Ds n * (H a)⁻¹ ^ (2 * (n + 3) + 5 + 5)) ∧
      (∀ a > aRef, ∀ e ξ, ‖f a e y₀ ξ‖ ≤ Ls) := by
  intro H m f
  let θ := levelGapFastPhase h δ
  let ρ := fun a ↦ H a ^ (-(1 / 2) : ℝ)
  have hρ a (ha : aRef < a) : 1 ≤ ρ a := by
    rw [← Real.rpow_zero (H a)]
    exact Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2 (by norm_num)
  have hm := contDiff_levelScheduleMetric_endpointAnnular hg
  have hmt : ∀ a y, DifferentiableAt ℝ (fun t ↦ m (t, y)) a := fun a y ↦
    ((hm.comp (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable (by simp)) a
  have hExt (t : ℝ) (y : Space) (hy : y ∉ S) : m (t, y) = m (t, y₀) := by
    unfold m levelScheduleMetric
    congr 1
    ext k j
    simp only [Matrix.of_apply, hext t y hy, hext t y₀ hy₀]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).bddAbove_image hP.continuous.norm.continuousOn
  have hPb a (i j : Fin 2) : ‖P (θ a) i j‖ ≤ M := by
    let t := toIcoMod Real.pi_pos 0 (θ a)
    have ht : t ∈ Icc 0 Real.pi := Ico_subset_Icc_self (toIcoMod_mem_Ico' Real.pi_pos (θ a))
    have hp : P (θ a) = P t := by
      rw [← toIcoMod_add_toIcoDiv_zsmul Real.pi_pos 0 (θ a)]
      exact (hPp.zsmul (toIcoDiv Real.pi_pos 0 (θ a))) t
    rw [hp]
    exact (norm_le_pi_norm (P t i) j).trans ((norm_le_pi_norm (P t) i).trans (hM (mem_image_of_mem _ ht)))
  obtain ⟨D₀, hD₀, hb₀⟩ := exists_level_gap_metric_time_jet_budget hg (fun _ _ ↦ zero_le_one) hlo
  obtain ⟨D₁, hD₁, hb₁⟩ := exists_level_gap_metric_time_jet_budget hg
    (fun a ha ↦ zero_le_one.trans (hρ a ha)) hhi
  obtain ⟨L, hL, hLJ⟩ := exists_slow_entry_jet_bound (m := m) (h := h) (δ := δ) hl hχs hχ (hD₀ 10) hPb hmt hc hell
    10 (fun a ha ↦ hb₀ 10 a (by decide) ha) (fun _ _ ↦ le_rfl)
  let N (n : ℕ) := 2 * (2 * (n + 3) + 5 + 5)
  choose D hD hDJ using fun n ↦ exists_slow_entry_jet_bound (m := m) (h := h) (δ := δ) hl hχs hχ (hD₁ (N n))
    hPb hmt hc hell (N n) (fun a ha ↦ hb₁ (N n) a le_top ha) hρ
  have hs a (ha : aRef < a) (e : Fin 2 × Fin 2) := by
    obtain ⟨hJ, _⟩ := hb₀ 10 a (by decide) ha
    have h1 : ContDiff ℝ ∞ (fun y ↦ deriv (fun t ↦ m (t, y)) a) := by
      simpa only [show ((1 : Fin 3) : ℕ) = 1 from rfl, iteratedDeriv_one] using (contDiff_pi.mp hJ) 1
    exact level_gap_slow_entry_smooth_support (P := P) (θ := θ) (h := h) (δ := δ)
      hl hχs hχ (hmt a) (hm.comp (contDiff_const.prodMk contDiff_id)) h1 hS hExt e.1 e.2
  have hL' (a : ℝ) (ha : aRef < a) (e : Fin 2 × Fin 2) (ξ : Space) : ‖f a e y₀ ξ‖ ≤ L := by
    simpa only [norm_iteratedFDeriv_zero, one_pow, mul_one] using hLJ a ha e.1 e.2 0 (by decide) y₀ ξ
  refine ⟨2 * L, fun n ↦ 2 * D n, mul_nonneg two_pos.le hL, fun n ↦ mul_nonneg two_pos.le (hD n),
    fun a ha e ↦ (hs a ha e).1, fun a ha e ↦ (hs a ha e).2, ?_, ?_, ?_⟩
  · intro a ha e j hj y ξ
    exact norm_slow_sub_const_le j y (by simpa only [one_pow, mul_one] using hLJ a ha e.1 e.2 j hj y ξ)
      (hL' a ha e ξ)
  · intro a ha e n j hj y ξ
    have hp : ρ a ^ j ≤ (H a)⁻¹ ^ (2 * (n + 3) + 5 + 5) := by
      refine (pow_le_pow_right₀ (hρ a ha) hj).trans_eq ?_
      rw [pow_mul]
      congr 1
      change (H a ^ (-(1 / 2) : ℝ)) ^ 2 = (H a)⁻¹
      rw [Real.rpow_neg (hH a ha).1.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt (hH a ha).1.le]
    have hz : ‖f a e y₀ ξ‖ ≤ D n := by
      simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using
        hDJ n a ha e.1 e.2 0 (Nat.zero_le _) y₀ ξ
    rw [mul_assoc]
    exact norm_slow_sub_const_le j y ((hDJ n a ha e.1 e.2 j hj y ξ).trans
      (mul_le_mul_of_nonneg_left hp (hD n))) (hz.trans
      (le_mul_of_one_le_right (hD n) ((one_le_pow₀ (hρ a ha)).trans hp)))
  · intro a ha e ξ
    exact (hL' a ha e ξ).trans (by linarith only [hL])

local notation "dₓ" => physicalLevelSpatialDerivative
local notation "Sc" => SchwartzMap Space ℂ

/-- Quarter-divergence of the full metric; the spatially constant exterior
matrix makes no contribution. -/
@[expose] def levelGapEndpointMetricCorrection (g : Fin 3 → Fin 3 → ST → ℝ) (z : ST) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (1 / 4 : ℝ) * dₓ i (dₓ j (g i j)) z

private theorem metricCoordDeriv_ofReal_sub_const {a : ℝ} {f : ST → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin 3) {c : ℂ} {v : Sc}
    (hv : ∀ x, v x = (f (a, x) : ℂ) - c) (x : Space) :
    metricCoordDeriv i v x = (dₓ i f (a, x) : ℂ) := by
  have hs : ContDiff ℝ ∞ (fun y ↦ f (a, y)) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x ((hs.differentiable (by simp) x).hasFDerivAt)
  have he : (v : Space → ℂ) = fun y ↦ (f (a, y) : ℂ) - c := funext hv
  rw [metricCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv, he]
  change (fderiv ℝ (fun y ↦ (Complex.ofRealCLM ∘ fun y ↦ f (a, y)) y - c) x) _ = _
  rw [(hd.sub_const c).fderiv, slice_spatial_deriv hf]
  congr 1

/-- (9.14), for the proof of Lemma 9.4: the metric term in the exact Hill residual is the
quarter-divergence of the plateau metric, independently of the frozen constant used to form its
Schwartz perturbation. -/
theorem annularPhysicalMetricCorrection_re_eq_endpoint
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (a : ℝ) (g₁ : Fin 3 → Fin 3 → Sc) (g₀ : Fin 3 → Fin 3 → ℂ)
    (hrep : ∀ i j x, (g i j (a, x) : ℂ) = g₀ i j + g₁ i j x) (x : Space) :
    (annularPhysicalMetricCorrection g₁ x).re = levelGapEndpointMetricCorrection g (a, x) := by
  have h₁ i j y : metricCoordDeriv j (g₁ i j) y = (dₓ j (g i j) (a, y) : ℂ) :=
    metricCoordDeriv_ofReal_sub_const (hg i j) j (c := g₀ i j) (fun y ↦ by rw [hrep]; abel) y
  have h₂ i j : metricCoordDeriv i (metricCoordDeriv j (g₁ i j)) x =
      (dₓ i (dₓ j (g i j)) (a, x) : ℂ) :=
    metricCoordDeriv_ofReal_sub_const (smooth_spatial (hg i j) j) i (c := 0)
      (fun y ↦ by rw [sub_zero, h₁]) x
  have hq : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  simp only [annularPhysicalMetricCorrection, levelGapEndpointMetricCorrection, h₂, hq,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

private theorem endpoint_metric_correction_jets
    {aRef : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hb : ∀ (i j : Fin 3) (n : ℕ), (n : WithTop ℕ) ≤ N →
      ∃ C ≥ (0 : ℝ), ∀ a > aRef, ∀ x,
        ‖iteratedFDeriv ℝ (n + 2) (fun y ↦ g i j (a, y)) x‖ ≤ C * ρ a ^ n) :
    GraphAdjointGlobalJets aRef ρ N (levelGapEndpointMetricCorrection g) := by
  classical
  have hS (i j : Fin 3) := smooth_spatial (smooth_spatial (hg i j) j) i
  let f (i j : Fin 3) (a : ℝ) : Space → ℝ := fun x ↦ (1 / 4 : ℝ) * dₓ i (dₓ j (g i j)) (a, x)
  have hf i j a : ContDiff ℝ ∞ (f i j a) := contDiff_const.mul ((hS i j).comp (contDiff_const.prodMk contDiff_id))
  have hc (i j : Fin 3) (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ a > aRef, ∀ x,
      (n : WithTop ℕ) ≤ N → ‖iteratedFDeriv ℝ n (f i j a) x‖ ≤ C * ρ a ^ n := by
    by_cases hn : (n : WithTop ℕ) ≤ N
    · obtain ⟨C, hC, h⟩ := hb i j n hn
      let v i := ‖levelGapSpatialDirection i‖
      refine ⟨(1 / 4 : ℝ) * (v i * (v j * C)), by positivity, fun a ha x _ ↦ ?_⟩
      have hs : ContDiff ℝ ∞ (fun y ↦ dₓ i (dₓ j (g i j)) (a, y)) :=
        (hS i j).comp (contDiff_const.prodMk contDiff_id)
      change ‖iteratedFDeriv ℝ n ((1 / 4 : ℝ) • fun x ↦ dₓ i (dₓ j (g i j)) (a, x)) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (hs.contDiffAt.of_le (by simp)), norm_smul]
      rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      refine (norm_slice_spatial_deriv_le (smooth_spatial (hg i j) j) a i n x).trans ?_
      refine (mul_le_mul_of_nonneg_left (norm_slice_spatial_deriv_le (hg i j) a j (n + 1) x)
        (norm_nonneg _)).trans ?_
      simpa only [v, mul_assoc] using (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h a ha x) (norm_nonneg (levelGapSpatialDirection j)))
        (norm_nonneg (levelGapSpatialDirection i)))
    · exact ⟨0, le_rfl, fun _ _ _ h ↦ (hn h).elim⟩
  choose C hC h using hc
  refine ⟨fun a _ ↦ ContDiff.sum (fun i _ ↦ ContDiff.sum (fun j _ ↦ hf i j a)),
    fun n ↦ ∑ i : Fin 3, ∑ j : Fin 3, C i j n,
    fun n ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j n, ?_⟩
  intro n hn a ha x
  change ‖iteratedFDeriv ℝ n (fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3, f i j a y) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦ (ContDiff.sum (fun j _ ↦ hf i j a)).contDiffAt.of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, C i j n * ρ a ^ n := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖iteratedFDeriv ℝ n (fun y ↦ ∑ j : Fin 3, f i j a y) x‖ ≤ _
      rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ (hf i j a).contDiffAt.of_le (by simp))]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ h i j n a ha x hn)
    _ = _ := by simp only [Finset.sum_mul]

/-- The quarter-divergence is zero outside the coefficient plateau. -/
theorem levelGapEndpointMetricCorrection_eq_zero_off
    {g : Fin 3 → Fin 3 → ST → ℝ} {S : Set Space} (hS : IsClosed S)
    {g₀ : Fin 3 → Fin 3 → ℝ} (hgout : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (a : ℝ) (x : Space) (hx : x ∉ S) : levelGapEndpointMetricCorrection g (a, x) = 0 := by
  have h₁ i j (y : ST) (hy : y.2 ∉ S) : dₓ j (g i j) y = 0 :=
    directional_zero_off hS (fun t z hz ↦ hgout t z hz i j) hy _
  have h₂ i j : dₓ i (dₓ j (g i j)) (a, x) = 0 :=
    directional_zero_off hS (fun t z hz ↦ h₁ i j (t, z) hz) hx _
  simp only [levelGapEndpointMetricCorrection, h₂, mul_zero, Finset.sum_const_zero]

/-- Proof of Lemma 9.4: uniform affine Fourier moments for the signed lower-source multiplier,
including the quarter-divergence and the atom `-b²`. Two reserved spatial derivatives of the metric
pay for the correction. -/
theorem exists_level_gap_endpoint_signed_potential_moments
    {aRef b : ℝ} {H : ℝ → ℝ} {S : Set Space} (hS : IsCompact S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ} {W : ST → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hgout : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (hWout : ∀ a x, x ∉ S → W (a, x) = 0)
    (hH : ∀ a > aRef, H a ∈ Ioc (0 : ℝ) 1)
    (hgl : ∀ i j, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 4 (g i j))
    (hgh : ∀ (i j : Fin 3) (k : ℕ), ∃ C ≥ (0 : ℝ), ∀ a > aRef, ∀ x,
      ‖iteratedFDeriv ℝ k (fun y ↦ g i j (a, y)) x‖ ≤ C * (H a ^ (-(1 / 2) : ℝ)) ^ (k - 2))
    (hWl : GraphAdjointGlobalJets aRef (fun _ ↦ 1) 2 W)
    (hWh : GraphAdjointGlobalJets aRef (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ W) :
    ∃ L : ℝ, ∃ D : ℕ → ℝ, 0 ≤ L ∧ (∀ n, 0 ≤ D n) ∧
      ∀ a > aRef, ∀ (g₁ : Fin 3 → Fin 3 → Sc) (v : Sc),
        (∀ i j x, (g i j (a, x) : ℂ) = (g₀ i j : ℂ) + g₁ i j x) →
        (∀ x, v x = (-(W (a, x) + (annularPhysicalMetricCorrection g₁ x).re) : ℝ)) →
        let ν := volume + Measure.dirac (0 : Space)
        let f (z : Space) := if z = 0 then (-(b ^ 2 : ℝ) : ℂ) else (𝓕 v : Sc) z
        Integrable (fun z ↦ ‖f z‖) ν ∧ (∫ z, ‖f z‖ ∂ν) ≤ L ∧
        ∀ n : ℕ, Integrable (fun z ↦ ‖z‖ ^ n * ‖f z‖) ν ∧
          (∫ z, ‖z‖ ^ n * ‖f z‖ ∂ν) ≤ D n * H a ^ (-(((n + 2 : ℕ) : ℝ) / 2)) := by
  have hl : GraphAdjointGlobalJets aRef (fun _ ↦ 1) 2 (levelGapEndpointMetricCorrection g) := by
    apply endpoint_metric_correction_jets hg
    intro i j n hn
    obtain ⟨C, hC, hb⟩ := (hgl i j).bounds
    have hn' : ((n + 2 : ℕ) : WithTop ℕ) ≤ 4 := by
      have hn'' : n ≤ 2 := by exact_mod_cast hn
      exact_mod_cast (show n + 2 ≤ 4 by omega)
    exact ⟨C (n + 2), hC _, fun a ha x ↦ by simpa only [one_pow, mul_one] using hb _ hn' a ha x⟩
  have hh : GraphAdjointGlobalJets aRef (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (levelGapEndpointMetricCorrection g) := by
    apply endpoint_metric_correction_jets hg
    intro i j n _
    simpa only [Nat.add_sub_cancel] using hgh i j (n + 2)
  let F (z : ST) := -(W z + levelGapEndpointMetricCorrection g z)
  have hF {ρ N} (hw : GraphAdjointGlobalJets aRef ρ N W)
      (hq : GraphAdjointGlobalJets aRef ρ N (levelGapEndpointMetricCorrection g)) :
      GraphAdjointGlobalJets aRef ρ N F := by
    have ht := jets_scale (c := -1) (jets_add (jets_zero_loss hw) (jets_zero_loss hq))
    simpa only [RescaledJets, pow_zero, inv_one, one_mul, neg_one_mul, F] using ht
  have ho (a : ℝ) (x : Space) (hx : x ∉ S) : F (a, x) = 0 := by
    simp only [F, hWout a x hx, levelGapEndpointMetricCorrection_eq_zero_off hS.isClosed hgout a x hx,
      add_zero, neg_zero]
  obtain ⟨L, D, hL, hD, hb⟩ := exists_level_gap_affine_source_moment_constants
    (-(b ^ 2 : ℝ) : ℂ) hS ho hH (hF hWl hl) (hF hWh hh)
  refine ⟨L, D, hL, hD, fun a ha g₁ v hg₁ hv ↦ hb a ha v fun x ↦ ?_⟩
  rw [hv, annularPhysicalMetricCorrection_re_eq_endpoint hg a g₁ _ hg₁]

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Σ" => (volume + Measure.dirac (0 : Space))

/-- Proof of Lemma 9.4: the lower-source row of the actual physical Hill evolution, with costs
chosen before the delay schedule. The block envelope is a separate input, as in the transport and
ordered row estimates. -/
theorem exists_level_gap_endpoint_lower_row_cost
    {aRef h δ C β : ℝ} {K : ℕ → ℝ} {S : Set Space} (hS : IsCompact S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W V : ST → ℝ} {V₀ : ℝ → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ}
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V)
    (hBo : ∀ j a x, x ∉ S → B j (a, x) = 0)
    (hgo : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (hWo : ∀ a x, x ∉ S → W (a, x) = 0)
    (hVeq : ∀ a x, V (a, x) - (sourceScheduleScale h δ a)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ a) = W (a, x))
    (hBl : ∀ j, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 3 (B j))
    (hBh : ∀ j, GraphAdjointGlobalJets aRef (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (B j))
    (hgl : ∀ i j, GraphAdjointGlobalJets aRef (fun _ ↦ 1) 4 (g i j))
    (hgh : ∀ (i j : Fin 3) (k : ℕ), ∃ C ≥ (0 : ℝ), ∀ a > aRef, ∀ x,
      ‖iteratedFDeriv ℝ k (fun y ↦ g i j (a, y)) x‖ ≤
        C * (sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ^ (k - 2))
    (hWl : GraphAdjointGlobalJets aRef (fun _ ↦ 1) 2 W)
    (hWh : GraphAdjointGlobalJets aRef (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ W)
    (hH : ∀ a > aRef, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (hC : 10 ≤ C) (hK : ∀ i, 0 < K i)
    {L₀ : ℝ} {D₀ : ℕ → ℝ} (hL₀ : 0 ≤ L₀) (hD₀ : ∀ n, 0 ≤ D₀ n) :
    ∃ D : ℕ → ℕ → ℝ, (∀ i N, 0 ≤ D i N) ∧
    ∀ {A t : ℕ → ℝ}, (∀ j, 0 < t j) → (∀ j, 0 ≤ A j) →
      ∀ (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop),
      100 * C < K 0 → (∀ j, 10 ^ 5 * C ^ 4 * K j < K (j + 1)) →
      ∀ (a : ℝ), aRef < a → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (i : ℕ) (kernels : ℕ → ST × Space → ℝ) {w : ST → ℝ},
      ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)),
      let H := sourceScheduleScale h δ
      (∀ y, p₁ (a, y) = ((H a)⁻¹ * w (a, y) : ℝ)) →
      (∀ y, p₂ (a, y) = (scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) →
      ∀ (g₁ : Fin 3 → Fin 3 → Sc),
      (∀ k l y, (g k l (a, y) : ℂ) = (g₀ k l : ℂ) + g₁ k l y) →
      ∀ u : L² × L²,
      let res := fun y ↦ annularPhysicalRemainder δ β (H a) (W (a, y))
        (annularPhysicalMetricCorrection g₁ y).re
        ((H a)⁻¹ * w (a, y), scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
          (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y)) + (0, physicalLevelOperator B g V β w (a, y))
      ((u.1 : Space → ℂ) =ᵐ[volume] fun y ↦ ((res y).1 : ℂ)) →
      ((u.2 : Space → ℂ) =ᵐ[volume] fun y ↦ ((res y).2 : ℂ)) →
      ∀ (q : Fin 2 → Fin 2 → Space → Space → ℂ) (E : Fin 2 → Fin 2 → Space → ℝ) (Q : Blocks),
      (∀ k l, Measurable (uncurry (q k l))) → (∀ k l, Measurable (E k l)) →
      (∀ k l z y, ‖q k l z y‖ ≤ E k l z) → (∀ k l, Integrable (E k l) Σ) →
      (∀ k l u, Q k l u =ᵐ[volume] weylFourierOp Σ (q k l) u) →
      (∀ x y : GapL², inner ℝ x (levelGapWeylBlock Q y) = inner ℝ (levelGapWeylBlock Q x) y) →
      (∀ k l x ξ, q k l x ξ ≠ 0 → ξ ∈ annularBand (H a) (K i) (C / 2)) →
      let N := delayedLevelCount A hs a
      let n := 4 * (N + 3) + 8
      (∀ k l, (∫ z, E k l z ∂Σ) ≤ L₀) →
      (∀ k l, Integrable (fun z ↦ ‖z‖ ^ n * E k l z) Σ) →
      (∀ k l, (∫ z, ‖z‖ ^ n * E k l z ∂Σ) ≤ D₀ N * H a ^ (-((n : ℝ) + 4) / 2)) →
      let F := smoothLevel (100 * δ) (δ / 32) A t i
      let rr := levelRamp (A i) (Real.sqrt (A i))
      let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
      let pairs := physicalLevelTestPairs H A kernels w
      let density := H a ^ (1 / 4 : ℝ) *
        (lpNorm (levelWeightedOutput (levelDelayLog h δ a)
          (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹ (a, ξ)))
            (pairs 0 a)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C (a, ξ))⁻¹ •
            weightedLevelTestFourier (physicalLevelOperator B g V β w) (a, ξ)) 2 volume ^ 2)
      |(rr a ^ 2 * Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ)) *
        (inner ℝ (WithLp.toLp 2 u) (levelGapWeylBlock Q z) +
          inner ℝ z (levelGapWeylBlock Q (WithLp.toLp 2 u)))| ≤ D i N * density := by
  obtain ⟨M, J, hM, hJ, hdm⟩ := exists_level_gap_lower_drift_moment_constants hS hBo hH hBl hBh
  obtain ⟨L, P, hL, hP, hpm⟩ := exists_level_gap_endpoint_signed_potential_moments (b := β)
    hS hg hgo hWo hH hgl hgh hWl hWh
  let n₀ (N : ℕ) := 4 * (N + 3) + 8
  obtain ⟨D, hD, hcost⟩ := exists_uniform_level_gap_lower_source_slice_cost (β := β)
    (D₁ := P ∘ n₀) hC hK hδ hM hL₀ hL hJ hD₀ (fun N ↦ hP (n₀ N))
  refine ⟨D, hD, ?_⟩
  intro A t ht hA hs hk0 hkg a ha ha₀ hlog i kernels w hw hwc p₁ p₂ H hp₁ hp₂ g₁ hg₁
    u res hu₁ hu₂ q E Q hqm hEm hq hEi hQ hsym hbnd N n hEL hEn hED F rr z pairs density
  have hBc (j : Fin 3) : HasCompactSupport (fun y ↦ B j (a, y)) :=
    HasCompactSupport.intro hS (fun y hy ↦ hBo j a y hy)
  let ws (x : Space) : ℂ := (W (a, x) : ℂ)
  have hws : ContDiff ℝ ∞ ws := Complex.ofRealCLM.contDiff.comp (hWh.smooth a ha)
  have hwcs : HasCompactSupport ws := HasCompactSupport.intro hS (fun y hy ↦ by simp only [ws, hWo a y hy, Complex.ofReal_zero])
  let Wsc := hwcs.toSchwartzMap hws
  have hWsc (y : Space) : Wsc y = (V (a, y) - (H a)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ a) : ℝ) :=
    congrArg Complex.ofReal (hVeq a y).symm
  obtain ⟨bv, s, st, U, m, hb, hsa, hst, hU, hm, hsrc⟩ :=
    exists_level_gap_physical_lower_source_slice hB hg hV hw hwc hh δ β a (V₀ (levelGapFastPhase h δ a)) hBc g₁ Wsc hWsc
  obtain ⟨hv, bv', s', st', _, hb', hs', hst', _, hd'⟩ :=
    exists_projectedTransport_compact_test_data hB hg hV hw hwc β a hBc
  have hbb : bv = bv' := funext fun j ↦ SchwartzMap.ext fun y ↦ (hb j y).trans (hb' j y).symm
  have hss : s = s' := SchwartzMap.ext fun y ↦ (hsa y).trans (hs' y).symm
  have hstt : st = st' := SchwartzMap.ext fun y ↦ (hst y).trans (hst' y).symm
  let Z₁ : Sc := (((H a)⁻¹ : ℝ) : ℂ) • s
  let Z₂ := st + adjointSpatialDriftSlice bv s
  have hz₁ : spacetimeSchwartzSliceL2 p₁ a = Z₁.toLp 2 volume :=
    spacetime_slice_eq_schwartz_toLp fun y ↦ by
      have hs' : s y = (w (a, y) : ℂ) := hsa y
      simp only [Z₁, hp₁, smul_apply, smul_eq_mul, hs', Complex.ofReal_mul]
  have hz₂ : spacetimeSchwartzSliceL2 p₂ a = Z₂.toLp 2 volume :=
    spacetime_slice_eq_schwartz_toLp fun y ↦ (hp₂ y).trans (by simpa only [Z₂, hbb, hss, hstt] using (hd' y).symm)
  let f := levelGapLowerSourceSchwartz δ β (-(β ^ 2 : ℝ)) m Z₁ Z₂ s U
  have hval (y : Space) : f.1 y = ((res y).1 : ℂ) ∧ f.2 y = ((res y).2 : ℂ) := by
    simpa only [res, hVeq a y] using hsrc y
  have he₁ : (fun y ↦ ((res y).1 : ℂ)) =ᵐ[volume] (f.1 : Space → ℂ) := .of_forall fun y ↦ (hval y).1.symm
  have he₂ : (fun y ↦ ((res y).2 : ℂ)) =ᵐ[volume] (f.2 : Space → ℂ) := .of_forall fun y ↦ (hval y).2.symm
  have hu : u = (f.1.toLp 2 volume, f.2.toLp 2 volume) := Prod.ext
    (Lp.ext (hu₁.trans (he₁.trans (f.1.coeFn_toLp two_ne_zero volume).symm)))
    (Lp.ext (hu₂.trans (he₂.trans (f.2.coeFn_toLp two_ne_zero volume).symm)))
  have hz : z = WithLp.toLp 2 (Z₁.toLp 2 volume, Z₂.toLp 2 volume) := by
    dsimp only [z]; rw [hz₁, hz₂]
  have hdens := level_gap_endpoint_density_eq_annular_tail (K := K) (C := C) (b := β) hs ht hA
    hh hh₁ hδ ha₀ hB hg hV hw hwc kernels s st U (fun y ↦ hsa y) (fun y ↦ by
      rw [hst y]; exact congrFun (scalarTimeDeriv_levelCoordinateTest hw) (scalarSliceMap a y)) hU
  have hmoment := hpm a ha g₁ m hg₁ fun y ↦ by rw [hm, hVeq a y]
  have hR : H a ^ (-(((n + 2 : ℕ) : ℝ) / 2)) ≤ H a ^ (-((n : ℝ) + 4) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2
    push_cast
    linarith
  have hbound := hcost ht hA hs (p := 1) le_rfl hk0 (fun j ↦ by simpa only [mul_one] using hkg j)
    hh hh₁ ha₀ hlog (100 * δ) i hB hv bv s st U m (-(β ^ 2 : ℝ)) hb hsa hst (hdm a ha bv hb).1
    q E Q hqm hEm hq hEi hQ hsym ((hdm a ha bv hb).2 (2 * (N + 7))) hbnd hEL hmoment.2.1
    hEn hED ((hmoment.2.2 n).2.trans (mul_le_mul_of_nonneg_left hR (hP n)))
  change _ ≤ D i N * _ at hbound
  rw [hz, hu]
  exact hbound.trans_eq (congrArg (fun d ↦ D i N * d) hdens.symm)

end NLW
