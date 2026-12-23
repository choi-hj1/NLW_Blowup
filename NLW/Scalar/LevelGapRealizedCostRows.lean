module

public import NLW.Scalar.LevelGapRealizedPotential

import NLW.Acoustic.GraphTrialUniformMetric
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Joint growth of the globally extended potential for the level-gap rows

Compare (9.2), for Lemma 9.4 (scalar level gap). `LevelGapRealizedPotential` proves the lower-source
potential moments for the realized potential slices `W h`, assuming uniform value, second-jet and
scaled jet bounds of these slices.

Here we prove the extension half of the potential analogue of
`exists_graph_global_metric_joint_growth`:

* `exists_graph_coefficient_extend_joint_growth`: for any family of
  coefficients `f i`, smooth on the coefficient tail `Ioi t₀ ×ˢ ball 0 R`, with
  joint jets `C n * (H ^ (-1/2)) ^ (n - k)` there, the spatially cut off and
  time-retracted extension has joint jets of the same form on all times
  `a ≥ 0`, with constants fixed before the family index (in particular `h`).
* `exists_graph_global_potential_joint_growth`: the instance for
  `graphGlobalPotential`.
* `exists_graph_global_potential_slice_bounds`: with reserve two, uniform
  value and second-jet bounds and scaled jets `J n * H ^ (-n/2)` of every
  spatial slice, in the exact form of the hypotheses of
  `exists_uniform_graph_global_potential_moment_budgets`.
* `exists_graph_global_potential_moment_budgets_of_joint_growth`: the
  resulting normalized potential moments of the lower-source row.

Not supplied here: the joint growth (reserve two) of the *unextended* trial
potential `graphTrialPotential` on the coefficient tail for the realized data,
which needs a jet formula for the potential analogous to `graphHighJetMetric`;
the slow Hill entry jets; and the instantiation of the slow, ordered Hill,
transport-commutator and differentiated-weight costs.
-/

public section

noncomputable section

open Filter Function Metric Set MeasureTheory
open scoped ContDiff Topology FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => (volume + Measure.dirac (0 : Space))

private theorem costRows_scale_ge_one {H : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1) :
    1 ≤ H ^ (-1 / 2 : ℝ) := by
  rw [← Real.rpow_zero H]
  exact Real.rpow_le_rpow_of_exponent_ge hH.1 hH.2 (by norm_num)

private theorem costRows_scale_weight_retracted_le {h δ t₀ η : ℝ} (hh : 0 < h)
    (hδ : 0 ≤ δ) (hη : 0 < η) {a : ℝ} (ha : 0 ≤ a) :
    sourceScheduleScale h δ (graphCoefficientTime t₀ η a) ^ (-1 / 2 : ℝ) ≤
      Real.exp (δ * (max 0 (t₀ + η)) / 2) * sourceScheduleScale h δ a ^ (-1 / 2 : ℝ) := by
  have he : ∀ b : ℝ, sourceScheduleScale h δ b ^ (-1 / 2 : ℝ) =
      h ^ (-1 / 2 : ℝ) * Real.exp (δ * b / 2) := by
    intro b
    change (h * Real.exp (-δ * b)) ^ (-1 / 2 : ℝ) = _
    rw [Real.mul_rpow hh.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have hj : graphCoefficientTime t₀ η a ≤ a + max 0 (t₀ + η) := by
    unfold graphCoefficientTime
    by_cases hp : 0 ≤ a - t₀ - η
    · have hmul := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one
        ((a - t₀ - η) / η)) hp
      rw [mul_one] at hmul
      linarith only [hmul, le_max_left 0 (t₀ + η)]
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) hη.le), mul_zero, add_zero]
      linarith only [ha, le_max_right 0 (t₀ + η)]
  rw [he, he, mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.rpow_nonneg hh.le _)
  nlinarith only [mul_le_mul_of_nonneg_left hj hδ]

private theorem costRows_exists_compact_jet_bound {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Set Y} (hK : IsCompact K) {g : Y → Z} (hg : ContDiff ℝ ∞ g) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ n ≤ N, ∀ y ∈ K, ‖iteratedFDeriv ℝ n g y‖ ≤ C := by
  classical
  have hb (n : ℕ) : ∃ C : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ n g y‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.bddAbove_image
      (hg.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ∞)).norm.continuousOn
    exact ⟨C, fun y hy ↦ hC (mem_image_of_mem _ hy)⟩
  choose C hC using hb
  let B := 1 + ∑ i ∈ Finset.range (N + 1), max 0 (C i)
  refine ⟨B, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ le_max_left _ _), ?_⟩
  intro n hn y hy
  exact (hC n y hy).trans ((le_max_right _ _).trans
    ((Finset.single_le_sum (fun i _ ↦ le_max_left 0 (C i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_add_of_nonneg_left zero_le_one)))

private theorem costRows_norm_iteratedFDeriv_linear_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {n : ℕ} (hn : 1 ≤ n) (x : X) : ‖iteratedFDeriv ℝ n L x‖ ≤ ‖L‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  cases j with
  | zero => rw [norm_iteratedFDeriv_one, L.fderiv]
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (L : X → Y) = fun _ ↦ L from funext fun _ ↦ L.fderiv,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

private theorem costRows_norm_iteratedFDeriv_const_le {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (z : Z) (n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ n (fun _ : X ↦ z) x‖ ≤ ‖z‖ := by
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ n => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact norm_nonneg _

private theorem costRows_norm_iteratedFDeriv_prod_le_max {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {g : X → Z}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ n (fun u ↦ (f u, g u)) x‖ ≤
      max ‖iteratedFDeriv ℝ n f x‖ ‖iteratedFDeriv ℝ n g x‖ := by
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞),
    ContinuousMultilinearMap.opNorm_prod]

private theorem costRows_exists_time_map_jet_bound {t₀ η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ D ≥ (1 : ℝ), ∀ n, 1 ≤ n → n ≤ N → ∀ z : ST,
      ‖iteratedFDeriv ℝ n (fun q : ST ↦ (graphCoefficientTime t₀ η q.1, q.2)) z‖ ≤ D := by
  let τ := graphCoefficientTime t₀ η
  have hτ : ContDiff ℝ ∞ τ := contDiff_graph_coefficient_time t₀ η
  obtain ⟨C, hC, hb⟩ := costRows_exists_compact_jet_bound
    (isCompact_Icc (a := t₀ + η) (b := t₀ + 2 * η)) hτ N
  let L := ContinuousLinearMap.fst ℝ ℝ Space
  let R := ContinuousLinearMap.snd ℝ ℝ Space
  let D := max (C * max 1 ‖L‖ ^ N) (max 1 ‖R‖)
  have hD : 1 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hτb (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) (a : ℝ) :
      ‖iteratedFDeriv ℝ n τ a‖ ≤ C := by
    rcases lt_trichotomy a (t₀ + η) with ha | ha | ha
    · have he : τ =ᶠ[𝓝 a] fun _ ↦ t₀ + η := by
        filter_upwards [Iio_mem_nhds ha] with b hb
        have hn' : b - t₀ - η ≤ 0 := by
          change b < t₀ + η at hb
          linarith only [hb]
        simp only [τ, graphCoefficientTime,
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hn' hη.le),
          mul_zero, add_zero]
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_of_ne (Nat.ne_of_gt hn),
        Pi.zero_apply, norm_zero]
      exact zero_le_one.trans hC
    · exact hb n hnN a ⟨ha.ge, by linarith only [ha, hη]⟩
    · by_cases ha' : a ≤ t₀ + 2 * η
      · exact hb n hnN a ⟨ha.le, ha'⟩
      · have he : τ =ᶠ[𝓝 a] fun x ↦ x := by
          filter_upwards [Ioi_mem_nhds (lt_of_not_ge ha')] with b hb
          exact graph_coefficient_time_eq hη hb.le
        rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
        exact (costRows_norm_iteratedFDeriv_linear_le (ContinuousLinearMap.id ℝ ℝ) hn a).trans
          ((ContinuousLinearMap.norm_id_le).trans hC)
  refine ⟨D, hD, fun n hn hnN z ↦ ?_⟩
  refine (costRows_norm_iteratedFDeriv_prod_le_max (hτ.comp L.contDiff) R.contDiff n z).trans
    (max_le ?_ ?_)
  · change ‖iteratedFDeriv ℝ n (τ ∘ L) z‖ ≤ D
    rw [L.iteratedFDeriv_comp_right hτ z (by simp)]
    refine ((iteratedFDeriv ℝ n τ (L z)).norm_compContinuousLinearMap_le
      (fun _ ↦ L)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine le_trans ?_ (le_max_left _ _)
    apply mul_le_mul (hτb n hn hnN (L z)) _ (pow_nonneg (norm_nonneg _) _) (zero_le_one.trans hC)
    exact (pow_le_pow_left₀ (norm_nonneg L) (le_max_right 1 ‖L‖) n).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖L‖) hnN)
  · exact (costRows_norm_iteratedFDeriv_linear_le R hn z).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- Every jet of a smooth compactly supported spatial cutoff, viewed as a
function of spacetime, is bounded. -/
private theorem costRows_exists_cutoff_snd_jet_bound {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (l : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ z : ST, ‖iteratedFDeriv ℝ l (fun q : ST ↦ χ q.2) z‖ ≤ B := by
  obtain ⟨B, hB⟩ := (hχ.continuous_iteratedFDeriv
    (by simp : ((l : ℕ) : ℕ∞ω) ≤ ∞)).bounded_above_of_compact_support (hc.iteratedFDeriv l)
  refine ⟨max B 0, le_max_right _ _, fun z ↦ ?_⟩
  let L := ContinuousLinearMap.snd ℝ ℝ Space
  change ‖iteratedFDeriv ℝ l (χ ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hχ z (by simp)]
  refine ((iteratedFDeriv ℝ l χ (L z)).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ Space))).trans
    ((hB _).trans (le_max_left _ _))

/-- The spatial cutoff extension keeps joint growth with the same reserve on
the open time tail, with constants independent of the family index. -/
private theorem costRows_exists_cutoff_extend_jet_bound {ι : Type*} {t₀ R : ℝ}
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ ball 0 R) {ρ : ι → ℝ → ℝ} (hρ : ∀ i a, t₀ < a → 1 ≤ ρ i a)
    {k : ℕ} {f : ι → ST → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hb : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, t₀ < a → x ∈ ball (0 : Space) R →
      ‖iteratedFDeriv ℝ n (f i) (a, x)‖ ≤ C * ρ i a ^ (n - k)) (j : ℕ) :
    ∃ P ≥ (0 : ℝ), ∀ i a x, t₀ < a →
      ‖iteratedFDeriv ℝ j (graphAdjointExtend t₀ χ 0 (f i)) (a, x)‖ ≤ P * ρ i a ^ (j - k) := by
  choose C hC hbC using hb
  choose B hB hbB using fun l ↦ costRows_exists_cutoff_snd_jet_bound hχ hc l
  refine ⟨∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * B l * C (j - l),
    Finset.sum_nonneg fun l _ ↦ by have := hB l; have := hC (j - l); positivity,
    fun i a x ha ↦ ?_⟩
  have hρ1 := hρ i a ha
  have hρ0 : 0 ≤ ρ i a ^ (j - k) := pow_nonneg (zero_le_one.trans hρ1) _
  let U := Ioi t₀ ×ˢ ball (0 : Space) R
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_ball
  by_cases hx : x ∈ ball (0 : Space) R
  · have hz : ((a, x) : ST) ∈ U := ⟨ha, hx⟩
    have he : graphAdjointExtend t₀ χ 0 (f i) =ᶠ[𝓝 (a, x)] fun z ↦ χ z.2 * f i z := by
      filter_upwards [hU.mem_nhds hz] with z hz'
      simp only [graphAdjointExtend, graphSourceExtend, ite_eq_left (show t₀ < z.1 from hz'.1),
        sub_zero, zero_add]
    have hχs : ContDiffOn ℝ ∞ (fun z : ST ↦ χ z.2) U := (hχ.comp contDiff_snd).contDiffOn
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen j hU hz]
    refine (norm_iteratedFDerivWithin_mul_le hχs (hf i) hU.uniqueDiffOn hz
      (by simp : ((j : ℕ) : ℕ∞ω) ≤ ∞)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl' : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [iteratedFDerivWithin_of_isOpen l hU hz, iteratedFDerivWithin_of_isOpen (j - l) hU hz]
    have h1 := hbB l (a, x)
    have h2 := hbC (j - l) i a x ha hx
    have hpow : ρ i a ^ (j - l - k) ≤ ρ i a ^ (j - k) := pow_le_pow_right₀ hρ1 (by omega)
    have hBl := hB l
    calc (j.choose l : ℝ) * ‖iteratedFDeriv ℝ l (fun z : ST ↦ χ z.2) (a, x)‖ *
          ‖iteratedFDeriv ℝ (j - l) (f i) (a, x)‖
        ≤ (j.choose l : ℝ) * B l * (C (j - l) * ρ i a ^ (j - k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
            (h2.trans (mul_le_mul_of_nonneg_left hpow (hC _))) (norm_nonneg _)
            (by positivity)
      _ = (j.choose l : ℝ) * B l * C (j - l) * ρ i a ^ (j - k) := by ring
  · have hxs : x ∉ tsupport χ := fun h ↦ hx (hs h)
    have he : graphAdjointExtend t₀ χ 0 (f i) =ᶠ[𝓝 (a, x)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hxs)] with z hz
      exact graph_adjoint_extend_eq_const hz
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    refine (costRows_norm_iteratedFDeriv_const_le (0 : ℝ) j (a, x)).trans ?_
    rw [norm_zero]
    have hsum : 0 ≤ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * B l * C (j - l) :=
      Finset.sum_nonneg fun l _ ↦ by have := hB l; have := hC (j - l); positivity
    exact mul_nonneg hsum hρ0

/-- Compare (9.2), for Lemma 9.4 (scalar level gap), extension half of the potential analogue of
`exists_graph_global_metric_joint_growth`. A family of coefficients with joint jets `C n * (H ^
(-1/2)) ^ (n - k)` on the coefficient tail `Ioi t₀ ×ˢ ball 0 R` has a spatially cut off,
time-retracted global extension with joint jets of the same form at every time `a ≥ 0`; all
constants are fixed before the family index. -/
theorem exists_graph_coefficient_extend_joint_growth
    {ι : Type*} {t₀ η r R δ : ℝ} {h : ι → ℝ} {f : ι → ST → ℝ} (k : ℕ)
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) (hδ : 0 ≤ δ) (hh : ∀ i, 0 < h i)
    (hscale : ∀ i a, t₀ < a → sourceScheduleScale (h i) δ a ≤ 1)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hb : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, t₀ < a → x ∈ ball (0 : Space) R →
      ‖iteratedFDeriv ℝ n (f i) (a, x)‖ ≤
        C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - k)) :
    let W i := graphCoefficientTimeExtend t₀ η
      (graphAdjointExtend t₀ (graphSourceCutoff hr hrR) 0 (f i))
    (∀ i, ContDiff ℝ ∞ (W i)) ∧
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, 0 ≤ a →
      ‖iteratedFDeriv ℝ n (W i) (a, x)‖ ≤
        C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - k) := by
  intro W
  obtain ⟨hχ, hc, hs, -, -⟩ := graph_source_cutoff_spec hr hrR
  let χ := graphSourceCutoff hr hrR
  let ρ (i : ι) (a : ℝ) := sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)
  have hρ (i : ι) (a : ℝ) (ha : t₀ < a) : 1 ≤ ρ i a :=
    costRows_scale_ge_one ⟨mul_pos (hh i) (Real.exp_pos _), hscale i a ha⟩
  have hg (i : ι) : ContDiffOn ℝ ∞ (graphAdjointExtend t₀ χ 0 (f i)) (Ioi t₀ ×ˢ univ) :=
    contDiffOn_graphAdjointExtend 0 hχ hs (hf i)
  refine ⟨fun i ↦ contDiff_graph_coefficient_time_extend hη (hg i), fun n ↦ ?_⟩
  choose P hP hPb using costRows_exists_cutoff_extend_jet_bound hχ hc hs hρ hf hb
  let Pm := ∑ j ∈ Finset.range (n + 1), P j
  have hPm : 0 ≤ Pm := Finset.sum_nonneg fun j _ ↦ hP j
  obtain ⟨U, hU, hu⟩ := costRows_exists_time_map_jet_bound (t₀ := t₀) hη n
  let V := Real.exp (δ * max 0 (t₀ + η) / 2)
  have hV : 1 ≤ V := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨(n.factorial : ℝ) * Pm * U ^ n * V ^ (n - k), by positivity, fun i a x ha ↦ ?_⟩
  let T : ST → ST := fun q ↦ (graphCoefficientTime t₀ η q.1, q.2)
  have hT : ContDiff ℝ ∞ T :=
    ((contDiff_graph_coefficient_time t₀ η).comp contDiff_fst).prodMk contDiff_snd
  let b := graphCoefficientTime t₀ η a
  have hb₀ : t₀ < b := lt_graph_coefficient_time hη a
  have hρb := hρ i b hb₀
  have ht : IsOpen (Ioi t₀ ×ˢ (univ : Set Space)) := isOpen_Ioi.prod isOpen_univ
  have hTz : T (a, x) ∈ Ioi t₀ ×ˢ (univ : Set Space) := ⟨hb₀, mem_univ _⟩
  have hC : ∀ j, j ≤ n → ‖iteratedFDerivWithin ℝ j (graphAdjointExtend t₀ χ 0 (f i))
      (Ioi t₀ ×ˢ univ) (T (a, x))‖ ≤ Pm * ρ i b ^ (n - k) := by
    intro j hj
    rw [iteratedFDerivWithin_of_isOpen j ht hTz]
    exact (hPb j i b x hb₀).trans (mul_le_mul
      (Finset.single_le_sum (fun j _ ↦ hP j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
      (pow_le_pow_right₀ hρb (Nat.sub_le_sub_right hj k))
      (pow_nonneg (zero_le_one.trans hρb) _) hPm)
  have hD : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDerivWithin ℝ j T univ (a, x)‖ ≤ U ^ j := by
    intro j hj hjn
    rw [iteratedFDerivWithin_univ]
    exact (hu j hj hjn (a, x)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hU hj)
  have hcomp := norm_iteratedFDerivWithin_comp_le (hg i) hT.contDiffOn
    (by simp : ((n : ℕ) : ℕ∞ω) ≤ ∞) ht.uniqueDiffOn uniqueDiffOn_univ
    (fun z _ ↦ ⟨lt_graph_coefficient_time hη z.1, mem_univ z.2⟩) (mem_univ (a, x)) hC hD
  rw [iteratedFDerivWithin_univ] at hcomp
  change ‖iteratedFDeriv ℝ n (graphAdjointExtend t₀ χ 0 (f i) ∘ T) (a, x)‖ ≤
    (n.factorial : ℝ) * Pm * U ^ n * V ^ (n - k) * ρ i a ^ (n - k)
  refine hcomp.trans ?_
  have htime : ρ i b ≤ V * ρ i a := costRows_scale_weight_retracted_le (hh i) hδ hη ha
  have hp := pow_le_pow_left₀ (zero_le_one.trans hρb) htime (n - k)
  calc (n.factorial : ℝ) * (Pm * ρ i b ^ (n - k)) * U ^ n
      ≤ (n.factorial : ℝ) * (Pm * (V * ρ i a) ^ (n - k)) * U ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hp hPm) (Nat.cast_nonneg _))
          (pow_nonneg (zero_le_one.trans hU) _)
    _ = (n.factorial : ℝ) * Pm * U ^ n * V ^ (n - k) * ρ i a ^ (n - k) := by
        rw [mul_pow]; ring

/-- Compare (9.2), for Lemma 9.4 (scalar level gap): the potential analogue of
`exists_graph_global_metric_joint_growth`. If the unextended trial potentials have joint jets with
reserve `k` on the coefficient tail, uniformly in the family index, then so has the globally
extended potential `graphGlobalPotential` at every time `a ≥ 0`. -/
theorem exists_graph_global_potential_joint_growth
    {ι : Type*} {t₀ η r R δ : ℝ} {h : ι → ℝ} (p : ℕ) {ψ V : ι → ST → ℝ}
    {Hs P : ι → ℝ → ℝ} (k : ℕ)
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) (hδ : 0 ≤ δ) (hh : ∀ i, 0 < h i)
    (hscale : ∀ i a, t₀ < a → sourceScheduleScale (h i) δ a ≤ 1)
    (hf : ∀ i, ContDiffOn ℝ ∞ (graphTrialPotential p (ψ i) (V i) (Hs i) (P i))
      (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hb : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, t₀ < a → x ∈ ball (0 : Space) R →
      ‖iteratedFDeriv ℝ n (graphTrialPotential p (ψ i) (V i) (Hs i) (P i)) (a, x)‖ ≤
        C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - k)) :
    (∀ i, ContDiff ℝ ∞ (graphGlobalPotential t₀ η hr hrR p (ψ i) (V i) (Hs i) (P i))) ∧
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, 0 ≤ a →
      ‖iteratedFDeriv ℝ n (graphGlobalPotential t₀ η hr hrR p (ψ i) (V i) (Hs i) (P i))
        (a, x)‖ ≤ C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - k) :=
  exists_graph_coefficient_extend_joint_growth (η := η) k hη hr hrR hδ hh hscale hf hb

/-- Compare (9.2), for Lemma 9.4 (scalar level gap): with a reserve of two derivatives, the spatial
slices of the globally extended potential have a value and second-jet bound `L` and scaled jets `J n
* H ^ (-n / 2)` at every time `a ≥ 0` with `H ≤ 1`, with `L` and `J` fixed before the family index.
These are exactly the slice hypotheses of `exists_uniform_graph_global_potential_moment_budgets`. -/
theorem exists_graph_global_potential_slice_bounds
    {ι : Type*} {t₀ η r R δ : ℝ} {h : ι → ℝ} (p : ℕ) {ψ V : ι → ST → ℝ}
    {Hs P : ι → ℝ → ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) (hδ : 0 ≤ δ) (hh : ∀ i, 0 < h i)
    (hscale : ∀ i a, t₀ < a → sourceScheduleScale (h i) δ a ≤ 1)
    (hf : ∀ i, ContDiffOn ℝ ∞ (graphTrialPotential p (ψ i) (V i) (Hs i) (P i))
      (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hb : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, t₀ < a → x ∈ ball (0 : Space) R →
      ‖iteratedFDeriv ℝ n (graphTrialPotential p (ψ i) (V i) (Hs i) (P i)) (a, x)‖ ≤
        C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - 2)) :
    ∃ (L : ℝ) (J : ℕ → ℝ), 0 ≤ L ∧ (∀ n, 0 ≤ J n) ∧
      ∀ i a, 0 ≤ a → sourceScheduleScale (h i) δ a ≤ 1 →
      let w := fun x ↦ graphGlobalPotential t₀ η hr hrR p (ψ i) (V i) (Hs i) (P i) (a, x)
      ContDiff ℝ ∞ w ∧ (∀ x, ‖w x‖ ≤ L) ∧ (∀ x, ‖iteratedFDeriv ℝ 2 w x‖ ≤ L) ∧
      ∀ n x, ‖iteratedFDeriv ℝ n w x‖ ≤ J n * sourceScheduleScale (h i) δ a ^ (-(n : ℝ) / 2) := by
  obtain ⟨hs, hg⟩ := exists_graph_global_potential_joint_growth (η := η) p 2 hη hr hrR hδ hh
    hscale hf hb
  choose J hJ hJb using hg
  refine ⟨max (J 0) (J 2), J, (hJ 0).trans (le_max_left _ _), hJ, ?_⟩
  intro i a ha hH w
  have hH₀ : 0 < sourceScheduleScale (h i) δ a := mul_pos (hh i) (Real.exp_pos _)
  have hW := hs i
  have hslice (n : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ n w x‖ ≤
        J n * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - 2) :=
    (norm_iteratedFDeriv_graph_spatial_slice_le hW a x n).trans (hJb n i a x ha)
  refine ⟨hW.comp (contDiff_const.prodMk contDiff_id), fun x ↦ ?_, fun x ↦ ?_,
    fun n x ↦ (hslice n x).trans
      (mul_le_mul_of_nonneg_left (scale_pow_sub_two_le hH₀ hH n) (hJ n))⟩
  · have h0 := hslice 0 x
    simp only [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one] at h0
    exact h0.trans (le_max_left _ _)
  · have h2 := hslice 2 x
    simp only [Nat.sub_self, pow_zero, mul_one] at h2
    exact h2.trans (le_max_right _ _)

/-- Compare (9.3), for Lemma 9.4 (scalar level gap): the normalized potential moments of the
lower-source row for every Schwartz representative of a slice of `graphGlobalPotential`, with
budgets `L₁`, `D₁` fixed before the family index, the time and the scale, from the joint growth
(reserve two) of the unextended trial potentials on the coefficient tail. -/
theorem exists_graph_global_potential_moment_budgets_of_joint_growth
    {ι : Type*} {t₀ η r R δ : ℝ} {h : ι → ℝ} (p : ℕ) {ψ V : ι → ST → ℝ}
    {Hs P : ι → ℝ → ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) (hδ : 0 ≤ δ) (hh : ∀ i, 0 < h i)
    (hscale : ∀ i a, t₀ < a → sourceScheduleScale (h i) δ a ≤ 1)
    (hf : ∀ i, ContDiffOn ℝ ∞ (graphTrialPotential p (ψ i) (V i) (Hs i) (P i))
      (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hb : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ i a x, t₀ < a → x ∈ ball (0 : Space) R →
      ‖iteratedFDeriv ℝ n (graphTrialPotential p (ψ i) (V i) (Hs i) (P i)) (a, x)‖ ≤
        C * (sourceScheduleScale (h i) δ a ^ (-1 / 2 : ℝ)) ^ (n - 2))
    {Lc : ℝ} (hLc : 0 ≤ Lc) :
    ∃ L₁ : ℝ, ∃ D₁ : ℕ → ℝ, 0 ≤ L₁ ∧ (∀ N, 0 ≤ D₁ N) ∧
      ∀ i a, 0 ≤ a → sourceScheduleScale (h i) δ a ≤ 1 →
      ∀ (m : Sc) (c : ℂ),
      (∀ y, m y = (graphGlobalPotential t₀ η hr hrR p (ψ i) (V i) (Hs i) (P i) (a, y) : ℂ)) →
      ‖c‖ ≤ Lc →
      let m₀ (z : Space) := if z = 0 then c else (𝓕 m : Sc) z
      (∫ z, ‖m₀ z‖ ∂Σ) ≤ L₁ ∧
      ∀ N : ℕ, let n := 4 * (N + 3) + 8
        (∫ z, ‖z‖ ^ n * ‖m₀ z‖ ∂Σ) ≤
          D₁ N * sourceScheduleScale (h i) δ a ^ (-((n : ℝ) + 4) / 2) := by
  obtain ⟨L, J, hL, hJ, hsl⟩ :=
    exists_graph_global_potential_slice_bounds (η := η) p hη hr hrR hδ hh hscale hf hb
  obtain ⟨L₁, D₁, hL₁, hD₁, hmom⟩ :=
    exists_uniform_graph_global_potential_moment_budgets (t₀ := t₀) (η := η) hr hrR p hL hLc hJ
  refine ⟨L₁, D₁, hL₁, hD₁, fun i a ha hH m c hm hc ↦ ?_⟩
  have hH₀ : 0 < sourceScheduleScale (h i) δ a := mul_pos (hh i) (Real.exp_pos _)
  obtain ⟨hw, h0, h2, hn⟩ := hsl i a ha hH
  exact hmom (ψ i) (V i) (Hs i) (P i) a hH₀ hH hw h0 h2 hn m c hm hc

end NLW
