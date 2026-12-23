module

public import NLW.Acoustic.GraphJoinReservedJets
public import NLW.Acoustic.GraphNarrowTransport

/-! # Extended metric and drift data for the finite-branch join -/

public section

noncomputable section

namespace NLW

open Metric Set
open scoped ContDiff

local notation "ST" => ℝ × Space

private theorem exists_join_remainder_bounds {K : Set Space} {T : Set ℝ}
    {H : ℝ → ℝ} {r : ℕ} {f : ℝ → Space → ℝ} (c : ℝ)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    (hf : JoinCoefficientJetBounds K T H r f (fun _ ↦ c)) :
    ∃ J : ℕ → ℝ, (∀ n, 0 ≤ J n) ∧
      (∀ a ∈ T, ∀ n ≤ 20 + r, ∀ x,
        ‖iteratedFDeriv ℝ n (fun y ↦ f a y - c) x‖ ≤ J n) ∧
      ∀ a ∈ T, ∀ n x,
        ‖iteratedFDeriv ℝ n (fun y ↦ f a y - c) x‖ ≤ J n * H a ^ (-(n : ℝ) / 2) := by
  obtain ⟨D, hD, hb⟩ := hf.bound
  let J (n : ℕ) := D n + if n = 0 then ‖c‖ else 0
  have hJ n : 0 ≤ J n := add_nonneg (hD n) (by split <;> positivity)
  have hj (a : ℝ) (ha : a ∈ T) (n : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ f a y - c) x‖ ≤ J n * joinCoefficientJetWeight (H a) r n := by
    cases n with
    | zero =>
      have hweight : joinCoefficientJetWeight (H a) r 0 = 1 := by
        simp [joinCoefficientJetWeight, joinCoefficientJetLoss]
      simpa only [hweight, mul_one, norm_iteratedFDeriv_zero, J, ite_true] using
        (norm_sub_le (f a x) c).trans (add_le_add
          (by simpa only [hweight, mul_one, norm_iteratedFDeriv_zero] using hb a ha 0 x) le_rfl)
    | succ n =>
      simpa only [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le n)),
        J, ite_eq_right (Nat.succ_ne_zero n), add_zero] using hb a ha (n + 1) x
  refine ⟨J, hJ, fun a ha n hn x ↦ ?_, fun a ha n x ↦ (hj a ha n x).trans ?_⟩
  · simpa only [joinCoefficientJetWeight, joinCoefficientJetLoss, ite_eq_left hn,
      Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one] using hj a ha n x
  · apply mul_le_mul_of_nonneg_left _ (hJ n)
    apply Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2
    have hLoss : joinCoefficientJetLoss r n ≤ n := by
      unfold joinCoefficientJetLoss
      split
      · exact Nat.zero_le n
      · exact Nat.sub_le n r
    have hcast : (joinCoefficientJetLoss r n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLoss
    linarith only [hcast]

private theorem sum_sq_le_three_norm_sq (z : Fin 3 → ℝ) :
    ∑ i, z i ^ 2 ≤ 3 * ‖z‖ ^ 2 := by
  calc
    ∑ i, z i ^ 2 ≤ ∑ _i : Fin 3, ‖z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi : |z i| ≤ ‖z‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm z i
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hi
    _ = _ := by simp

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]

/-- The actual smoothed trial supplies the finite-branch join's metric and drift data.
The spatial extension uses the coefficient radius of `graph.joinGeometry`. The
exterior drift is zero and the exterior matrix is the identity. The common
jet bound, ellipticity constant, and growth witnesses work for every tail
starting at or after the end of the time-extension transition. -/
theorem RegularGraphTrial.exists_joinGeometry_metric_data
    {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀) {η : ℝ} (hη : 0 < η)
    (hh : 0 < h) (hH : ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hphase : graph.ψ = fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q))
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ C) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let B := graphGlobalDrift t₀ η hr hrR graph.ψ
    let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
    let Bbase : ℝ → Space := fun _ ↦ 0
    let dbase : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦ if i = j then 1 else 0
    let K := tsupport (graphSourceCutoff hr hrR)
    let H := sourceScheduleScale h δ
    ContDiff ℝ ∞ B ∧
    (∀ i j, ContDiff ℝ ∞ (d i j)) ∧
    (∀ s x i j, d i j (s, x) = d j i (s, x)) ∧
    ContDiff ℝ ∞ Bbase ∧
    (∀ i j, ContDiff ℝ ∞ (dbase i j)) ∧
    IsCompact K ∧
    (∀ s x, x ∉ K → B (s, x) = Bbase s) ∧
    (∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s) ∧
    ∃ (M ell : ℝ) (Jβ Jg : ℕ → ℝ), 0 ≤ M ∧ 0 < ell ∧
      (∀ n, 0 ≤ Jβ n) ∧ (∀ n, 0 ≤ Jg n) ∧
      ∀ {a₀ : ℝ}, t₀ + 2 * η ≤ a₀ →
      (∀ i, JoinCoefficientJetBounds K (Ioi a₀) H 2 (fun s x ↦ B (s, x) i) 0) ∧
      (∀ i, JoinCoefficientJetBounds K (Ioi a₀) H 1
        (fun s x ↦ (fderiv ℝ B (s, x) (1, 0)) i) 0) ∧
      (∀ i j, JoinCoefficientJetBounds K (Ioi a₀) H 1 (fun s x ↦ d i j (s, x)) (dbase i j)) ∧
      (∀ t ∈ Ioi a₀, ∀ i, ‖Bbase t i‖ ≤ M) ∧
      (∀ t ∈ Ioi a₀, ∀ i j, ‖dbase i j t‖ ≤ M ∧ ‖deriv (dbase i j) t‖ ≤ M) ∧
      (∀ t ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
        ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤ M) ∧
      (∀ t ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
        ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - dbase i j t) x‖ ≤ M) ∧
      (∀ t ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
        ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (t, y) (1, 0) - deriv (dbase i j) t) x‖ ≤ M) ∧
      (∀ t ∈ Ioi a₀, ∀ x (z : Fin 3 → ℝ),
        ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (t, x) * (z i * z j)) ∧
      (∀ t ∈ Ioi a₀, ∀ i n x,
        ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤ Jβ n * H t ^ (-(n : ℝ) / 2)) ∧
      ∀ t ∈ Ioi a₀, ∀ i j n x,
        ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - dbase i j t) x‖ ≤ Jg n * H t ^ (-(n : ℝ) / 2) := by
  intro hr hrR B d Bbase dbase K H
  let s := t₀ + 2 * η
  have hs : t₀ < s := lt_add_of_pos_right _ (mul_pos (by norm_num) hη)
  have hscale (a : ℝ) (ha : t₀ < a) : H a ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hh (Real.exp_pos _), hH a ha⟩
  have hscale_tail (a : ℝ) (ha : a ∈ Ioi s) : H a ∈ Ioc (0 : ℝ) 1 :=
    hscale a (hs.trans ha)
  obtain ⟨_, ⟨hψ₀, hgrad, _⟩, hψ, _, _⟩ :=
    graph_trial_evaluated_graph_jets (R := graph.r) rate hh hH L hf hbd
  have hψ₄ := graph_trial_evaluated_narrow_fixed_jets (R := graph.r) rate hh hH L hf hbd
  rw [← hphase] at hψ₀ hgrad hψ hψ₄
  simp only [neg_div] at hψ
  have hw (q : ST) (hq : q ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :=
    (graph.slope_bounds q hq).1
  have hrad (q : ST) (hq : q ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :=
    sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap q hq)
  have hgap := sq_pos_of_pos graph.gap_pos
  obtain ⟨hB, hd⟩ := contDiff_graph_global_metric hη hr hrR graph.phase_smooth
    (fun q hq ↦ graph.min_slope_pos.trans_le (hw q hq))
    (fun q hq ↦ hgap.trans_le (hrad q hq))
  obtain ⟨_, hc, _, _, _⟩ := graph_source_cutoff_spec hr hrR
  have hext (t : ℝ) (x : Space) (hx : x ∉ K) :=
    graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hr hrR 0
      graph.ψ graph.V H (fun _ ↦ 0) (z := (t, x)) hx
  refine ⟨hB, hd, fun t x i j ↦ graph_global_matrix_symm hr hrR graph.ψ i j (t, x),
    contDiff_const, fun _ _ ↦ contDiff_const, hc, fun t x hx ↦ (hext t x hx).1,
    fun i j t x hx ↦ (hext t x hx).2.1 i j, ?_⟩
  obtain ⟨hBj, _, hdj⟩ :=
    graph.joinGeometry_reserved_coefficient_jets hη (le_refl s) hscale hψ₀ hψ
  choose A hA hAl hAg using fun i ↦ exists_join_remainder_bounds 0 hscale_tail (hBj i)
  choose D hD hDl hDg using fun i j ↦
    exists_join_remainder_bounds (if i = j then 1 else 0) hscale_tail (hdj i j)
  obtain ⟨_, _, hdt, _⟩ :=
    graph_global_narrow_transport_jets (N := 98) hη hr hrR hψ₄
      graph.min_slope_pos hgap hw hrad δ
  choose U hU hUb using fun i j ↦ (hdt i j 1 (by decide)).bounds
  obtain ⟨C, hC, hg⟩ := hgrad.bounds
  have hg' (q : ST) (hq : q ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :
      ‖gradient (fun x ↦ graph.ψ (q.1, x)) q.2‖ ≤ C 0 := by
    simpa only [norm_iteratedFDeriv_zero, one_pow, mul_one] using hg 0 (by decide) q.1 hq.1 q.2 hq.2
  obtain ⟨κ, hκ, hell⟩ := exists_graph_global_matrix_narrow_ellipticity hη hr hrR
    (hC 0) graph.min_slope_pos hgap graph.phase_smooth hw hrad hg'
  let Jβ (n : ℕ) := ∑ i, A i n
  let Jg (n : ℕ) := ∑ i, ∑ j, D i j n
  let Jt (n : ℕ) := ∑ i, ∑ j, U i j n
  have hJβ n : 0 ≤ Jβ n := Finset.sum_nonneg fun i _ ↦ hA i n
  have hJg n : 0 ≤ Jg n := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hD i j n
  have hJt n : 0 ≤ Jt n := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hU i j n
  have hA_le i n : A i n ≤ Jβ n := Finset.single_le_sum (fun j _ ↦ hA j n) (Finset.mem_univ i)
  have hD_le i j n : D i j n ≤ Jg n :=
    (Finset.single_le_sum (fun j _ ↦ hD i j n) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hD i j n) (Finset.mem_univ i))
  have hU_le i j n : U i j n ≤ Jt n :=
    (Finset.single_le_sum (fun j _ ↦ hU i j n) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hU i j n) (Finset.mem_univ i))
  let Mβ := ∑ n ∈ Finset.range 8, Jβ n
  let Mg := ∑ n ∈ Finset.range 7, Jg n
  let Mt := ∑ n ∈ Finset.range 3, Jt n
  let M := 1 + Mβ + Mg + Mt
  have hMβ : 0 ≤ Mβ := Finset.sum_nonneg fun n _ ↦ hJβ n
  have hMg : 0 ≤ Mg := Finset.sum_nonneg fun n _ ↦ hJg n
  have hMt : 0 ≤ Mt := Finset.sum_nonneg fun n _ ↦ hJt n
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hMβ, hMg, hMt]
  have hMβ' : Mβ ≤ M := by dsimp only [M]; linarith only [hMg, hMt]
  have hMg' : Mg ≤ M := by dsimp only [M]; linarith only [hMβ, hMt]
  have hMt' : Mt ≤ M := by dsimp only [M]; linarith only [hMβ, hMg]
  refine ⟨M, κ / 3, Jβ, Jg, zero_le_one.trans hM, div_pos hκ (by norm_num),
    hJβ, hJg, fun {a₀} ha₀ ↦ ?_⟩
  obtain ⟨hb, hbt, hg⟩ := graph.joinGeometry_reserved_coefficient_jets hη ha₀ hscale hψ₀ hψ
  have htail (t : ℝ) (ht : t ∈ Ioi a₀) : t ∈ Ioi s := ha₀.trans_lt ht
  have hdbase i j t : deriv (dbase i j) t = 0 := deriv_const t _
  refine ⟨hb, hbt, hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ i
    simpa [Bbase] using zero_le_one.trans hM
  · intro t _ i j
    refine ⟨?_, by rw [hdbase, norm_zero]; exact zero_le_one.trans hM⟩
    by_cases hij : i = j
    · simpa [dbase, hij] using hM
    · simpa [dbase, hij] using zero_le_one.trans hM
  · intro t ht i n hn x
    have hJ : Jβ n ≤ Mβ :=
      Finset.single_le_sum (fun l _ ↦ hJβ l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    simpa [Bbase] using
      (hAl i t (htail t ht) n (hn.trans (by decide)) x).trans ((hA_le i n).trans (hJ.trans hMβ'))
  · intro t ht i j n hn x
    have hJ : Jg n ≤ Mg :=
      Finset.single_le_sum (fun l _ ↦ hJg l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    exact (hDl i j t (htail t ht) n (hn.trans (by decide)) x).trans
      ((hD_le i j n).trans (hJ.trans hMg'))
  · intro t ht i j n hn x
    have hJ : Jt n ≤ Mt :=
      Finset.single_le_sum (fun l _ ↦ hJt l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    have hn' : (n : WithTop ℕ) ≤ ((98 + 1 : ℕ) : WithTop ℕ) :=
      WithTop.coe_le_coe.mpr (hn.trans (by decide))
    have hu := hUb i j n hn' t (htail t ht) x
    simp only [graphAdjointTimeJet, spacetimeBasisPartial, spacetimeBasisDirection_zero,
      one_pow, mul_one] at hu
    simpa only [hdbase, sub_zero] using hu.trans ((hU_le i j n).trans (hJ.trans hMt'))
  · intro t _ x z
    calc
      (κ / 3) * (∑ i, z i ^ 2) ≤ (κ / 3) * (3 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_sq_le_three_norm_sq z) (div_nonneg hκ.le (by norm_num))
      _ = κ * ‖z‖ ^ 2 := by ring
      _ ≤ _ := by simpa only [mul_assoc] using hell (t, x) z
  · intro t ht i n x
    simpa [Bbase] using (hAg i t (htail t ht) n x).trans
      (mul_le_mul_of_nonneg_right (hA_le i n) (Real.rpow_nonneg (hscale_tail t (htail t ht)).1.le _))
  · intro t ht i j n x
    exact (hDg i j t (htail t ht) n x).trans
      (mul_le_mul_of_nonneg_right (hD_le i j n) (Real.rpow_nonneg (hscale_tail t (htail t ht)).1.le _))

/-- The extended drift and metric agree with the physical coefficients on the
equation cylinder of the plateau trial. -/
theorem RegularGraphTrial.joinGeometry_metric_eqOn_joinPlateau
    {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀)
    {η a : ℝ} (hη : 0 < η) (ha : t₀ + 2 * η ≤ a) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let B := graphGlobalDrift t₀ η hr hrR graph.ψ
    let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
    let Ω := Ioi a ×ˢ ball (0 : Space) graph.joinPlateauTrial.r
    (∀ i, EqOn (fun q ↦ B q i) (graphTrialDrift graph.joinPlateauTrial.ψ i) Ω) ∧
    (∀ i j, EqOn (d i j) (graphTrialSpatialMatrix graph.joinPlateauTrial.ψ i j) Ω) := by
  intro hr hrR B d Ω
  obtain ⟨hB, hd, _⟩ := graph.joinGeometry_coefficients_eqOn 0 hη ha
  have hΩ : Ω ⊆ Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius :=
    prod_mono_right (ball_subset_ball (graph.joinPlateauTrial_radius.le.trans graph.joinGeometry.r₁_lt_R.le))
  exact ⟨fun i ↦ (hB i).mono hΩ, fun i j ↦ (hd i j).mono hΩ⟩

end NLW
