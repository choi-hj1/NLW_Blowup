module

public import NLW.Acoustic.GraphJoinActualPlateau
public import NLW.Scalar.JoinFullMoments

/-! # Reserved derivatives of the graph join coefficients

The fixed coordinate derivatives of the phase supply derivatives of the drift
and metric at no spatial scale cost. The estimates extend through the actual
spatial cutoff and the late-time change of variables.
-/

public section

noncomputable section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology FourierTransform

local notation "ST" => ℝ × Space

private theorem fixed_jets_smooth {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {k : ℕ} {f : ST → ℝ} (hf : GraphFixedJets t₀ R ρ N k f) :
    ContDiffOn ℝ ∞ f (Ioi t₀ ×ˢ ball 0 R) := by
  induction k with
  | zero => exact hf.1
  | succ k ih => exact ih hf.1

private theorem slice_succ_jet_le {t₀ R a : ℝ} {f : ST → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi t₀ ×ˢ ball 0 R)) (ha : t₀ < a)
    {x : Space} (hx : x ∈ ball (0 : Space) R) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n + 1) (fun y ↦ f (a, y)) x‖ ≤
      ∑ i : Fin 3, ‖iteratedFDeriv ℝ n (fun y ↦ spacetimeBasisPartial i.succ f (a, y)) x‖ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (fun y ↦ f (a, y))) (ball (0 : Space) R) :=
    (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hy ↦ ⟨ha, hy⟩)).fderiv_of_isOpen isOpen_ball (by simp)
  have hpartial (i : Fin 3) : EqOn
      (fun y ↦ fderiv ℝ (fun y ↦ f (a, y)) y (e i))
      (fun y ↦ spacetimeBasisPartial i.succ f (a, y)) (ball (0 : Space) R) := by
    intro y hy
    let L := ContinuousLinearMap.inr ℝ ℝ Space
    have hL : HasFDerivAt (fun y : Space ↦ (a, y)) L y := by
      simpa only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
        using (L.hasFDerivAt.const_add (a, 0))
    have hz : (a, y) ∈ Ioi t₀ ×ˢ ball (0 : Space) R := ⟨ha, hy⟩
    have hfy : DifferentiableAt ℝ f (a, y) :=
      (hf.contDiffAt ((isOpen_Ioi.prod isOpen_ball).mem_nhds hz)).differentiableAt (by simp)
    have hcomp : fderiv ℝ (fun y ↦ f (a, y)) y = (fderiv ℝ f (a, y)).comp L :=
      (hfy.hasFDerivAt.comp y hL).fderiv
    change fderiv ℝ (fun y ↦ f (a, y)) y (e i) = spacetimeBasisPartial i.succ f (a, y)
    unfold spacetimeBasisPartial
    rw [hcomp, ContinuousLinearMap.comp_apply,
      spacetimeBasisDirection_succ, ContinuousLinearMap.inr_apply]
    simp only [e, EuclideanSpace.basisFun_apply, PiLp.toLp_single]
  have hjet (i : Fin 3) (v : Fin n → Space) :
      iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (fun y ↦ f (a, y)) y) x v (e i) =
        iteratedFDeriv ℝ n (fun y ↦ spacetimeBasisPartial i.succ f (a, y)) x v := by
    have h := iteratedFDerivWithin_clm_apply_const_apply isOpen_ball.uniqueDiffOn hd
      (by simp : (n : ℕ∞ω) ≤ ∞) hx (u := e i) (m := v)
    simp only [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx] at h
    have hloc : (fun y ↦ fderiv ℝ (fun y ↦ f (a, y)) y (e i)) =ᶠ[𝓝 x]
        (fun y ↦ spacetimeBasisPartial i.succ f (a, y)) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) (hpartial i)
    rw [← h, (hloc.iteratedFDeriv ℝ n).eq_of_nhds]
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  intro v
  rw [iteratedFDeriv_succ_apply_right]
  let A := iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (fun y ↦ f (a, y)) y) x (Fin.init v)
  change ‖A (v (Fin.last n))‖ ≤ _
  calc
    _ = ‖∑ i : Fin 3, v (Fin.last n) i • A (e i)‖ := by
      nth_rw 1 [← e.sum_repr (v (Fin.last n))]
      simp only [map_sum, map_smul, e, EuclideanSpace.basisFun_repr]
    _ ≤ ∑ i : Fin 3, ‖v (Fin.last n) i • A (e i)‖ := norm_sum_le _ _
    _ ≤ (∑ i : Fin 3, ‖iteratedFDeriv ℝ n
        (fun y ↦ spacetimeBasisPartial i.succ f (a, y)) x‖) * ∏ j, ‖v j‖ := by
      rw [Finset.sum_mul, Fin.prod_univ_castSucc]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, show A (e i) = _ from hjet i (Fin.init v)]
      exact (mul_le_mul (PiLp.norm_apply_le _ _) ((iteratedFDeriv ℝ n
        (fun y ↦ spacetimeBasisPartial i.succ f (a, y)) x).le_opNorm (Fin.init v))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by
          simp only [Fin.init]
          ac_rfl)

/-- Fixed spacetime coordinate directions bound the first k spatial
derivatives uniformly. At order n only n - k derivatives incur the
spatial cost. -/
theorem GraphFixedJets.exists_reserved_spatial_bounds {t₀ R : ℝ} {ρ : ℝ → ℝ}
    {N : WithTop ℕ} {k : ℕ} {f : ST → ℝ} (hN : 0 ≤ N)
    (hf : GraphFixedJets t₀ R ρ N k f) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ n : ℕ, ((n - k : ℕ) : WithTop ℕ) ≤ N → ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ n (fun y ↦ f (a, y)) x‖ ≤ C n * ρ a ^ (n - k) := by
  induction k generalizing f with
  | zero => simpa only [Nat.sub_zero] using hf.spatial.bounds
  | succ k ih =>
    have hchildren (i : Fin 3) := ih (hf.2 i.succ)
    choose C hC hb using hchildren
    obtain ⟨D, hD, hDb⟩ := hf.spatial.bounds
    refine ⟨fun n ↦ if n = 0 then D 0 else ∑ i, C i (n - 1), ?_, ?_⟩
    · intro n
      dsimp only
      split
      · exact hD 0
      · exact Finset.sum_nonneg fun i _ ↦ hC i _
    · intro n hn a ha x hx
      cases n with
      | zero =>
        simpa only [ite_eq_left rfl, ite_true, Nat.zero_sub] using
          hDb 0 (by simpa only [Nat.cast_zero] using hN) a ha x hx
      | succ n =>
        simp only [Nat.succ_sub_succ_eq_sub] at hn
        simp only [ite_eq_right (Nat.succ_ne_zero n), Nat.succ_sub_succ_eq_sub]
        rw [Finset.sum_mul]
        exact (slice_succ_jet_le (fixed_jets_smooth hf) ha hx n).trans
          (Finset.sum_le_sum fun i _ ↦ hb i n hn a ha x hx)

/-- The spatial cutoff preserves the reserve on the extension with its
prescribed exterior value. Each Leibniz term uses the reserve at its own
source order and is bounded by the scale at the output order. -/
theorem exists_graph_adjoint_extend_reserved_bounds {t₀ R : ℝ} {χ : Space → ℝ}
    {ρ : ℝ → ℝ} {N : WithTop ℕ} {k : ℕ} {f : ST → ℝ}
    (c : ℝ) (hρ : ∀ a > t₀, 1 ≤ ρ a) (hN : 0 ≤ N)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball 0 R)
    (hf : GraphFixedJets t₀ R ρ N k f) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ n : ℕ, ((n - k : ℕ) : WithTop ℕ) ≤ N → ∀ a > t₀, ∀ x,
        ‖iteratedFDeriv ℝ n (fun y ↦ graphAdjointExtend t₀ χ c f (a, y)) x‖ ≤
          C n * ρ a ^ (n - k) := by
  obtain ⟨A, hA, hAjet⟩ := hf.exists_reserved_spatial_bounds hN
  obtain ⟨D, hD, hDjet⟩ := exists_graph_source_cutoff_derivative_bounds hχ hc
  let A' (n : ℕ) := A n + if n = 0 then ‖c‖ else 0
  let C (n : ℕ) := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D i * A' (n - i)
  have hA' n : 0 ≤ A' n := add_nonneg (hA n) (by split <;> positivity)
  have hC n : 0 ≤ C n := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD i)) (hA' _)
  refine ⟨fun n ↦ C n + if n = 0 then ‖c‖ else 0,
    fun n ↦ add_nonneg (hC n) (by split <;> positivity), ?_⟩
  intro n hn a ha x
  let u : ST → ℝ := fun z ↦ f z - c
  let S := ρ a ^ (n - k)
  have hS : 0 ≤ S := pow_nonneg (zero_le_one.trans (hρ a ha)) _
  have hlocal (i : ℕ) (hi : i ≤ n) (y : Space) (hy : y ∈ ball (0 : Space) R) :
      ‖iteratedFDeriv ℝ i (fun y ↦ u (a, y)) y‖ ≤ A' i * S := by
    have hik := Nat.sub_le_sub_right hi k
    have hb := hAjet i ((WithTop.coe_le_coe.mpr hik).trans hn) a ha y hy
    have hsub : ‖iteratedFDeriv ℝ i (fun y ↦ u (a, y)) y‖ ≤ A' i * ρ a ^ (i - k) := by
      cases i with
      | zero =>
        simpa only [u, A', norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one, ite_true]
          using (norm_sub_le (f (a, y)) c).trans (add_le_add_left
            (by simpa only [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one] using hb) ‖c‖)
      | succ i =>
        simpa only [u, iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le i)),
          A', ite_eq_right (Nat.succ_ne_zero i), add_zero] using hb
    exact hsub.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ a ha) hik) (hA' i))
  have hf' : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R) :=
    (fixed_jets_smooth hf).sub contDiffOn_const
  have hbound : ‖iteratedFDeriv ℝ n (graphSourceExtend t₀ χ u a) x‖ ≤ C n * S := by
    have hb := norm_iteratedFDeriv_graphSourceExtend_le n hχ hs hf' ha hDjet
      (fun i _ ↦ mul_nonneg (hA' i) hS) hlocal x
    simpa only [C, Finset.sum_mul, mul_assoc] using hb
  change ‖iteratedFDeriv ℝ n (fun y ↦ c + graphSourceExtend t₀ χ u a y) x‖ ≤ _
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, ite_true, S, Nat.zero_sub, pow_zero, mul_one] at hbound ⊢
    exact ((norm_add_le _ _).trans (add_le_add_right hbound ‖c‖)).trans_eq (add_comm _ _)
  | succ n =>
    rw [show (fun y ↦ c + graphSourceExtend t₀ χ u a y) =
        fun y ↦ graphSourceExtend t₀ χ u a y + c from funext fun _ ↦ add_comm _ _,
      iteratedFDeriv_add_const_apply (Nat.succ_le_succ (Nat.zero_le n))]
    simpa only [ite_eq_right (Nat.succ_ne_zero n), add_zero] using hbound

private theorem fixed_time_jet {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {k m : ℕ} {f : ST → ℝ} (hf : GraphFixedJets t₀ R ρ N (k + m) f) :
    GraphFixedJets t₀ R ρ N k (graphAdjointTimeJet m f) := by
  induction m generalizing k with
  | zero => exact hf
  | succ m ih =>
    rw [show k + (m + 1) = (k + 1) + m by omega] at hf
    exact (ih hf).2 0

/-- The late-time extension preserves the reserve of the localized mixed
derivatives and keeps the prescribed constant at spatial infinity. -/
theorem graph_coefficient_time_extend_reserved_jets {t₀ R η a₀ : ℝ} {χ : Space → ℝ}
    {H : ℝ → ℝ} {f : ST → ℝ} {k m : ℕ} (c : ℝ) (hη : 0 < η) (ha₀ : t₀ + 2 * η ≤ a₀)
    (hH : ∀ a > t₀, H a ∈ Ioc (0 : ℝ) 1)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball 0 R)
    (hf₀ : GraphFixedJets t₀ R (fun _ ↦ 1) 100 (k + m) f)
    (hf : GraphFixedJets t₀ R (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ (k + m) f) :
    JoinCoefficientJetBounds (tsupport χ) (Ioi a₀) H k
      (fun a x ↦ graphAdjointTimeJet m
        (graphCoefficientTimeExtend t₀ η (graphAdjointExtend t₀ χ c f)) (a, x))
      (fun _ ↦ if m = 0 then c else 0) := by
  have hρ (a : ℝ) (ha : t₀ < a) : 1 ≤ H a ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_zero (H a)]
    exact Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2 (by norm_num)
  let c' := if m = 0 then c else 0
  let g := graphAdjointTimeJet m f
  have hg := fixed_time_jet hf
  obtain ⟨D, hD, hbD⟩ := exists_graph_adjoint_extend_reserved_bounds c'
    (fun _ _ ↦ le_rfl) (show (0 : WithTop ℕ) ≤ 100 by decide) hχ hc hs (fixed_time_jet hf₀)
  obtain ⟨C, hC, hbC⟩ := exists_graph_adjoint_extend_reserved_bounds c' hρ le_top hχ hc hs hg
  have ht : ∀ a ∈ Ioi a₀, t₀ < a := fun a ha ↦
    lt_trans (by linarith only [hη]) (ha₀.trans_lt ha)
  have he (a : ℝ) (ha : a ∈ Ioi a₀) :
      (fun x ↦ graphAdjointTimeJet m
        (graphCoefficientTimeExtend t₀ η (graphAdjointExtend t₀ χ c f)) (a, x)) =
      fun x ↦ graphAdjointExtend t₀ χ c' g (a, x) := by
    funext x
    exact (graph_coefficient_time_extend_time_jet_eqOn hη _ m
      (show (a, x) ∈ Ioi (t₀ + 2 * η) ×ˢ univ from ⟨ha₀.trans_lt ha, mem_univ x⟩)).trans
        (graph_adjoint_time_jet_extend (c := c) (Nat.le_add_left m k) hχ hs hf
          ⟨ht a ha, mem_univ x⟩)
  refine JoinCoefficientJetBounds.of_shifted_bounds (M := ∑ i ∈ Finset.range (20 + k + 1), D i)
    (fun a ha ↦ ?_) (fun a ha x hx ↦ ?_) (Finset.sum_nonneg fun i _ ↦ hD i)
    (fun a ha n hn x ↦ ?_) (J := fun n ↦ C (n + k)) (fun n ↦ hC _) (fun a ha n x ↦ ?_)
  · rw [he a ha]
    exact (contDiffOn_graphAdjointExtend c' hχ hs (fixed_jets_smooth hg)).comp_contDiff
      (contDiff_const.prodMk contDiff_id) fun x ↦ ⟨ht a ha, mem_univ x⟩
  · exact (congrFun (he a ha) x).trans (graph_adjoint_extend_eq_const hx)
  · rw [he a ha]
    have hn' : (((n - k : ℕ) : WithTop ℕ)) ≤ 100 := WithTop.coe_le_coe.mpr (show n - k ≤ (100 : ℕ) by omega)
    have hb := hbD n hn' a (ht a ha) x
    simp only [one_pow, mul_one] at hb
    exact hb.trans (Finset.single_le_sum (fun i _ ↦ hD i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  · rw [he a ha]
    have hb := hbC (n + k) le_top a (ht a ha) x
    rw [Nat.add_sub_cancel, ← Real.rpow_mul_natCast (hH a (ht a ha)).1.le,
      show -(1 / 2 : ℝ) * n = -(n : ℝ) / 2 by ring] at hb
    exact hb

private theorem graph_global_drift_time_component {t₀ η r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ} (hB : ContDiff ℝ ∞ (graphGlobalDrift t₀ η hr hrR ψ)) (i : Fin 3) (z : ST) :
    (fderiv ℝ (graphGlobalDrift t₀ η hr hrR ψ) z (1, 0)) i =
      graphAdjointTimeJet 1 (graphCoefficientTimeExtend t₀ η
        (graphAdjointExtendedDrift t₀ hr hrR ψ i)) z := by
  let L : Space →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have he : L ∘ graphGlobalDrift t₀ η hr hrR ψ =
      graphCoefficientTimeExtend t₀ η (graphAdjointExtendedDrift t₀ hr hrR ψ i) :=
    funext fun z ↦ graph_global_drift_apply hr hrR ψ z i
  rw [graphAdjointTimeJet, graphAdjointTimeJet, spacetimeBasisPartial,
    spacetimeBasisDirection_zero, ← he,
    (L.hasFDerivAt.comp z (hB.differentiable (by simp) z).hasFDerivAt).fderiv]
  rfl

/-- The metric extensions used in the join have reserve two for the drift and
reserve one for its time derivative and the spatial matrix. The constants
at spatial infinity are zero for both drift terms and the identity for the matrix. -/
theorem RegularGraphTrial.joinGeometry_reserved_coefficient_jets
    {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀)
    {η a₀ : ℝ} (hη : 0 < η) (ha₀ : t₀ + 2 * η ≤ a₀)
    (hH : ∀ a > t₀, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    (hψ₀ : GraphFixedJets t₀ graph.r (fun _ ↦ 1) 100 3 graph.ψ)
    (hψ : GraphFixedJets t₀ graph.r (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ))
      ⊤ 3 graph.ψ) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let K := tsupport (graphSourceCutoff hr hrR)
    let B := graphGlobalDrift t₀ η hr hrR graph.ψ
    let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
    (∀ i, JoinCoefficientJetBounds K (Ioi a₀) (sourceScheduleScale h δ) 2
      (fun a x ↦ B (a, x) i) 0) ∧
    (∀ i, JoinCoefficientJetBounds K (Ioi a₀) (sourceScheduleScale h δ) 1
      (fun a x ↦ (fderiv ℝ B (a, x) (1, 0)) i) 0) ∧
    (∀ i j, JoinCoefficientJetBounds K (Ioi a₀) (sourceScheduleScale h δ) 1
      (fun a x ↦ d i j (a, x)) (fun _ ↦ if i = j then 1 else 0)) := by
  intro hr hrR K B d
  have hρ (a : ℝ) (ha : t₀ < a) : 1 ≤ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_zero (sourceScheduleScale h δ a)]
    exact Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2 (by norm_num)
  have hw z hz := (graph.slope_bounds z hz).1
  have hd z hz := sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le
    (graph.spacelike_gap z hz)
  obtain ⟨hB₀, hd₀⟩ := graph_trial_metric_fixed_jets (k := 2) (fun _ _ ↦ le_rfl)
    (by decide) hψ₀ graph.min_slope_pos (sq_pos_of_pos graph.gap_pos) hw hd
  obtain ⟨hB₁, hd₁⟩ := graph_trial_metric_fixed_jets (k := 2) hρ le_top hψ
    graph.min_slope_pos (sq_pos_of_pos graph.gap_pos) hw hd
  obtain ⟨hχ, hc, hs, _, _⟩ := graph_source_cutoff_spec hr hrR
  have hBs := (contDiff_graph_global_metric hη hr hrR graph.phase_smooth
    (fun z hz ↦ graph.min_slope_pos.trans_le (hw z hz))
    (fun z hz ↦ (sq_pos_of_pos graph.gap_pos).trans_le (hd z hz))).1
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · change JoinCoefficientJetBounds _ _ _ 2 (fun a x ↦ graphGlobalDrift t₀ η hr hrR graph.ψ (a, x) i) 0
    simp only [graph_global_drift_apply, graphAdjointExtendedDrift]
    change JoinCoefficientJetBounds _ _ _ 2 _ (fun _ : ℝ ↦ (0 : ℝ))
    simpa only [graphAdjointTimeJet, ite_self] using
      graph_coefficient_time_extend_reserved_jets (k := 2) (m := 0) 0 hη ha₀ hH hχ hc hs (hB₀ i) (hB₁ i)
  · have he : (fun a x ↦ (fderiv ℝ B (a, x) (1, 0)) i) = fun a x ↦
        graphAdjointTimeJet 1 (graphCoefficientTimeExtend t₀ η
          (graphAdjointExtendedDrift t₀ hr hrR graph.ψ i)) (a, x) :=
      funext fun a ↦ funext fun x ↦ graph_global_drift_time_component hr hrR hBs i (a, x)
    rw [he]
    exact graph_coefficient_time_extend_reserved_jets (k := 1) (m := 1) 0 hη ha₀ hH hχ hc hs
      (hB₀ i) (hB₁ i)
  · exact graph_coefficient_time_extend_reserved_jets (k := 1) (m := 0)
      (if i = j then 1 else 0) hη ha₀ hH hχ hc hs (hd₀ i j).1 (hd₁ i j).1

section Potential

variable {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀)

local notation "H" => sourceScheduleScale h δ
local notation "P₀" => (fun a ↦ (@RegularGraphTrial.P h δ t₀ graph) (1 / (δ * H a)))
local notation "ρ" => (fun a ↦ H a ^ (-(1 / 2) : ℝ))
local notation "err" => (fun z : ST ↦ (graph.V z - P₀ (Prod.fst z)) / H (Prod.fst z) ^ 2)

private theorem join_geometry_potential_jets
    (p : ℕ) {η a₀ : ℝ} (hη : 0 < η) (ha₀ : t₀ + 2 * η ≤ a₀)
    (hH : ∀ a > t₀, H a ∈ Ioc (0 : ℝ) 1)
    (hψ₀ : GraphFixedJets t₀ graph.r (fun _ ↦ 1) 100 3 graph.ψ)
    (hψ : GraphFixedJets t₀ graph.r ρ ⊤ 3 graph.ψ)
    {C : ℝ} (hC : 0 ≤ C) (hP : ∀ a > t₀, |P₀ a| ≤ C)
    (hV₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 graph.V)
    (he₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 err)
    (hV : GraphSpatialJets t₀ graph.r ρ ⊤ graph.V)
    (he : GraphSpatialJets t₀ graph.r ρ ⊤ err) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    JoinCoefficientJetBounds (tsupport (graphSourceCutoff hr hrR)) (Ioi a₀) H 0
      (fun a x ↦ graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀ (a, x)) 0 := by
  intro hr hrR
  have hρ (a : ℝ) (ha : t₀ < a) : 1 ≤ ρ a := by
    change 1 ≤ H a ^ (-(1 / 2) : ℝ)
    rw [← Real.rpow_zero (H a)]
    exact Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2 (by norm_num)
  have hw (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball 0 graph.r) := (graph.slope_bounds z hz).1
  have hd (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball 0 graph.r) :=
    sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)
  obtain ⟨hχ, hc, hs, _, _⟩ := graph_source_cutoff_spec hr hrR
  have hW₀ := graph_trial_potential_spatial_jets p (fun _ _ ↦ le_rfl) (by decide)
    hψ₀ graph.min_slope_pos (sq_pos_of_pos graph.gap_pos) hw hd hC hP hV₀ he₀
  have hW := graph_trial_potential_spatial_jets p hρ le_top
    hψ graph.min_slope_pos (sq_pos_of_pos graph.gap_pos) hw hd hC hP hV he
  have g₀ := (graph_adjoint_extend_spatial_jets 0 (fun _ _ ↦ le_rfl) hχ hc hs hW₀).time_extend
    (m := 0) hη
  have g : GraphAdjointGlobalJets (t₀ + 2 * η) ρ ⊤
      (graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀) :=
    (graph_adjoint_extend_spatial_jets 0 hρ hχ hc hs hW).time_extend (m := 0) hη
  obtain ⟨A, hA, hbA⟩ := g₀.bounds
  obtain ⟨J, hJ, hbJ⟩ := g.bounds
  refine JoinCoefficientJetBounds.of_shifted_bounds (M := ∑ j ∈ Finset.range 21, A j)
    (fun a ha ↦ g.smooth a (ha₀.trans_lt ha))
    (fun _ _ _ hx ↦ graph_adjoint_extend_eq_const hx)
    (Finset.sum_nonneg fun j _ ↦ hA j) (fun a ha n hn x ↦ ?_)
    hJ (fun a ha n x ↦ ?_)
  · have hn' : (n : WithTop ℕ) ≤ 100 := WithTop.coe_le_coe.mpr (show n ≤ (100 : ℕ) by omega)
    have hb := hbA n hn' a (ha₀.trans_lt ha) x
    simp only [one_pow, mul_one] at hb
    exact hb.trans (Finset.single_le_sum (fun j _ ↦ hA j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  · have hb := hbJ n le_top a (ha₀.trans_lt ha) x
    have ht : t₀ < a := lt_trans (by linarith only [hη]) (ha₀.trans_lt ha)
    change _ ≤ J n * (H a ^ (-(1 / 2) : ℝ)) ^ n at hb
    rw [← Real.rpow_mul_natCast (hH a ht).1.le,
      show -(1 / 2 : ℝ) * n = -(n : ℝ) / 2 by ring] at hb
    rw [Nat.add_zero]
    exact hb

local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "lam" => japaneseBracket

/-- The actual coefficients at the join geometry have the first and full
Fourier moments, the transport envelope, and the all-order frequency tails
used in the low-frequency commutator. The potential comes from the trial
profile and its normalized error. -/
theorem RegularGraphTrial.exists_joinGeometry_lowError_tail_moments
    (p : ℕ) (b : ℝ) {η a₀ : ℝ} (hη : 0 < η) (ha₀ : t₀ + 2 * η ≤ a₀)
    (hH : ∀ a > t₀, H a ∈ Ioc (0 : ℝ) 1)
    (hψ₀ : GraphFixedJets t₀ graph.r (fun _ ↦ 1) 100 3 graph.ψ)
    (hψ : GraphFixedJets t₀ graph.r ρ ⊤ 3 graph.ψ)
    {C : ℝ} (hC : 0 ≤ C) (hP : ∀ a > t₀, |P₀ a| ≤ C)
    (hV₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 graph.V)
    (he₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 err)
    (hV : GraphSpatialJets t₀ graph.r ρ ⊤ graph.V)
    (he : GraphSpatialJets t₀ graph.r ρ ⊤ err) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let B := graphGlobalDrift t₀ η hr hrR graph.ψ
    let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
    let W := fun a x ↦ graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀ (a, x)
    let β : Fin 3 → ℝ → ℝ := 0
    let βt : Fin 3 → ℝ → ℝ := 0
    let dInf : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦ if i = j then 1 else 0
    let WInf : ℝ → ℝ := 0
    let U₁ := fun i (x : ST) ↦ (joinT1JetIndex i).coefficient b B d W x.1 x.2
    let U₂ := fun i (x : ST) ↦ joinT2JetSlot (fun j ↦ j.coefficient b B d W x.1 x.2) i
    let b₁ := fun i ↦ (joinT1JetIndex i).exteriorConstant b β βt dInf WInf
    let b₂ := fun i a ↦ joinT2JetSlot (fun j ↦ j.exteriorConstant b β βt dInf WInf a) i
    let c₁ := fun (i : I₁) ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U₁ i) (b₁ i)
    let c₂ := fun (i : I₂) ↦ joinRealCycleDensity
      (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2))) (U₂ i) (b₂ i)
    let c := Sum.elim c₁ c₂
    let atom := fun i a ↦ ((joinTransportCoefficientScale i * b₁ i a : ℝ) : ℂ)
    ∃ (M N : ℝ) (C : ℕ → ℝ) (E : Space → ℝ), 0 ≤ M ∧ 0 ≤ N ∧ (∀ n, 0 ≤ C n) ∧
      (∀ j, ∀ᵐ a ∂volume.restrict (Ioi a₀),
        Integrable (fun z ↦ ‖z‖ * ‖c j (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c j (a, z)‖) ≤ M) ∧
      (∀ j n, ∀ᵐ a ∂volume.restrict (Ioi a₀),
        Integrable (fun z ↦ lam z ^ n * ‖c j (a, z)‖) ∧
        (∫ z, lam z ^ n * ‖c j (a, z)‖) ≤ C n * H a ^ (-(((n + 5 : ℕ) : ℝ) / 2))) ∧
      (∀ᵐ a ∂volume.restrict (Ioi a₀), ∀ᵐ z ∂joinMainShiftMeasure,
        ‖joinMainShiftCoefficient c₁ atom none (a, z)‖ +
          (1 + lam z / 2) * ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ atom) (a, z)‖ ≤ E z) ∧
      (∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun z ↦ E z * (2 * lam z) ^ n) joinMainShiftMeasure) ∧
      (∀ n ∈ ({2, 4} : Set ℕ), (∫ z, E z * (2 * lam z) ^ n ∂joinMainShiftMeasure) ≤ N) ∧
      ∀ (k R : ℕ) (c₀ : ℝ), 0 < c₀ →
        ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
          ∀ a ∈ Ioi a₀, ∀ i : ℕ, H a ≤ ε i → ∀ j,
            H a ^ (-((i : ℝ) / 32)) *
              (∫ z in {z : Space | c₀ * (H a ^ 4)⁻¹ ≤ ‖z‖},
                lam z ^ k * ‖c j (a, z)‖) ≤ H a ^ R := by
  intro hr hrR B d W β βt dInf WInf
  obtain ⟨hB, hBt, hd⟩ := graph.joinGeometry_reserved_coefficient_jets hη ha₀ hH hψ₀ hψ
  obtain ⟨_, hc, _, _, _⟩ := graph_source_cutoff_spec hr hrR
  have ht (a : ℝ) (ha : a ∈ Ioi a₀) : t₀ < a :=
    lt_trans (by linarith only [hη]) (ha₀.trans_lt ha)
  exact exists_joinGraphLowError_tail_moments hc (fun a ha ↦ hH a (ht a ha)) b hB hBt hd
    (join_geometry_potential_jets graph p hη ha₀ hH hψ₀ hψ hC hP hV₀ he₀ hV he)

end Potential

end NLW
