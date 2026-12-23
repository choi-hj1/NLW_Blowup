module

public import NLW.Acoustic.VanishCloseAssembleFaceCoefficients
public import NLW.Acoustic.VanishCloseBasicNullData
public import NLW.Acoustic.VanishCloseBasicNullFace

import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinUniformEndpoint
import all NLW.Scalar.LevelPhysicalTests
import NLW.Acoustic.GraphCoefficientTimeExtension
import NLW.Acoustic.GraphJoinPlateauVanishing
import NLW.Acoustic.GraphTrialUniformMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The basic sequences of the realized trial

Steps 2 and 3 of the proof of Proposition 8.1: for the realized trial the limit measures of a basic
sequence have no mass on the face `k = ∞`, if this holds for the failure sequences with tests in a
slightly larger ball. The coefficients of the trial are uniform in the scale, and the truncated
velocity is bounded by Lemma 8.2.

* `basicNull_face_eq_zero_of_failureSequences`: the absence of mass for the basic sequences, used in
  `exists_basicNull_face_eq_zero_trial`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The support of a real test from the support of its coordinate version. -/
private theorem support_of_adjointTest {u : ST → ℝ} {outer a : ℝ} (hs : ∀ p ∈ tsupport u, a < p.1)
    (hu : IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest u)) :
    tsupport u ⊆ Ioi a ×ˢ ball (0 : Space) outer := by
  intro p hp
  have h₁ : tsupport u ⊆ levelPhysicalCoordinates.symm ⁻¹' tsupport (levelCoordinateTest u) := by
    refine closure_minimal (fun q hq ↦ ?_) ((isClosed_tsupport _).preimage levelPhysicalCoordinates.symm.continuous)
    refine subset_tsupport _ fun hz ↦ hq ?_
    have hz' : ((u (levelPhysicalCoordinates (levelPhysicalCoordinates.symm q)) : ℝ) : ℂ) = 0 := hz
    rw [levelPhysicalCoordinates.apply_symm_apply] at hz'
    exact Complex.ofReal_eq_zero.mp hz'
  exact ⟨hs p hp, (hu.2.2 _ (h₁ hp)).2⟩

private theorem norm_iteratedFDeriv_sub_const_le {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) {M b : ℝ} (hb : |b| ≤ 1) (r : ℕ)
    (z : ST) (h : ‖iteratedFDeriv ℝ r f z‖ ≤ M) : ‖iteratedFDeriv ℝ r (fun x ↦ f x - b) z‖ ≤ M + 1 := by
  have hc : ContDiff ℝ ∞ fun _ : ST ↦ b := contDiff_const
  change ‖iteratedFDeriv ℝ r (f - fun _ ↦ b) z‖ ≤ M + 1
  rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hc.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_sub_le _ _).trans (add_le_add h ?_)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hb
  · rw [iteratedFDeriv_const_of_ne hr.ne']
    simp

section Trial

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ} {δ h₀ a r R₀ ε w M : ℝ} {P v : ℝ → ℝ}
  {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ} {t₀ b μ₀ q : ℝ} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ outer outer' : ℝ} {ho : 0 < outer} {ho' : 0 < outer'}

/-- Steps 2 and 3 of the proof of Proposition 8.1, for the basic estimate of the realized trial: no
mass on the face `k = ∞`, used in `exists_basicNull_face_eq_zero_trial`. Assumed are the realized
trial data, regularity and ellipticity of the comparison metric, and the same statement `hface` for
the failure sequences with tests in a ball of a larger radius `outer'`. -/
theorem basicNull_face_eq_zero_of_failureSequences (hodd : Odd p) (hp : 1 < p) (hq : 0 < q) (hqr : q < r)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a r R₀ ε w M P v corr wave
      t₀ h₀ b μ₀) (hw : 0 < w) (hε : 0 < ε) (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) {c₀ c₁ c : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : c ∈ Icc c₀ c₁) (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ θ ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x)) (hoo : outer < outer') :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R₀ base) (graphJoinTrialCorr eG R₀ corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R₀ (wave i)) ∘
        graphTrialClock rate h δ
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    let gm (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
    (∀ S' : GraphJoinFailureSequence δ h₀ c₀ c₁ (t₀ + 2 * η) outer' ho' rate L₁ L₂ Bcomp F gm,
      (S'.μ 0 + S'.μ 1) (graphJoinInfiniteFrequencyFace outer') = 0) →
    ∀ {radius : ℝ} (h : ℕ → ℝ) (u : ℕ → weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) radius)),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) → Tendsto h atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n))
        (graphJoinPhysicalPotential (h n) δ (W (h n)) V) c (u n)))) atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0) →
      ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {μ : Fin 4 → Measure (Carrier outer)}, (∀ j, IsFiniteMeasure (μ j)) →
      (∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
          (graphSourceCutoff ho (lt_add_one outer))
          (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f
          (graphJoinLargeRebasedPhase rate L₁ L₂ 0) (carrierScale (h (σ n)) δ)
          (fun a ↦ max 1 (Real.log (1 / carrierScale (h (σ n)) δ a)))
          (weylLpPolarization (rowsBracketField (levelCoordinateTest (u (σ n))))
            (fun z : ST ↦ carrierP (fun t ↦ Real.smoothTransition (t - 1))
              (carrierScale (h (σ n)) δ z.1) z.2 • scalarSpatialFourier (scalarTransport
                (fun i ↦ B (h (σ n)) i ∘ levelPhysicalCoordinates) (levelCoordinateTest (u (σ n)))) z) j)) atTop
          (𝓝 (∫ x : Carrier outer, f x ∂μ j))) →
      (μ 0 + μ 1) (graphJoinInfiniteFrequencyFace outer) = 0 := by
  intro ψ Φ B d W V F gm hface radius h u hs hh₀ hres hl2 σ hσ μ hμ hpair
  obtain ⟨J, -, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  obtain ⟨κ₀, B₀, hκ₀, hB₀, hK, hext₀, hmet⟩ := exists_graph_join_realized_rebased_metric_data
    rate eG eW base hData hη hq hqr hw hε
  obtain ⟨cap, hcap, C, hC, hsat⟩ := exists_graph_join_realized_plateau_saturated_transport_bound
    (radius := radius) (c := c) hp hodd rate eG eW base hData hδ hη hq hqr hw hε
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ht₀, _⟩
    exact ht₀
  -- the uniform coefficients
  let K := tsupport (graphSourceCutoff hq hqr)
  have hbounds : ∃ D, ∀ h ∈ Ioo (0 : ℝ) h₀, ContDiff ℝ ∞ (graphGlobalDrift t₀ η hq hqr (ψ h)) ∧
      ∀ n ≤ 102, ∀ z, ‖iteratedFDeriv ℝ n (graphGlobalDrift t₀ η hq hqr (ψ h)) z‖ ≤ D ∧
        ∀ i j, ‖iteratedFDeriv ℝ n (d h i j) z‖ ≤ D := by
    rcases hData with ⟨hPC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hrealize⟩
    have hscale (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) h₀) := (hrealize h hh).2.1
    obtain ⟨_, _, D, _, hm₀⟩ := exists_graph_trial_uniform_metric_bounds rate (graphTrialBallGraphChart eG)
      hη hq hqr (half_pos hw) (half_pos hε) hscale hG103 hG103bd
    refine ⟨D, fun h hh ↦ ?_⟩
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _, _⟩ := hrealize h hh
    have hm := hm₀ h hh graph hrad hmin.ge hgap.ge hψ
    have hψeq : graph.ψ = ψ h := hψ
    rw [hψeq] at hm
    exact ⟨hm.1, hm.2.2.2.2.2.1⟩
  obtain ⟨D, hD⟩ := hbounds
  have hext (h : ℝ) (z : ST) (hz : z.2 ∉ K) :=
    graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s))) hz
  let ι := {h : ℝ // h ∈ Ioo (0 : ℝ) h₀}
  let B' (i : ι) (j : Fin 3) : CT → ℝ := B i.1 j ∘ levelPhysicalCoordinates
  let γ (i : ι) (j k : Fin 3) : CT → ℝ := (fun z ↦ d i.1 j k z - if j = k then 1 else 0) ∘ levelPhysicalCoordinates
  have hB' (j : Fin 3) : basicNullUniform K 14 fun i ↦ B' i j := by
    refine basicNullUniform_physical (f := fun (i : ι) z ↦ B i.1 j z) (fun i ↦ (hcoeff _ i.2).2.1 j)
      (fun i z hz ↦ ?_) (M := D) fun i r hr z ↦ ?_
    · change graphGlobalDrift t₀ η hq hqr (ψ i.1) z j = 0
      rw [(hext i.1 z hz).1]
      rfl
    · let Q : Space →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j
      have hQ : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one fun x ↦ by
        rw [one_mul]
        exact PiLp.norm_apply_le x j
      obtain ⟨h₁, h₂⟩ := hD _ i.2
      have h₃ := Q.norm_iteratedFDeriv_comp_left (x := z) h₁.contDiffAt (by exact_mod_cast le_top : (r : ℕ∞ω) ≤ ∞)
      exact h₃.trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (h₂ r (hr.trans (by norm_num)) z).1)
  have hγ (j k : Fin 3) : basicNullUniform K 13 fun i ↦ γ i j k := by
    refine basicNullUniform_physical (f := fun (i : ι) z ↦ d i.1 j k z - if j = k then 1 else 0)
      (fun i ↦ ((hcoeff _ i.2).2.2 j k).sub contDiff_const) (fun i z hz ↦ ?_) (M := D + 1) fun i r hr z ↦ ?_
    · exact sub_eq_zero.mpr ((hext i.1 z hz).2.1 j k)
    · refine norm_iteratedFDeriv_sub_const_le ((hcoeff _ i.2).2.2 j k) ?_ r z
        (((hD _ i.2).2 r (hr.trans (by norm_num)) z).2 j k)
      split_ifs <;> simp
  obtain ⟨A, L, hdata⟩ := exists_basicNull_uniform_data hK hB' hγ c
  have hG : BasicNullFamily δ h₀ J κ₀ B₀ K F gm :=
    { energy := fun h hh ↦ (hcoeff h hh).1
      metric_eq := fun h hh s a y i j ↦ graph_join_signed_metric_evaluated hh.1 hδ (B h) (d h) (W h) V 0 1 0 a y i j
      isCompact := hK
      exterior := hext₀
      elliptic_pos := hκ₀
      bound_pos := hB₀
      metric := hmet }
  -- the tail on which the scale is small and the residual is at most one
  have hev : ∀ᶠ n in atTop, h n < cap ∧ h n ≤ 1 ∧ scalarL2Norm (levelCoordinateTest (physicalLevelOperator
      (B (h n)) (d (h n)) (graphJoinPhysicalPotential (h n) δ (W (h n)) V) c (u n))) ≤ 1 := by
    filter_upwards [hh₀.eventually (gt_mem_nhds hcap), hh₀.eventually (gt_mem_nhds zero_lt_one),
      hres.eventually (gt_mem_nhds zero_lt_one)] with n h₁ h₂ h₃
    exact ⟨h₁, h₂.le, h₃.le⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  let τ (n : ℕ) : ℕ := σ (n + n₀)
  have hτ₀ (n : ℕ) : n₀ ≤ τ n := (Nat.le_add_left n₀ n).trans (hσ.id_le _)
  have hτ : Tendsto τ atTop atTop := hσ.tendsto_atTop.comp (tendsto_add_atTop_nat n₀)
  let i (n : ℕ) : ι := ⟨h (τ n), (hs _).1⟩
  let g' (n : ℕ) (j k : Fin 3) : CT → ℝ := d (h (τ n)) j k ∘ levelPhysicalCoordinates
  let r' (n : ℕ) (t : ℝ) : ℝ := (carrierScale (h (τ n)) δ t)⁻¹ ^ 2 * V (1 / (δ * carrierScale (h (τ n)) δ t))
  let W' (n : ℕ) : CT → ℝ := W (h (τ n)) ∘ levelPhysicalCoordinates
  have hmatch (n : ℕ) := graph_join_frozen_profiles_match (B := B (h (τ n))) (d := d (h (τ n))) (W := W (h (τ n)))
    (V := V) 0 1 0 (hs (τ n)).1.1 hδ.ne'
  have hop (n : ℕ) (w : CT → ℂ) : (F (h (τ n))).operator δ 0 1 (h (τ n)) 0 c w =
      scalarShiftedOperator (B' (i n)) (g' n) (fun x ↦ r' n x.1 + W' n x) c w :=
    graph_join_frozen_operator_match (hs (τ n)).1.1 hδ.ne' (B (h (τ n))) (d (h (τ n))) (W (h (τ n))) V 0 1 0 c w
  have hdr (n : ℕ) : (F (h (τ n))).B δ 0 1 (h (τ n)) 0 = B' (i n) := by
    funext j x
    exact (hmatch n).1 x j
  have hslow (n : ℕ) : (F (h (τ n))).W₀ δ 0 1 (h (τ n)) 0 = W' n := by
    funext x
    exact (hmatch n).2.2.2 x
  have hresidual (n : ℕ) : scalarL2Norm (scalarShiftedOperator (B' (i n)) (g' n) (fun x ↦ r' n x.1 + W' n x) c
      (levelCoordinateTest (u (τ n)))) = scalarL2Norm (levelCoordinateTest (physicalLevelOperator
        (B (h (τ n))) (d (h (τ n))) (graphJoinPhysicalPotential (h (τ n)) δ (W (h (τ n))) V) c (u (τ n)))) := by
    have he := graph_join_realized_coordinate_operator
      (V := graphJoinPhysicalPotential (h (τ n)) δ (W (h (τ n))) V) (hcoeff _ (hs (τ n)).1).2.1
      (hcoeff _ (hs (τ n)).1).2.2 (u (τ n)).property.1 c
    exact congrArg scalarL2Norm he
  have hVc : Continuous V := (hcoeff _ (hs 0).1).1.continuous_rapid
  have hS : BasicNullSequence δ c (t₀ + 2 * η) outer A L J (1 + C * 2) K (fun n ↦ h (τ n)) (fun n ↦ (u (τ n) : ST → ℝ))
      (fun n ↦ B' (i n)) g' (fun n ↦ γ (i n)) r' W' :=
    { damping := hδ.le
      start := by positivity
      scale_pos := fun n ↦ (hs _).1.1
      scale_le := fun n ↦ (hn₀ _ (hτ₀ n)).2.1
      tendsto_scale := hh₀.comp hτ
      smooth := fun n ↦ (u (τ n)).property.1
      compact := fun n ↦ (u (τ n)).property.2.1
      support := fun n ↦ support_of_adjointTest (fun p hp ↦ ((u (τ n)).property.2.2 hp).1) (hs _).2.2
      drift := fun n ↦ (hdata (i n)).1
      metric_smooth := fun n j k ↦ (hγ j k).1 (i n)
      metric_eq := fun n j k x ↦ (add_sub_cancel _ _).symm
      coefficient_smooth := fun n ↦ (hdata (i n)).2.1
      coefficient_exterior := fun n ↦ (hdata (i n)).2.2.1
      coefficient_decay := fun n ↦ (hdata (i n)).2.2.2
      rapid := fun n ↦ by
        have hHc := scale_continuous (h (τ n)) δ
        have hH (t : ℝ) : carrierScale (h (τ n)) δ t ≠ 0 := (scale_pos (hs _).1.1 δ t).ne'
        exact ((hHc.inv₀ hH).pow 2).mul (hVc.comp (continuous_const.div (continuous_const.mul hHc)
          fun t ↦ mul_ne_zero hδ.ne' (hH t)))
      slow := fun n ↦ by
        rw [← hslow]
        exact (hcoeff _ (hs _).1).1.continuous_slow _ (hs _).1.1 0
      slow_bound := fun n x ↦ by
        rw [← hslow]
        exact (hcoeff _ (hs _).1).1.slow_bound _ (hs _).1.1 0 x
      energy := fun n ↦ by
        have h₁ := (hsat (h (τ n)) (hs _).1 (hn₀ _ (hτ₀ n)).1 (u (τ n))).2
        have h₂ := (hn₀ _ (hτ₀ n)).2.2
        have h₃ := (hs (τ n)).2.1
        change adjointBracketNorm (levelCoordinateTest (u (τ n))) +
          adjointTruncatedTimeNorm (carrierScale (h (τ n)) δ) (levelCoordinateTest (u (τ n))) ≤ _
        refine add_le_add h₃.le (h₁.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
        rw [h₃]
        have h₄ : scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B (h (τ n))) (d (h (τ n)))
          (graphJoinPhysicalPotential (h (τ n)) δ (W (h (τ n))) V) c (u (τ n)))) ≤ 1 := h₂
        exact (add_le_add le_rfl h₄).trans_eq one_add_one_eq_two
      tendsto_l2 := hl2.comp hτ
      tendsto_residual := (hres.comp hτ).congr fun n ↦ (hresidual n).symm }
  exact hS.face_eq_zero (ho := ho) (ho' := ho') hG hδ hc₀ hc (fun n ↦ (hs _).1) hop hdr (fun n ↦ (hs _).2.1.le) hκ hB
    hEll hoo hface hμ fun j f hf ↦ (hpair j hf).comp (tendsto_add_atTop_nat n₀)

end Trial

end NLW
