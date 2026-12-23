module

public import NLW.Acoustic.GraphJoinRealizedLarge
public import NLW.Acoustic.GraphCarrierProjectionTest
import NLW.Acoustic.GraphCarrierSobolevRealization
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Scalar.AdjointCoercivity

/-! # Normalized obstructions to the realized graph bracket estimate -/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexOrder ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "N₂" => scalarL2Norm

/-- The normalization in step 1 of the proof of Theorem 5 can be made directly on real tests,
without shifting the time support or changing the coefficients. -/
theorem exists_graph_join_basic_real_counterexamples
    {h₀ a ρ c cap : ℝ} (hcap : 0 < cap)
    (B : ℝ → Fin 3 → ST → ℝ) (d : ℝ → Fin 3 → Fin 3 → ST → ℝ)
    (V : ℝ → ST → ℝ)
    (hB : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ i, ContDiff ℝ ∞ (B h i))
    (hd : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ i j, ContDiff ℝ ∞ (d h i j))
    (hfail : ¬ ∃ hBasic > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, h < hBasic →
        ∀ u : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) ρ),
          adjointBracketNorm (levelCoordinateTest u) ≤ C *
            N₂ (levelCoordinateTest (physicalLevelOperator (B h) (d h) (V h) c u))) :
    ∃ (h : ℕ → ℝ) (u : ℕ → weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) ρ)),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ h n < cap ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        N₂ (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n)) (V (h n)) c (u n))) <
          1 / ((n : ℝ) + 1)) ∧ Tendsto h atTop (𝓝 0) := by
  let U := weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) ρ)
  let A (h : ℝ) : (CT → ℂ) → CT → ℂ := scalarShiftedOperator (fun i ↦ B h i ∘ levelPhysicalCoordinates)
    (fun i j ↦ d h i j ∘ levelPhysicalCoordinates) (V h ∘ levelPhysicalCoordinates) c
  let L (_ : ℝ) (u : U) := adjointBracketNorm (levelCoordinateTest u)
  let R (h : ℝ) (u : U) := N₂ (A h (levelCoordinateTest u))
  have he (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) h₀) (u : U) :
      A h (levelCoordinateTest u) = levelCoordinateTest (physicalLevelOperator (B h) (d h) (V h) c u) :=
    graph_join_realized_coordinate_operator (hB h hh) (hd h hh) u.property.1 c
  obtain ⟨k, h, u, hs⟩ := exists_normalized_counterexample_seq
    (eligible := fun k h (_ : U) ↦ h = k ∧ h ∈ Ioo (0 : ℝ) h₀ ∧ h < cap)
    (L := L) (R := R)
    (fun _ _ _ _ hm _ ↦ hm)
    (fun _ _ _ ht ↦ by
      simp only [L, Submodule.coe_smul, graph_join_large_levelCoordinateTest_smul, bracket_smul, abs_of_pos ht])
    (fun _ _ _ ht ↦ by
      simp only [R, A, Submodule.coe_smul, graph_join_large_levelCoordinateTest_smul,
        scalarShiftedOperator_smul_const, l2_smul, abs_of_pos ht])
    (fun _ _ ↦ scalarL2Norm_nonneg _)
    (fun hest ↦ by
      obtain ⟨η, hη, C, hC, hest⟩ := hest
      apply hfail
      refine ⟨min η cap, lt_min hη hcap, C, hC, fun h hh hsmall u ↦ ?_⟩
      have hb := hest h hh.1 ((lt_min_iff.mp hsmall).1) h u
        ⟨rfl, hh, (lt_min_iff.mp hsmall).2⟩
      simpa only [L, R, he h hh u] using hb)
  have hh (n : ℕ) := (hs n).2.2.1.2.1
  refine ⟨h, u, fun n ↦ ⟨hh n, (hs n).2.2.1.2.2, (hs n).2.2.2.1, ?_⟩, ?_⟩
  · rw [← he _ (hh n)]
    exact (hs n).2.2.2.2
  · exact tendsto_zero_of_le (fun n ↦ (hh n).1.le)
      (fun n ↦ by rw [(hs n).2.2.1.1]; exact (hs n).2.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat

section Realized

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- In the normalization in step 1 of the proof of Theorem 5, an obstruction on the earliest test
cylinder has a vanishing physical residual and is reconstructed in spacetime by the low carrier of
the realized graph. The truncated time derivative is uniformly bounded along the same obstruction.
-/
theorem exists_graph_join_realized_basic_carrier_obstruction
    {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε) :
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
    let V := fun h ↦ graphJoinPhysicalPotential h δ (W h) (fun a ↦ (p : ℝ) * P a ^ (p - 1))
    let a := t₀ + 2 * η
    let ρ := r₀ + (r - 1) / 160
    let c := graphTrialDensityRate p δ + 100 * δ
    let U := weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) ρ)
    (¬ ∃ hBasic > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, h < hBasic → ∀ u : U,
        adjointBracketNorm (levelCoordinateTest u) ≤ C *
          N₂ (levelCoordinateTest (physicalLevelOperator (B h) (d h) (V h) c u))) →
    ∃ (h : ℕ → ℝ) (u : ℕ → U) (χ : ℝ → ℝ) (D : ℝ),
      let image n := levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n)) (V (h n)) c (u n))
      let v n := levelCoordinateTest (u n)
      let H n := carrierScale (h n) δ
      let θ n := acousticFastPhase (h n) δ
      let b' n i := graphAdjointExtendedDrift t₀ hr₀ hr₀r (ψ (h n)) i ∘ levelPhysicalCoordinates
      let Ulow n := physicalCarrierLow χ (H n)
        (fun x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) (b' n) c δ (v n) x).1)
      let E n := fun x : CT ↦ v n x - g (θ n x.1) • Ulow n x
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (v n) = 1 ∧
        IsAdjointTest (graphJoinTestBall (1 + 9 * (r - 1) / 10)) (v n)) ∧
      Tendsto h atTop (𝓝 0) ∧
      (∀ n, MemLp (image n) 2 volume) ∧ Tendsto (fun n ↦ N₂ (image n)) atTop (𝓝 0) ∧
      ContDiff ℝ ∞ χ ∧ (∀ k ≤ 1, χ k = 1) ∧ (∀ k ≥ 2, χ k = 0) ∧ 0 < D ∧
      (∀ n, MemLp (E n) 2 volume ∧ N₂ (E n) ≤ D * h n ∧ adjointTruncatedTimeNorm (H n) (v n) ≤ D) := by
  intro L Q Pwave Bext Fext Uext ψ Φ r₀ hr₀ hr₀r B d W V a ρ c U hfail
  obtain ⟨_, _, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hr₀ hr₀r hw hε
  rcases hData with ⟨_, _, hP₀, _, hP, hg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hG103, hG103bd, hU200, hU200bd, _, _, hangle, _, _, ht₀, hh₀, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨χ, J, hχ, hJ, hχb, hχ₁, hχ₂, hχlog⟩ := graph_join_realized_carrier_cutoff
  obtain ⟨cap, hcap, C, hC, hcarrier⟩ :=
    exists_graph_trial_uniform_physical_carrier_bounds rate L Q hη hr₀ hr₀r
      (half_pos hw) (half_pos hε) hh₀ hδ.le (fun h hh ↦ (hrealize h hh).2.1)
      hG103 hG103bd hU200 hU200bd hp ho hP hg hP₀.ne' hangle
      (K₀ := 1) le_rfl hχ hχb hχ₁ (by simpa using hχ₂) hJ hχlog c
  obtain ⟨h, u, hs, ht⟩ := exists_graph_join_basic_real_counterexamples hcap B d V
    (fun h hh ↦ (hcoeff h hh).2.1) (fun h hh ↦ (hcoeff h hh).2.2) hfail
  let v n := levelCoordinateTest (u n)
  let res n := N₂ (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n)) (V (h n)) c (u n)))
  have hrle (n : ℕ) : res n ≤ 1 / ((n : ℝ) + 1) := (hs n).2.2.2.le
  have ha : 0 ≤ a := add_nonneg ht₀ (by positivity)
  have hρ : ρ < 1 + 9 * (r - 1) / 10 := by dsimp only [ρ, r₀]; linarith only [hr]
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) := Complex.ofRealCLM.contDiff.comp
    ((u n).property.1.comp levelPhysicalCoordinates.contDiff)
  have hvc (n : ℕ) : HasCompactSupport (v n) := graph_join_large_levelCoordinateTest_compact (u n).property.2.1
  have hsup (n : ℕ) (x : CT) (hx : x ∈ tsupport (v n)) : a < x.1 :=
    ((u n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (u n) hx)).1
  have htest (n : ℕ) : IsAdjointTest (graphJoinTestBall (1 + 9 * (r - 1) / 10)) (v n) := by
    refine ⟨hv n, hvc n, fun x hx ↦ ⟨ha.trans_lt (hsup n x hx), ?_⟩⟩
    change (levelPhysicalCoordinates x).2 ∈ ball (0 : Space) (1 + 9 * (r - 1) / 10)
    exact closedBall_subset_ball hρ
      ((u n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (u n) hx)).2
  have hLp (n : ℕ) : MemLp (levelCoordinateTest
      (physicalLevelOperator (B (h n)) (d (h n)) (V (h n)) c (u n))) 2 volume := by
    have hh := (hs n).1
    obtain ⟨_, _, graph, hrad, _, _, _, _, _, _, hψ, hΦ, _⟩ := hrealize (h n) hh
    have hH : ContDiff ℝ ∞ (sourceScheduleScale (h n) δ) :=
      contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
    have hHne (a : ℝ) : sourceScheduleScale (h n) δ a ≠ 0 := (scale_pos hh.1 δ a).ne'
    have hclock : ContDiff ℝ ∞ (fun s ↦ 1 / (δ * sourceScheduleScale (h n) δ s)) :=
      contDiff_const.div (contDiff_const.mul hH) (fun s ↦ mul_ne_zero hδ.ne' (hHne s))
    have hPclock := ((oscillator_contDiff hP hg).1.comp hclock)
    have hW : ContDiff ℝ ∞ (W (h n)) := by
      dsimp only [W]
      have hψ' : graph.ψ = ψ (h n) := hψ
      have hΦ' : graph.V = Φ (h n) := hΦ
      rw [← hψ', ← hΦ']
      have hgs := graph.phase_smooth
      have hvs := graph.trial_smooth
      rw [hrad] at hgs hvs
      refine contDiff_graph_global_potential hη hr₀ hr₀r p hgs hvs
        hH.contDiffOn hPclock.contDiffOn (fun a _ ↦ hHne a) ?_ ?_
      · intro z hz
        rw [← hrad] at hz
        exact graph.slope_pos hz
      · intro z hz
        rw [← hrad] at hz
        exact (sq_pos_of_pos graph.gap_pos).trans_le
          (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz))
    have hV : ContDiff ℝ ∞ (V (h n)) := by
      change ContDiff ℝ ∞ (fun z : ST ↦ (sourceScheduleScale (h n) δ z.1)⁻¹ ^ 2 *
        ((p : ℝ) * P (1 / (δ * sourceScheduleScale (h n) δ z.1)) ^ (p - 1)) + W (h n) z)
      exact (((hH.inv hHne).pow 2).comp contDiff_fst |>.mul
        ((contDiff_const.mul (hPclock.pow _)).comp contDiff_fst)).add hW
    obtain ⟨hsmooth, hsupport⟩ := physicalLevelOperator_test (hcoeff _ hh).2.1
      (hcoeff _ hh).2.2 hV c (u n).property.1
    have hcont := Complex.ofRealCLM.continuous.comp (hsmooth.continuous.comp levelPhysicalCoordinates.continuous)
    exact hcont.memLp_of_hasCompactSupport (graph_join_large_levelCoordinateTest_compact
        ((u n).property.2.1.of_isClosed_subset (isClosed_tsupport _) hsupport))
  refine ⟨h, u, χ, 2 * C, fun n ↦ ⟨(hs n).1, (hs n).2.2.1, htest n⟩, ht, hLp,
    tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _) hrle tendsto_one_div_add_atTop_nhds_zero_nat,
    hχ, hχ₁, hχ₂, mul_pos zero_lt_two hC, fun n ↦ ?_⟩
  have hh := (hs n).1
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, hΦ, _⟩ := hrealize (h n) hh
  have himage := graph_join_realized_carrier_image (c := c) hη hh.1 hδ.ne' hr₀ hr₀r p (ψ (h n)) (Φ (h n)) P (hsup n)
  have himage' : graphBasicPhysicalOperator t₀ hr₀ hr₀r p (ψ (h n)) (Φ (h n))
      (carrierScale (h n) δ) (P ∘ acousticFastPhase (h n) δ) c (v n) =
        levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n)) (V (h n)) c (u n)) :=
    himage.trans (graph_join_realized_coordinate_operator (hcoeff _ hh).2.1
      (hcoeff _ hh).2.2 (u n).property.1 c)
  have hb := hcarrier (h n) ⟨hh.1, (hs n).2.1⟩ graph hrad hmin.ge hgap.ge hψ hΦ (v n) (hv n) (hvc n)
    (fun x hx ↦ ⟨ha.trans (hsup n x hx).le, hsup n x hx⟩)
  dsimp only at hb
  rw [hψ, hΦ, himage', (hs n).2.2.1] at hb
  have hr₁ : res n ≤ 1 := (hrle n).trans ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hbudget : 1 + res n ≤ 2 := by linarith only [hr₁]
  refine ⟨hb.1.1, hb.1.2.trans ?_, hb.2.2.1.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left hbudget (mul_nonneg hC.le hh.1.le)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hbudget hC.le).trans_eq (mul_comm _ _)

end Realized

local notation "E₀" => WithLp 2 ST
local notation "L²" => Lp ℂ 2 (volume : Measure E₀)
local notation "chart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))

/-- The displacement limit of Corollary 8.4(i) on a varying family. After physical reconstruction, a
uniform spacetime `H¹` bound on the low amplitude and a pairing estimate on smooth compact sources
suffice. No common fixed graph or early-time extension to negative time is required. -/
theorem tendsto_graph_join_basic_displacement_of_compact_pairing
    {h residual : ℕ → ℝ} (hh : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝 0))
    (hr₀ : ∀ n, 0 ≤ residual n) (hr : Tendsto residual atTop (𝓝 0))
    {Ω : Set (Fin 3 → ℝ)} {v u : ℕ → CT → ℂ} {m : ℕ → ℝ → ℝ}
    {χ : ℝ → ℝ} {δ : ℝ}
    (hv : ∀ n, IsAdjointTest Ω (v n)) (hb : ∀ n, adjointBracketNorm (v n) = 1)
    {D A M C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hm : ∀ n, Measurable (m n)) (hmD : ∀ n t, |m n t| ≤ D)
    (U : ℕ → L²) (hU : ∀ n, (U n : E₀ → ℂ) =ᵐ[volume]
      physicalCarrierLow χ (carrierScale (h n) δ) (u n) ∘ chart)
    (hSob : ∀ n, MemLp (carrierWeightedFourier 1 (U n)) 2 volume)
    (hSobB : ∀ n, lpNorm (carrierWeightedFourier 1 (U n)) 2 volume ≤ M)
    (hrecon : ∀ n,
      let E := fun x : CT ↦ v n x - m n x.1 • physicalCarrierLow χ (carrierScale (h n) δ) (u n) x
      MemLp E 2 volume ∧ N₂ E ≤ A * h n)
    (hpair : ∀ n (F : SchwartzMap E₀ ℂ), HasCompactSupport (F : E₀ → ℂ) →
      ‖∫ x : E₀, inner ℂ (v n (chart x)) (m n (WithLp.ofLp x).1 • F x)‖ ≤
        C * (residual n + h n) * ‖carrierSchwartzWeightedFourier F‖) :
    Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0) := by
  choose W hW using fun n ↦ exists_graph_test_spacetime_lp (hv n)
  choose G hGbound hG using fun n ↦ exists_graph_carrier_multiplier (hm n) hD (hmD n)
  have hWB (n : ℕ) : N₂ (v n) ≤ 1 := by
    rw [← hb n]
    exact (bracket_bounds (hv n).1 (hv n).2.1).1
  refine tendsto_graph_displacement_of_carrier_projection (g := id) (θ := m)
    hh ht hr₀ hr (fun n ↦ (hv n).1.continuous) W U G hW hU hG hC hGbound hWB hSob hSobB hrecon ?_
  intro n
  apply (carrier_pairing_bound_iff_compact_schwartz (W n) (G n) (C * (residual n + h n))).mpr
  intro F hF
  rw [MeasureTheory.L2.inner_def]
  apply le_trans (le_of_eq (congrArg norm ?_)) (hpair n F hF)
  apply integral_congr_ae
  filter_upwards [hW n, hG n (F.toLp 2 volume), F.coeFn_toLp two_ne_zero volume] with x hx hg hFx
  rw [hx, hg, hFx]
  rfl

/-- Once the displacement limit in Corollary 8.4(i) holds, the remaining normalized spatial mass has
a Weyl limit of trace one. This uses only bracket normalization, not large-shift normalization or
any bound on `H⁻¹ w`. The phase and scale are the unre-based graph orbit. -/
theorem exists_graph_join_basic_unit_trace_of_displacement
    {r : ℝ} (hr : 0 < r) {v : ℕ → CT → ℂ}
    (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) = 1)
    (hz : Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0))
    {δ : ℝ} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (rate : ℝ × ℝ) (L₁ L₂ : ℝ)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {k : ℝ}
    (hk : 0 < k) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, k * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) :
    let phase := graphJoinLargeRebasedPhase rate L₁ L₂ 0
    let H n := carrierScale (h n) δ
    let N n a := max 1 (Real.log (1 / H n a))
    let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
    let χ := graphSourceCutoff hr (lt_add_one r)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let X := weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure X), StrictMono σ ∧
      (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = 1 ∧
      ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q phase
          (H (σ n)) (N (σ n)) (weylLpPolarization (Z (σ n)) 0 j)) atTop
          (𝓝 (∫ x : X, q x ∂μ j)) := by
  intro phase H N Z χ ρ X
  have hp : Measurable phase := by
    apply Continuous.measurable
    unfold phase graphJoinLargeRebasedPhase
    fun_prop
  have hHm (n : ℕ) : Measurable (H n) := (scale_continuous (h n) δ).measurable
  have hNm (n : ℕ) : Measurable (N n) :=
    measurable_const.max ((measurable_const.div (hHm n)).log)
  obtain ⟨σ, μ, E, hσ, _, hfin, hreg, hpos, htr, hlim, hpair⟩ :=
    exists_graph_join_large_bracket_weyl_measure hr hv (fun n ↦ (hb n).le)
      zero_lt_one (fun n ↦ (hb n).ge) hz hk hB hEll (fun _ ↦ hp)
      (fun _ a ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ 0 a) hHm
      (fun n a ↦ (scale_pos (hh n) δ a).le) hNm
      (fun _ _ ↦ zero_lt_one.trans_le (le_max_left _ _))
  have he : E = 1 := tendsto_nhds_unique hlim (by simpa only [hb, one_pow] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))
  exact ⟨σ, μ, hσ, hfin, hreg, hpos, htr.trans he, hpair⟩

end NLW
