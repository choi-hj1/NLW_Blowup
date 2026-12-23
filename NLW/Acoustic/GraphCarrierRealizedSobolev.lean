module

public import NLW.Acoustic.GraphBasicBracketLimits
import all NLW.Acoustic.GraphCarrierUniformFamily
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphCarrierSobolevRealization
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Acoustic.GraphAdjointSlabEnergy
import all NLW.Scalar.AdjointCoercivity

/-! # Uniform spacetime Sobolev realization on late graph tests

The carrier estimate uses the nonnegative time support to bound the moving
scale. Separately, the coefficient retraction must be the identity near the
support. These conditions do not require a negative graph start time.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

noncomputable section

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "E₀" => WithLp 2 ST
local notation "L²" => Lp ℂ 2 (volume : Measure E₀)
local notation "N₂" => scalarL2Norm
local notation "F" => graphTrialProductChart.symm
local notation "chart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))

/-- The spacetime carrier estimate used in Lemma 8.2, with constants chosen before the coefficients.
The saturated transport estimate is the input from the graph metric calculation. -/
theorem exists_uniform_physical_carrier_sobolev
    {S : Set Space} (hS : IsCompact S) {J M δ c : ℝ}
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hP₀ : P 0 ≠ 0)
    {χ : ℝ → ℝ} {K L : ℝ} (hK : 1 ≤ K) (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1) (hone : ∀ a ≤ K, χ a = 1)
    (hzero : ∀ a, 2 * K ≤ a → χ a = 0) (hL : 0 ≤ L)
    (hlog : ∀ a, |deriv χ a * a| ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {b : Fin 3 → CT → ℝ},
      (∀ i, ContDiff ℝ ∞ (b i)) →
      (∀ i a, tsupport (b i ∘ scalarSliceMap a) ⊆ S) →
      (∀ i a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (b i ∘ scalarSliceMap a) y‖ ≤ J) →
      ∀ {m : Fin 3 → Fin 3 → CT → ℝ} {V : CT → ℝ},
      (∀ i j, ContDiff ℝ ∞ (m i j)) → (∀ i j x, |m i j x| ≤ M) →
      ContDiff ℝ ∞ V → (∀ x, |V x| ≤ M) →
      ∀ {h B : ℝ} {θ : ℝ → ℝ} {w : CT → ℂ},
      0 < h → h ≤ 1 → 0 ≤ B → ContDiff ℝ ∞ w → HasCompactSupport w →
      (∀ x ∈ tsupport w, 0 ≤ x.1) →
      let H := carrierScale h δ
      let f := scalarShiftedOperator b m
        (fun x ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + V x) c w
      let Z := fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (scalarTimeWeight H (scalarTransport b w)) z
      (∀ a, HasDerivAt θ (H a)⁻¹ a) → adjointBracketNorm w ≤ B → N₂ f ≤ B →
      MemLp Z 2 volume → lpNorm Z 2 volume ≤ B →
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).1
      let err := fun x : CT ↦ w x - g (θ x.1) • physicalCarrierLow χ H u x
      ∃ U : L², (U : E₀ → ℂ) =ᵐ[volume] physicalCarrierLow χ H u ∘ chart ∧
        MemLp (carrierWeightedFourier 1 U) 2 volume ∧
        lpNorm (carrierWeightedFourier 1 U) 2 volume ≤ C * B ∧
        MemLp err 2 volume ∧ N₂ err ≤ C * h * B := by
  obtain ⟨C, hC, hclose⟩ := uniform_physical_carrier_closure (c := c) (δ := δ)
    hp ho hP hg hP₀ hS hJ hK (hχ.of_le (by simp)) hχb hone hzero hL hlog hM hδ
  refine ⟨C, hC, ?_⟩
  intro b hb hbs hbj m V hm hmM hV hVM h B θ w hh hh₁ hB hw hwc hsup H f Z hθ hWB hf hZ hZB u err
  have hwf (x : CT) (hx : x.1 < 0) : w x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hs ↦ (not_le_of_gt hx) (hsup x hs)
  have hWlp := (scalarBracketFrequency_plancherel hw hwc).1
  have hW : lpNorm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) 2 volume ≤ B := by
    rw [← scalarL2Norm_eq_lpNorm hWlp.aestronglyMeasurable]
    exact hWB
  have he := hclose (b₀ := fun _ _ ↦ 0) (d := b) (fun _ ↦ contDiff_const) hb hbs
    (fun _ _ ↦ by simpa only [abs_zero] using hJ) hbj
    (h := h) (B := B) (θ := θ) (m := m) (W₀ := V) (w := w)
  dsimp only at he
  simp only [zero_add] at he
  obtain ⟨huc, _, _, _, _, herr, hmain, herror⟩ :=
    he hh hh₁ hB hθ hm hmM hV hVM hw hwc hwf hZ hW hZB hf
  have hH := contDiff_carrierScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hθc : ContDiff ℝ ∞ θ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ a).differentiableAt, ?_⟩
    rw [show deriv θ = fun a ↦ (H a)⁻¹ from funext fun a ↦ (hθ a).deriv]
    exact hH.inv (fun a ↦ (hHp a).ne')
  have hu : ContDiff ℝ ∞ u := (physical_carrier_amplitudes_smooth_support (c := c) (δ := δ)
    hP hg hH (fun a ↦ (hHp a).ne') hθc hb hw).1.1
  obtain ⟨U, hU, hSob, hSobB⟩ := exists_spacetime_lp_physicalCarrierLow hu huc hh hχ hzero
  obtain ⟨he, heB⟩ := scalarL2Norm_physical_carrier_reconstruction hχ hzero
    hH.continuous.measurable hHp ((oscillator_contDiff hP hg).2.continuous.comp hθc.continuous).measurable
    hw hwc hu huc herr
  refine ⟨U, hU, hSob, hSobB.trans ?_, he, heB.trans_le herror⟩
  exact (le_add_of_nonneg_left (add_nonneg lpNorm_nonneg (scalarL2Norm_nonneg _))).trans
    (by simpa only [add_assoc] using hmain)

/-- On the late test cylinder (Lemma 8.2) the global coefficient retraction does not change either
the residual or the carrier. The same Sobolev constant works for any graph satisfying the common
budgets. -/
theorem exists_uniform_graph_carrier_sobolev_of_bounds
    {t₀ η r R J M δ c : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hP₀ : P 0 ≠ 0)
    {χ : ℝ → ℝ} {K L : ℝ} (hK : 1 ≤ K) (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1) (hone : ∀ a ≤ K, χ a = 1)
    (hzero : ∀ a, 2 * K ≤ a → χ a = 0) (hL : 0 ≤ L)
    (hlog : ∀ a, |deriv χ a * a| ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {ψ V : ST → ℝ} {h B : ℝ} {w : CT → ℂ},
      0 < h → h ≤ 1 → 0 ≤ B → ContDiff ℝ ∞ w → HasCompactSupport w →
      (∀ x ∈ tsupport w, 0 ≤ x.1 ∧ t₀ + 2 * η < x.1) →
      let H := carrierScale h δ
      let θ := acousticFastPhase h δ
      let b₁ i (x : CT) := graphGlobalDrift t₀ η hr hrR ψ (F x) i
      let m₁ i j := graphGlobalMatrix t₀ η hr hrR ψ i j ∘ F
      let V₁ := graphGlobalPotential t₀ η hr hrR p ψ V H (P ∘ θ) ∘ F
      let b i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
      let f := graphBasicPhysicalOperator t₀ hr hrR p ψ V H (P ∘ θ) c w
      let Z := fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (scalarTimeWeight H (scalarTransport b w)) z
      (∀ i, ContDiff ℝ ∞ (b₁ i)) →
      (∀ i a, tsupport (b₁ i ∘ scalarSliceMap a) ⊆ tsupport (graphSourceCutoff hr hrR)) →
      (∀ i a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (b₁ i ∘ scalarSliceMap a) y‖ ≤ J) →
      (∀ i j, ContDiff ℝ ∞ (m₁ i j)) → (∀ i j x, |m₁ i j x| ≤ M) →
      ContDiff ℝ ∞ V₁ → (∀ x, |V₁ x| ≤ M) →
      adjointBracketNorm w ≤ B → N₂ f ≤ B → MemLp Z 2 volume → lpNorm Z 2 volume ≤ B →
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).1
      let err := fun x : CT ↦ w x - g (θ x.1) • physicalCarrierLow χ H u x
      ∃ U : L², (U : E₀ → ℂ) =ᵐ[volume] physicalCarrierLow χ H u ∘ chart ∧
        MemLp (carrierWeightedFourier 1 U) 2 volume ∧
        lpNorm (carrierWeightedFourier 1 U) 2 volume ≤ C * B ∧
        MemLp err 2 volume ∧ N₂ err ≤ C * h * B := by
  obtain ⟨C, hC, hreal⟩ := exists_uniform_physical_carrier_sobolev (c := c)
    (graph_source_cutoff_spec hr hrR).2.1 hJ hM hδ hp ho hP hg hP₀ hK hχ hχb hone hzero hL hlog
  refine ⟨C, hC, ?_⟩
  intro ψ V h B w hh hh₁ hB hw hwc hsup H θ b₁ m₁ V₁ b f Z hb hbs hbj hm hmM hV hVM hbr hf hZ hZB u err
  let O : Set CT := Ioi (t₀ + 2 * η) ×ˢ univ
  have hb' (i : Fin 3) : EqOn (b₁ i) (b i) O := by
    intro x hx
    rw [show b₁ i x = graphGlobalDrift t₀ η hr hrR ψ (F x) i from rfl, graph_global_drift_apply]
    exact graph_coefficient_time_extend_eq hη _ hx.1.le
  have hm' (i j : Fin 3) : EqOn (m₁ i j)
      (graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F) O :=
    fun _ hx ↦ graph_coefficient_time_extend_eq hη _ hx.1.le
  have hpot : EqOn (fun x : CT ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + V₁ x)
      (fun x ↦ graphTrialOscillatorPotential p H (P ∘ θ) (F x) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ V H (P ∘ θ) (F x)) O := by
    intro x hx
    have he : V₁ x = _ := graph_coefficient_time_extend_eq (z := F x) hη
      (graphAdjointExtendedPotential t₀ hr hrR p ψ V H (P ∘ θ)) hx.1.le
    simp only [he, graphTrialOscillatorPotential, Function.comp_apply, show (F x).1 = x.1 from rfl,
      div_eq_mul_inv, inv_pow, mul_comm ((H x.1 ^ 2)⁻¹)]
  obtain ⟨hD, hfe⟩ := scalar_adjoint_images_eq_of_eqOn_tsupport (isOpen_Ioi.prod isOpen_univ)
    (show tsupport w ⊆ O from fun x hx ↦ ⟨(hsup x hx).2, mem_univ _⟩) c hb' hm' hpot
  change _ = f at hfe
  have hZeq : (fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (scalarTimeWeight H (scalarTransport b₁ w)) z) = Z := by
    unfold Z
    rw [hD]
  have hu : (fun x ↦ (physicalCarrierAmplitudes p P g H θ b₁ c δ w x).1) = u := by
    simp only [u, physicalCarrierAmplitudes, hD]
  have hs := hreal hb hbs hbj hm hmM hV hVM hh hh₁ hB hw hwc (fun x hx ↦ (hsup x hx).1)
    (hasDerivAt_acoustic_fast_phase hh) hbr (hfe.symm ▸ hf) (hZeq.symm ▸ hZ) (hZeq.symm ▸ hZB)
  rw [hu] at hs
  exact hs

section TrialFamily

variable {E G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- The low amplitude `Π₀ u₁` in (8.5) is uniformly in spacetime `H¹` on the common smoothed trial
family. The graph, test, and time support are chosen after the threshold and the constant. -/
theorem exists_graph_trial_uniform_carrier_sobolev
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (Q : (E × ℝ) × ST →L[ℝ] Y) {Pwave : Y → ℝ} {wave : ℕ → Y → ℝ}
    {δ t₀ η r R w ε h₀ : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hw : 0 < w) (hε : 0 < ε) (hh₀ : 0 < h₀) (hδ : 0 ≤ δ)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C)
    (hreg : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hjets : ∀ i ∈ Finset.Icc 2 200, ∀ n ≤ 200, ∃ B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ n (wave i) x‖ ≤ B)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hP₀ : P 0 ≠ 0) (hangle : ∀ q : (E × ℝ) × ST, Pwave (Q q) = P q.1.2)
    {χ : ℝ → ℝ} {K₀ L₀ : ℝ} (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1) (hone : ∀ a, a ≤ K₀ → χ a = 1)
    (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0) (hL₀ : 0 ≤ L₀)
    (hlog : ∀ a, |deriv χ a * a| ≤ L₀) (c : ℝ) :
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Φ (h : ℝ) := graphTrialSmoothedProfile Q Pwave wave ∘ graphTrialClock rate h δ
    ∃ cap > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) (min h₀ cap),
      ∀ graph : RegularGraphTrial h δ t₀, graph.r = R → w ≤ graph.wMin → ε ≤ graph.ε →
      graph.ψ = ψ h → graph.V = Φ h →
      ∀ v : CT → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      (∀ x ∈ tsupport v, 0 ≤ x.1 ∧ t₀ + 2 * η < x.1) →
      let H := carrierScale h δ
      let θ := acousticFastPhase h δ
      let b i := graphAdjointExtendedDrift t₀ hr hrR (ψ h) i ∘ F
      let f := graphBasicPhysicalOperator t₀ hr hrR p (ψ h) (Φ h) H (P ∘ θ) c v
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ v x).1
      let A := adjointBracketNorm v + N₂ f
      let err := fun x : CT ↦ v x - g (θ x.1) • physicalCarrierLow χ H u x
      (∃ U : L², (U : E₀ → ℂ) =ᵐ[volume] physicalCarrierLow χ H u ∘ chart ∧
        MemLp (carrierWeightedFourier 1 U) 2 volume ∧
        lpNorm (carrierWeightedFourier 1 U) 2 volume ≤ C * A) ∧
        MemLp err 2 volume ∧ N₂ err ≤ C * h * A := by
  intro ψ Φ
  obtain ⟨a, ha, Cz, hCz, hcarrier⟩ := exists_graph_trial_uniform_physical_carrier_bounds
    rate L Q hη hr hrR hw hε hh₀ hδ hscale hf hbd hreg hjets hp ho hP hg hP₀ hangle
    hK₀ hχ hχb hone hzero hL₀ hlog c
  obtain ⟨D, hD, hmetric⟩ := exists_graph_trial_uniform_carrier_coefficient_bounds
    rate L hη hr hrR hw hε hscale hf hbd
  obtain ⟨M₀, hM₀, hgeom⟩ := exists_graph_trial_uniform_geometric_potential_bound rate L hr hrR hw hε hscale
    (fun i hi ↦ (hf i hi).of_le (by decide : ((3 : ℕ) : ℕ∞ω) ≤ ((103 : ℕ) : ℕ∞ω)))
    (fun i hi n hn ↦ hbd i hi n (hn.trans (by decide)))
  obtain ⟨Mwave, hMwave, hwave⟩ := exists_graph_trial_uniform_waveform_potential_bound
    rate Q hangle hreg hjets δ p
    (show 0 ≤ max 1 (smallHillEnergy p P g / oscillatorAlpha p) from zero_le_one.trans (le_max_left ..))
    (fun a ↦ (carrier_oscillator_bounds hp ho hP hg a).2)
  let M := D + M₀ + Mwave
  have hDM : D ≤ M := by dsimp only [M]; linarith only [hM₀, hMwave]
  obtain ⟨C, hC, hreal⟩ := exists_uniform_graph_carrier_sobolev_of_bounds (t₀ := t₀) (c := c)
    hη hr hrR (zero_le_one.trans hD) ((zero_le_one.trans hD).trans hDM) hδ
    hp ho hP hg hP₀ hK₀ hχ hχb hone hzero hL₀ hlog
  refine ⟨min a 1, lt_min ha zero_lt_one, C * (Cz + 1), by positivity, ?_⟩
  intro h hh graph hR hW hε' hψ hΦ v hv hvc hsup H θ b f u A err
  have hh₀' : h ∈ Ioo (0 : ℝ) h₀ := ⟨hh.1, hh.2.trans_le (min_le_left ..)⟩
  have hha : h ∈ Ioo (0 : ℝ) a := ⟨hh.1, hh.2.trans_le ((min_le_right ..).trans (min_le_left ..))⟩
  have hh₁ : h ≤ 1 := hh.2.le.trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨hb, hbs, hbj, _, _, hm, hmD⟩ := hmetric h hh₀' graph hR hW hε' hψ
  obtain ⟨_, ⟨hZ, hZB⟩, _⟩ := hcarrier h hha graph hR hW hε' hψ hΦ v hv hvc hsup
  let V₁ := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H (P ∘ θ)
  have hV₁ : ContDiff ℝ ∞ V₁ := by
    have hH := contDiff_carrierScale h δ
    have hHp (s : ℝ) : 0 < H s := mul_pos hh.1 (Real.exp_pos _)
    have hθ (s : ℝ) : HasDerivAt θ (H s)⁻¹ s := hasDerivAt_acoustic_fast_phase hh.1 s
    have hθc : ContDiff ℝ ∞ θ := by
      apply contDiff_infty_iff_deriv.mpr
      refine ⟨fun s ↦ (hθ s).differentiableAt, ?_⟩
      rw [show deriv θ = fun s ↦ (H s)⁻¹ from funext fun s ↦ (hθ s).deriv]
      exact hH.inv (fun s ↦ (hHp s).ne')
    have hψs := graph.phase_smooth
    have hVs := graph.trial_smooth
    rw [hR] at hψs hVs
    apply contDiff_graph_global_potential hη hr hrR p hψs hVs hH.contDiffOn
      ((oscillator_contDiff hP hg).1.comp hθc).contDiffOn (fun s _ ↦ (hHp s).ne')
    · intro z hz
      rw [← hR] at hz
      exact graph.slope_pos hz
    · intro z hz
      rw [← hR] at hz
      exact (sq_pos_of_pos graph.gap_pos).trans_le
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz))
  have hV₁M (z : ST) : |V₁ z| ≤ M := by
    let z' : ST := (graphCoefficientTime t₀ η z.1, z.2)
    have hz' : t₀ < z'.1 := lt_graph_coefficient_time hη z.1
    have hgeom' := hgeom h hh₀' graph hR hW hε' hψ p H (P ∘ θ) z' hz'
    have hcorr := hwave h hh.1 z' (hscale h hh₀' z'.1 hz') graph.ψ
    let a₁ := graphAdjointExtendedPotential t₀ hr hrR p graph.ψ ((P ∘ θ) ∘ Prod.fst) H (P ∘ θ) z'
    let d := graphAdjointExtendedPotential t₀ hr hrR p graph.ψ graph.V H (P ∘ θ) z'
    have he : |d - a₁| ≤ Mwave := by
      dsimp only [d, a₁]
      simp only [graphAdjointExtendedPotential, graphAdjointExtend, graphSourceExtend,
        ite_eq_left hz', sub_zero, zero_add, ← mul_sub, abs_mul]
      rw [hΦ]
      have hcut := (graph_source_cutoff_spec hr hrR).2.2.2.1 z'.2
      rw [abs_of_nonneg hcut.1]
      exact (mul_le_mul_of_nonneg_left hcorr hcut.1).trans (mul_le_of_le_one_left hMwave hcut.2)
    change |d| ≤ M
    rw [← sub_add_cancel d a₁]
    exact (abs_add_le _ _).trans ((add_le_add he (show |a₁| ≤ M₀ from hgeom')).trans
      (by dsimp only [M]; linarith only [hD]))
  let B := (Cz + 1) * A
  have hA : 0 ≤ A := add_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _)
  have hAB : A ≤ B := le_mul_of_one_le_left hA (by linarith only [hCz])
  have hbr := (le_add_of_nonneg_right (a := adjointBracketNorm v) (scalarL2Norm_nonneg f)).trans hAB
  have hfB : N₂ f ≤ B := (show N₂ f ≤ A from
    le_add_of_nonneg_left (show 0 ≤ adjointBracketNorm v from scalarL2Norm_nonneg _)).trans hAB
  have hZB' := hZB.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (add_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _)))
  obtain ⟨U, hU, hSob, hSobB, he, heB⟩ := hreal (ψ := graph.ψ) (V := graph.V)
    hh.1 hh₁ (hA.trans hAB) hv hvc hsup hb hbs hbj hm (fun i j x ↦ (hmD i j x).trans hDM)
    (hV₁.comp graphTrialProductChart.symm.contDiff) (fun x ↦ hV₁M (F x))
    hbr (by rw [hψ, hΦ]; exact hfB) hZ (by rw [hψ, hΦ] at hZB'; rw [hψ]; exact hZB')
  rw [hψ] at hU he heB
  exact ⟨⟨U, hU, hSob, hSobB.trans_eq (by dsimp only [B]; ring)⟩,
    he, heB.trans_eq (by dsimp only [B]; ring)⟩

end TrialFamily

section Realized

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- The displacement limit in Corollary 8.4(i) for normalized sequences on the realized graphs. The
compact-source pairing is the only additional estimate needed on a sequence with vanishing physical
residual. -/
theorem tendsto_graph_join_realized_basic_displacement
    {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η ρ c : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hρ : 0 < ρ) (hρr : ρ < r) (hw : 0 < w) (hε : 0 < ε)
    {h : ℕ → ℝ} (hh : ∀ n, h n ∈ Ioo (0 : ℝ) h₀) (ht : Tendsto h atTop (𝓝 0))
    {Ω : Set (Fin 3 → ℝ)} {v : ℕ → CT → ℂ}
    (hv : ∀ n, IsAdjointTest Ω (v n)) (hb : ∀ n, adjointBracketNorm (v n) = 1)
    (hsup : ∀ n x, x ∈ tsupport (v n) → t₀ + 2 * η < x.1)
    {C : ℝ} (hC : 0 ≤ C) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Pwave := P ∘ graphTrialBallFastAngle eW
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let ψ (k : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale k δ q.1), q)
    let Φ (k : ℝ) := graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate k δ
    let θ n := acousticFastPhase (h n) δ
    let residual n := N₂ (graphBasicPhysicalOperator t₀ hρ hρr p (ψ (h n)) (Φ (h n))
      (carrierScale (h n) δ) (P ∘ θ n) c (v n))
    Tendsto residual atTop (𝓝 0) →
    (∀ n (s : SchwartzMap E₀ ℂ), HasCompactSupport (s : E₀ → ℂ) →
      ‖∫ x : E₀, inner ℂ (v n (chart x)) (g (θ n (WithLp.ofLp x).1) • s x)‖ ≤
        C * (residual n + h n) * ‖carrierSchwartzWeightedFourier s‖) →
    Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0) := by
  intro L Q Pwave Bext Fext Uext ψ Φ θ residual hres hpair
  rcases hData with ⟨_, _, hP₀, _, hP, hg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hG103, hG103bd, hU200, hU200bd, _, _, hangle, _, _, ht₀, hh₀, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨χ, J, hχ, hJ, hχb, hχ₁, hχ₂, hχlog⟩ := graph_join_realized_carrier_cutoff
  obtain ⟨cap, hcap, D, hD, hreal⟩ := exists_graph_trial_uniform_carrier_sobolev
    rate L Q hη hρ hρr (half_pos hw) (half_pos hε) hh₀ hδ.le (fun k hk ↦ (hrealize k hk).2.1)
    hG103 hG103bd hU200 hU200bd hp ho hP hg hP₀.ne' hangle
    (K₀ := 1) le_rfl hχ hχb hχ₁ (by simpa using hχ₂) hJ hχlog c
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((ht.eventually_lt_const hcap).and
    (hres.eventually_lt_const zero_lt_one))
  let k (n : ℕ) := n + N
  have hk (n : ℕ) : N ≤ k n := Nat.le_add_left ..
  let u (n : ℕ) (x : CT) := (physicalCarrierAmplitudes p P g (carrierScale (h (k n)) δ)
    (θ (k n)) (fun i ↦ graphAdjointExtendedDrift t₀ hρ hρr (ψ (h (k n))) i ∘ F) c δ (v (k n)) x).1
  have hs (n : ℕ) := hN (k n) (hk n)
  have hbounds (n : ℕ) :
      (∃ U : L², (U : E₀ → ℂ) =ᵐ[volume] physicalCarrierLow χ (carrierScale (h (k n)) δ) (u n) ∘ chart ∧
        MemLp (carrierWeightedFourier 1 U) 2 volume ∧
        lpNorm (carrierWeightedFourier 1 U) 2 volume ≤ D * 2) ∧
      (let err := fun x : CT ↦ v (k n) x - g (θ (k n) x.1) •
        physicalCarrierLow χ (carrierScale (h (k n)) δ) (u n) x
       MemLp err 2 volume ∧ N₂ err ≤ (D * 2) * h (k n)) := by
    have hn := hh (k n)
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, hΦ, _⟩ := hrealize (h (k n)) hn
    obtain ⟨⟨U, hU, hSob, hSobB⟩, he, heB⟩ := hreal (h (k n))
      ⟨hn.1, lt_min hn.2 (hs n).1⟩ graph hrad hmin.ge hgap.ge hψ hΦ (v (k n))
      (hv (k n)).1 (hv (k n)).2.1 (fun x hx ↦
        ⟨(add_nonneg ht₀ (by positivity)).trans (hsup (k n) x hx).le, hsup (k n) x hx⟩)
    have hbudget : adjointBracketNorm (v (k n)) + residual (k n) ≤ 2 := by
      rw [hb]
      linarith only [(hs n).2]
    exact ⟨⟨U, hU, hSob, hSobB.trans (mul_le_mul_of_nonneg_left hbudget hD)⟩, he,
      heB.trans ((mul_le_mul_of_nonneg_left hbudget (mul_nonneg hD hn.1.le)).trans_eq (by ring))⟩
  choose U hU hSob hSobB using fun n ↦ (hbounds n).1
  apply (tendsto_add_atTop_iff_nat N).mp
  refine tendsto_graph_join_basic_displacement_of_compact_pairing (h := h ∘ k)
    (residual := residual ∘ k) (v := v ∘ k) (u := u) (m := fun n ↦ g ∘ θ (k n))
    (fun n ↦ (hh (k n)).1) ((tendsto_add_atTop_iff_nat N).mpr ht)
    (fun _ ↦ scalarL2Norm_nonneg _) ((tendsto_add_atTop_iff_nat N).mpr hres)
    (fun n ↦ hv (k n)) (fun n ↦ hb (k n)) (Real.sqrt_nonneg (smallHillEnergy p P g)) hC
    (fun n ↦ ((oscillator_contDiff hP hg).2.continuous.comp ?_).measurable)
    (fun n a ↦ (carrier_oscillator_bounds hp ho hP hg (θ (k n) a)).1)
    U hU hSob hSobB (fun n ↦ (hbounds n).2) (fun n s hs ↦ hpair (k n) s hs)
  exact continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_acoustic_fast_phase (δ := δ) (hh (k n)).1 a).continuousAt

/-- In step 1 of the proof of Theorem 5, with Corollary 8.4(i), failure of the real bracket estimate
produces normalized cylinder tests with vanishing displacement, provided the compact-source
projection estimate of Lemma 8.3 holds on those tests. -/
theorem exists_graph_join_realized_basic_obstruction_with_displacement
    {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {C : ℝ} (hC : 0 ≤ C) :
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
    let U := weightedLevelCompactTests (Ioi a ×ˢ Metric.closedBall (0 : Space) ρ)
    let residual (h : ℝ) (u : U) := N₂ (levelCoordinateTest (physicalLevelOperator (B h) (d h) (V h) c u))
    (¬ ∃ hBasic > (0 : ℝ), ∃ D > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, h < hBasic → ∀ u : U,
        adjointBracketNorm (levelCoordinateTest u) ≤ D * residual h u) →
    (∀ h ∈ Ioo (0 : ℝ) h₀, ∀ u : U, adjointBracketNorm (levelCoordinateTest u) = 1 →
      ∀ s : SchwartzMap E₀ ℂ, HasCompactSupport (s : E₀ → ℂ) →
        ‖∫ x : E₀, inner ℂ (levelCoordinateTest u (chart x))
          (g (acousticFastPhase h δ (WithLp.ofLp x).1) • s x)‖ ≤
          C * (residual h u + h) * ‖carrierSchwartzWeightedFourier s‖) →
    ∃ (h : ℕ → ℝ) (u : ℕ → U),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall (1 + 9 * (r - 1) / 10)) (levelCoordinateTest (u n))) ∧
      Tendsto h atTop (𝓝 0) ∧ Tendsto (fun n ↦ residual (h n) (u n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ N₂ (levelCoordinateTest (u n))) atTop (𝓝 0) := by
  intro L Q Pwave Bext Fext Uext ψ Φ r₀ hr₀ hr₀r B d W V a ρ c U residual hfail hpair
  obtain ⟨h, u, _, _, hs, ht, _, hres, _⟩ := exists_graph_join_realized_basic_carrier_obstruction
    hp ho rate eG eW base hData hδ hη hr hw hε hfail
  refine ⟨h, u, hs, ht, hres, ?_⟩
  have hsup (n : ℕ) (x : CT) (hx : x ∈ tsupport (levelCoordinateTest (u n))) : a < x.1 :=
    ((u n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (u n) hx)).1
  obtain ⟨_, _, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hr₀ hr₀r hw hε
  have himage (n : ℕ) : graphBasicPhysicalOperator t₀ hr₀ hr₀r p (ψ (h n)) (Φ (h n))
      (carrierScale (h n) δ) (P ∘ acousticFastPhase (h n) δ) c (levelCoordinateTest (u n)) =
      levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n)) (V (h n)) c (u n)) := by
    have hc := hcoeff (h n) (hs n).1
    exact (graph_join_realized_carrier_image (c := c) hη (hs n).1.1 hδ.ne' hr₀ hr₀r
      p (ψ (h n)) (Φ (h n)) P (hsup n)).trans
      (graph_join_realized_coordinate_operator hc.2.1 hc.2.2 (u n).property.1 c)
  have he := tendsto_graph_join_realized_basic_displacement (c := c)
    hp ho rate eG eW base hData hδ hη hr₀ hr₀r hw hε (fun n ↦ (hs n).1) ht
    (fun n ↦ (hs n).2.2) (fun n ↦ (hs n).2.1) hsup hC
  let res (n : ℕ) := N₂ (graphBasicPhysicalOperator t₀ hr₀ hr₀r p (ψ (h n)) (Φ (h n))
    (carrierScale (h n) δ) (P ∘ acousticFastPhase (h n) δ) c (levelCoordinateTest (u n)))
  have hres_eq (n : ℕ) : res n = residual (h n) (u n) := congrArg N₂ (himage n)
  refine he (show Tendsto res atTop (𝓝 0) from ?_) (fun n s hsc ↦ ?_)
  · rw [show res = (fun n ↦ residual (h n) (u n)) from funext hres_eq]
    exact hres
  · change _ ≤ C * (res n + h n) * _
    rw [hres_eq]
    exact hpair (h n) (hs n).1 (u n) (hs n).2.1 s hsc

end Realized

end

end NLW
