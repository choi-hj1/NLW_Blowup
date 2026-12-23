module

public import NLW.Acoustic.FinalAssemblyData
import NLW.Acoustic.FinalAssemblyLow
import NLW.Acoustic.VanishCloseLowActualFailureStatement
public import NLW.Acoustic.GraphJoinFourInputs
import NLW.Acoustic.FinalAssemblyLine
import NLW.Acoustic.FinalAssemblySolver
import NLW.Acoustic.VanishCloseAssembleFaceEndpoint
import NLW.Acoustic.VanishCloseOrderedEndpoint
import NLW.Acoustic.OddExponentParameter
import NLW.Radial.DirectionalLinearExists
import all NLW.Acoustic.GraphJoinSuppliedEndpoint
import all NLW.Acoustic.ShiftedSolvesActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite-time blowup from the data of the final assembly

All sections. Under the hypothesis `FinalAssemblyStatement`, the hypotheses of
`exists_finite_time_blowup_of_four_inputs` are obtained for all small `ε` and every odd exponent `p`
within one of `oddExponentParameter ℓ ε`; for such a pair one base family and one bound for the
damping serve all four inputs. The inputs have the numbers 1 to 4 of `GraphJoinFourInputs`. Every
sufficiently large odd `p` is equal to `oddExponentParameter ℓ ε` for a small `ε`
(`exists_threshold_oddExponentParameter_eq`), so the conclusion holds for all these `p`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))

attribute [local instance] FinalAssemblySeed.topology FinalAssemblySeed.measurable
  FinalAssemblySeed.opens FinalAssemblySeed.openPos

/-- **Blowup data for the given exponent from the four inputs.** The same hypotheses as in
`exists_finite_time_blowup_of_four_inputs`, for an odd `p` with
`gapFreeEllipticPlateauBlowupThreshold ≤ p`. The data and the solution are obtained for this `p`,
while the conclusion of that theorem states that some exponent exists. The proof is that of
`exists_finite_time_blowup_of_limit_measures_family_gap_free` with the constant identity metric. -/
private theorem exists_blowup_data_of_four_inputs {p : ℕ} (ho : Odd p)
    (hp : gapFreeEllipticPlateauBlowupThreshold ≤ p) (rate : Angles)
    {L₁ L₂ R ε η : ℝ} (base : ℝ → Slow → ℝ) (hR : 1 < R) (hη : 0 < η)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hinv : GraphCarrierTimeLineRightInverse (2 / ((p : ℝ) - 1)) (conditionalBlowupRadius R)
      (fun _ z ↦ base 0 (z.1 • rate, z.2)))
    (hsmall : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁,
      GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ) ∧
      GraphJoinShiftedSolves p rate L₁ L₂ δ R (base δ) ∧
      GraphJoinPlateauLimitMeasuresVanish p rate conditionalBlowupSlowEquiv
        conditionalBlowupWaveEquiv L₁ L₂ δ (one_lt_conditionalBlowupRadius hR) R ε (base δ)
        η (fun _ ↦ ContinuousLinearMap.id ℝ Space)) :
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M δ : ℝ, 0 < δ →
        ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) := by
  have hr := one_lt_conditionalBlowupRadius hR
  have hrR := conditionalBlowupRadius_lt hR
  obtain ⟨δcap, hδcap, hclose⟩ := exists_graph_join_plateau_endpoint_clauses_of_family_inverse
    ho (seven_le_gapFreeEllipticPlateauBlowupThreshold.trans hp) rate conditionalBlowupSlowEquiv
    conditionalBlowupWaveEquiv hr (graphCarrierTimeLineRightInverse_family_of_base_zero hlim hinv)
  obtain ⟨δ₁, hδ₁, hall⟩ := hsmall
  obtain ⟨hA, hB, hvan⟩ := hall (min δcap δ₁) ⟨lt_min hδcap hδ₁, min_le_right _ _⟩
  have hδ : min δcap δ₁ ∈ Ioc 0 δcap := ⟨lt_min hδcap hδ₁, min_le_left _ _⟩
  generalize min δcap δ₁ = δ at hA hB hvan hδ
  obtain ⟨h₁, h₂, hδ', _, hε, hb, hper, hmarg, heq⟩ := hA
  have hb₁ : ContDiff ℝ 1 (base δ) :=
    hb.of_le (by exact_mod_cast (by omega : 1 ≤ trialWaveBallOrder 2 + 3))
  obtain ⟨M, hM⟩ := exists_graph_join_base_slope_upper rate hb₁ h₁ h₂ (zero_lt_one.trans hR)
    (hper (L₁, 0) (by simp)) (hper (0, L₂) (by simp))
  have hbase (θ : Angles) (z : ℝ × Space) (hz : z ∈ Ioi (0 : ℝ) ×ˢ ball (0 : Space)
      (conditionalBlowupRadius R)) :
      (let u := gradient (fun y ↦ base δ (θ, y)) z.2
       ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
      1 / 2 ≤ phaseGraphSlope 1
        (fun x : ℝ × Space ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ∧
      phaseGraphSlope 1 (fun x : ℝ × Space ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ≤ M := by
    have hy := ball_subset_ball hrR.le hz.2
    rw [graph_join_centered_slope rate θ (base δ) (hb₁.differentiable one_ne_zero)]
    exact ⟨(hmarg θ z.2 hy).1, (hmarg θ z.2 hy).2, hM θ z.2 (ball_subset_closedBall hy)⟩
  have hAt := graphJoinEllipticSparsePlateauEstimatesAt_of_limit_measures (εwidth := 1)
    ho rate hr hrR.le hε hη zero_lt_one contDiff_const (fun _ _ _ x ↦ by
      rw [one_mul, ContinuousLinearMap.id_apply]
      exact (real_inner_self_eq_norm_sq x).ge) hδ hclose hbase hvan
  exact (Classical.choose_spec
    (exists_forward_blowup_of_periodic_graph_base_elliptic_sparse_punctured
      (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6)))).2 ho hp rate
    conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv h₁ h₂ hδ' hr hrR hε (base δ) hb hper
    hmarg heq hB η 1 M hη zero_lt_one hM hAt

/-- **Finite-time blowup from the data of the final assembly.** The conclusion is the statement of
`exists_finite_time_blowup_of_large_odd`: there is `p₀` such that for every odd `p ≥ p₀` there are
smooth compactly supported data whose solution blows up in finite time. The hypothesis `h` contains
the hypotheses on the seed, the comparisons, the linearizations and the phase, with the order of all
parameters. This theorem is conditional on it; `FinalComposeMain` (`finalAssemblyStageStatement`)
proves what is needed for it. The limits of the low system for the sequences of the realized trial
(Input 4) are theorems of the library (`finalAssemblyFailureStatement`). The
directional version of Proposition `linear` which Input 3 uses is a theorem of the
library (`directionalJoinedLinearStatement`). -/
theorem exists_finite_time_blowup_of_finalAssembly {cW C : ℝ} (hcW : 0 ≤ cW) (hC : 1 ≤ C)
    (o : FinalAssemblyOrders) (h : FinalAssemblyStatement cW C o) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → Odd p →
      ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
        ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
        0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
        (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
          T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
          ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
        (∀ M δ : ℝ, 0 < δ →
          ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) := by
  -- The numerical constants of the paths.
  obtain ⟨Cβ, hCβ, M₁, Cp, hM₁, hCp, hvanish⟩ :=
    eventually_graphJoinPlateauLimitMeasuresVanish_of_assembleInputs
  obtain ⟨M₂, C₂, p₀, hseq⟩ := finalAssemblySequenceStatement_of_failure
    finalAssemblyFailureStatement
  let Mp := max M₁ M₂
  let C₀ := max Cp C₂
  have hMp : 0 < Mp := (by norm_num : (0 : ℝ) < 10 ^ 8).trans_le (hM₁.trans (le_max_left _ _))
  have hC₀ : 0 ≤ C₀ := (by norm_num : (0 : ℝ) ≤ 4 / 3).trans (hCp.trans (le_max_left _ _))
  obtain ⟨η₀, hη₀, hgeom⟩ :=
    exists_eventually_finalAssembly_geometry o.three_le_jets hC hC₀ hMp hCβ.le
  -- The exponents and thresholds of the linear theory.
  obtain ⟨Bl, Nl, hline⟩ := exists_timeLineRightInverse_of_directionalStatement
    (directionalJoinedLinearStatement (by norm_num : 19 ≤ 40) hcW)
  obtain ⟨c, Br₀, c'', Bs, N₀min, Nmin, hBr, hinputs⟩ := exists_eventually_finalAssembly_inputs
    o.le_mid o.mid_le o.shifted_le o.M_le hcW o.loss (Bl + o.extra)
  -- The angular construction, the scale and the constants.
  obtain ⟨d, hd, h⟩ := h c Br₀ c'' Bs Bl N₀min (max (max Nmin Nl) 1) hBr η₀ hη₀
  obtain ⟨Λ₀, -, hgeom⟩ := hgeom d hd
  obtain ⟨Λ, hΛ, N₀, hN₀, N, hN, ℓ, hℓ, k, hηs, h⟩ := h Λ₀
  have hN₁ : Nmin ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN₂ : Nl ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN₃ : 0 < N := (le_max_right _ _).trans hN
  obtain ⟨N₁, N₂, N₃, hinputs⟩ := hinputs N₀ hN₀ N hN₁ ℓ hℓ k.net o.twelve_le o.core_le o.seed_le
    o.readout_le (M₁ := k.M₁) (A₀ := k.A₀) k.C₁_pos k.C₂_pos k.μ₁_pos k.μ₂_pos k.one_le_R₀ k.R₀_lt
    k.one_le_e k.N₄ k.Hg_nonneg one_pos one_pos k.c₃_pos k.T_nonneg k.cb_pos k.Cb_nonneg
  obtain ⟨Br, hBr', w, h⟩ := h N₁ N₂ N₃
  -- The range of the small parameter, and the small parameter of a given large odd exponent.
  have hev := ((h.and (hinputs Br hBr' w)).and (hline N hN₂ w ℓ hℓ)).and
    (((hgeom Λ hΛ k.cs k.cs_pos k.Cz k.Cz_nonneg k.ηs k.ηs_nonneg hηs 1 ℓ zero_le_one hℓ).and
      (hvanish (le_max_left _ _ : M₁ ≤ Mp) (le_max_left _ _ : Cp ≤ C₀) hℓ)).and
        ((eventually_exists_finalAssembly_params hℓ).and (finalAssembly_eventually_exists_odd hℓ
          (max (max gapFreeEllipticPlateauBlowupThreshold p₀) 201))))
  obtain ⟨ε₀, hε₀, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  obtain ⟨P₀, hP₀⟩ := exists_threshold_oddExponentParameter_eq hℓ hε₀
  refine ⟨P₀, fun p hp hodd ↦ ?_⟩
  obtain ⟨-, ε, hε, hpε, -⟩ := hP₀ p hp hodd
  have hround : |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 := by
    rw [hpε, sub_self, abs_zero]
    exact zero_le_one
  obtain ⟨⟨⟨h, hinputs⟩, hline⟩, ⟨hgeom, hvanish⟩, hparams, -, hthr⟩ := hev hε
  obtain ⟨hp5, hpT⟩ := hthr p hodd hround
  obtain ⟨g, hg, hq⟩ := hparams p hodd hround
  obtain ⟨q, rfl, rfl, hα, hv, hΩ, hqN⟩ := hq ((2 * Real.pi)⁻¹ • angularTime N) N₀
  -- The data at these parameters.
  obtain ⟨s, Φ, h⟩ := h p hodd hround g hg q rfl rfl hα hqN hv hΩ
  obtain ⟨cap, hcap, hth, hinputs⟩ := hinputs p hodd hround g hg q rfl rfl hα hqN s.P₁ s.wave s.center
    s.trialOp s.dampingOp s.source s.chirp s.Md s.lip s.bound s.trial s.source_le
  obtain ⟨rd, hrd, hrds, hrdb, hinputs⟩ := hinputs s.low s.P s.low_ge s.low_lt s.approx_smooth
    s.approx_periodic s.approx_jet s.space s.measure Φ
  obtain ⟨r⟩ := h cap hcap hth rd hrd hrds hrdb
  obtain ⟨capf, fb, Gc, hR, hlim, ⟨εb, hεb, δ₂, hδ₂, hsmall⟩, hfam, hpass⟩ :=
    hinputs r.slots r.comparison r.basis r.identity
  have hlow : 0 < s.low := (by norm_num : (0 : ℝ) < 9 / 10).trans_le s.low_ge
  have hbase : ∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
      GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ (fullConeSimilarityRadius q.α q.L) η
        (seedDampingBase q.α q.L q.K q.ε g fb Gc δ) :=
    ⟨εb, hεb, δ₂, hδ₂, fun δ hδ ↦ (hsmall δ hδ).1⟩
  obtain ⟨hrate, hirr⟩ := rate_irrational hN₃ q.eps_pos hΩ
  have hrate₀ : q.Ω.1 ≠ 0 := fun h0 ↦ hrate (by
    change q.ε⁻¹ * q.Ω.1 = 0
    rw [h0, mul_zero])
  have hp₁ : 1 < p := lt_trans (by norm_num) hp5
  have hm : 44 ≤ o.m := le_trans (le_trans (by
    unfold trialPhaseBallOrder trialWaveBallOrder
    omega) o.shifted_le) o.M_le
  -- Input 3 of `GraphJoinFourInputs`.
  have hinv := hfam.timeLineRightInverse hp₁ hα hrate hirr hlow hlim hbase r.transverse_ne
    (hline p hodd hround q rfl rfl hα s.P₁ (s.wave.finalAssembly_of_le hm)) r.line
  -- Input 4 of `GraphJoinFourInputs`.
  have hΩ₁ : ‖q.Ω‖ ≤ 1 := by
    have hv := finalAssembly_velocity_le N
    rw [← hΩ] at hv
    exact max_le hv.1 hv.2
  obtain ⟨δ₃, hδ₃, hphase⟩ := r.phase capf fb Gc hfam hlim hbase hpass
  obtain ⟨δ₄, hδ₄, hsequences⟩ := hseq (le_max_right _ _ : M₂ ≤ Mp) (le_max_right _ _ : C₂ ≤ C₀) hCβ p hodd
    (((le_max_right _ _).trans (le_max_left _ _)).trans hpT) (q.ε⁻¹ • q.Ω) hrate hR hεb _ hlim
    ⟨δ₂, hδ₂, fun δ hδ ↦ (hsmall δ hδ).1⟩
  have hα₁ : 2 / ((p : ℝ) - 1) ≤ 1 / 100 := by
    have h₁ : (201 : ℝ) ≤ p := by exact_mod_cast (le_max_right _ _).trans hpT
    rw [div_le_div_iff₀ (by linarith only [h₁]) (by norm_num)]
    linarith only [h₁]
  have hEll : ∀ y ∈ weylPhaseTorus, ∀ (_ : Space) (x : Space),
      1 * ‖x‖ ^ 2 ≤ inner ℝ x (ContinuousLinearMap.id ℝ Space x) := fun _ _ _ x ↦ by
    rw [one_mul, ContinuousLinearMap.id_apply]
    exact (real_inner_self_eq_norm_sq x).ge
  replace hgeom := hgeom p hodd hround
  replace hvanish := hvanish p hodd hround
  rw [← hα] at hgeom hvanish hg
  let δ₅ := min (min δ₂ δ₃) (min δ₄ (min capf 1))
  have hδ₅ : 0 < δ₅ :=
    lt_min (lt_min hδ₂ hδ₃) (lt_min hδ₄ (lt_min hfam.cap_pos one_pos))
  have hassemble : ∀ δ ∈ Ioc 0 δ₅, VanishCloseAssembleInputs Mp C₀ Cβ p (q.ε⁻¹ • q.Ω)
      conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv 1 1 δ (one_lt_conditionalBlowupRadius hR)
      (conditionalBlowupRadius_lt hR).le εb (seedDampingBase q.α q.L q.K q.ε g fb Gc δ) 1
      (fun _ ↦ ContinuousLinearMap.id ℝ Space) := by
    intro δ hδ
    have h₂ : δ ∈ Ioc 0 δ₂ := ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have h₃ : δ ∈ Ioc 0 δ₃ := ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    have h₄ : δ ∈ Ioc 0 δ₄ := ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have h₅ : δ ≤ min capf 1 := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact vanishCloseAssembleInputs_of_sequences hp₁ hodd
      ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans (three_quarters_le_graphTrialDensityRate_add hδ.1.le hα₁))
      one_pos one_pos contDiff_const hEll (hsmall δ h₂).1
      (hgeom q.Ω hΩ₁ hrate₀ hg (hphase δ h₃)
        (hfam.matching δ ⟨hδ.1.le, h₅.trans (min_le_left _ _)⟩) hδ.1.le (h₅.trans (min_le_right _ _))
          hR (hsmall δ h₂).1) (hsequences δ h₄)
  obtain ⟨δ₆, hδ₆, hmeasures⟩ := hvanish hR q.Ω 1 1 (seedDampingBase q.α q.L q.K q.ε g fb Gc) εb 1 hεb
    one_pos (fun _ ↦ ContinuousLinearMap.id ℝ Space) 1 one_pos contDiff_const hEll ⟨δ₅, hδ₅, hassemble⟩
  exact exists_blowup_data_of_four_inputs hodd (((le_max_left _ _).trans (le_max_left _ _)).trans hpT) (q.ε⁻¹ • q.Ω)
    (seedDampingBase q.α q.L q.K q.ε g fb Gc) hR one_pos hlim
    (by rw [← hα]; exact hinv)
    ⟨min δ₂ δ₆, lt_min hδ₂ hδ₆, fun δ hδ ↦
      ⟨(hsmall δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩).1,
        (hsmall δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩).2,
        hmeasures δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩⟩⟩

end NLW
