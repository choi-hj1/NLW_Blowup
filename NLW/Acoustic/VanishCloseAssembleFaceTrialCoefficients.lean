module

public import NLW.Acoustic.VanishCloseAssembleFaceSequence
public import NLW.Acoustic.VanishCloseFixedRowsTrial

import NLW.Acoustic.GraphCoefficientTimeExtension
import NLW.Acoustic.GraphTrialUniformMetric
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The coefficients of the realized trial for the transport identity

Corollary 6.7, (8.12) and Section 8.11: the physical coefficients of the realized trial are the
limiting symbols at the radius `√h`, where `h` is the scale of the paper, and the torus phase. At
times shifted by `s n`, on the late tail, the drift and the metric converge with eight position
derivatives, and the drift has nine uniform position derivatives.

* `assembleCoefficients_trial`: the hypotheses `AssembleCoefficients`.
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

private theorem jet_comp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : F →L[ℝ] ℝ)
    (hℓ : ‖ℓ‖ ≤ 1) {f : Space → F} {m : ℕ} (hf : ContDiff ℝ m f) (y : Space) :
    ‖iteratedFDeriv ℝ m (fun y ↦ ℓ (f y)) y‖ ≤ ‖iteratedFDeriv ℝ m f y‖ :=
  (ℓ.norm_iteratedFDeriv_comp_left hf.contDiffAt le_rfl).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ)

private theorem norm_proj_le (i : Fin 3) : ‖(EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact PiLp.norm_apply_le x i

/-- The entry `(A eⱼ)ᵢ` of a matrix. -/
private def entry (i j : Fin 3) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single j (1 : ℝ)))

private theorem norm_entry_le (i j : Fin 3) : ‖entry i j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    rw [one_mul]
    refine (PiLp.norm_apply_le (T (EuclideanSpace.single j (1 : ℝ))) i).trans ((T.le_opNorm _).trans
      (le_of_eq ?_))
    simp

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {rate : ℝ × ℝ} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ}
  {L₁ L₂ δ a₁ r R ε w M : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
  {t₀ h₀ b μ q : ℝ} (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R)
  (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
  (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r R ε w M P g corr wave
    t₀ h₀ b μ) (Rad : ℝ)

/-- (8.12): the coefficients of the realized trial, at times shifted by `s n`, converge to the
symbols of the trial when the scales `h n * exp (-δ * s n)` at the shifted origin tend to zero. The
times are those of the late tail. -/
theorem assembleCoefficients_trial (hw : 0 < w) {η : ℝ} (hη : 0 < η) {h s : ℕ → ℝ}
    (hh : ∀ n, h n ∈ Ioo (0 : ℝ) h₀)
    (hk : Tendsto (fun n ↦ carrierScale (h n) δ (s n)) atTop (𝓝 0)) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    (∀ n i, ContDiff ℝ ∞ fun z ↦ graphGlobalDrift t₀ η hq hqr (ψ (h n)) z i) →
    (∀ n i j, ContDiff ℝ ∞ (graphGlobalMatrix t₀ η hq hqr (ψ (h n)) i j)) →
    AssembleCoefficients (graphJoinTrialSymbols hq hqr hrR hA hData Rad) r
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n))
      (fun n ↦ {t | 0 ≤ t ∧ t₀ + 2 * η ≤ t + s n})
      (fun n i x ↦ graphGlobalDrift t₀ η hq hqr (ψ (h n))
        (levelPhysicalCoordinates (adjointTimeRebase (s n) x)) i)
      (fun n i j x ↦ graphGlobalMatrix t₀ η hq hqr (ψ (h n)) i j
        (levelPhysicalCoordinates (adjointTimeRebase (s n) x))) := by
  intro ψ hBs hds
  let L := graphJoinTrialSymbols hq hqr hrR hA hData Rad
  have hsm := contDiff_fixedRows_trial hq hqr hrR hA hData Rad
  have hδ : 0 < δ := hA.2.2.1
  have hε : 0 < ε := hA.2.2.2.2.1
  have hchart : ContDiff ℝ 8 fun x : ℝ × (WeylPhaseAmbient × Space) ↦
      ((x.1, graphJoinChartPhase x.2.1, x.2.2) : ℝ × (TorusPhase × Space)) :=
    contDiff_fst.prodMk ((graphJoinChartPhaseCLM.contDiff.comp contDiff_snd.fst).prodMk
      contDiff_snd.snd)
  have hkp (n : ℕ) : 0 < carrierScale (h n) δ (s n) := mul_pos (hh n).1 (Real.exp_pos _)
  have hle (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
      acousticScale (h n) δ (t + s n) ≤ carrierScale (h n) δ (s n) := by
    rw [acousticScale_add_fixedRows, carrierScale.eq_def (carrierScale (h n) δ (s n))]
    exact mul_le_of_le_one_right (hkp n).le
      (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hδ.le ht]))
  have hshift (n : ℕ) : ContDiff ℝ ∞ fun x : CT ↦
      levelPhysicalCoordinates (adjointTimeRebase (s n) x) :=
    levelPhysicalCoordinates.contDiff.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hphase (n : ℕ) (t : ℝ) : graphJoinLargeRebasedPhase rate L₁ L₂ 0 (t + s n) =
      graphJoinLargeRebasedPhase rate L₁ L₂ (s n) t := by
    unfold graphJoinLargeRebasedPhase
    rw [add_zero]
  have hphys (n : ℕ) (t : ℝ) (ht : t₀ + 2 * η ≤ t + s n) (y : Space) :=
    graphJoinTrialSymbols_eq_physical hq hqr hrR hA hData Rad hw hη (hh n) (z := (t + s n, y)) ht
  have hout (z : ST) (hz : r ≤ ‖z.2‖) : z.2 ∉ tsupport (graphSourceCutoff hq hqr) := fun hx ↦
    (mem_ball_zero_iff.mp ((graph_source_cutoff_spec hq hqr).2.2.1 hx)).not_ge hz
  -- the radius of the symbols tends to zero
  have hrad {d : ℝ} (hd : 0 < d) : ∀ᶠ n in atTop, ∀ t, 0 ≤ t →
      √(acousticScale (h n) δ (t + s n)) ∈ Icc 0 d := by
    filter_upwards [hk.eventually_le_const (pow_pos hd 2)] with n hn t ht
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨hd.le, (hle n ht).trans hn⟩⟩
  have hT (n : ℕ) (t : ℝ) := graph_join_large_rebased_phase_mem rate L₁ L₂ (s n) t
  have jB := (exists_fixedRows_family_jets (k := 8) (hsm.2.comp hchart) (r := r) (c := (0 : Space))
    fun ρ x y hy ↦ (graphJoinTrialSymbols_exterior hq hqr hrR hA hData Rad ρ _
      fun h ↦ (mem_ball_zero_iff.mp h).not_ge hy).2).2
  have jb := (exists_fixedRows_family_jets (k := 8) (hsm.1.comp hchart) (r := r)
    (c := ContinuousLinearMap.id ℝ Space) fun ρ x y hy ↦
      (graphJoinTrialSymbols_exterior hq hqr hrR hA hData Rad ρ _
        fun h ↦ (mem_ball_zero_iff.mp h).not_ge hy).1).2
  -- the symbols at fixed radius and phase
  have hpt (ρ : ℝ) (x : WeylPhaseAmbient) : ContDiff ℝ 8 fun y : Space ↦
      ((ρ, graphJoinChartPhase x, y) : ℝ × (TorusPhase × Space)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  -- the uniform derivatives of the drift
  have hjets : ∃ K : ℝ, ∀ n, ∀ m ≤ 9, ∀ a y,
      ‖iteratedFDeriv ℝ m (fun y ↦ graphGlobalDrift t₀ η hq hqr (ψ (h n)) (a, y)) y‖ ≤ K ∧
        ContDiff ℝ ∞ fun y ↦ graphGlobalDrift t₀ η hq hqr (ψ (h n)) (a, y) := by
    have hData' := hData
    rcases hData' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hrealize⟩
    have hscale (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) h₀) := (hrealize h hh).2.1
    obtain ⟨_, _, K, _, hmet⟩ := exists_graph_trial_uniform_metric_bounds rate (graphTrialBallGraphChart eG)
      hη hq hqr (half_pos hw) (half_pos hε) hscale hG103 hG103bd
    refine ⟨K, fun n m hm a y ↦ ?_⟩
    obtain ⟨_, _, graph, hr', hgap, hmin, _, _, _, _, hψ, _, _⟩ := hrealize (h n) (hh n)
    have hm' := hmet (h n) (hh n) graph hr' hmin.ge hgap.ge hψ
    have hψeq : graph.ψ = ψ (h n) := hψ
    rw [hψeq] at hm'
    exact ⟨hm'.2.2.2.2.2.2.1 m (hm.trans (by norm_num)) a y,
      hm'.1.comp (contDiff_const.prodMk contDiff_id)⟩
  obtain ⟨K, hK⟩ := hjets
  exact
    { symbol_drift := hsm.2
      symbol_metric := hsm.1
      drift_smooth := fun n i ↦ (hBs n i).comp (hshift n)
      metric_smooth := fun n i j ↦ (hds n i j).comp (hshift n)
      metric_symm := fun n i j ↦ funext fun x ↦ graph_global_matrix_symm hq hqr (ψ (h n)) i j _
      drift_exterior := fun n i a y hy ↦ by
        have h₁ := (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hq hqr p (ψ (h n))
          (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (z := (a + s n, y)) (hout _ hy)).1
        exact congrArg (fun v : Space ↦ v i) h₁
      metric_exterior := fun n i j a y hy ↦
        (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hq hqr p (ψ (h n))
          (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (z := (a + s n, y)) (hout _ hy)).2.1 i j
      drift_jets := ⟨K, fun n i a _ m hm y ↦ by
        obtain ⟨h₁, h₂⟩ := hK n m hm (a + s n) y
        exact (jet_comp_le _ (norm_proj_le i) (h₂.of_le (by exact_mod_cast le_top)) y).trans h₁⟩
      drift_tendsto := fun e he ↦ by
        obtain ⟨d, hd, hj⟩ := jB e he
        filter_upwards [hrad hd] with n hn t ht i m hm y
        have hm' : (m : ℕ∞ω) ≤ 8 := by exact_mod_cast hm
        let ρ := √(acousticScale (h n) δ (t + s n))
        let x := graphJoinLargeRebasedPhase rate L₁ L₂ (s n) t
        let f (y : Space) : Space := L.B (ρ, graphJoinChartPhase x, y) - L.B (0, graphJoinChartPhase x, y)
        have hf : ContDiff ℝ m f :=
          ((hsm.2.comp (hpt ρ x)).sub (hsm.2.comp (hpt 0 x))).of_le hm'
        have e₁ : (fun y : Space ↦ graphGlobalDrift t₀ η hq hqr (ψ (h n)) (levelPhysicalCoordinates
            (adjointTimeRebase (s n) (scalarSliceMap t y))) i - L.B (L.p₀, graphJoinChartPhase x, y) i) =
              fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ) (f y) := by
          funext y
          have h₁ := (hphys n t ht.2 y).1
          dsimp only at h₁
          rw [hphase] at h₁
          exact congrArg (· - L.B (0, graphJoinChartPhase x, y) i)
            (congrArg (fun v : Space ↦ v i) h₁).symm
        change ‖iteratedFDeriv ℝ m (fun y : Space ↦ graphGlobalDrift t₀ η hq hqr (ψ (h n))
          (levelPhysicalCoordinates (adjointTimeRebase (s n) (scalarSliceMap t y))) i -
            L.B (L.p₀, graphJoinChartPhase x, y) i) y‖ ≤ e
        rw [e₁]
        exact (jet_comp_le _ (norm_proj_le i) hf y).trans (hj ρ (hn t ht.1) x (hT n t) m hm y)
      metric_tendsto := fun e he ↦ by
        obtain ⟨d, hd, hj⟩ := jb e he
        filter_upwards [hrad hd] with n hn t ht i j m hm y
        have hm' : (m : ℕ∞ω) ≤ 8 := by exact_mod_cast hm
        let ρ := √(acousticScale (h n) δ (t + s n))
        let x := graphJoinLargeRebasedPhase rate L₁ L₂ (s n) t
        let f (y : Space) : Space →L[ℝ] Space :=
          L.b (ρ, graphJoinChartPhase x, y) - L.b (0, graphJoinChartPhase x, y)
        have hf : ContDiff ℝ m f :=
          ((hsm.1.comp (hpt ρ x)).sub (hsm.1.comp (hpt 0 x))).of_le hm'
        have e₁ : (fun y : Space ↦ graphGlobalMatrix t₀ η hq hqr (ψ (h n)) i j (levelPhysicalCoordinates
            (adjointTimeRebase (s n) (scalarSliceMap t y))) -
              L.b (L.p₀, graphJoinChartPhase x, y) (EuclideanSpace.single j 1) i) =
              fun y ↦ entry i j (f y) := by
          funext y
          have h₁ := (hphys n t ht.2 y).2
          dsimp only at h₁
          rw [hphase] at h₁
          have h₂ : graphGlobalMatrix t₀ η hq hqr (ψ (h n)) i j (t + s n, y) =
              L.b (ρ, graphJoinChartPhase x, y) (EuclideanSpace.single j 1) i := by
            refine Eq.trans ?_ (congrArg (fun A : Space →L[ℝ] Space ↦
              A (EuclideanSpace.single j 1) i) h₁).symm
            rw [Matrix.ofLp_toEuclideanCLM]
            exact (congrFun (Matrix.mulVec_single_one (Matrix.of fun i j ↦
              graphGlobalMatrix t₀ η hq hqr (ψ (h n)) i j (t + s n, y)) j) i).symm
          exact congrArg (· - L.b (0, graphJoinChartPhase x, y) (EuclideanSpace.single j 1) i) h₂
        change ‖iteratedFDeriv ℝ m (fun y : Space ↦ graphGlobalMatrix t₀ η hq hqr (ψ (h n)) i j
          (levelPhysicalCoordinates (adjointTimeRebase (s n) (scalarSliceMap t y))) -
            L.b (L.p₀, graphJoinChartPhase x, y) (EuclideanSpace.single j 1) i) y‖ ≤ e
        rw [e₁]
        exact (jet_comp_le _ (norm_entry_le i j) hf y).trans (hj ρ (hn t ht.1) x (hT n t) m hm y) }

end NLW
