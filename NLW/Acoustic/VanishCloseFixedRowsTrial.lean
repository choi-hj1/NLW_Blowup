module

public import NLW.Acoustic.VanishCloseFixedRowsConvergence
public import NLW.Acoustic.VanishCloseSymbolsActual
public import NLW.Scalar.AdjointTimeRebase

import NLW.Acoustic.GraphJoinVanishingAssembly
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The coefficients of the realized trial converge

Appendix B.4, (B.19), and Lemma 8.8. The physical coefficients of the realized trial are the
limiting symbols at the radius `√H` and the torus phase. Their radius tends to zero with the scale,
also after a shift of the time, so the metric converges with eight position derivatives and the
drift stays bounded.

* `exists_fixedRowsLimit_trial`: the limiting metric of the realized trial.
* `fixedRowsCoefficients_trial`: the coefficients at shifted times.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ}
  {L₁ L₂ δ a₁ r R ε w M : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
  {t₀ h₀ b μ q : ℝ} (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R)
  (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
  (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r R ε w M P g corr wave
    t₀ h₀ b μ) (Rad : ℝ)

/-- A phase on the torus gives a point of the sine-cosine torus. -/
theorem graphJoinChartPhase_mem_of_torus {x : WeylPhaseAmbient} (hx : x ∈ weylPhaseTorus) :
    graphJoinChartPhase x ∈ torusPhaseSet := by
  have hz (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : z.im ^ 2 + z.re ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm] at hz
    have hv := Complex.sq_norm z
    rw [hz, one_pow, Complex.normSq_apply] at hv
    linarith only [hv]
  exact ⟨hz _ hx.1, hz _ hx.2⟩

/-- The joint symbols of the realized trial have eight continuous derivatives. -/
theorem contDiff_fixedRows_trial :
    ContDiff ℝ 8 (graphJoinTrialSymbols hq hqr hrR hA hData Rad).b ∧
      ContDiff ℝ 8 (graphJoinTrialSymbols hq hqr hrR hA hData Rad).B :=
  contDiff_graphJoinChart (k := 8) (pow_pos (half_pos hA.2.2.2.2.1) 2)
    (fun i hi ↦ (hData.contDiff_coefficient i hi).of_le (by norm_num))
    (hData.coefficient_periodic (mem_insert _ _))
    (hData.coefficient_periodic (mem_insert_of_mem _ rfl))

/-- The frozen metric of the realized trial is a limiting metric. Its ellipticity constant may be
decreased. -/
theorem exists_fixedRowsLimit_trial : ∃ κ₀ > (0 : ℝ), ∀ κ ≤ κ₀, FixedRowsLimit κ r
    fun x ↦ (graphJoinTrialSymbols hq hqr hrR hA hData Rad).b (0, graphJoinChartPhase x.1, x.2) := by
  obtain ⟨κ₀, hκ₀, h⟩ := exists_graphJoinTrialSymbols_elliptic hq hqr hrR hA hData Rad
  refine ⟨κ₀, hκ₀, fun κ hκ ↦ ⟨?_, fun x y hy ↦ ?_, fun x hx y v ↦ ?_⟩⟩
  · exact (contDiff_fixedRows_trial hq hqr hrR hA hData Rad).1.comp (contDiff_const.prodMk
      ((graphJoinChartPhaseCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd))
  · exact (graphJoinTrialSymbols_exterior hq hqr hrR hA hData Rad 0 _
      fun h ↦ (mem_ball_zero_iff.mp h).not_ge hy).1
  · exact (mul_le_mul_of_nonneg_right hκ (sq_nonneg _)).trans
      (h _ (graphJoinChartPhase_mem_of_torus hx) y v)

/-- Shifting the time of a physical scale. -/
theorem acousticScale_add_fixedRows (h δ t s : ℝ) :
    acousticScale h δ (t + s) = carrierScale (carrierScale h δ s) δ t := by
  rw [acousticScale, carrierScale, carrierScale, mul_assoc, ← Real.exp_add]
  ring_nf

/-- Appendix B.4, (B.19): the coefficients of the realized trial, at times shifted by `s n`,
converge when the scales `h n * exp (-δ * s n)` at the shifted origin tend to zero. The times are
those of the late tail. -/
theorem fixedRowsCoefficients_trial (hw : 0 < w) {η : ℝ} (hη : 0 < η) {h s : ℕ → ℝ}
    (hh : ∀ n, h n ∈ Ioo (0 : ℝ) h₀)
    (hk : Tendsto (fun n ↦ carrierScale (h n) δ (s n)) atTop (𝓝 0)) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    (∀ n i, ContDiff ℝ ∞ fun z ↦ graphGlobalDrift t₀ η hq hqr (ψ (h n)) z i) →
    (∀ n i j, ContDiff ℝ ∞ (graphGlobalMatrix t₀ η hq hqr (ψ (h n)) i j)) →
    FixedRowsCoefficients r
      (fun x ↦ (graphJoinTrialSymbols hq hqr hrR hA hData Rad).b (0, graphJoinChartPhase x.1, x.2))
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
  obtain ⟨K, hK⟩ := hk.bddAbove_range
  refine fixedRowsCoefficients_of_symbols (m := fun x ↦ L.b (x.1, graphJoinChartPhase x.2.1, x.2.2))
    (k := fun x ↦ L.B (x.1, graphJoinChartPhase x.2.1, x.2.2))
    (ρ := fun n t ↦ Real.sqrt (acousticScale (h n) δ (t + s n))) (ρ₁ := Real.sqrt K)
    (hsm.1.comp hchart) (hsm.2.comp hchart)
    (fun ρ x y hy ↦ (graphJoinTrialSymbols_exterior hq hqr hrR hA hData Rad ρ _
      fun h ↦ (mem_ball_zero_iff.mp h).not_ge hy).1)
    (fun ρ x y hy ↦ (graphJoinTrialSymbols_exterior hq hqr hrR hA hData Rad ρ _
      fun h ↦ (mem_ball_zero_iff.mp h).not_ge hy).2)
    (fun n t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ (s n) t)
    (fun n t (ht : 0 ≤ t ∧ t₀ + 2 * η ≤ t + s n) ↦ ⟨Real.sqrt_nonneg _,
      Real.sqrt_le_sqrt ((hle n ht.1).trans (hK (mem_range_self n)))⟩) (fun e he ↦ ?_)
    (fun n i ↦ (hBs n i).comp (hshift n)) (fun n i j ↦ (hds n i j).comp (hshift n))
    (fun n i a ↦ hasCompactSupport_fixedRows (r := r) fun y hy ↦ ?_)
    (fun n i j a ↦ hasCompactSupport_fixedRows (r := r) fun y hy ↦ ?_)
    (fun n t ht i y ↦ ?_) (fun n t ht i j y ↦ ?_)
  · filter_upwards [hk.eventually_le_const (pow_pos he 2)] with n hn t ht
    exact Real.sqrt_le_iff.mpr ⟨he.le, (hle n ht.1).trans hn⟩
  · have h₁ := (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hq hqr p (ψ (h n))
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (z := (a + s n, y)) (hout _ hy)).1
    exact congrArg (fun v : Space ↦ v i) h₁
  · have h₁ := (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hq hqr p (ψ (h n))
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (z := (a + s n, y)) (hout _ hy)).2.1 i j
    exact sub_eq_zero.mpr h₁
  · have h₁ := (hphys n t ht.2 y).1
    dsimp only at h₁
    rw [hphase] at h₁
    exact (congrArg (fun v : Space ↦ v i) h₁).symm
  · have h₁ := (hphys n t ht.2 y).2
    dsimp only at h₁
    rw [hphase] at h₁
    refine Eq.trans ?_ (congrArg (fun A : Space →L[ℝ] Space ↦
      A (EuclideanSpace.single j 1) i) h₁).symm
    rw [Matrix.ofLp_toEuclideanCLM]
    exact (congrFun (Matrix.mulVec_single_one (Matrix.of fun i j ↦
      graphGlobalMatrix t₀ η hq hqr (ψ (h n)) i j (t + s n, y)) j) i).symm

end NLW
