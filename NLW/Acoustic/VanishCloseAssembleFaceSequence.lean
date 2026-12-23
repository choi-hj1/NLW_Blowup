module

public import NLW.Acoustic.VanishCloseAssembleFaceIntegrated

import NLW.Acoustic.VanishCloseFixedRowsUniform
import all NLW.Scalar.AdjointEnergy
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite-scale transport identity for a sequence

(8.13), at finite scale. For coefficients which converge to the limiting symbols with eight position
derivatives, tests with bounded norms, scales which tend to zero and forcings which tend to zero,
the sums `assembleBalance` are small for the late members.

* `exists_assemble_amp_of_jets`: Fourier amplitudes from position derivatives.
* `AssembleCoefficients`: the convergence of the coefficients.
* `vanishCloseAssembleBalances_of_coefficients`: the statement `VanishCloseAssembleBalances`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "J" => japaneseBracket
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

private theorem ofReal_slice {f : Space → ℝ} {ρ : ℝ} (hs : ∀ y, ρ ≤ ‖y‖ → f y = 0) {n : ℕ∞ω}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun y ↦ ((f y : ℝ) : ℂ)) ∧
      HasCompactSupport (fun y ↦ ((f y : ℝ) : ℂ)) ∧ Integrable fun y ↦ ((f y : ℝ) : ℂ) := by
  have h₁ : ContDiff ℝ n fun y ↦ ((f y : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  have h₂ : HasCompactSupport fun y ↦ ((f y : ℝ) : ℂ) := hasCompactSupport_fixedRows (r := ρ) fun y hy ↦ by
    rw [hs y hy, Complex.ofReal_zero]
  exact ⟨h₁, h₂, h₁.continuous.integrable_of_hasCompactSupport h₂⟩

private theorem norm_jet_ofReal_le {f : Space → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (y : Space) :
    ‖iteratedFDeriv ℝ n (fun y ↦ ((f y : ℝ) : ℂ)) y‖ ≤ ‖iteratedFDeriv ℝ n f y‖ := by
  refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hf.contDiffAt le_rfl).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun t ↦ by rw [one_mul]; exact (Complex.norm_real t).le)

/-- The difference of the Fourier coefficients of two functions supported in a ball, from eight derivatives of
the difference. -/
theorem exists_assemble_amp_of_jets (ρ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {f h : Space → ℝ} {L : ℝ},
    ContDiff ℝ 8 f → ContDiff ℝ 8 h → (∀ y, ρ ≤ ‖y‖ → f y = 0) → (∀ y, ρ ≤ ‖y‖ → h y = 0) →
    (∀ m ≤ 8, ∀ y, ‖iteratedFDeriv ℝ m (fun y ↦ f y - h y) y‖ ≤ L) →
    FixedRowsAmp (C * L) fun z _ ↦ 𝓕 (fun y ↦ ((f y : ℝ) : ℂ)) z - 𝓕 (fun y ↦ ((h y : ℝ) : ℂ)) z := by
  obtain ⟨C, hC, hd⟩ := exists_fixedRows_fourier_decay ρ
  refine ⟨C, hC, fun {f h L} hf hh hfs hhs hL ↦ ?_⟩
  obtain ⟨-, -, if'⟩ := ofReal_slice hfs hf
  obtain ⟨-, -, ih⟩ := ofReal_slice hhs hh
  have hg : ContDiff ℝ 8 fun y ↦ f y - h y := hf.sub hh
  have hgs (y : Space) (hy : ρ ≤ ‖y‖) : f y - h y = 0 := by rw [hfs y hy, hhs y hy, sub_zero]
  obtain ⟨hg₁, -, -⟩ := ofReal_slice hgs hg
  have e (z : Space) : 𝓕 (fun y ↦ ((f y : ℝ) : ℂ)) z - 𝓕 (fun y ↦ ((h y : ℝ) : ℂ)) z =
      𝓕 (fun y ↦ ((f y - h y : ℝ) : ℂ)) z := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub
      ((Real.fourierIntegral_convergent_iff z).2 if') ((Real.fourierIntegral_convergent_iff z).2 ih)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_sub]
    ring
  have hc {u : Space → ℂ} (hu : Integrable u) : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner) hu
  refine ⟨((hc if').measurable.comp measurable_fst).sub ((hc ih).measurable.comp measurable_fst),
    fun z _ ↦ ?_⟩
  rw [e]
  refine hd _ L hg₁ (fun y hy ↦ by rw [hgs y hy, Complex.ofReal_zero]) (fun m hm y ↦ ?_) z
  exact (norm_jet_ofReal_le (hg.of_le (by exact_mod_cast hm)) y).trans (hL m hm y)

/-- The Fourier coefficients of a derivative, from nine derivatives. -/
theorem exists_assemble_amp_deriv (ρ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Space → ℝ} {L : ℝ},
    ContDiff ℝ ∞ f → (∀ y, ρ ≤ ‖y‖ → f y = 0) → (∀ m ≤ 9, ∀ y, ‖iteratedFDeriv ℝ m f y‖ ≤ L) → ∀ i,
    FixedRowsAmp (C * L) fun z _ ↦ 2 * Real.pi * Complex.I * (z i : ℝ) * 𝓕 (fun y ↦ ((f y : ℝ) : ℂ)) z := by
  obtain ⟨C, hC, hd⟩ := exists_assemble_amp_of_jets (ρ + 1)
  refine ⟨C, hC, fun {f L} hf hfs hL i ↦ ?_⟩
  let e : Space := EuclideanSpace.single i 1
  let f' (y : Space) : ℝ := fderiv ℝ f y e
  have he : ‖e‖ = 1 := by simp [e]
  have hf' : ContDiff ℝ ∞ f' := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hfs' (y : Space) (hy : ρ + 1 ≤ ‖y‖) : f' y = 0 := by
    have h : f =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show ρ < ‖y‖ by linarith only [hy])] with x hx
      exact hfs x (le_of_lt hx)
    simp only [f', h.fderiv_eq, fderiv_const_apply, zero_apply]
  have hj (m : ℕ) (hm : m ≤ 8) (y : Space) : ‖iteratedFDeriv ℝ m (fun y ↦ f' y - 0) y‖ ≤ L := by
    simp only [sub_zero]
    have h₁ := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (f := fderiv ℝ f) (c := e) (x := y) (N := ∞)
      (n := m) ((hf.fderiv_right (by simp)).contDiffAt) (by exact_mod_cast le_top)
    rw [he, one_mul, norm_iteratedFDeriv_fderiv] at h₁
    exact h₁.trans (hL (m + 1) (by omega) y)
  have key := hd (hf'.of_le (by simp)) (contDiff_const (c := (0 : ℝ))) hfs' (fun _ _ ↦ rfl) hj
  obtain ⟨hf₁, hf₂, hf₃⟩ := ofReal_slice hfs hf
  have hfd : Integrable (fderiv ℝ fun y ↦ ((f y : ℝ) : ℂ)) :=
    (hf₁.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hf₂.fderiv ℝ)
  have hz (z : Space) : 𝓕 (fun y ↦ ((f' y : ℝ) : ℂ)) z =
      2 * Real.pi * Complex.I * (z i : ℝ) * 𝓕 (fun y ↦ ((f y : ℝ) : ℂ)) z := by
    have h := congrArg (fun T : Space →L[ℝ] ℂ ↦ T e)
      (congrFun (Real.fourier_fderiv hf₃ (hf₁.differentiable (by simp)) hfd) z)
    have h₂ : (𝓕 (fderiv ℝ fun y ↦ ((f y : ℝ) : ℂ)) z) e =
        𝓕 (fun y ↦ fderiv ℝ (fun y ↦ ((f y : ℝ) : ℂ)) y e) z := by
      rw [Real.fourier_eq, Real.fourier_eq, ContinuousLinearMap.integral_apply]
      · rfl
      · exact (Real.fourierIntegral_convergent_iff z).2 hfd
    have h₃ (y : Space) : fderiv ℝ (fun y ↦ ((f y : ℝ) : ℂ)) y e = ((f' y : ℝ) : ℂ) := by
      have h₄ : HasFDerivAt (fun y ↦ ((f y : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f y)) y :=
        Complex.ofRealCLM.hasFDerivAt.comp y ((hf.differentiable (by simp)) y).hasFDerivAt
      rw [h₄.fderiv]
      rfl
    simp only [h₂, h₃] at h
    refine h.trans ?_
    have hi : (⟪e, z⟫ : ℝ) = z i := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [← hi, real_inner_comm]
    simp only [VectorFourier.fourierSMulRight]
    simp [mul_assoc]
    exact .inl rfl
  have h₀ (z : Space) : 𝓕 (fun _ : Space ↦ (((0 : ℝ) : ℝ) : ℂ)) z = 0 := by
    rw [Real.fourier_eq]
    simp
  simp only [h₀, sub_zero, hz] at key
  exact key

/-- Coefficients of a sequence which converge to the limiting symbols, uniformly on the times `S n`, with eight position
derivatives, and which are flat outside the ball of radius `r₀`. The drift has nine uniform position derivatives. -/
structure AssembleCoefficients {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (r₀ : ℝ)
    (θ : ℕ → ℝ → WeylPhaseAmbient) (S : ℕ → Set ℝ) (D : ℕ → Fin 3 → CT → ℝ)
    (g : ℕ → Fin 3 → Fin 3 → CT → ℝ) : Prop where
  symbol_drift : ContDiff ℝ 8 L.B
  symbol_metric : ContDiff ℝ 8 L.b
  drift_smooth : ∀ n i, ContDiff ℝ ∞ (D n i)
  metric_smooth : ∀ n i j, ContDiff ℝ ∞ (g n i j)
  metric_symm : ∀ n i j, g n i j = g n j i
  drift_exterior : ∀ n i a y, r₀ ≤ ‖y‖ → D n i (scalarSliceMap a y) = 0
  metric_exterior : ∀ n i j a y, r₀ ≤ ‖y‖ → g n i j (scalarSliceMap a y) = if i = j then 1 else 0
  drift_jets : ∃ K, ∀ n i, ∀ a ∈ S n, ∀ m ≤ 9, ∀ y,
    ‖iteratedFDeriv ℝ m (fun y ↦ D n i (scalarSliceMap a y)) y‖ ≤ K
  drift_tendsto : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ S n, ∀ i, ∀ m ≤ 8, ∀ y,
    ‖iteratedFDeriv ℝ m (fun y ↦ D n i (scalarSliceMap t y) -
      L.B (L.p₀, graphJoinChartPhase (θ n t), y) i) y‖ ≤ ε
  metric_tendsto : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ S n, ∀ i j, ∀ m ≤ 8, ∀ y,
    ‖iteratedFDeriv ℝ m (fun y ↦ g n i j (scalarSliceMap t y) -
      L.b (L.p₀, graphJoinChartPhase (θ n t), y) (EuclideanSpace.single j 1) i) y‖ ≤ ε

/-- The convergence passes to subsequences. -/
theorem AssembleCoefficients.comp {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {r₀ : ℝ}
    {θ : ℕ → ℝ → WeylPhaseAmbient} {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
    {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} (h : AssembleCoefficients L r₀ θ S D g) {ϑ : ℕ → ℕ}
    (hϑ : Tendsto ϑ atTop atTop) :
    AssembleCoefficients L r₀ (fun n ↦ θ (ϑ n)) (fun n ↦ S (ϑ n)) (fun n ↦ D (ϑ n)) fun n ↦ g (ϑ n) :=
  ⟨h.symbol_drift, h.symbol_metric, fun _ ↦ h.drift_smooth _, fun _ ↦ h.metric_smooth _,
    fun _ ↦ h.metric_symm _, fun _ ↦ h.drift_exterior _, fun _ ↦ h.metric_exterior _,
    h.drift_jets.imp fun _ hK _ ↦ hK _, fun ε hε ↦ hϑ.eventually (h.drift_tendsto ε hε),
    fun ε hε ↦ hϑ.eventually (h.metric_tendsto ε hε)⟩

private theorem jet_triangle {f h u : Space → ℝ} (hf : ContDiff ℝ 8 f) (hh : ContDiff ℝ 8 h)
    (hu : ContDiff ℝ 8 u) {a b : ℝ} (h₁ : ∀ m ≤ 8, ∀ y, ‖iteratedFDeriv ℝ m (fun y ↦ f y - u y) y‖ ≤ a)
    (h₂ : ∀ m ≤ 8, ∀ y, ‖iteratedFDeriv ℝ m (fun y ↦ h y - u y) y‖ ≤ b) (m : ℕ) (hm : m ≤ 8) (y : Space) :
    ‖iteratedFDeriv ℝ m (fun y ↦ f y - h y) y‖ ≤ a + b := by
  have hm' : (m : ℕ∞ω) ≤ 8 := by exact_mod_cast hm
  have e : (fun y ↦ f y - h y) = fun y ↦ (f y - u y) - (h y - u y) := funext fun y ↦ by ring
  rw [e]
  have h₃ := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := m) (x := y) ((hf.sub hu).of_le hm').contDiffAt
    ((hh.sub hu).of_le hm').contDiffAt
  exact (congrArg norm h₃).trans_le ((norm_sub_le _ _).trans (add_le_add (h₁ m hm y) (h₂ m hm y)))

/-- (8.13), at finite scale, for a sequence: if the scales `k n ≤ 1` tend to zero, the coefficients
converge to the limiting symbols, the gradients and the saturated velocities are bounded and the
forcings tend to zero, then the sums `assembleBalance` are bounded by a multiple of `x₀` for all
large `n`, for all smooth coefficients within `x₀` of the limiting symbols. -/
theorem vanishCloseAssembleBalances_of_coefficients {R : ℝ} {L : GraphJoinPlateauLimitSymbols R}
    {r₀ δ c : ℝ} (r : ℝ) (hδ : 0 < δ) {k : ℕ → ℝ} (hk : ∀ n, 0 < k n ∧ k n ≤ 1)
    (hk₀ : Tendsto k atTop (𝓝 0)) {θ : ℕ → ℝ → WeylPhaseAmbient}
    (hθ : ∀ n, AssembleFlow δ L.Ω (carrierScale (k n) δ) (θ n)) (hθT : ∀ n t, θ n t ∈ weylPhaseTorus)
    {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ} {g : ℕ → Fin 3 → Fin 3 → CT → ℝ}
    (hco : AssembleCoefficients L r₀ θ S D g) {v : ℕ → CT → ℂ} (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hc : ∀ n, HasCompactSupport (v n)) (hvS : ∀ n, ∀ x ∈ tsupport (v n), 0 ≤ x.1 ∧ x.1 ∈ S n)
    {V₀ : ℕ → ℝ → ℝ} (hV : ∀ n, Continuous (V₀ n)) {W₀ : ℕ → CT → ℝ} {N : ℝ}
    (hN : ∀ n, adjointBracketNorm (v n) ≤ N)
    (hN₂ : ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (k n) δ z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST ≤ N)
    (hF : Tendsto (fun n ↦ scalarL2Norm (rowsForcing (D n) (g n) (carrierScale (k n) δ) (V₀ n) (W₀ n) c
      (v n))) atTop (𝓝 0)) :
    VanishCloseAssembleBalances L r δ c (fun n ↦ carrierScale (k n) δ) θ v D := by
  intro G hG
  let ρ := max r r₀
  obtain ⟨C₀, hC₀, h⟩ := exists_assembleBalance_le hG hδ c L.Ω
  obtain ⟨CF, hCF, hamp⟩ := exists_assemble_amp_of_jets ρ
  obtain ⟨CM, hCM, hampd⟩ := exists_assemble_amp_deriv ρ
  obtain ⟨K, hK⟩ := hco.drift_jets
  refine ⟨8 * (C₀ * CF) * N ^ 2 + N ^ 2 + 1, by positivity, fun {x₀} hx₀ hx₁ {P g'} hP ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h hP.drift_smooth hP.metric_smooth
  choose AP hAP hPA using fun i ↦ exists_assembleFourier_amp (hP.drift_smooth i)
  choose AG hAG hGA using fun i j ↦ exists_assembleFourier_amp (hP.metric_smooth i j)
  let A := CF * (2 * x₀) + ∑ i, AP i + ∑ i, ∑ j, AG i j
  let M := CM * |K|
  have hM : 0 ≤ M := by positivity
  have hSP : 0 ≤ ∑ i, AP i := Finset.sum_nonneg fun i _ ↦ hAP i
  have hSG : 0 ≤ ∑ i, ∑ j, AG i j := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hAG i j
  have hA : 0 ≤ A := by positivity
  let s := x₀ / (C + 1)
  have hs : 0 < s := by positivity
  have hsC : C * s ≤ x₀ := by
    simp only [s]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [hx₀, hC]
  have hr₁ {y : Space} (hy : ρ ≤ ‖y‖) : r ≤ ‖y‖ := (le_max_left _ _).trans hy
  have hr₂ {y : Space} (hy : ρ ≤ ‖y‖) : r₀ ≤ ‖y‖ := (le_max_right _ _).trans hy
  have hslice (a : ℝ) : ContDiff ℝ ∞ (scalarSliceMap a : Space → CT) := contDiff_scalarSliceMap a
  have hchart (p : WeylPhaseAmbient) : ContDiff ℝ 8 fun y : Space ↦
      ((L.p₀, graphJoinChartPhase p, y) : ℝ × (TorusPhase × Space)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hB (p : WeylPhaseAmbient) (i : Fin 3) : ContDiff ℝ 8 fun y ↦ L.B (L.p₀, graphJoinChartPhase p, y) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hco.symbol_drift.comp (hchart p))
  have hb (p : WeylPhaseAmbient) (i j : Fin 3) : ContDiff ℝ 8 fun y ↦
      L.b (L.p₀, graphJoinChartPhase p, y) (EuclideanSpace.single j 1) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp ((hco.symbol_metric.comp (hchart p)).clm_apply
      contDiff_const)
  have ev₁ : ∀ᶠ n in atTop, 4 * (C * (k n * (1 + M))) * N ^ 2 ≤ x₀ / 2 := by
    have ht : Tendsto (fun n ↦ 4 * (C * (k n * (1 + M))) * N ^ 2) atTop (𝓝 0) := by
      have := (((hk₀.mul_const (1 + M)).const_mul C).const_mul 4).mul_const (N ^ 2)
      simpa using this
    exact ht.eventually_le_const (by positivity)
  have ev₂ : ∀ᶠ n in atTop, C * (s⁻¹ * scalarL2Norm (rowsForcing (D n) (g n) (carrierScale (k n) δ) (V₀ n)
      (W₀ n) c (v n)) ^ 2) ≤ x₀ / 2 := by
    have ht : Tendsto (fun n ↦ C * (s⁻¹ * scalarL2Norm (rowsForcing (D n) (g n) (carrierScale (k n) δ) (V₀ n)
        (W₀ n) c (v n)) ^ 2)) atTop (𝓝 0) := by
      have := ((hF.pow 2).const_mul s⁻¹).const_mul C
      simpa using this
    exact ht.eventually_le_const (by positivity)
  filter_upwards [hco.drift_tendsto x₀ hx₀, hco.metric_tendsto x₀ hx₀, ev₁, ev₂] with n hD hg h₁ h₂
  have c₁ (x : CT) (hx : x ∈ tsupport (v n)) (i : Fin 3) : FixedRowsAmp (CF * (2 * x₀)) fun z _ ↦
      scalarSpatialFourier (fun x ↦ (D n i x : ℂ)) (x.1, z) - assembleFourier (P i) (θ n x.1) z := by
    have hPs : ContDiff ℝ 8 fun y ↦ P i (θ n x.1, y) :=
      ((hP.drift_smooth i).smooth.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hDs : ContDiff ℝ 8 fun y ↦ D n i (scalarSliceMap x.1 y) :=
      ((hco.drift_smooth n i).comp (hslice x.1)).of_le (by simp)
    refine hamp hDs hPs (fun y hy ↦ hco.drift_exterior n i _ y (hr₂ hy))
      (fun y hy ↦ hP.drift_exterior i _ y (hr₁ hy)) fun m hm y ↦ ?_
    rw [two_mul]
    exact jet_triangle hDs hPs (hB (θ n x.1) i) (hD x.1 (hvS n x hx).2 i)
      (hP.drift_close _ (hθT n x.1) i) m hm y
  have c₂ (x : CT) (hx : x ∈ tsupport (v n)) (i j : Fin 3) : FixedRowsAmp (CF * (2 * x₀)) fun z _ ↦
      fixedRowsSlicePotential (g n) x.1 i j z - assembleFourier (g' i j) (θ n x.1) z := by
    have hPs : ContDiff ℝ 8 fun y ↦ g' i j (θ n x.1, y) :=
      ((hP.metric_smooth i j).smooth.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hDs : ContDiff ℝ 8 fun y ↦ g n i j (scalarSliceMap x.1 y) - if i = j then 1 else 0 :=
      (((hco.metric_smooth n i j).comp (hslice x.1)).of_le (by simp)).sub contDiff_const
    refine hamp hDs hPs (fun y hy ↦ sub_eq_zero.mpr (hco.metric_exterior n i j _ y (hr₂ hy)))
      (fun y hy ↦ hP.metric_exterior i j _ y (hr₁ hy)) fun m hm y ↦ ?_
    rw [two_mul]
    refine jet_triangle hDs hPs ((hb (θ n x.1) i j).sub (contDiff_const (c := if i = j then (1 : ℝ) else 0)))
      (fun m hm y ↦ ?_) (hP.metric_close _ (hθT n x.1) i j) m hm y
    simp only [sub_sub_sub_cancel_right]
    exact hg x.1 (hvS n x hx).2 i j m hm y
  have hrecover {q q' : Space → ℂ} {a b : ℝ} (h₁ : FixedRowsAmp a fun z _ ↦ q z - q' z)
      (h₂ : FixedRowsAmp b fun z _ ↦ q' z) (hab : a + b ≤ A) : FixedRowsAmp A fun z _ ↦ q z := by
    have h := (h₁.add h₂).mono hab
    simpa only [sub_add_cancel] using h
  have hm : AssembleMember P g' (θ n) (v n) (D n) (g n) (CF * (2 * x₀)) A M :=
    { test_smooth := hv n
      test_compact := hc n
      drift_smooth := hco.drift_smooth n
      metric_smooth := hco.metric_smooth n
      drift_compact := fun i a ↦ hasCompactSupport_fixedRows (r := r₀) (hco.drift_exterior n i a)
      metric_compact := fun i j a ↦ hasCompactSupport_fixedRows (r := r₀) fun y hy ↦
        sub_eq_zero.mpr (hco.metric_exterior n i j a y hy)
      metric_symm := hco.metric_symm n
      drift_close := c₁
      drift_amp := fun x hx i ↦ hrecover (c₁ x hx i) (hPA i (θ n x.1)) (by
        have := Finset.single_le_sum (fun i _ ↦ hAP i) (Finset.mem_univ i)
        simp only [A]
        linarith only [this, hSG])
      drift_deriv := fun x hx i ↦ hampd ((hco.drift_smooth n i).comp (hslice x.1))
        (fun y hy ↦ hco.drift_exterior n i _ y (hr₂ hy))
        (fun m hm y ↦ (hK n i x.1 (hvS n x hx).2 m hm y).trans (le_abs_self K)) i
      metric_close := c₂
      metric_amp := fun x hx i j ↦ hrecover (c₂ x hx i j) (hGA i j (θ n x.1)) (by
        have h₁ := Finset.single_le_sum (fun j _ ↦ hAG i j) (Finset.mem_univ j)
        have h₂ := Finset.single_le_sum (f := fun i ↦ ∑ j, AG i j)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hAG i j) (Finset.mem_univ i)
        simp only [A]
        linarith only [h₁, h₂, hSP]) }
  refine (h (hk n).1 (hk n).2 (hθ n) (by positivity) hA hM hm (fun x hx ↦ (hvS n x hx).1) (hV n) hs (hN n)
    (hN₂ n) (W₀ := W₀ n) le_rfl).trans ?_
  have h₃ : C * (s * N ^ 2) ≤ x₀ * N ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsC (sq_nonneg N)
  linarith only [h₁, h₂, h₃]

end NLW
