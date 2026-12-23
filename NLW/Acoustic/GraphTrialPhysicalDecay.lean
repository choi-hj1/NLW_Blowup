module

public import NLW.Acoustic.GraphTrialComponentAssembly

import all NLW.Acoustic.GraphTrialResidualDecay


/-! # Physical coefficients for the finite graph trial

The centered graph and wave polynomials use the same coefficients as the
formal correction equations. The leading wave is independent of slow
spacetime, and the degree-one profile is zero.
-/

public section

namespace NLW

open Filter Finset
open scoped ContDiff Topology

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "A" => ST → ℝ → ℝ

section Coefficients

variable {G W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The constant coefficient of the graph polynomial on a centered orbit. -/
@[expose] def graphTrialCenteredBase (L : ST →L[ℝ] G) (c : G) (base : G → ℝ) :
    ST → ℝ := fun z ↦ base (L z + c)

/-- The positive-degree graph corrections on a centered orbit, with support
in the degrees used by the graph trial. -/
@[expose] def graphTrialCenteredGraphCoeffs (L : ST →L[ℝ] G) (c : G)
    (corr : ℕ → G → ℝ) (m : ℕ) : A :=
  fun z _ ↦ if m ∈ Icc 2 199 then corr m (L z + c) else 0

/-- The centered profile coefficients with the leading oscillator in
degree zero and the wave corrections in degrees 2 through 200. -/
@[expose] def graphTrialCenteredWaveCoeffs (L : ℝ × ST →L[ℝ] W) (c : W)
    (P₀ : ℝ → ℝ) (wave : ℕ → W → ℝ) (m : ℕ) : A :=
  fun z θ ↦ if m = 0 then P₀ θ else if m ∈ Icc 2 200 then wave m (L (θ, z) + c) else 0

/-- The first profile correction vanishes for the trial polynomial. -/
@[simp] theorem graphTrialCenteredWaveCoeffs_one (L : ℝ × ST →L[ℝ] W) (c : W)
    (P₀ : ℝ → ℝ) (wave : ℕ → W → ℝ) :
    graphTrialCenteredWaveCoeffs L c P₀ wave 1 = 0 := by
  funext z θ
  simp [graphTrialCenteredWaveCoeffs, Finset.mem_Icc]

/-- The centered graph polynomial agrees with the unsmoothed coefficient
sum used in the smoothing comparison. -/
theorem graphTrialPhasePolynomial_centered_eq (L : ST →L[ℝ] G) (c : G)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (θ : ℝ) :
    graphTrialPhasePolynomial (graphTrialCenteredBase L c base)
      (graphTrialCenteredGraphCoeffs L c corr) θ 200 =
    trialGraphCoefficientOrbit L c
      (trialUnsmoothedSum (insert 0 (Icc 2 199)) id (trialGraphCoefficient base corr)) := by
  funext q
  unfold graphTrialPhasePolynomial trialGraphCoefficientOrbit trialUnsmoothedSum
  have hsub : insert 0 (Icc 2 199) ⊆ range (200 + 1) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · decide
    · exact mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
  rw [← sum_subset hsub (f := fun m ↦ q.2 ^ m *
    graphTrialPhaseCoefficients (graphTrialCenteredBase L c base)
      (graphTrialCenteredGraphCoeffs L c corr) θ m q.1) (by
        intro i _ hi
        have hn : i ≠ 0 := fun he ↦ hi (by rw [he]; exact mem_insert_self _ _)
        have hc : i ∉ Icc 2 199 := fun he ↦ hi (mem_insert_of_mem he)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [graphTrialPhaseCoefficients, graphTrialCenteredGraphCoeffs, hc])]
  apply sum_congr rfl
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · simp [graphTrialPhaseCoefficients, graphTrialCenteredBase, trialGraphCoefficient]
  · have hn : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [graphTrialPhaseCoefficients, graphTrialCenteredGraphCoeffs, trialGraphCoefficient, hi]

/-- The centered wave polynomial agrees with the unsmoothed sum in the
coefficient chart when the leading coefficient is the oscillator. -/
theorem trialProfilePolynomial_centered_eq (L : ℝ × ST →L[ℝ] W) (c : W)
    (P : W → ℝ) (P₀ : ℝ → ℝ) (wave : ℕ → W → ℝ)
    (hP : ∀ θ z, P (L (θ, z) + c) = P₀ θ) :
    trialProfilePolynomial 200 (fun m θ z ↦ graphTrialCenteredWaveCoeffs L c P₀ wave m z θ) =
    trialProfileCoefficientOrbit L c
      (fun H r ↦ P r + trialUnsmoothedSum (Icc 2 200) id wave H r) := by
  funext θ q
  unfold trialProfilePolynomial trialProfileCoefficientOrbit trialUnsmoothedSum
  have hsub : insert 0 (Icc 2 200) ⊆ range (200 + 1) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · decide
    · exact mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
  rw [← sum_subset hsub (f := fun m ↦ q.2 ^ m *
    graphTrialCenteredWaveCoeffs L c P₀ wave m q.1 θ) (by
      intro i _ hi
      have hn : i ≠ 0 := fun he ↦ hi (by rw [he]; exact mem_insert_self _ _)
      have hc : i ∉ Icc 2 200 := fun he ↦ hi (mem_insert_of_mem he)
      simp [graphTrialCenteredWaveCoeffs, hn, hc]),
    sum_insert (by decide : 0 ∉ Icc 2 200)]
  dsimp only [id_eq]
  rw [hP]
  have hzero : graphTrialCenteredWaveCoeffs L c P₀ wave 0 q.1 θ = P₀ θ := by
    simp [graphTrialCenteredWaveCoeffs]
  rw [pow_zero, one_mul, hzero]
  apply congrArg (fun a : ℝ ↦ P₀ θ + a)
  apply sum_congr rfl
  intro i hi
  have hn : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
  simp only [graphTrialCenteredWaveCoeffs, ite_eq_right hn, ite_eq_left hi]

/-- On each degree through 200 the centered graph slices have the
regularity required for the acoustic, drift, and slow-wave realization. -/
theorem contDiff_graphTrialCenteredGraph_slice (L : ST →L[ℝ] G) (c : G)
    {base : G → ℝ} {corr : ℕ → G → ℝ} (θ : ℝ) (m : ℕ)
    (hb : ContDiff ℝ 201 base) (hc : ∀ j ∈ Icc 2 199, ContDiff ℝ 201 (corr j)) :
    ContDiff ℝ 201 (graphTrialPhaseCoefficients (graphTrialCenteredBase L c base)
      (graphTrialCenteredGraphCoeffs L c corr) θ m) := by
  have hL : ContDiff ℝ 201 (fun z ↦ L z + c) := L.contDiff.add contDiff_const
  cases m with
  | zero => exact hb.comp hL
  | succ j =>
    by_cases hj : j + 1 ∈ Icc 2 199
    · simpa only [graphTrialPhaseCoefficients, graphTrialCenteredGraphCoeffs, ite_eq_left hj, Function.comp_def]
        using (hc _ hj).comp hL
    · simpa only [graphTrialPhaseCoefficients, graphTrialCenteredGraphCoeffs, ite_eq_right hj]
        using (contDiff_const : ContDiff ℝ 201 (fun _ : ST ↦ (0 : ℝ)))

/-- Joint regularity of the centered wave coefficients in slow spacetime
and independent angle, including the leading oscillator and zero degree one. -/
theorem contDiff_graphTrialCenteredWave {n : ℕ} (L : ℝ × ST →L[ℝ] W) (c : W)
    {P₀ : ℝ → ℝ} {wave : ℕ → W → ℝ} (m : ℕ)
    (hP : ContDiff ℝ n P₀) (hw : ∀ j ∈ Icc 2 200, ContDiff ℝ n (wave j)) :
    ContDiff ℝ n (Function.uncurry (graphTrialCenteredWaveCoeffs L c P₀ wave m)) := by
  change ContDiff ℝ n (fun q : Point ↦ graphTrialCenteredWaveCoeffs L c P₀ wave m q.1 q.2)
  by_cases h₀ : m = 0
  · simpa only [Function.comp_def, graphTrialCenteredWaveCoeffs, ite_eq_left h₀]
      using hP.comp (contDiff_snd (E := ST))
  by_cases hm : m ∈ Icc 2 200
  · simpa only [Function.comp_def, graphTrialCenteredWaveCoeffs, ite_eq_right h₀, ite_eq_left hm]
      using (hw m hm).comp ((L.contDiff.comp (contDiff_snd.prodMk contDiff_fst)).add
        (contDiff_const (c := c)))
  · simpa only [Function.comp_def, graphTrialCenteredWaveCoeffs, ite_eq_right h₀, ite_eq_right hm]
      using (contDiff_const : ContDiff ℝ n (fun _ : Point ↦ (0 : ℝ)))

/-- Taking a formal angle derivative of a jointly regular coefficient
loses one derivative in the joint variables. -/
theorem contDiff_uncurry_trialAngleDerivative {n : ℕ} {u : A}
    (hu : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry u)) :
    ContDiff ℝ n (Function.uncurry (trialAngleDerivative u)) := by
  have hEq : Function.uncurry (trialAngleDerivative u) =
      fun q : Point ↦ fderiv ℝ (Function.uncurry u) q (0, 1) := by
    funext q
    rcases q with ⟨z, θ⟩
    have hmap : HasDerivAt (fun t : ℝ ↦ (z, t)) (0, 1) θ :=
      (hasDerivAt_const θ z).prodMk (hasDerivAt_id' θ)
    have hD := hu.differentiable (by exact_mod_cast (Nat.succ_ne_zero n)) (z, θ)
    have hd : HasDerivAt (u z) (fderiv ℝ (Function.uncurry u) (z, θ) (0, 1)) θ :=
      HasFDerivAt.comp_hasDerivAt θ hD.hasFDerivAt hmap
    exact (trialAngleDerivative_apply (U := u) hd.differentiableAt).trans hd.deriv
  rw [hEq]
  have hn : (n : ℕ∞ω) + 1 ≤ ((n + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (le_rfl : n + 1 ≤ n + 1)
  exact (hu.fderiv_right hn).clm_apply contDiff_const

/-- The finite centered coefficient data realize all the Taylor
components at a point with positive slope and mass at zero scale. -/
theorem graphTrialCentered_residualComponents
    (p : ℕ) (δ : ℝ) (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W) (cg : G) (cv : W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P₀ : ℝ → ℝ) (wave : ℕ → W → ℝ) (θ : ℝ) (z : ST)
    (hb : ContDiff ℝ 201 base) (hc : ∀ j ∈ Icc 2 199, ContDiff ℝ 201 (corr j))
    (hP : ContDiff ℝ (202 : ℕ) P₀) (hw : ∀ j ∈ Icc 2 200, ContDiff ℝ (202 : ℕ) (wave j)) :
    let B := graphTrialCenteredBase Lg cg base
    let f := graphTrialCenteredGraphCoeffs Lg cg corr
    let U := graphTrialCenteredWaveCoeffs Lv cv P₀ wave
    let g := trialGraphCoefficientOrbit Lg cg
      (trialUnsmoothedSum (insert 0 (Icc 2 199)) id (trialGraphCoefficient base corr))
    graphTrialSlope δ g (z, 0) ≠ 0 →
    graphTrialMassSq δ g (z, 0) ≠ 0 →
    graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : Point ↦ B q.1) (z, 0) = 0 →
    TrialResidualComponents (graphTrialActualFormalData p δ B)
      (fun t x ↦ graphTrialPhaseEval x t) p δ f U g
      (graphTrialPhaseCoefficients B f θ) θ z (graphTrialPhaseJetEval z θ).toAddMonoidHom := by
  dsimp only
  rw [← graphTrialPhasePolynomial_centered_eq Lg cg base corr θ]
  intro hs hm hbase
  have hU m := contDiff_graphTrialCenteredWave Lv cv m hP hw
  refine graphTrialActualFormalData_residualComponents p δ _ _ _ θ z
    (fun m _ ↦ (contDiff_graphTrialCenteredGraph_slice Lg cg θ m hb hc).contDiffAt)
    hs hm hbase ?_ ?_
  · intro j _
    exact ((hU j).comp (contDiff_id.prodMk (contDiff_const (c := θ)))).contDiffAt.of_le
      (by decide)
  · intro j _
    have h := (contDiff_uncurry_trialAngleDerivative (n := 201) (hU j)).comp
      (contDiff_id.prodMk (contDiff_const (c := θ)))
    exact (h.differentiable (by decide)) z

/-- The leading oscillator ODE gives the degree-zero formal profile
equation, and the leading profile is annihilated by the drift. -/
theorem graphTrialCenteredWave_leading
    (p : ℕ) (δ : ℝ) (B : ST → ℝ) (Lv : ℝ × ST →L[ℝ] W) (cv : W)
    (wave : ℕ → W → ℝ) {P₀ v : ℝ → ℝ}
    (hP : ∀ θ, HasDerivAt P₀ (v θ) θ) (hv : ∀ θ, HasDerivAt v (-(P₀ θ ^ p)) θ) :
    let T := graphTrialActualFormalData p δ B
    let U := graphTrialCenteredWaveCoeffs Lv cv P₀ wave
    T.angle (T.angle (U 0)) + U 0 ^ p = 0 ∧
      ∀ k (b : Fin k → A), T.drift k 0 b (T.angle (U 0)) = 0 := by
  have hU₀ : graphTrialCenteredWaveCoeffs Lv cv P₀ wave 0 = fun _ : ST ↦ P₀ := by
    funext z θ
    simp [graphTrialCenteredWaveCoeffs]
  dsimp only
  rw [hU₀]
  refine ⟨?_, fun k b ↦ graphTrialActualFormalData_drift_angle_const p δ B k b
    (fun θ ↦ (hP θ).differentiableAt)⟩
  have h₁ : trialAngleDerivative (fun _ : ST ↦ P₀) = fun _ : ST ↦ v :=
    funext fun z ↦ funext fun θ ↦
      (trialAngleDerivative_apply (x := z) (hP θ).differentiableAt).trans (hP θ).deriv
  funext z θ
  change trialAngleDerivative (trialAngleDerivative (fun _ : ST ↦ P₀)) z θ +
    P₀ θ ^ p = 0
  rw [h₁, trialAngleDerivative_apply (x := z) (hv θ).differentiableAt, (hv θ).deriv,
    neg_add_cancel]

/-- The unsmoothed centered trial residual cancels through degree 200
under the frozen acoustic equation, the oscillator ODE, and the
positive-degree correction equations. -/
theorem trialTaylorCoeff_graphTrialCenteredResidual_eq_zero
    (p : ℕ) (δ : ℝ) (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W) (cg : G) (cv : W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ) (θ : ℝ) (z : ST)
    {P₀ v : ℝ → ℝ} (hP : ∀ t x, P (Lv (t, x) + cv) = P₀ t)
    (hP₀ : ∀ t, HasDerivAt P₀ (v t) t) (hv : ∀ t, HasDerivAt v (-(P₀ t ^ p)) t)
    (hb : ContDiff ℝ 201 base) (hc : ∀ j ∈ Icc 2 199, ContDiff ℝ 201 (corr j))
    (hPC : ContDiff ℝ (202 : ℕ) P) (hw : ∀ j ∈ Icc 2 200, ContDiff ℝ (202 : ℕ) (wave j)) :
    let B := graphTrialCenteredBase Lg cg base
    let f := graphTrialCenteredGraphCoeffs Lg cg corr
    let U := graphTrialCenteredWaveCoeffs Lv cv P₀ wave
    let T := graphTrialActualFormalData p δ B
    let g := trialGraphCoefficientOrbit Lg cg
      (trialUnsmoothedSum (insert 0 (Icc 2 199)) id (trialGraphCoefficient base corr))
    let V := trialProfileCoefficientOrbit Lv cv
      (fun H r ↦ P r + trialUnsmoothedSum (Icc 2 200) id wave H r)
    graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : Point ↦ B q.1) (z, 0) = 0 →
    ContDiffAt ℝ 203 g (z, 0) →
    0 < graphTrialSlope δ g (z, 0) →
    0 < graphTrialMassSq δ g (z, 0) →
    (∀ m, 2 ≤ m → m ≤ 200 →
      graphTrialPhaseEval z θ
        (T.angleLinearization p (U 0) (U m) +
          (T.angle (U 0) * T.shiftedAcoustic (m - 1) (f (m - 1)) +
            T.lowerResidualCoeff p f U m)) = 0) →
    ∀ n ≤ 200, trialTaylorCoeff (fun H ↦ graphTrialResidual p δ g V θ (z, H)) n = 0 := by
  let B := graphTrialCenteredBase Lg cg base
  let f := graphTrialCenteredGraphCoeffs Lg cg corr
  let U := graphTrialCenteredWaveCoeffs Lv cv P₀ wave
  let T := graphTrialActualFormalData p δ B
  let g := trialGraphCoefficientOrbit Lg cg
    (trialUnsmoothedSum (insert 0 (Icc 2 199)) id (trialGraphCoefficient base corr))
  let V := trialProfileCoefficientOrbit Lv cv
    (fun H r ↦ P r + trialUnsmoothedSum (Icc 2 200) id wave H r)
  change graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : Point ↦ B q.1) (z, 0) = 0 →
    ContDiffAt ℝ 203 g (z, 0) → 0 < graphTrialSlope δ g (z, 0) →
    0 < graphTrialMassSq δ g (z, 0) → _ →
    ∀ n ≤ 200, trialTaylorCoeff (fun H ↦ graphTrialResidual p δ g V θ (z, H)) n = 0
  intro hBase hg hs hm hCorr n hn
  have hSlope : ContinuousAt (graphTrialSlope δ g) (z, 0) := by
    apply (contDiffAt_const.add ((hg.fderiv_right (m := 0) (by decide)).clm_apply
      (show ContDiffAt ℝ 0 (trialClockField δ 1 (fun _ : ST ↦ (1, 0))) (z, 0) by
        unfold trialClockField
        fun_prop))).continuousAt
  have hMass := (contDiffAt_graphTrialMassSq_finite (n := 0) (δ := δ)
    (contDiffAt_graphTrialVector_finite (hg.of_le (by decide)) hs.ne')).continuousAt
  have hmap : ContinuousAt (fun r : ℝ ↦ (z, r)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hNear : ∀ᶠ H : ℝ in 𝓝 0,
      ContDiffAt ℝ (200 + 1 + 1 + 1 : ℕ∞ω) g (z, H) ∧
      graphTrialSlope δ g (z, H) ≠ 0 ∧ 0 < graphTrialMassSq δ g (z, H) := by
    filter_upwards [hmap.eventually (hg.eventually (by decide)),
      hmap.eventually (hSlope (isOpen_Ioi.mem_nhds hs)),
      hmap.eventually (hMass (isOpen_Ioi.mem_nhds hm))] with H h₁ h₂ h₃
    exact ⟨h₁, ne_of_gt h₂, h₃⟩
  have hRegP : ContDiff ℝ (202 : ℕ) P₀ := by
    have hEq : (fun t ↦ P (Lv (t, 0) + cv)) = P₀ := funext fun t ↦ hP t 0
    rw [← hEq]
    exact hPC.comp ((Lv.contDiff.comp (contDiff_id.prodMk contDiff_const)).add contDiff_const)
  have hRegU m := contDiff_graphTrialCenteredWave Lv cv m hRegP hw
  have hU m : ContDiff ℝ 202 (fun x ↦ U m x θ) :=
    (hRegU m).comp (contDiff_id.prodMk contDiff_const)
  have hUθ m : ContDiff ℝ 201 (fun x ↦ trialAngleDerivative (U m) x θ) :=
    (contDiff_uncurry_trialAngleDerivative (n := 201) (hRegU m)).comp
      (contDiff_id.prodMk contDiff_const)
  have hAngle m x : ContDiff ℝ 2 (U m x) :=
    ((hRegU m).comp (contDiff_const.prodMk contDiff_id)).of_le (by decide)
  obtain ⟨hOsc, hDrift⟩ := graphTrialCenteredWave_leading p δ B Lv cv wave hP₀ hv
  have hFormal : graphTrialPhaseEval z θ (T.residualCoeff p f U n) = 0 := by
    rcases n with _ | n
    · rw [T.residualCoeff_zero_degree, hOsc, map_zero]
    rcases n with _ | n
    · rw [T.residualCoeff_one_of_one_eq_zero p f U
        (graphTrialCenteredWaveCoeffs_one Lv cv P₀ wave) (hDrift _ _), map_zero]
    rw [T.residualCoeff_eq_linear_add_lower p f U (by omega : 2 ≤ n + 1 + 1) hDrift, add_assoc]
    exact hCorr (n + 1 + 1) (by omega) hn
  have hgEq : graphTrialPhasePolynomial B f θ 200 = g :=
    graphTrialPhasePolynomial_centered_eq Lg cg base corr θ
  have hVEq : trialProfilePolynomial 200 (fun m t x ↦ U m x t) = V :=
    trialProfilePolynomial_centered_eq Lv cv P P₀ wave hP
  have hn' : (n : ℕ∞ω) ≤ 200 := by exact_mod_cast hn
  have hNearN : ∀ᶠ H : ℝ in 𝓝 0,
      ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) g (z, H) ∧
      graphTrialSlope δ g (z, H) ≠ 0 ∧ 0 < graphTrialMassSq δ g (z, H) :=
    hNear.mono fun _ h ↦ ⟨h.1.of_le (by gcongr), h.2⟩
  rw [← hgEq] at hNearN
  rw [← hgEq, ← hVEq,
    trialTaylorCoeff_graphTrialActualResidual_eq_residualCoeff p δ B f U θ z hn
      (fun m _ ↦ (contDiff_graphTrialCenteredGraph_slice Lg cg θ m hb hc).contDiffAt)
      hBase hNearN
      (fun m _ ↦ hAngle m)
      (fun m _ ↦ (hU m).contDiffAt)
      (fun m _ ↦ (hUθ m).contDiffAt),
    hFormal]

private theorem trialJetComparison_self {I X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : I → X} {F : I → X → ℝ} {n : ℕ}
    (h : ∃ C ≥ (0 : ℝ), ∀ i, ContDiffAt ℝ n (F i) (x i) ∧
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k (F i) (x i)‖ ≤ C) :
    TrialJetComparison x (fun _ ↦ 0) n F F := by
  obtain ⟨C, hC, hF⟩ := h
  exact ⟨fun i ↦ (hF i).1, fun i ↦ (hF i).1, C, hC,
    fun i k hk ↦ ⟨(hF i).2 k hk, (hF i).2 k hk, by simp⟩⟩

/-- The centered trial polynomials have a uniform order-201 residual
through 100 slow derivatives. The joint jet bounds require orders 304
and 303, while the coefficient equations are used through degree 200. -/
theorem exists_centered_graphTrialActualResidual_taylor_bound
    {I : Type*} (p : ℕ) (δ : ℝ) (θ : I → ℝ)
    (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W) (cg : I → G) (cv : I → W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ)
    {P₀ v : ℝ → ℝ} (hP : ∀ i t x, P (Lv (t, x) + cv i) = P₀ t)
    (hP₀ : ∀ t, HasDerivAt P₀ (v t) t) (hv : ∀ t, HasDerivAt v (-(P₀ t ^ p)) t)
    (hbC : ContDiff ℝ 201 base) (hfC : ∀ j ∈ Icc 2 199, ContDiff ℝ 201 (corr j))
    (hPC : ContDiff ℝ (202 : ℕ) P) (hvC : ∀ j ∈ Icc 2 200, ContDiff ℝ (202 : ℕ) (wave j))
    {s : Set ST} (hs : IsOpen s) {b R ε μ : ℝ}
    (hb : 0 < b) (hR : 0 ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hx : ∀ z ∈ s, ∀ H ∈ Set.Icc 0 b, ‖(z, H)‖ ≤ R) :
    let B i := graphTrialCenteredBase Lg (cg i) base
    let f i := graphTrialCenteredGraphCoeffs Lg (cg i) corr
    let U i := graphTrialCenteredWaveCoeffs Lv (cv i) P₀ wave
    let T i := graphTrialActualFormalData p δ (B i)
    let g i := trialGraphCoefficientOrbit Lg (cg i)
      (trialUnsmoothedSum (insert 0 (Icc 2 199)) id (trialGraphCoefficient base corr))
    let V i := trialProfileCoefficientOrbit Lv (cv i)
      (fun H r ↦ P r + trialUnsmoothedSum (Icc 2 200) id wave H r)
    (∀ i z, z ∈ s → graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (fun q : Point ↦ B i q.1) (z, 0) = 0) →
    (∀ i z, z ∈ s → ∀ m, 2 ≤ m → m ≤ 200 →
      graphTrialPhaseEval z (θ i)
        ((T i).angleLinearization p (U i 0) (U i m) +
          ((T i).angle (U i 0) * (T i).shiftedAcoustic (m - 1) (f i (m - 1)) +
            (T i).lowerResidualCoeff p (f i) (U i) m)) = 0) →
    (∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b,
      ContDiffAt ℝ 304 (g i) (z, H) ∧
        ∀ k ≤ 304, ‖iteratedFDeriv ℝ k (g i) (z, H)‖ ≤ C) →
    (∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b,
      ContDiffAt ℝ 303 (fun q : (ℝ × ST) × ℝ ↦ V i q.1.1 (q.1.2, q.2)) ((θ i, z), H) ∧
        ∀ k ≤ 303, ‖iteratedFDeriv ℝ k (fun q : (ℝ × ST) × ℝ ↦ V i q.1.1 (q.1.2, q.2))
          ((θ i, z), H)‖ ≤ C) →
    (∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b, ε ≤ graphTrialSlope δ (g i) (z, H)) →
    (∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b, μ ≤ graphTrialMassSq δ (g i) (z, H)) →
    ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b, ∀ m ≤ 100,
      ‖iteratedFDeriv ℝ m (fun y ↦ graphTrialResidual p δ (g i) (V i) (θ i) (y, H)) z‖ ≤
        C * H ^ (201 : ℕ) := by
  let g i := trialGraphCoefficientOrbit Lg (cg i)
    (trialUnsmoothedSum (insert 0 (Icc 2 199)) id (trialGraphCoefficient base corr))
  let V i := trialProfileCoefficientOrbit Lv (cv i)
    (fun H r ↦ P r + trialUnsmoothedSum (Icc 2 200) id wave H r)
  dsimp only
  intro hbase hCorr hgraph hprofile hSlope hMass
  let K := I × s × Set.Icc (0 : ℝ) b
  let x (i : K) : Point := (i.2.1, i.2.2)
  let t (i : K) := θ i.1
  have hw : ∀ _ : K, (0 : ℝ) ≤ 0 := fun _ ↦ le_rfl
  obtain ⟨Cg, hCg, hg⟩ := hgraph
  obtain ⟨Cv, hCv, hV⟩ := hprofile
  have hgc : TrialJetComparison x (fun _ ↦ 0) 304 (fun i ↦ g i.1) (fun i ↦ g i.1) :=
    trialJetComparison_self ⟨Cg, hCg, fun i ↦ hg i.1 _ i.2.1.property _ i.2.2.property⟩
  let W (i : K) (q : (ℝ × ST) × ℝ) := V i.1 q.1.1 (q.1.2, q.2)
  have hvc : TrialJetComparison (fun i ↦ ((t i, (x i).1), (x i).2)) (fun _ ↦ 0) 303 W W :=
    trialJetComparison_self ⟨Cv, hCv, fun i ↦ hV i.1 _ i.2.1.property _ i.2.2.property⟩
  obtain ⟨hV₀, hV₁, hV₂⟩ := trialJetComparison_profileAngleSlices x t hw hvc
  have hE := trialJetComparison_graphTrialResidual (n := 301) p δ hgc hw hR
    (fun i ↦ hx _ i.2.1.property _ i.2.2.property) hε hμ
    (fun i ↦ let h := hSlope i.1 _ i.2.1.property _ i.2.2.property; ⟨h, h⟩)
    (fun i ↦ let h := hMass i.1 _ i.2.1.property _ i.2.2.property; ⟨h, h⟩)
    t hV₀ hV₁ hV₂
  obtain ⟨C, hC, hCb⟩ := hE.bounds
  refine ⟨C / ((Nat.factorial 200 : ℕ) : ℝ), div_nonneg hC (Nat.cast_nonneg _), ?_⟩
  intro i z hz H hH m hm
  apply norm_iteratedFDeriv_trialSlice_le_of_taylor_coeff_eq_zero hs hb hH hz
  · intro y hy r hr
    exact (hE.smooth_left (i, ⟨y, hy⟩, ⟨r, hr⟩)).of_le
      (Nat.cast_le.mpr (by omega : m + 201 ≤ 301))
  · intro r hr
    exact (hCb (i, ⟨z, hz⟩, ⟨r, hr⟩) (m + 201) (by omega)).1
  · intro y hy
    have hzero : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb.le⟩
    exact trialTaylorCoeff_graphTrialCenteredResidual_eq_zero
      p δ Lg Lv (cg i) (cv i) base corr P wave (θ i) y (hP i) hP₀ hv hbC hfC hPC hvC
      (hbase i y hy) ((hg i y hy 0 hzero).1.of_le (by decide))
      (hε.trans_le (hSlope i y hy 0 hzero)) (hμ.trans_le (hMass i y hy 0 hzero))
      (hCorr i y hy)

end Coefficients

section Smoothing

open MeasureTheory

variable {G W : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The degree-200 coefficient equations and the smoothing comparison
give centered residual decay of order 201 through 100 spatial derivatives. -/
theorem exists_centered_graphTrialActualSmoothedResidual_spatial_decay
    {I : Type*} (p : ℕ) (δ : ℝ) (θ : I → ℝ)
    (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W) (cg : I → G) (cv : I → W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ)
    {P₀ v : ℝ → ℝ} (hP : ∀ i t x, P (Lv (t, x) + cv i) = P₀ t)
    (hP₀ : ∀ t, HasDerivAt P₀ (v t) t) (hv : ∀ t, HasDerivAt v (-(P₀ t ^ p)) t)
    (hbC : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ r, ‖iteratedFDeriv ℝ k base r‖ ≤ B)
    (hfC : ∀ l ∈ Icc 2 199, ContDiff ℝ (1101 : ℕ) (corr l))
    (hfB : ∀ l ∈ Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ r, ‖iteratedFDeriv ℝ k (corr l) r‖ ≤ B)
    (hPC : ContDiff ℝ ∞ P)
    (hvC : ∀ l ∈ Icc 2 200, ContDiff ℝ (1101 : ℕ) (wave l))
    (hvB : ∀ l ∈ Icc 2 200, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ r, ‖iteratedFDeriv ℝ k (wave l) r‖ ≤ B)
    {s : Set ST} (hs : IsOpen s) {b R ε μ : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hR : 0 ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hx : ∀ z ∈ s, ∀ H ∈ Set.Icc 0 b, ‖(z, H)‖ ≤ R) :
    let B i := graphTrialCenteredBase Lg (cg i) base
    let f i := graphTrialCenteredGraphCoeffs Lg (cg i) corr
    let U i := graphTrialCenteredWaveCoeffs Lv (cv i) P₀ wave
    let T i := graphTrialActualFormalData p δ (B i)
    let Χ := trialUnsmoothedSum (insert 0 (Icc 2 199)) id (trialGraphCoefficient base corr)
    let Z := fun H r ↦ P r + trialUnsmoothedSum (Icc 2 200) id wave H r
    let ψ i := trialGraphCoefficientOrbit Lg (cg i) Χ
    let V i := trialProfileCoefficientOrbit Lv (cv i) Z
    let gs i := trialGraphCoefficientOrbit Lg (cg i) (trialSmoothedGraph base corr)
    let vs i := trialProfileCoefficientOrbit Lv (cv i) (trialSmoothedWave P wave)
    (∀ i z, z ∈ s → graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (fun q : Point ↦ B i q.1) (z, 0) = 0) →
    (∀ i z, z ∈ s → ∀ m, 2 ≤ m → m ≤ 200 →
      graphTrialPhaseEval z (θ i)
        ((T i).angleLinearization p (U i 0) (U i m) +
          ((T i).angle (U i 0) * (T i).shiftedAcoustic (m - 1) (f i (m - 1)) +
            (T i).lowerResidualCoeff p (f i) (U i) m)) = 0) →
    (hgraph : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b,
      ContDiffAt ℝ 304 (ψ i) (z, H) ∧
        ∀ k ≤ 304, ‖iteratedFDeriv ℝ k (ψ i) (z, H)‖ ≤ C) →
    (hprofile : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b,
      ContDiffAt ℝ 303 (fun q : (ℝ × ST) × ℝ ↦ V i q.1.1 (q.1.2, q.2)) ((θ i, z), H) ∧
        ∀ k ≤ 303, ‖iteratedFDeriv ℝ k (fun q : (ℝ × ST) × ℝ ↦ V i q.1.1 (q.1.2, q.2))
          ((θ i, z), H)‖ ≤ C) →
    (hslope : ∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b, ε ≤ graphTrialSlope δ (ψ i) (z, H)) →
    (hmass : ∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b, μ ≤ graphTrialMassSq δ (ψ i) (z, H)) →
    ∀ Ag Av : ℝ, 0 ≤ Ag → 0 ≤ Av →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Set.Ioc 0 b, ∀ j m, j + m ≤ 103 →
      ‖iteratedFDeriv ℝ m (fun r ↦ trialLogDerivative^[j] (fun h ↦ Χ h r) H)
        (Lg (0, y) + cg i)‖ ≤ Ag) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Set.Ioc 0 b, ∀ j m, j + m ≤ 102 →
      ‖iteratedFDeriv ℝ m (fun r ↦ trialLogDerivative^[j] (fun h ↦ Z h r) H)
        (Lv (θ i, (0, y)) + cv i)‖ ≤ Av) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Set.Ioc 0 b, ε ≤ graphTrialSlope δ (gs i) ((0, y), H)) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Set.Ioc 0 b,
      ∀ᶠ q : Point in 𝓝 ((0, y), H), μ ≤ graphTrialMassSq δ (gs i) q ∧
        μ ≤ graphTrialMassSq δ (ψ i) q) →
    ∃ C ≥ (0 : ℝ), ∀ i y, (0, y) ∈ s → ∀ H ∈ Set.Ioc 0 b, ∀ m ≤ 100,
      ‖iteratedFDeriv ℝ m (fun x ↦ graphTrialResidual p δ (gs i) (vs i) (θ i) ((0, x), H)) y‖ ≤
        C * H ^ (201 : ℕ) := by
  dsimp only
  intro hbase hCorr hgraph hprofile hslope hmass Ag Av hAg hAv hglog hvlog hss hms
  let Χ := trialUnsmoothedSum (insert 0 (Icc 2 199)) id (trialGraphCoefficient base corr)
  let Z := fun H r ↦ P r + trialUnsmoothedSum (Icc 2 200) id wave H r
  let ψ i := trialGraphCoefficientOrbit Lg (cg i) Χ
  let V i := trialProfileCoefficientOrbit Lv (cv i) Z
  let gs i := trialGraphCoefficientOrbit Lg (cg i) (trialSmoothedGraph base corr)
  let vs i := trialProfileCoefficientOrbit Lv (cv i) (trialSmoothedWave P wave)
  obtain ⟨B, hB, hBt⟩ := exists_centered_graphTrialActualResidual_taylor_bound p δ θ
    Lg Lv cg cv base corr P wave hP hP₀ hv (hbC.of_le (by decide))
    (fun l hl ↦ (hfC l hl).of_le (by decide)) (hPC.of_le (by simp))
    (fun l hl ↦ (hvC l hl).of_le (by decide)) hs hb hR hε hμ hx
    hbase hCorr hgraph hprofile hslope hmass
  let K := I × {y : Space // (0, y) ∈ s} × Set.Ioc (0 : ℝ) b
  let kH (i : K) : ℝˣ := Units.mk0 i.2.2.val i.2.2.property.1.ne'
  let ky (i : K) : Space := i.2.1
  have hK (i : K) : (kH i : ℝ) ∈ Set.Ioc 0 b := i.2.2.property
  have hK₀ (i : K) : (kH i : ℝ) ∈ Set.Icc 0 b := ⟨(hK i).1.le, (hK i).2⟩
  obtain ⟨D, hD, hDt⟩ := exists_graphTrialResidual_trialSmoothed_error_bound p δ
    kH (fun _ => 0) ky (fun i => θ i.1) 100 (by decide)
    (fun i => ⟨(hK i).1, (hK i).2.trans hb₁⟩) hR
    (fun i => ((norm_snd_le ((0 : ℝ), ky i)).trans
      (norm_fst_le ((0, ky i), (kH i : ℝ)))).trans (hx _ i.2.1.property _ (hK₀ i)))
    hε hμ Lg Lv (fun i => cg i.1) (fun i => cv i.1)
    base corr P wave hbC hbB hfC hfB (hPC.of_le (by simp)) hvC hvB
    Ag Av hAg hAv (fun i j m hm => hglog i.1 _ i.2.1.property _ (hK i) j m hm)
    (fun i j m hm => hvlog i.1 _ i.2.1.property _ (hK i) j m hm)
    (fun i => ⟨hss i.1 _ i.2.1.property _ (hK i), hslope i.1 _ i.2.1.property _ (hK₀ i)⟩)
    (fun i => hms i.1 _ i.2.1.property _ (hK i))
  refine ⟨B + D, add_nonneg hB hD, ?_⟩
  intro i y hy H hH m hm
  let E := graphTrialResidual p δ (ψ i) (V i) (θ i)
  let Es := graphTrialResidual p δ (gs i) (vs i) (θ i)
  let i₀ : K := (i, ⟨y, hy⟩, ⟨H, hH⟩)
  have hD₀ : ‖iteratedFDeriv ℝ m (fun q : Point => Es (q.1, H * q.2) -
      E (q.1, H * q.2)) ((0, y), 1)‖ ≤ D * H ^ (400 : ℕ) := by
    have hzero : trialGraphTimeShift 0 = id := by
      funext q
      change q + (0 : Point) = q
      exact add_zero q
    simpa [i₀, kH, ky, Es, E, gs, vs, ψ, V, Χ, Z, hzero, Function.comp_def]
      using hDt i₀ m hm
  obtain ⟨Bg, _, hBg⟩ := hgraph
  obtain ⟨Bv, _, hBv⟩ := hprofile
  have hH₀ : H ∈ Set.Icc 0 b := ⟨hH.1.le, hH.2⟩
  have hE : ContDiffAt ℝ 100 E ((0, y), H) :=
    contDiffAt_graphTrialResidual_of_joint
      ((hBg i _ hy _ hH₀).1.of_le (by norm_num)) ((hBv i _ hy _ hH₀).1.of_le (by norm_num))
      (hε.trans_le (hslope i _ hy _ hH₀)) (hμ.trans_le (hmass i _ hy _ hH₀))
  have hEs : ContDiffAt ℝ 100 Es ((0, y), H) := contDiffAt_graphTrialResidual_of_joint
    ((contDiffAt_residualSmoothedGraph hbC.continuous
      (fun l hl => (hfC l hl).continuous) Lg (cg i) hH.1).of_le (by simp))
    ((contDiffAt_residualSmoothedWave hPC (fun l hl => (hvC l hl).continuous)
      Lv (cv i) (q := ((θ i, (0, y)), H)) hH.1).of_le (by simp))
    (hε.trans_le (hss i y hy H hH)) (hμ.trans_le ((hms i y hy H hH).self_of_nhds.1))
  have hmap : ContDiffAt ℝ m (fun q : Point => (q.1, H * q.2)) ((0, y), 1) :=
    contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd)
  have heval : (fun q : Point => (q.1, H * q.2)) ((0, y), 1) = ((0, y), H) := by simp
  have hdiff₀ : ContDiffAt ℝ m (Es - E) ((fun q : Point => (q.1, H * q.2)) ((0, y), 1)) :=
    heval.symm ▸ (hEs.sub hE).of_le (Nat.cast_le.mpr hm)
  have hdiff := hdiff₀.comp ((0, y), 1) hmap
  have hsp : ‖iteratedFDeriv ℝ m (fun x : Space => Es ((0, x), H) - E ((0, x), H)) y‖ ≤
      D * H ^ (400 : ℕ) := by
    simpa only [Function.comp_apply, Pi.sub_apply, mul_one] using
      (norm_iteratedFDeriv_trialSpatial_le (a := 0) (H := 1) hdiff).trans hD₀
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  have hEx : ContDiffAt ℝ m (fun z : ST => E (z, H)) (L y + 0) := by
    simpa [L, Function.comp_def] using (hE.of_le (Nat.cast_le.mpr hm)).comp (0, y)
      (contDiffAt_id.prodMk (contDiffAt_const (c := H)))
  have hsmall : ‖iteratedFDeriv ℝ m (fun x : Space => E ((0, x), H)) y‖ ≤
      B * H ^ (201 : ℕ) := by
    have ha := norm_iteratedFDeriv_trialAffine_le L 0 (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Space) hEx
    exact (by simpa [L] using ha :
      ‖iteratedFDeriv ℝ m (fun x : Space => E ((0, x), H)) y‖ ≤
        ‖iteratedFDeriv ℝ m (fun z : ST => E (z, H)) (0, y)‖).trans
      (hBt i (0, y) hy H hH₀ m hm)
  have hEslice : ContDiffAt ℝ m (fun x : Space => Es ((0, x), H)) y :=
    (hEs.of_le (Nat.cast_le.mpr hm)).comp y
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)
  have hEslice₀ : ContDiffAt ℝ m (fun x : Space => E ((0, x), H)) y :=
    (hE.of_le (Nat.cast_le.mpr hm)).comp y
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)
  have hsimp : iteratedFDeriv ℝ m (fun x : Space => Es ((0, x), H) - E ((0, x), H)) y =
      iteratedFDeriv ℝ m (fun x : Space => Es ((0, x), H)) y -
      iteratedFDeriv ℝ m (fun x : Space => E ((0, x), H)) y :=
    iteratedFDeriv_sub_apply hEslice hEslice₀
  rw [hsimp] at hsp
  exact norm_le_pow_201_of_smoothing hH.1.le (hH.2.trans hb₁) hD hsmall hsp


/-- For the physical clock, the signed smoothed graph correction source
has order-199 decay through 100 spatial derivatives. The centered
coefficient charts supply the angle and component realizations. -/
theorem exists_graphTrialActualSmoothedCorrectionSource_spatial_decay
    {p : ℕ} (hp : 1 < p)
    {h δ t₀ : ℝ} (hh : 0 < h) (ht₀ : 0 ≤ t₀)
    (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ)
    {P₀ v : ℝ → ℝ} (hP : ∀ t z, P (Lv (t, z)) = P₀ t)
    (hP₀ : ∀ t, HasDerivAt P₀ (v t) t) (hv : ∀ t, HasDerivAt v (-(P₀ t ^ p)) t)
    (ref : ST → ℝ) (href : ContDiff ℝ ∞ ref)
    (hbC : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ r, ‖iteratedFDeriv ℝ k base r‖ ≤ B)
    (hfC : ∀ l ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (corr l))
    (hfB : ∀ l ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ r, ‖iteratedFDeriv ℝ k (corr l) r‖ ≤ B)
    (hPC : ContDiff ℝ ∞ P)
    (hvC : ∀ l ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (wave l))
    (hvB : ∀ l ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ r, ‖iteratedFDeriv ℝ k (wave l) r‖ ≤ B)
    {s : Set ST} (hs : IsOpen s) {b R ε μ : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hR : 0 ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hx : ∀ z ∈ s, ∀ H ∈ Set.Icc 0 b, ‖(z, H)‖ ≤ R)
    {D : Set Space} (ho : IsOpen D) (hD : ∀ y ∈ D, (0, y) ∈ s)
    (hH : ∀ a > t₀, acousticScale h δ a ∈ Set.Ioc 0 b) :
    let θ := fun a : Set.Ioi t₀ => acousticFastPhase h δ a
    let cg := fun a : Set.Ioi t₀ => Lg (a, 0)
    let cv := fun a : Set.Ioi t₀ => Lv (0, (a, 0))
    let Χ := trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr)
    let Z := fun H r => P r + trialUnsmoothedSum (Finset.Icc 2 200) id wave H r
    let ψ i := trialGraphCoefficientOrbit Lg (cg i) Χ
    let V i := trialProfileCoefficientOrbit Lv (cv i) Z
    let gs i := trialGraphCoefficientOrbit Lg (cg i) (trialSmoothedGraph base corr)
    let B i := graphTrialCenteredBase Lg (cg i) base
    let f i := graphTrialCenteredGraphCoeffs Lg (cg i) corr
    let U i := graphTrialCenteredWaveCoeffs Lv (cv i) P₀ wave
    let T i := graphTrialActualFormalData p δ (B i)
    (∀ i z, z ∈ s → graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (fun q : Point ↦ B i q.1) (z, 0) = 0) →
    (∀ i z, z ∈ s → ∀ m, 2 ≤ m → m ≤ 200 →
      graphTrialPhaseEval z (θ i)
        ((T i).angleLinearization p (U i 0) (U i m) +
          ((T i).angle (U i 0) * (T i).shiftedAcoustic (m - 1) (f i (m - 1)) +
            (T i).lowerResidualCoeff p (f i) (U i) m)) = 0) →
    (hgraph : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b,
      ContDiffAt ℝ 304 (ψ i) (z, H) ∧
        ∀ k ≤ 304, ‖iteratedFDeriv ℝ k (ψ i) (z, H)‖ ≤ C) →
    (hprofile : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b,
      ContDiffAt ℝ 303 (fun q : (ℝ × ST) × ℝ => V i q.1.1 (q.1.2, q.2)) ((θ i, z), H) ∧
        ∀ k ≤ 303, ‖iteratedFDeriv ℝ k (fun q : (ℝ × ST) × ℝ => V i q.1.1 (q.1.2, q.2))
          ((θ i, z), H)‖ ≤ C) →
    (hslope : ∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b, ε ≤ graphTrialSlope δ (ψ i) (z, H)) →
    (hmass : ∀ i z, z ∈ s → ∀ H ∈ Set.Icc 0 b, μ ≤ graphTrialMassSq δ (ψ i) (z, H)) →
    ∀ Ag Av : ℝ, 0 ≤ Ag → 0 ≤ Av →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Set.Ioc 0 b, ∀ j m, j + m ≤ 103 →
      ‖iteratedFDeriv ℝ m (fun r => trialLogDerivative^[j] (fun h => Χ h r) H)
        (Lg (0, y) + cg i)‖ ≤ Ag) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Set.Ioc 0 b, ∀ j m, j + m ≤ 102 →
      ‖iteratedFDeriv ℝ m (fun r => trialLogDerivative^[j] (fun h => Z h r) H)
        (Lv (θ i, (0, y)) + cv i)‖ ≤ Av) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Set.Ioc 0 b, ε ≤ graphTrialSlope δ (gs i) ((0, y), H)) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Set.Ioc 0 b,
      ∀ᶠ q : Point in 𝓝 ((0, y), H), μ ≤ graphTrialMassSq δ (gs i) q ∧
        μ ≤ graphTrialMassSq δ (ψ i) q) →
    let g := graphTrialSmoothedOrbit Lg base corr
    let graph := graphTrialPatched h δ ref g
    let S := fun a y => physicalGraphSigma p graph (a, y) ^ (1 / 2 : ℝ)
    let Vclock := graphTrialSpatialClockProfile Lv P wave
    (∀ z ∈ Set.Ioi t₀ ×ˢ D, 0 < phaseGraphSlope 1 graph z ∧ 0 < physicalGraphRadicand graph z) →
    (∃ M ≥ (0 : ℝ), ∀ a > t₀, ∀ y ∈ D, ∀ m ≤ 100, ‖iteratedFDeriv ℝ m (S a) y‖ ≤ M) →
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ a > t₀, ∀ y ∈ D, ∀ m ≤ 100,
      ‖iteratedFDeriv ℝ m (fun x =>
        graphCorrectionTrialSource p graph h δ (Vclock ∘ graphTrialClock (0 : ℝ) h δ) (a, x)) y‖ ≤
          C m * acousticScale h δ a ^ (199 : ℕ) := by
  dsimp only
  intro hbase hCorr hgraph hprofile hslope hmass Ag Av hAg hAv hglog hvlog hss hms hgeo hSb
  have hPc (i : Set.Ioi t₀) (t : ℝ) (z : ST) : P (Lv (t, z) + Lv (0, (i, 0))) = P₀ t := by
    rw [← map_add]
    simpa only [Prod.fst_add, Prod.mk_add_mk, add_zero] using hP t (z + ((i : ℝ), 0))
  obtain ⟨B, hB, hBt⟩ := exists_centered_graphTrialActualSmoothedResidual_spatial_decay
    p δ (fun a : Set.Ioi t₀ ↦ acousticFastPhase h δ a) Lg Lv (fun a ↦ Lg (a, 0))
    (fun a ↦ Lv (0, (a, 0))) base corr P wave hPc hP₀ hv
    hbC hbB hfC hfB hPC hvC hvB hs hb hb₁ hR hε hμ hx
    hbase hCorr hgraph hprofile hslope hmass Ag Av hAg hAv hglog hvlog hss hms
  exact exists_graphTrialPhysicalDecay_of_centered hp hh ht₀ ho Lg Lv base corr P wave ref href
    hbC.continuous (fun l hl ↦ (hfC l hl).continuous) hPC (fun l hl ↦ (hvC l hl).continuous)
    hH hB hgeo
    (fun a ha y hy ↦ hε.trans_le (hss ⟨a, ha⟩ y (hD y hy) _ (hH a ha)))
    hSb
    (fun a ha y hy ↦ (hms ⟨a, ha⟩ y (hD y hy) _ (hH a ha)).mono
      (fun _ hq ↦ hμ.trans_le hq.1))
    (fun a ha y hy m hm ↦ hBt ⟨a, ha⟩ y (hD y hy) _ (hH a ha) m hm)

end Smoothing

end NLW
