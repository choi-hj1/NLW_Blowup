module

public import NLW.Radial.JoinedBasicBTransferred

import all NLW.Radial.JoinedPrincipalRealization
import all NLW.Radial.JoinedActualWaveBudget

/-! # Operator-norm inputs for the transferred basic estimate

Proves the shell coefficient and wave-compression operator-norm bounds
used in `eventually_joined_basic_B_of_transferred_principal`, from
pointwise bounds on the coefficient profile and its radial derivative
and an almost-everywhere phasewise bound on the chart wave operators.
Restates the main theorem of `NLW.Radial.JoinedBasicBTransferred` with
those three operator-norm inputs discharged.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "Y" => OuterTorus × UnitSphere
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => PlaneL2 →L[ℂ] PlaneL2
local notation "EndS" => Module.End ℂ 𝓢(Space, ℂ)
local notation "jw" => shellWaveEmbedding

private theorem norm_sq_eq_integral_norm_sq {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : Lp E 2 μ) :
    ‖u‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂μ := by
  have hr : (⟪u, u⟫_ℂ).re = Complex.reCLM (∫ z, ⟪u z, u z⟫_ℂ ∂μ) := by
    rw [Complex.reCLM_apply]
    exact congrArg (fun z : ℂ => z.re) (L2.inner_def (𝕜 := ℂ) u u)
  rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner u u)] at hr
  have hl : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
    simpa only [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [hl] at hr
  rw [hr]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [Complex.reCLM_apply]
  simpa only [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) (u z)

private theorem integrable_norm_sq_Lp {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : Lp E 2 μ) :
    Integrable (fun z => ‖u z‖ ^ 2) μ := by
  refine (Complex.reCLM.integrable_comp (L2.integrable_inner u u)).congr ?_
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [Complex.reCLM_apply]
  simpa only [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) (u z)

/-- Operator-norm bound for a phase multiplication on the full-line
physical shell from a pointwise bound at a fixed phase. -/
theorem norm_joinedPhaseShellMul_le {S M : ℝ} {q : ℝ → C(Y, ℝ)}
    (hq : Continuous q) (hqc : HasCompactSupport q) (hM : 0 ≤ M) (θ : OuterTorus)
    (hbound : ∀ x z, |q x (θ, z)| ≤ M) :
    ‖joinedPhaseShellMul S q hq hqc θ‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun w => ?_
  set f := joinedPhaseShellMul S q hq hqc θ w
  have hsq : ‖f‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq f, mul_pow, norm_sq_eq_integral_norm_sq w,
      ← integral_const_mul]
    refine integral_mono_ae (integrable_norm_sq_Lp f)
      ((integrable_norm_sq_Lp w).const_mul (M ^ 2)) ?_
    filter_upwards [joinedPhaseShellMul_ae S hq hqc θ w] with z hz
    rw [hz, norm_mul, joinedPhaseProfile, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hbound z.2 z.1) 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp hsq

/-- Operator-norm bound for a phase compression on the physical shell
from an almost-everywhere phasewise operator-norm bound. -/
theorem norm_joinedActualWaveCompression_le_of_ae {a b S M : ℝ}
    (F : C(OuterTorus, Lp ℂ 2 ((physicalSphereArea S).prod (volume : Measure ℝ)) →L[ℂ]
      Lp ℂ 2 ((physicalSphereArea S).prod (volume : Measure ℝ))))
    (hM : 0 ≤ M) (hbound : ∀ᵐ θ ∂outerTorusMeasure, ‖F θ‖ ≤ M) :
    ‖joinedActualWaveCompression (a := a) (b := b) F‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u => ?_
  set T := joinedActualWaveCompression (a := a) (b := b) F
  set P := joinedNativePhaseSliceLine a b S
  have hlift : ‖joinedActualWavePhaseLift F (P u)‖ ≤ M * ‖P u‖ := by
    set g := joinedActualWavePhaseLift F (P u)
    have hsq : ‖g‖ ^ 2 ≤ (M * ‖P u‖) ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq g, mul_pow, norm_sq_eq_integral_norm_sq (P u),
        ← integral_const_mul]
      refine integral_mono_ae (integrable_norm_sq_Lp g)
        ((integrable_norm_sq_Lp (P u)).const_mul (M ^ 2)) ?_
      filter_upwards [joinedActualWavePhaseLift_ae F (P u), hbound] with θ hθ hFθ
      rw [hθ, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((F θ).le_of_opNorm_le hFθ (P u θ)) 2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp hsq
  have hinner : ‖T u‖ ^ 2 ≤ (M * ‖u‖) * ‖T u‖ := by
    calc
      ‖T u‖ ^ 2 = ⟪T u, T u⟫_ℝ := (real_inner_self_eq_norm_sq (T u)).symm
      _ = (⟪joinedActualWavePhaseLift F (P u), P (T u)⟫_ℂ).re :=
            inner_joinedActualWaveCompression F u (T u)
      _ ≤ ‖⟪joinedActualWavePhaseLift F (P u), P (T u)⟫_ℂ‖ :=
            Complex.re_le_norm _
      _ ≤ ‖joinedActualWavePhaseLift F (P u)‖ * ‖P (T u)‖ :=
            norm_inner_le_norm _ _
      _ ≤ (M * ‖P u‖) * ‖P (T u)‖ :=
            mul_le_mul_of_nonneg_right hlift (norm_nonneg _)
      _ = (M * ‖u‖) * ‖T u‖ := by rw [P.norm_map, P.norm_map]
  by_cases h0 : ‖T u‖ = 0
  · rw [h0]
    exact mul_nonneg hM (norm_nonneg u)
  · have hpos : 0 < ‖T u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_right (by simpa only [sq] using hinner) hpos

/-- Operator-norm bound for a native shell coefficient multiplier from a
pointwise bound on its radial support interval. -/
theorem norm_joinedCoefficientMul_le {a b S M : ℝ} {q : ℝ → C(Y, ℝ)}
    (hq : Continuous q) (hqc : HasCompactSupport q) (hqs : tsupport q ⊆ Ioc a b)
    (hM : 0 ≤ M) (hbound : ∀ x ∈ Ioc a b, ∀ z, |q x z| ≤ M) :
    ‖joinedCoefficientMul a b S q hq hqc‖ ≤ M := by
  rw [joinedCoefficientMul_eq_joinedActualWaveCompression hq hqc]
  refine norm_joinedActualWaveCompression_le _ hM fun θ => ?_
  refine norm_joinedPhaseShellMul_le hq hqc hM θ fun x z => ?_
  by_cases hx : x ∈ Ioc a b
  · exact hbound x hx (θ, z)
  · have hzero : q x = 0 := by
      by_contra h
      exact hx (hqs (subset_tsupport q h))
    rw [hzero]
    simpa only [zero_apply, abs_zero] using hM

/-- Operator-norm bound for a chart-sum operator on the physical shell
from a uniform bound on the chart operators and the squared-cutoff bound. -/
theorem norm_joinedActualWaveChartFamily_le {ι : Type*} (I : Finset ι) {S M : ℝ}
    (hS : 0 < S) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A : ι → C(OuterTorus, Op)) (hM : 0 ≤ M) (θ : OuterTorus)
    (hbound : ∀ i ∈ I, ‖A i θ‖ ≤ M) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    ‖joinedActualWaveChartFamily I B A θ‖ ≤ M := by
  intro B
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun w => ?_
  set v := joinedActualWaveChartFamily I B A θ w
  have hv_sq : ‖v‖ ^ 2 ≤ (M * ‖w‖) * ‖v‖ := by
    have hre : ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
    have hcs : ∑ i ∈ I, ‖B i w‖ * ‖B i v‖ ≤
        Real.sqrt (∑ i ∈ I, ‖B i w‖ ^ 2) * Real.sqrt (∑ i ∈ I, ‖B i v‖ ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq I (fun i => ‖B i w‖) (fun i => ‖B i v‖)
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hsq
    have hw_sum : Real.sqrt (∑ i ∈ I, ‖B i w‖ ^ 2) ≤ ‖w‖ := by
      refine Real.sqrt_le_iff.mpr ⟨norm_nonneg w, ?_⟩
      simpa only [one_mul] using sum_norm_sq_l2ShellWaveChart_le I hS y χ hχ hχb hk w
    have hv_sum : Real.sqrt (∑ i ∈ I, ‖B i v‖ ^ 2) ≤ ‖v‖ := by
      refine Real.sqrt_le_iff.mpr ⟨norm_nonneg v, ?_⟩
      simpa only [one_mul] using sum_norm_sq_l2ShellWaveChart_le I hS y χ hχ hχb hk v
    calc
      ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := hre
      _ ≤ ‖⟪v, v⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖∑ i ∈ I, ⟪A i θ (B i w), B i v⟫_ℂ‖ := by
            rw [show v = chartOperatorSum I B (fun i => A i θ) w from rfl,
              inner_chartOperatorSum]
      _ ≤ ∑ i ∈ I, ‖⟪A i θ (B i w), B i v⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ I, M * (‖B i w‖ * ‖B i v‖) := by
            refine Finset.sum_le_sum fun i hi => ?_
            calc
              ‖⟪A i θ (B i w), B i v⟫_ℂ‖ ≤ ‖A i θ (B i w)‖ * ‖B i v‖ :=
                norm_inner_le_norm _ _
              _ ≤ (M * ‖B i w‖) * ‖B i v‖ :=
                mul_le_mul_of_nonneg_right
                  ((A i θ).le_of_opNorm_le (hbound i hi) _) (norm_nonneg _)
              _ = M * (‖B i w‖ * ‖B i v‖) := mul_assoc _ _ _
      _ = M * ∑ i ∈ I, ‖B i w‖ * ‖B i v‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ M * (Real.sqrt (∑ i ∈ I, ‖B i w‖ ^ 2) * Real.sqrt (∑ i ∈ I, ‖B i v‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs hM
      _ ≤ M * (‖w‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hw_sum hv_sum (Real.sqrt_nonneg _) (norm_nonneg _)) hM
      _ = (M * ‖w‖) * ‖v‖ := (mul_assoc _ _ _).symm
  by_cases h0 : ‖v‖ = 0
  · rw [h0]
    exact mul_nonneg hM (norm_nonneg w)
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_right (by simpa only [sq] using hv_sq) hpos

/-- Section 5.4, (5.40), (5.37), and Lemma 5.5, with the interior coefficient of Section 6.1, (5.7).
Discharges the three operator-norm hypotheses `‖P‖ ≤ C * ε`, `‖P'‖ ≤ Dnorm * ε`, and `‖S₀‖ ≤ C` of
`eventually_joined_basic_B_of_transferred_principal` from pointwise bounds on `p` and `deriv p` and
an almost-everywhere phasewise bound on the chart wave operators. -/
theorem eventually_joined_basic_B_of_transferred_principal_inputs
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) (m : ℕ) {S Rball ℓ α : ℝ} (hS : 0 < S)
    (hα : 0 < α) (hα₁ : α ≤ 1 / 4) (v₀ : ℝ → ℝ)
    (y : ι → UnitSphere) (χ : ι → UnitSphere → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hzero : ∀ i z, z ∉ frameChartUnitHemisphere (y i) → χ i z = 0)
    (x : Space) (hx₀ : x 0 = 1) (hx₁ : x 1 = 0) (hx₂ : x 2 = 0)
    {C Rc Δc Qc Dload Dnorm : ℝ}
    (hC : 0 ≤ C) (hRc : 0 ≤ Rc) (hΔ : 0 ≤ Δc) (hQc : 0 ≤ Qc)
    (hDload : 0 ≤ Dload) (hDnorm₀ : 0 ≤ Dnorm) (hDnorm : 5 * (m : ℝ) * Dnorm ≤ C)
    {Berr loss Cx CbErr Ct : ℝ} {mx mb mt : ℕ}
    (hCx : 0 ≤ Cx) (hCbErr : 0 ≤ CbErr) (hCt : 0 ≤ Ct)
    (hloss : loss < Berr - (max mx (max mb mt) : ℕ)) :
    ∃ Nmin : ℕ, 56033280 ≤ Nmin ∧ ∀ N ≥ Nmin,
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ (he : 0 < ε),
      let c := radialOuterCoefficients ε ℓ α v₀
      let a := -3 * radialCut ε / ε
      let b := c.xc
      let Hx := JoinedPhysicalShellScalarL2 a b S
      let χs := fun (i : ι) (z : UnitSphere × ℝ) => χ i z.1
      let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χs i)
        ((hχ i).comp measurable_fst) (fun z => hχb i z.1)
      ∀ (p : ℝ → C(Y, ℝ)) (hp : ContDiff ℝ 2 p) (hpc : HasCompactSupport p),
      tsupport p ⊆ Ioc a b →
      (∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χs i z) ^ 2 ≤ 1) →
      (∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ),
        z.2 ∈ Ioc a b → ∑ i ∈ I, (χs i z) ^ 2 = 1) →
      ∀ (A Dφ : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, PlaneL2))
        (load : OuterTorus → ι → PlaneL2) (Ω : ℝ × ℝ)
        (cutoffs : OuterTorus → ι → AngularIndex N → Op),
      (∀ θ, ∀ i ∈ I, ∑ k, cutoffs θ i k = ContinuousLinearMap.id ℂ PlaneL2) →
      (∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (Dφ i θ) 0) →
      (∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0) →
      (∀ i ∈ I, ∀ θ s t, ⟪A i θ s, t⟫_ℂ = ⟪s, A i θ t⟫_ℂ) →
      ∀ (τ : ℝ) (_ : τ ≠ 0) (j : ℕ), j ≤ m →
      ∀ (U V F L Rx Ex hx : Hx) (A₀ Ib pb₀ pb Cb Sb Zenergy : ℝ),
      0 ≤ Ib → 0 ≤ Cb → 0 ≤ Sb →
      let avg := joinedShellAverage a b S τ
      let avgD := joinedShellAverageDeriv a b S τ
      let P := joinedCoefficientMul a b S p hp.continuous hpc
      let P' := joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv
      let W := fun i => joinedTransferredPrincipal hS (y i) (deriv p)
        (hp.continuous_deriv (by norm_num)) hpc.deriv ε
      let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
      let l := joinedNativePhaseSliceLine a b S (avg L)
      let u₀ := joinedNativePhaseSliceLine a b S (avg U)
      let MV := joinedShellEta a b S c V
      let M := U + (MV + (ε * c.lam) • F)
      let Ztest := joinedPairingMultiplier avg S₀ U
      let Q := avgD (P (avg U))
      let Jd := (j : ℝ) • joinedSmoothedDefect avg P' U
      let X := L + Rx + (-(ε * c.B)) • U
      let E₀ := Ib + ε * (‖U‖ ^ 2 + (c.lam / c.K) * ‖V‖ ^ 2 + c.lam * A₀ ^ 2)
      let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
      hx = X + (Q + Jd) + Ex →
      ‖F‖ ≤ (4 * c.K / ε) * ‖U‖ →
      ⟪X, M⟫_ℝ - pb₀ ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
        (c.lam / c.K / 5) * ‖V‖ ^ 2 + (c.lam / 8) * A₀ ^ 2) →
      (∀ r ∈ Ioc a b, ∀ z, |p r z| ≤ C * ε) →
      (∀ r ∈ Ioc a b, ∀ z, |deriv p r z| ≤ Dnorm * ε) →
      P (avgD F) = P (avg U) →
      |⟪Q, MV⟫_ℝ| ≤ C * ε * c.lam * ‖U‖ ^ 2 +
        C * ε * (ε * c.lam / c.K) * ‖U‖ * ‖V‖ →
      (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖A i θ‖ ≤ C) →
      |⟪Rx + (Q + Jd), ε • Ztest⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2 →
      |pb| ≤ Cb * Sb * ℬ →
      (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
        |(⟪B i (l θ) - load θ i, A i θ (B i (u₀ θ))⟫_ℂ).re| ≤
          (Dload * ε ^ (7 / 8 : ℝ)) * ‖B i (u₀ θ)‖ ^ 2) →
      (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
        let packets := fun k => W i θ ∘L cutoffs θ i k
        ∃ (M₀ K₀ M₁ G : EndS) (F₀ : Op) (project : AngularIndex N → Op)
          (z f : 𝓢(Space, ℂ)) (Frep Urep : UnitSphere × ℝ → ℂ) (ζ : Space → ℂ),
          let Xrad := joinedPacketMomentum x
          let Z := (SchwartzMap.smulLeftCLM ℂ ζ).toLinearMap
          let Mcut := Z * M₀ * Z
          ζ.HasTemperateGrowth ∧ (∀ w : Space, w 0 ∉ Ioo a b → ζ w = 0) ∧
          (∀ w, ∀ t ∈ Ioo a b, HasDerivAt (fun s => Frep (w, s)) (Urep (w, t)) t) ∧
          (∀ w, f w = joinedPacketChartFunction S (y i) (χs i) Frep w) ∧
          (∀ w, z w = joinedPacketChartFunction S (y i) (χs i) Urep w) ∧
          Commute Z K₀ ∧ Commute Xrad K₀ ∧
          (∀ w, Dφ i θ (jw w) = jw ((Xrad * M₁ * Xrad) w)) ∧
          (∀ w, F₀ (jw w) = jw (G w)) ∧
          WaveGainAt 0 0 (Δc * ε ^ (7 / 8 : ℝ))
            (waveTestCommutator Xrad Mcut K₀ 0 - Xrad * M₁ * Xrad - G) ∧
          ‖F₀ - ((-2 * ((j : ℝ) + 1 / 2) : ℝ) : ℂ) •
            (∑ k : AngularIndex N, (packets k - project k * packets k * project k))‖ ≤
              Rc * ε ^ (7 / 8 : ℝ) ∧
          JoinedConeProjectedBound project packets (joinedConeFormCost N Qc ε) ∧
          (∀ s t, ⟪jw (Mcut s), jw t⟫_ℂ = ⟪jw s, jw (Mcut t)⟫_ℂ) ∧
          (∀ s t, ⟪jw (K₀ s), jw t⟫_ℂ = ⟪jw s, jw (K₀ t)⟫_ℂ) ∧
          B i (u₀ θ) = jw z ∧ u i θ = jw z ∧
          A i θ (jw z) = jw ((Xrad * Mcut * Xrad) z) ∧
          load θ i = v i θ - (1 / 4 : ℂ) • jw (K₀ f)) →
      ∀ (ρb : C(BallForcingDomain Rball, ℝ)) (H dScale : ℝ → ℝ)
        (hH : Continuous H) (width δ : ℝ) (hwidth : 0 < width) (hδ : 0 < δ)
        (hdScale : Continuous dScale) (hd₀ : ∀ ξ, dScale ξ ≠ 0)
        (BerrOp OerrOp : C(ℝ × Y, E →L[ℝ] ℝ)) (e : E)
        (tb : Lp ℝ 2 (ballForcingMeasure Rball ρb)),
      let iso := joinedShellForcingStripIsometry a b S
      let qerr := joinedNativeFixedWidthPerturbation (Ω := Ω) ρb 1 hH he hα hwidth hδ
        hdScale hd₀ BerrOp OerrOp e
      let test : JoinedL2Source Rball a b S ρb 1 := WithLp.toLp 1 (tb, iso.symm M)
      let err := joinedNativeSignedChartPairings (Ω := Ω) ρb 1 hH he hα hwidth hδ
        hdScale hd₀ BerrOp OerrOp e test
      Ex = iso qerr.snd →
      pb - pb₀ = ⟪qerr.fst, tb⟫_ℝ →
      Zenergy ^ 2 ≤ ε ^ (-loss) * E₀ →
      |err.2| ≤ ε ^ Berr * Cx * (1 + ε⁻¹) ^ mx * Zenergy ^ 2 →
      |err.1| ≤ ε ^ Berr * CbErr * (1 + ε⁻¹) ^ mb * Zenergy ^ 2 →
      |⟪Ex, Ztest⟫_ℝ| ≤ ε ^ Berr * Ct * (1 + ε⁻¹) ^ mt * Zenergy ^ 2 →
      ε * ℬ ≤ ((1 + 5 * Real.sqrt (c.lam * c.K) + 4 * (c.lam * c.K) + ε * ‖S₀‖) *
        ‖hx‖ + Cb * Sb) / (1 / 32) := by
  obtain ⟨Nmin, hmin, hN⟩ :=
    eventually_joined_basic_B_of_transferred_principal (E := E) I m hS hα hα₁ v₀ y χ hχ hχb hzero
      x hx₀ hx₁ hx₂ hC hRc hΔ hQc hDload hDnorm hCx hCbErr hCt hloss
  refine ⟨Nmin, hmin, fun N hlarge => ?_⟩
  filter_upwards [hN N hlarge] with ε hε
  intro he c a b Hx χs B p hp hpc hps hk hcov A Dφ u v load Ω cutoffs hcutoffs
    hA hu hs τ hτ j hj U V F L Rx Ex hx A₀ Ib pb₀ pb Cb Sb Zenergy hIb hCb hSb
    avg avgD P P' W S₀ l u₀ MV M Ztest Q Jd X E₀ ℬ
    heq hF hbase hpBound hp'Bound hprimitive hEta hABound hDiv hBall hdefect hcore
    ρb H dScale hH width δ hwidth hδ hdScale hd₀ BerrOp OerrOp e tb iso qerr test err
    hEx hpb henergy herrx herrb herrt
  have hPnorm : ‖P‖ ≤ C * ε :=
    norm_joinedCoefficientMul_le (a := a) (b := b) (S := S)
      hp.continuous hpc hps (mul_nonneg hC he.le) hpBound
  have hP'norm : ‖P'‖ ≤ Dnorm * ε :=
    norm_joinedCoefficientMul_le (a := a) (b := b) (S := S)
      (hp.continuous_deriv (by norm_num)) hpc.deriv
      (tsupport_deriv_subset.trans hps) (mul_nonneg hDnorm₀ he.le) hp'Bound
  have hS₀ : ‖S₀‖ ≤ C :=
    norm_joinedActualWaveCompression_le_of_ae (a := a) (b := b) (S := S)
      (joinedActualWaveChartFamily I B A) hC (by
        filter_upwards [hABound] with θ hθ
        exact norm_joinedActualWaveChartFamily_le I hS y χs
          (fun i => (hχ i).comp measurable_fst) (fun i z => hχb i z.1) hk A hC θ hθ)
  exact hε he p hp hpc hps hk hcov A Dφ u v load Ω cutoffs hcutoffs hA hu hs τ hτ j hj
    U V F L Rx Ex hx A₀ Ib pb₀ pb Cb Sb Zenergy hIb hCb hSb heq hF hbase hPnorm hP'norm
    hprimitive hEta hS₀ hDiv hBall hdefect hcore ρb H dScale hH width δ hwidth hδ
    hdScale hd₀ BerrOp OerrOp e tb hEx hpb henergy herrx herrb herrt

end NLW
