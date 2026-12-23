module

public import NLW.Radial.JoinedBasicBInputs

/-! # Pairing-bound reductions for the transferred basic estimate

Reduces the inner-product hypotheses of
`eventually_joined_basic_B_of_transferred_principal_inputs` — the
eta-weighted pairing on `Q` and `MV`, the divergence pairing on
`Rx + (Q + Jd)` against `ε • Ztest`, and the almost-everywhere
phasewise load-defect pairing — to norm-level bounds on the
constituent vectors and operators, reusing the phasewise operator-norm
bound on `A`. Restates the main theorem of
`NLW.Radial.JoinedBasicBInputs` with those three pairing inputs
discharged.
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

/-- Reduces the real inner-product estimate on `⟪Q, MV⟫_ℝ` to norm
bounds on `Q` and `MV`, yielding the form required by
`eventually_joined_basic_B_of_transferred_principal_inputs`. -/
theorem abs_inner_eta_le_of_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Q MV U V : H} {C ε lam K : ℝ}
    (hQ : ‖Q‖ ≤ C * ε * ‖U‖)
    (hMV : ‖MV‖ ≤ lam * ‖U‖ + (ε * lam / K) * ‖V‖) :
    |⟪Q, MV⟫_ℝ| ≤ C * ε * lam * ‖U‖ ^ 2 +
      C * ε * (ε * lam / K) * ‖U‖ * ‖V‖ := by
  calc
    |⟪Q, MV⟫_ℝ| ≤ ‖Q‖ * ‖MV‖ := abs_real_inner_le_norm Q MV
    _ ≤ (C * ε * ‖U‖) * (lam * ‖U‖ + (ε * lam / K) * ‖V‖) :=
      mul_le_mul hQ hMV (norm_nonneg MV) (le_trans (norm_nonneg Q) hQ)
    _ = C * ε * lam * ‖U‖ ^ 2 + C * ε * (ε * lam / K) * ‖U‖ * ‖V‖ := by ring

/-- Reduces the divergence pairing estimate on
`⟪Rx + (Q + Jd), ε • Ztest⟫_ℝ` to norm bounds on the summands `Rx`, `Q`,
`Jd` and on the multiplier output `Ztest`. -/
theorem abs_inner_div_le_of_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Rx Q Jd Ztest U : H} {C Cr Cq Cj Cz ε : ℝ}
    (hε : 0 ≤ ε) (hC : (Cr + Cq + Cj) * Cz ≤ C)
    (hRx : ‖Rx‖ ≤ Cr * ε * ‖U‖)
    (hQ : ‖Q‖ ≤ Cq * ε * ‖U‖)
    (hJd : ‖Jd‖ ≤ Cj * ε * ‖U‖)
    (hZ : ‖Ztest‖ ≤ Cz * ‖U‖) :
    |⟪Rx + (Q + Jd), ε • Ztest⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2 := by
  have hsum : ‖Rx + (Q + Jd)‖ ≤ (Cr + Cq + Cj) * ε * ‖U‖ := by
    calc
      ‖Rx + (Q + Jd)‖ ≤ ‖Rx‖ + ‖Q + Jd‖ := norm_add_le _ _
      _ ≤ ‖Rx‖ + (‖Q‖ + ‖Jd‖) := add_le_add le_rfl (norm_add_le _ _)
      _ ≤ Cr * ε * ‖U‖ + (Cq * ε * ‖U‖ + Cj * ε * ‖U‖) :=
        add_le_add hRx (add_le_add hQ hJd)
      _ = (Cr + Cq + Cj) * ε * ‖U‖ := by ring
  have hsum_nn : 0 ≤ (Cr + Cq + Cj) * ε * ‖U‖ :=
    le_trans (norm_nonneg _) hsum
  have hsq_nn : 0 ≤ ε ^ 2 * ‖U‖ ^ 2 := by positivity
  calc
    |⟪Rx + (Q + Jd), ε • Ztest⟫_ℝ|
        = |ε * ⟪Rx + (Q + Jd), Ztest⟫_ℝ| := by rw [real_inner_smul_right]
    _ = ε * |⟪Rx + (Q + Jd), Ztest⟫_ℝ| := by rw [abs_mul, abs_of_nonneg hε]
    _ ≤ ε * (‖Rx + (Q + Jd)‖ * ‖Ztest‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hε
    _ ≤ ε * (((Cr + Cq + Cj) * ε * ‖U‖) * (Cz * ‖U‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsum hZ (norm_nonneg _) hsum_nn) hε
    _ = ((Cr + Cq + Cj) * Cz) * (ε ^ 2 * ‖U‖ ^ 2) := by ring
    _ ≤ C * (ε ^ 2 * ‖U‖ ^ 2) := mul_le_mul_of_nonneg_right hC hsq_nn
    _ = C * ε ^ 2 * ‖U‖ ^ 2 := by ring

/-- Reduces a single chart load-defect pairing estimate to a norm bound
on the load defect and an operator-norm bound on the chart wave
operator. -/
theorem abs_re_inner_load_le_of_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) {r u : H} {Dload D₀ C ε : ℝ}
    (hε : 0 ≤ ε) (hD : D₀ * C ≤ Dload)
    (hr : ‖r‖ ≤ (D₀ * ε ^ (7 / 8 : ℝ)) * ‖u‖)
    (hA : ‖A‖ ≤ C) :
    |(⟪r, A u⟫_ℂ).re| ≤ (Dload * ε ^ (7 / 8 : ℝ)) * ‖u‖ ^ 2 := by
  have hpow : 0 ≤ ε ^ (7 / 8 : ℝ) := Real.rpow_nonneg hε _
  have hAu : ‖A u‖ ≤ C * ‖u‖ := A.le_of_opNorm_le hA u
  have hr_nn : 0 ≤ (D₀ * ε ^ (7 / 8 : ℝ)) * ‖u‖ := le_trans (norm_nonneg r) hr
  calc
    |(⟪r, A u⟫_ℂ).re| ≤ ‖⟪r, A u⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖r‖ * ‖A u‖ := norm_inner_le_norm r (A u)
    _ ≤ ((D₀ * ε ^ (7 / 8 : ℝ)) * ‖u‖) * (C * ‖u‖) :=
        mul_le_mul hr hAu (norm_nonneg _) hr_nn
    _ = (D₀ * C) * (ε ^ (7 / 8 : ℝ) * ‖u‖ ^ 2) := by ring
    _ ≤ Dload * (ε ^ (7 / 8 : ℝ) * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hD (mul_nonneg hpow (sq_nonneg _))
    _ = (Dload * ε ^ (7 / 8 : ℝ)) * ‖u‖ ^ 2 := by ring

/-- Lifts almost-everywhere phasewise norm bounds on the chart load
defects and wave operators to the phasewise load-defect pairing
estimate. -/
theorem ae_abs_re_inner_load_le_of_norm_le {ι : Type*} (I : Finset ι)
    (A : ι → C(OuterTorus, Op)) (r u : OuterTorus → ι → PlaneL2)
    {Dload D₀ C ε : ℝ} (hε : 0 ≤ ε) (hD : D₀ * C ≤ Dload)
    (hr : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖r θ i‖ ≤ (D₀ * ε ^ (7 / 8 : ℝ)) * ‖u θ i‖)
    (hA : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖A i θ‖ ≤ C) :
    ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      |(⟪r θ i, A i θ (u θ i)⟫_ℂ).re| ≤ (Dload * ε ^ (7 / 8 : ℝ)) * ‖u θ i‖ ^ 2 := by
  filter_upwards [hr, hA] with θ hθr hθA i hi
  exact abs_re_inner_load_le_of_norm_le (A i θ) hε hD (hθr i hi) (hθA i hi)

/-- Section 5.4, (5.40), (5.37), and Lemma 5.5, with the interior coefficient of Section 6.1, (5.7).
Discharges the three inner-product hypotheses on `⟪Q, MV⟫_ℝ`, `⟪Rx + (Q + Jd), ε • Ztest⟫_ℝ`, and
the phasewise load-defect pairing of `eventually_joined_basic_B_of_transferred_principal_inputs`
from norm-level bounds on `Q`, `MV`, `Rx`, `Jd`, `Ztest`, and the chart load defects, reusing the
phasewise operator-norm bound on `A`.
-/
theorem eventually_joined_basic_B_of_transferred_principal_inputs_next
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) (m : ℕ) {S Rball ℓ α : ℝ} (hS : 0 < S)
    (hα : 0 < α) (hα₁ : α ≤ 1 / 4) (v₀ : ℝ → ℝ)
    (y : ι → UnitSphere) (χ : ι → UnitSphere → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hzero : ∀ i z, z ∉ frameChartUnitHemisphere (y i) → χ i z = 0)
    (x : Space) (hx₀ : x 0 = 1) (hx₁ : x 1 = 0) (hx₂ : x 2 = 0)
    {C Rc Δc Qc Dload D₀ Dnorm Cr Cq Cj Cz : ℝ}
    (hC : 0 ≤ C) (hRc : 0 ≤ Rc) (hΔ : 0 ≤ Δc) (hQc : 0 ≤ Qc)
    (hDload : 0 ≤ Dload) (hD₀C : D₀ * C ≤ Dload)
    (hDnorm₀ : 0 ≤ Dnorm) (hDnorm : 5 * (m : ℝ) * Dnorm ≤ C)
    (hCqC : Cq ≤ C) (hDivConst : (Cr + Cq + Cj) * Cz ≤ C)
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
      ‖Rx‖ ≤ Cr * ε * ‖U‖ →
      ‖Q‖ ≤ Cq * ε * ‖U‖ →
      ‖Jd‖ ≤ Cj * ε * ‖U‖ →
      ‖MV‖ ≤ c.lam * ‖U‖ + (ε * c.lam / c.K) * ‖V‖ →
      ‖Ztest‖ ≤ Cz * ‖U‖ →
      (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖A i θ‖ ≤ C) →
      |pb| ≤ Cb * Sb * ℬ →
      (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
        ‖B i (l θ) - load θ i‖ ≤ (D₀ * ε ^ (7 / 8 : ℝ)) * ‖B i (u₀ θ)‖) →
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
    eventually_joined_basic_B_of_transferred_principal_inputs (E := E) I m hS hα hα₁ v₀ y χ hχ
      hχb hzero x hx₀ hx₁ hx₂ hC hRc hΔ hQc hDload hDnorm₀ hDnorm hCx hCbErr hCt hloss
  refine ⟨Nmin, hmin, fun N hlarge => ?_⟩
  filter_upwards [hN N hlarge] with ε hε
  intro he c a b Hx χs B p hp hpc hps hk hcov A Dφ u v load Ω cutoffs hcutoffs
    hA hu hs τ hτ j hj U V F L Rx Ex hx A₀ Ib pb₀ pb Cb Sb Zenergy hIb hCb hSb
    avg avgD P P' W S₀ l u₀ MV M Ztest Q Jd X E₀ ℬ
    heq hF hbase hpBound hp'Bound hprimitive hRx hQ hJd hMV hZ hABound hBall hLoadNorm hcore
    ρb H dScale hH width δ hwidth hδ hdScale hd₀ BerrOp OerrOp e tb iso qerr test err
    hEx hpb henergy herrx herrb herrt
  have hQ_C : ‖Q‖ ≤ C * ε * ‖U‖ :=
    le_trans hQ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCqC he.le) (norm_nonneg U))
  have hEta : |⟪Q, MV⟫_ℝ| ≤ C * ε * c.lam * ‖U‖ ^ 2 +
      C * ε * (ε * c.lam / c.K) * ‖U‖ * ‖V‖ :=
    abs_inner_eta_le_of_norm_le hQ_C hMV
  have hDiv : |⟪Rx + (Q + Jd), ε • Ztest⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2 :=
    abs_inner_div_le_of_norm_le he.le hDivConst hRx hQ hJd hZ
  have hdefect : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      |(⟪B i (l θ) - load θ i, A i θ (B i (u₀ θ))⟫_ℂ).re| ≤
        (Dload * ε ^ (7 / 8 : ℝ)) * ‖B i (u₀ θ)‖ ^ 2 :=
    ae_abs_re_inner_load_le_of_norm_le I A (fun θ i => B i (l θ) - load θ i)
      (fun θ i => B i (u₀ θ)) he.le hD₀C hLoadNorm hABound
  exact hε he p hp hpc hps hk hcov A Dφ u v load Ω cutoffs hcutoffs hA hu hs τ hτ j hj
    U V F L Rx Ex hx A₀ Ib pb₀ pb Cb Sb Zenergy hIb hCb hSb heq hF hbase hpBound hp'Bound
    hprimitive hEta hABound hDiv hBall hdefect hcore ρb H dScale hH width δ hwidth hδ
    hdScale hd₀ BerrOp OerrOp e tb hEx hpb henergy herrx herrb herrt

end NLW
