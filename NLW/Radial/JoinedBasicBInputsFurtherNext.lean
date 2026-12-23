module

public import NLW.Radial.JoinedBasicBInputsFurther

/-! # Next norm reductions for the transferred basic estimate

Reduces three remaining hypotheses of
`eventually_joined_basic_B_of_transferred_principal_inputs_further`:
1. The pointwise operator-norm bound `‖A i θ‖ ≤ C` is derived from a
   vector-application bound `∀ w, ‖A i θ w‖ ≤ C * ‖w‖`.
2. The boundary-pairing bound `|pb| ≤ Cb * Sb * ℬ` is derived from
   `|pb₀| + ‖qerr.fst‖ * ‖tb‖ ≤ Cb * Sb * ℬ` using the identity
   `pb - pb₀ = ⟪qerr.fst, tb⟫_ℝ`.
3. The second load-defect step
   `‖v i θ - load θ i‖ ≤ (D₂ * ε ^ (7 / 8)) * ‖B i (u₀ θ)‖` is discharged
   directly from the core identity `load θ i = v i θ - (1 / 4 : ℂ) • jw (K₀ f)`
   and a norm bound on `jw (K₀ f)` inside the core witness.
Restates the main theorem of `NLW.Radial.JoinedBasicBInputsFurther` with
those reductions applied.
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

/-- Lifts a pointwise vector-application bound on `A i θ` to an
operator-norm bound `‖A i θ‖ ≤ C`. -/
theorem opNorm_le_of_forall_vector_le {ι : Type*} (I : Finset ι)
    (A : ι → C(OuterTorus, Op)) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ θ, ∀ i ∈ I, ∀ w : PlaneL2, ‖A i θ w‖ ≤ C * ‖w‖) :
    ∀ θ, ∀ i ∈ I, ‖A i θ‖ ≤ C := fun θ i hi =>
  ContinuousLinearMap.opNorm_le_bound (A i θ) hC (hA θ i hi)

/-- Bounds `|pb|` using the splitting `pb = pb₀ + (pb - pb₀)`,
the identity `pb - pb₀ = ⟪q, t⟫_ℝ`, and Cauchy–Schwarz. -/
theorem abs_le_of_sub_eq_real_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {pb pb₀ Cb Sb B : ℝ} {q t : H}
    (hpb : pb - pb₀ = ⟪q, t⟫_ℝ)
    (hbound : |pb₀| + ‖q‖ * ‖t‖ ≤ Cb * Sb * B) :
    |pb| ≤ Cb * Sb * B := by
  have hsplit : pb = pb₀ + (pb - pb₀) := by ring
  calc
    |pb| = |pb₀ + (pb - pb₀)| := by rw [← hsplit]
    _ ≤ |pb₀| + |pb - pb₀| := abs_add_le pb₀ (pb - pb₀)
    _ = |pb₀| + |⟪q, t⟫_ℝ| := by rw [hpb]
    _ ≤ |pb₀| + ‖q‖ * ‖t‖ := add_le_add le_rfl (abs_real_inner_le_norm q t)
    _ ≤ Cb * Sb * B := hbound

/-- Bounds `‖v - load‖` from `load = v - (1 / 4 : ℂ) • k` and a
scaled norm bound on `k`. -/
theorem norm_sub_le_of_eq_sub_quarter_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {v load k u : H} {D₂ ε : ℝ}
    (hload : load = v - (1 / 4 : ℂ) • k)
    (hk : ‖k‖ ≤ (4 * D₂ * ε ^ (7 / 8 : ℝ)) * ‖u‖) :
    ‖v - load‖ ≤ (D₂ * ε ^ (7 / 8 : ℝ)) * ‖u‖ := by
  have hsub : v - load = (1 / 4 : ℂ) • k := by
    rw [hload]
    abel
  have hquarter : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
  calc
    ‖v - load‖ = ‖(1 / 4 : ℂ) • k‖ := by rw [hsub]
    _ = ‖(1 / 4 : ℂ)‖ * ‖k‖ := norm_smul _ _
    _ = (1 / 4 : ℝ) * ‖k‖ := by rw [hquarter]
    _ ≤ (1 / 4 : ℝ) * ((4 * D₂ * ε ^ (7 / 8 : ℝ)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hk (by norm_num)
    _ = (D₂ * ε ^ (7 / 8 : ℝ)) * ‖u‖ := by ring

/-- Section 5.4, (5.40), (5.37), and Lemma 5.5, with the interior coefficient of Section 6.1, (5.7).
Reduces the operator-norm bound on `A` to a vector-application bound, reduces `|pb| ≤ Cb * Sb * ℬ`
via `pb - pb₀ = ⟪qerr.fst, tb⟫_ℝ` and Cauchy–Schwarz, and discharges the second load-defect step
from the core identity `load θ i = v i θ
- (1 / 4 : ℂ) • jw (K₀ f)` plus a bound on `jw (K₀ f)`. -/
theorem eventually_joined_basic_B_of_transferred_principal_inputs_further_next
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) (m : ℕ) {S Rball ℓ α : ℝ} (hS : 0 < S)
    (hα : 0 < α) (hα₁ : α ≤ 1 / 4) (v₀ : ℝ → ℝ)
    (y : ι → UnitSphere) (χ : ι → UnitSphere → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hzero : ∀ i z, z ∉ frameChartUnitHemisphere (y i) → χ i z = 0)
    (x : Space) (hx₀ : x 0 = 1) (hx₁ : x 1 = 0) (hx₂ : x 2 = 0)
    {C Rc Δc Qc Dload D₀ D₁ D₂ Dnorm Cr Cq Cad Cp Ca Cj Cd Cz : ℝ}
    (hC : 0 ≤ C) (hRc : 0 ≤ Rc) (hΔ : 0 ≤ Δc) (hQc : 0 ≤ Qc)
    (hDload : 0 ≤ Dload) (hD₀C : D₀ * C ≤ Dload) (hD₁₂ : D₁ + D₂ ≤ D₀)
    (hDnorm₀ : 0 ≤ Dnorm) (hDnorm : 5 * (m : ℝ) * Dnorm ≤ C)
    (hCqC : Cq ≤ C) (hCad : 0 ≤ Cad) (hCp : 0 ≤ Cp)
    (hProd : Cad * Cp * Ca ≤ Cq)
    (hCd : 0 ≤ Cd) (hCj : (m : ℝ) * Cd ≤ Cj)
    (hDivConst : (Cr + Cq + Cj) * Cz ≤ C)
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
      (∀ w, ‖avgD w‖ ≤ Cad * ‖w‖) →
      (∀ w, ‖P w‖ ≤ Cp * ε * ‖w‖) →
      (∀ w, ‖avg w‖ ≤ Ca * ‖w‖) →
      ‖joinedSmoothedDefect avg P' U‖ ≤ Cd * ε * ‖U‖ →
      ‖MV‖ ≤ c.lam * ‖U‖ + (ε * c.lam / c.K) * ‖V‖ →
      ‖Ztest‖ ≤ Cz * ‖U‖ →
      (∀ θ, ∀ i ∈ I, ∀ w : PlaneL2, ‖A i θ w‖ ≤ C * ‖w‖) →
      (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
        ‖B i (l θ) - v i θ‖ ≤ (D₁ * ε ^ (7 / 8 : ℝ)) * ‖B i (u₀ θ)‖) →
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
          load θ i = v i θ - (1 / 4 : ℂ) • jw (K₀ f) ∧
          ‖jw (K₀ f)‖ ≤ (4 * D₂ * ε ^ (7 / 8 : ℝ)) * ‖jw z‖) →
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
      |pb₀| + ‖qerr.fst‖ * ‖tb‖ ≤ Cb * Sb * ℬ →
      Zenergy ^ 2 ≤ ε ^ (-loss) * E₀ →
      |err.2| ≤ ε ^ Berr * Cx * (1 + ε⁻¹) ^ mx * Zenergy ^ 2 →
      |err.1| ≤ ε ^ Berr * CbErr * (1 + ε⁻¹) ^ mb * Zenergy ^ 2 →
      |⟪Ex, Ztest⟫_ℝ| ≤ ε ^ Berr * Ct * (1 + ε⁻¹) ^ mt * Zenergy ^ 2 →
      ε * ℬ ≤ ((1 + 5 * Real.sqrt (c.lam * c.K) + 4 * (c.lam * c.K) + ε * ‖S₀‖) *
        ‖hx‖ + Cb * Sb) / (1 / 32) := by
  obtain ⟨Nmin, hmin, hN⟩ :=
    eventually_joined_basic_B_of_transferred_principal_inputs_further (E := E) I m hS hα hα₁
      v₀ y χ hχ hχb hzero x hx₀ hx₁ hx₂ hC hRc hΔ hQc hDload hD₀C hD₁₂ hDnorm₀ hDnorm hCqC
      hCad hCp hProd hCd hCj hDivConst hCx hCbErr hCt hloss
  refine ⟨Nmin, hmin, fun N hlarge => ?_⟩
  filter_upwards [hN N hlarge] with ε hε
  intro he c a b Hx χs B p hp hpc hps hk hcov A Dφ u v load Ω cutoffs hcutoffs
    hA hu hs τ hτ j hj U V F L Rx Ex hx A₀ Ib pb₀ pb Cb Sb Zenergy hIb hCb hSb
    avg avgD P P' W S₀ l u₀ MV M Ztest Q Jd X E₀ ℬ
    heq hF hbase hpBound hp'Bound hprimitive hRx havgD hP havg hDef hMV hZ hAVec
    hLoadStep1 hcore'
    ρb H dScale hH width δ hwidth hδ hdScale hd₀ BerrOp OerrOp e tb iso qerr test err
    hEx hpb hpbBound henergy herrx herrb herrt
  have hABoundPt : ∀ θ, ∀ i ∈ I, ‖A i θ‖ ≤ C :=
    opNorm_le_of_forall_vector_le I A hC hAVec
  have hBall : |pb| ≤ Cb * Sb * ℬ :=
    abs_le_of_sub_eq_real_inner hpb hpbBound
  have hLoadStep2 : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      ‖v i θ - load θ i‖ ≤ (D₂ * ε ^ (7 / 8 : ℝ)) * ‖B i (u₀ θ)‖ := by
    filter_upwards [hcore'] with θ hθ i hi
    rcases hθ i hi with ⟨M₀, K₀, M₁, G, F₀, project, z, f, Frep, Urep, ζ,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBuz, _, _, hload, hK₀⟩
    have hK₀' : ‖jw (K₀ f)‖ ≤ (4 * D₂ * ε ^ (7 / 8 : ℝ)) * ‖B i (u₀ θ)‖ := by
      rwa [hBuz]
    exact norm_sub_le_of_eq_sub_quarter_smul hload hK₀'
  have hcore : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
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
        load θ i = v i θ - (1 / 4 : ℂ) • jw (K₀ f) := by
    filter_upwards [hcore'] with θ hθ i hi
    rcases hθ i hi with ⟨M₀, K₀, M₁, G, F₀, project, z, f, Frep, Urep, ζ,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, _⟩
    exact ⟨M₀, K₀, M₁, G, F₀, project, z, f, Frep, Urep, ζ,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  exact hε he p hp hpc hps hk hcov A Dφ u v load Ω cutoffs hcutoffs hA hu hs τ hτ j hj
    U V F L Rx Ex hx A₀ Ib pb₀ pb Cb Sb Zenergy hIb hCb hSb heq hF hbase hpBound hp'Bound
    hprimitive hRx havgD hP havg hDef hMV hZ hABoundPt hBall hLoadStep1 hLoadStep2 hcore
    ρb H dScale hH width δ hwidth hδ hdScale hd₀ BerrOp OerrOp e tb hEx hpb henergy herrx herrb herrt

end NLW
