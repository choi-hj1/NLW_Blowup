module

public import NLW.Radial.JoinedBasicBInputsNext

/-! # Further norm reductions for the transferred basic estimate

Reduces four remaining norm-level hypotheses of
`eventually_joined_basic_B_of_transferred_principal_inputs_next` —
the composite bound on `Q = avgD (P (avg U))`, the scaled defect bound
on `Jd = (j : ℝ) • joinedSmoothedDefect avg P' U`, the almost-everywhere
operator-norm bound on `A`, and the almost-everywhere load-defect norm
bound `‖B i (l θ) - load θ i‖` — to pointwise operator-growth bounds,
a single unscaled defect bound, a pointwise bound on `A`, and a two-step
triangle-inequality splitting through `v i θ`. Restates the main theorem
of `NLW.Radial.JoinedBasicBInputsNext` with those inputs discharged.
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

/-- Bounds the norm of a threefold composition `f (g (h w))` when the
middle map carries a factor of `ε`. -/
theorem norm_comp_three_scale_le {H : Type*} [NormedAddCommGroup H]
    (f g h : H → H) {w : H} {C₁ C₂ C₃ Cq ε : ℝ}
    (hε : 0 ≤ ε) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hprod : C₁ * C₂ * C₃ ≤ Cq)
    (hf : ∀ x, ‖f x‖ ≤ C₁ * ‖x‖)
    (hg : ∀ x, ‖g x‖ ≤ C₂ * ε * ‖x‖)
    (hh : ∀ x, ‖h x‖ ≤ C₃ * ‖x‖) :
    ‖f (g (h w))‖ ≤ Cq * ε * ‖w‖ := by
  calc
    ‖f (g (h w))‖ ≤ C₁ * ‖g (h w)‖ := hf _
    _ ≤ C₁ * (C₂ * ε * ‖h w‖) := mul_le_mul_of_nonneg_left (hg _) hC₁
    _ ≤ C₁ * (C₂ * ε * (C₃ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hh _) (mul_nonneg hC₂ hε)) hC₁
    _ = (C₁ * C₂ * C₃) * (ε * ‖w‖) := by ring
    _ ≤ Cq * (ε * ‖w‖) :=
        mul_le_mul_of_nonneg_right hprod (mul_nonneg hε (norm_nonneg w))
    _ = Cq * ε * ‖w‖ := by ring

/-- Bounds `‖(j : ℝ) • d‖` uniformly over `j ≤ m` from a single norm
bound on `d`. -/
theorem norm_nat_smul_scale_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {j m : ℕ} {d u : H} {Cd Cj ε : ℝ}
    (hjm : j ≤ m) (hε : 0 ≤ ε) (hCd : 0 ≤ Cd)
    (hCj : (m : ℝ) * Cd ≤ Cj)
    (hd : ‖d‖ ≤ Cd * ε * ‖u‖) :
    ‖(j : ℝ) • d‖ ≤ Cj * ε * ‖u‖ := by
  have hjm' : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hjm
  have hjnn : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  calc
    ‖(j : ℝ) • d‖ = ‖(j : ℝ)‖ * ‖d‖ := norm_smul _ _
    _ = (j : ℝ) * ‖d‖ := by rw [Real.norm_of_nonneg hjnn]
    _ ≤ (j : ℝ) * (Cd * ε * ‖u‖) := mul_le_mul_of_nonneg_left hd hjnn
    _ ≤ (m : ℝ) * (Cd * ε * ‖u‖) :=
        mul_le_mul_of_nonneg_right hjm'
          (mul_nonneg (mul_nonneg hCd hε) (norm_nonneg u))
    _ = ((m : ℝ) * Cd) * (ε * ‖u‖) := by ring
    _ ≤ Cj * (ε * ‖u‖) :=
        mul_le_mul_of_nonneg_right hCj (mul_nonneg hε (norm_nonneg u))
    _ = Cj * ε * ‖u‖ := by ring

/-- Splits a load-defect norm bound `‖a - c‖ ≤ (D₀ * ε ^ (7 / 8)) * ‖u‖`
via an intermediate vector `b` using the triangle inequality. -/
theorem norm_sub_le_of_two_scale_bounds {H : Type*} [NormedAddCommGroup H]
    {a b c u : H} {D₀ D₁ D₂ ε : ℝ}
    (hε : 0 ≤ ε) (hD : D₁ + D₂ ≤ D₀)
    (hab : ‖a - b‖ ≤ (D₁ * ε ^ (7 / 8 : ℝ)) * ‖u‖)
    (hbc : ‖b - c‖ ≤ (D₂ * ε ^ (7 / 8 : ℝ)) * ‖u‖) :
    ‖a - c‖ ≤ (D₀ * ε ^ (7 / 8 : ℝ)) * ‖u‖ := by
  have hpow : 0 ≤ ε ^ (7 / 8 : ℝ) := Real.rpow_nonneg hε _
  have htri : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)
  calc
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := htri
    _ ≤ (D₁ * ε ^ (7 / 8 : ℝ)) * ‖u‖ + (D₂ * ε ^ (7 / 8 : ℝ)) * ‖u‖ :=
        add_le_add hab hbc
    _ = (D₁ + D₂) * (ε ^ (7 / 8 : ℝ) * ‖u‖) := by ring
    _ ≤ D₀ * (ε ^ (7 / 8 : ℝ) * ‖u‖) :=
        mul_le_mul_of_nonneg_right hD (mul_nonneg hpow (norm_nonneg u))
    _ = (D₀ * ε ^ (7 / 8 : ℝ)) * ‖u‖ := by ring

/-- Lifts a pointwise phasewise operator-norm bound to an
almost-everywhere bound with respect to `outerTorusMeasure`. -/
theorem ae_norm_le_of_forall_mem {ι : Type*} (I : Finset ι)
    (A : ι → C(OuterTorus, Op)) {C : ℝ}
    (hA : ∀ θ, ∀ i ∈ I, ‖A i θ‖ ≤ C) :
    ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖A i θ‖ ≤ C :=
  Filter.Eventually.of_forall hA

/-- Lifts the two-step load-defect norm bound to an almost-everywhere
statement over `outerTorusMeasure` and `i ∈ I`. -/
theorem ae_norm_sub_le_of_two_scale_bounds {ι : Type*} (I : Finset ι)
    (a b c u : OuterTorus → ι → PlaneL2) {D₀ D₁ D₂ ε : ℝ}
    (hε : 0 ≤ ε) (hD : D₁ + D₂ ≤ D₀)
    (hab : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      ‖a θ i - b θ i‖ ≤ (D₁ * ε ^ (7 / 8 : ℝ)) * ‖u θ i‖)
    (hbc : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      ‖b θ i - c θ i‖ ≤ (D₂ * ε ^ (7 / 8 : ℝ)) * ‖u θ i‖) :
    ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      ‖a θ i - c θ i‖ ≤ (D₀ * ε ^ (7 / 8 : ℝ)) * ‖u θ i‖ := by
  filter_upwards [hab, hbc] with θ hθ₁ hθ₂ i hi
  exact norm_sub_le_of_two_scale_bounds hε hD (hθ₁ i hi) (hθ₂ i hi)

/-- Section 5.4, (5.40), (5.37), and Lemma 5.5, with the interior coefficient of Section 6.1, (5.7).
Discharges the composite `Q` norm bound, the scaled `Jd` norm bound, the almost-everywhere
operator-norm bound on `A`, and the load-defect norm bound of
`eventually_joined_basic_B_of_transferred_principal_inputs_next` from elementary growth bounds, an
unscaled defect bound, a pointwise bound on `A`, and a two-step splitting of the load defect through
`v`. -/
theorem eventually_joined_basic_B_of_transferred_principal_inputs_further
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
      (∀ θ, ∀ i ∈ I, ‖A i θ‖ ≤ C) →
      |pb| ≤ Cb * Sb * ℬ →
      (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
        ‖B i (l θ) - v i θ‖ ≤ (D₁ * ε ^ (7 / 8 : ℝ)) * ‖B i (u₀ θ)‖) →
      (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
        ‖v i θ - load θ i‖ ≤ (D₂ * ε ^ (7 / 8 : ℝ)) * ‖B i (u₀ θ)‖) →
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
    eventually_joined_basic_B_of_transferred_principal_inputs_next (E := E) I m hS hα hα₁ v₀ y χ hχ
      hχb hzero x hx₀ hx₁ hx₂ hC hRc hΔ hQc hDload hD₀C hDnorm₀ hDnorm hCqC hDivConst
      hCx hCbErr hCt hloss
  refine ⟨Nmin, hmin, fun N hlarge => ?_⟩
  filter_upwards [hN N hlarge] with ε hε
  intro he c a b Hx χs B p hp hpc hps hk hcov A Dφ u v load Ω cutoffs hcutoffs
    hA hu hs τ hτ j hj U V F L Rx Ex hx A₀ Ib pb₀ pb Cb Sb Zenergy hIb hCb hSb
    avg avgD P P' W S₀ l u₀ MV M Ztest Q Jd X E₀ ℬ
    heq hF hbase hpBound hp'Bound hprimitive hRx havgD hP havg hDef hMV hZ hABoundPt
    hBall hLoadStep1 hLoadStep2 hcore
    ρb H dScale hH width δ hwidth hδ hdScale hd₀ BerrOp OerrOp e tb iso qerr test err
    hEx hpb henergy herrx herrb herrt
  have hQ : ‖Q‖ ≤ Cq * ε * ‖U‖ :=
    norm_comp_three_scale_le avgD P avg he.le hCad hCp hProd havgD hP havg
  have hJd : ‖Jd‖ ≤ Cj * ε * ‖U‖ :=
    norm_nat_smul_scale_le hj he.le hCd hCj hDef
  have hABound : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖A i θ‖ ≤ C :=
    ae_norm_le_of_forall_mem I A hABoundPt
  have hLoadNorm : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      ‖B i (l θ) - load θ i‖ ≤ (D₀ * ε ^ (7 / 8 : ℝ)) * ‖B i (u₀ θ)‖ :=
    ae_norm_sub_le_of_two_scale_bounds I
      (fun θ i => B i (l θ)) (fun θ i => v i θ) (fun θ i => load θ i)
      (fun θ i => B i (u₀ θ)) he.le hD₁₂ hLoadStep1 hLoadStep2
  exact hε he p hp hpc hps hk hcov A Dφ u v load Ω cutoffs hcutoffs hA hu hs τ hτ j hj
    U V F L Rx Ex hx A₀ Ib pb₀ pb Cb Sb Zenergy hIb hCb hSb heq hF hbase hpBound hp'Bound
    hprimitive hRx hQ hJd hMV hZ hABound hBall hLoadNorm hcore ρb H dScale hH width δ hwidth hδ
    hdScale hd₀ BerrOp OerrOp e tb hEx hpb henergy herrx herrb herrt

end NLW
