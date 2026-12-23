module

public import NLW.Radial.BasicBCloseEnergy
public import NLW.Radial.JoinedBasicBInputs

import all NLW.Radial.BasicBCloseEnergy

/-! # The transferred basic estimate with the actual energy pairings

Section 5.4, (5.40), (5.37). The paired-defect route
`eventually_joined_basic_B_of_transferred_principal_inputs` still assumes the temporal pairing
`hEta` and the localized primitive identity. Both are proved here for the actual temporal multiplier
and the actual interior coefficient, for fields given by full-line radial jets with a phase
derivative, as in step 2 of the proof of Proposition 5.7: integrate once in `x`, commute `η` through
the average, and integrate by parts along the phase flow.

The later restatements in `JoinedBasicBInputsNext` and its successors
replace `hEta` by the norm bound `‖η V‖ ≤ λ‖U‖ + (ελ/K)‖V‖`. Since
`|η| ≥ λ`, that bound forces `V = 0` when `U = 0`
(`eq_zero_of_norm_joinedShellEta_le`), so those restatements do not yield
the estimate for general fields.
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

section Temporal

variable {a S τ : ℝ}

/-- Section 5.4, (5.40): the actual temporal multiplier is bounded below by `λ`, since `η = -λ(1 +
ε(x_c - x)/K)` on the outer interval. -/
theorem lam_mul_norm_le_norm_joinedShellEta (c : OuterCoefficients) (he : 0 ≤ c.eps)
    (hK : 0 < c.K) (hlam : 0 < c.lam) (V : JoinedPhysicalShellScalarL2 a c.xc S) :
    c.lam * ‖V‖ ≤ ‖joinedShellEta a c.xc S c V‖ := by
  have h : ‖V‖ ≤ c.lam⁻¹ * ‖joinedShellEta a c.xc S c V‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [joinedShellEta_ae c V,
      ae_restrict_mem (μ := volume) (s := Ioc a c.xc) measurableSet_Ioc] with x hx hxm
    rw [hx, norm_smul, Real.norm_eq_abs, ← mul_assoc]
    have hδ : 0 ≤ c.eps * (c.xc - x) / c.K :=
      div_nonneg (mul_nonneg he (sub_nonneg.mpr hxm.2)) hK.le
    have heta : c.lam ≤ |c.eta x| := by
      rw [OuterCoefficients.eta, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right hlam.le (by linarith only [hδ])
    have hone : 1 ≤ c.lam⁻¹ * |c.eta x| := by
      rw [inv_mul_eq_div, one_le_div hlam]
      exact heta
    exact le_mul_of_one_le_left (norm_nonneg _) hone
  have := mul_le_mul_of_nonneg_left h hlam.le
  rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this

/-- Section 5.4, (5.40): the norm bound `‖η V‖ ≤ λ‖U‖ + (ελ/K)‖V‖`, taken with `U = 0`, holds only
for `V = 0` when `ε < K`; the temporal pairing estimate here uses phase integration by parts. -/
theorem eq_zero_of_norm_joinedShellEta_le (c : OuterCoefficients) (he : 0 ≤ c.eps)
    (hK : 0 < c.K) (hlam : 0 < c.lam) (hεK : c.eps < c.K)
    (V : JoinedPhysicalShellScalarL2 a c.xc S)
    (h : ‖joinedShellEta a c.xc S c V‖ ≤
      c.lam * ‖(0 : JoinedPhysicalShellScalarL2 a c.xc S)‖ + (c.eps * c.lam / c.K) * ‖V‖) :
    V = 0 := by
  have hlow := lam_mul_norm_le_norm_joinedShellEta c he hK hlam V
  rw [norm_zero, mul_zero, zero_add] at h
  have hq : c.eps * c.lam / c.K < c.lam := by
    rw [div_lt_iff₀ hK, mul_comm c.eps]
    exact mul_lt_mul_of_pos_left hεK hlam
  have hle : (c.lam - c.eps * c.lam / c.K) * ‖V‖ ≤ 0 := by
    linarith only [hlow, h]
  have hn : ‖V‖ = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith only [hle]) (sub_pos.mpr hq)) (norm_nonneg V)
  exact norm_eq_zero.mp hn

end Temporal

section Primitive

variable {a b S τ : ℝ}
local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)

/-- Section 5.4, (5.40): the coefficient-localized primitive identity `P(∂ₓΠ_τ F) = P(Π_τ U)` for
the actual interior coefficient, when `F, U` are restrictions of a full-line field and its strong
radial derivative. -/
theorem joinedCoefficientMul_averageDeriv_eq (hτ : τ ≠ 0)
    {p : ℝ → C(Y, ℝ)} (hp : Continuous p) (hpc : HasCompactSupport p)
    (hbuf : ∀ x ∈ Ioc a b, p x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b)
    (f df : Lp Vx 2 (volume : Measure ℝ))
    (hf : HasDerivAt (fun t : ℝ => shellLineTranslate t f) df 0) :
    let R : Lp Vx 2 (volume : Measure ℝ) →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
      LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
    let P := joinedCoefficientMul a b S p hp hpc
    P (joinedShellAverageDeriv a b S τ (R f)) = P (joinedShellAverage a b S τ (R df)) := by
  intro R P
  have hbuf' : ∀ x ∈ Ioc a b, (joinedCoefficientSliceMul S ∘ p) x ≠ 0 →
      ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b :=
    fun x hx hne => hbuf x hx fun h => hne (by simp only [Function.comp_apply, h, map_zero])
  change joinedCoefficientMul a b S p hp hpc _ = joinedCoefficientMul a b S p hp hpc _
  rw [joinedCoefficientMul_eq_fibre]
  exact joinedNativeFibreMul_averageDeriv_eq ((joinedCoefficientSliceMul S).continuous.comp hp)
    (hpc.comp_left (joinedCoefficientSliceMul S).map_zero) hτ hbuf' f df hf

end Primitive

/-- Section 5.4, (5.40), (5.37), and Lemma 5.5, with the interior coefficient of Section 6.1, (5.7),
on the paired-defect route. Compared with
`eventually_joined_basic_B_of_transferred_principal_inputs`, the temporal pairing `hEta` and the
primitive identity are proved. The field is `F = R f₁`, `U = F_x = R df₁`, `V = R f₂`, with `df₁,
df₂` the strong radial derivatives of the full-line fields `f₁, f₂`. Only `D₀U = R df₂` is assumed;
`V = D₀F` is not assumed or claimed. The coefficient `p` is supported in `1/2 ≤ κ ≤ K/2`, has a
phase derivative `dφ`, and `p, dφ` are bounded by `Dε`. -/
theorem eventually_joined_basic_B_of_transferred_principal_actualEnergy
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
    (hloss : loss < Berr - (max mx (max mb mt) : ℕ))
    {D C₂ : ℝ} (hD : 0 ≤ D) (hC₂ : 0 ≤ C₂) (hDC : D ≤ C) (hC₁ : D * 5 / 2 ≤ C)
    (hCk : D * (∫ w : ℝ, ‖deriv joinedShellKernel w‖ * |w|) ≤ C) :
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
      (∀ x, p x ≠ 0 → 1 / 2 ≤ 1 + ε * x ∧ 1 + ε * x ≤ radialCut ε / 2) →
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
      ∀ (τ : ℝ) (_ : τ ≠ 0), ε * |τ| < min (3 * radialCut ε - 1 / 2) (radialCut ε / 2) →
      ∀ (j : ℕ), j ≤ m →
      ∀ (dφ : ℝ → C(Y, ℝ)) (_ : Continuous dφ) (_ : HasCompactSupport dφ),
      (∀ x (z : Y), HasDerivAt (fun t => p x (z.1 + outerPhaseShift Ω t, z.2)) (dφ x z) 0) →
      (∀ x (z : Y), ContDiff ℝ 2 (fun t => p x (z.1 + outerPhaseShift Ω t, z.2))) →
      (∀ x (z : Y) t,
        ‖deriv (deriv (fun s => p x (z.1 + outerPhaseShift Ω s, z.2))) t‖ ≤ C₂) →
      ∀ (f₁ df₁ f₂ df₂ : Lp (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) 2
        (volume : Measure ℝ)),
      HasDerivAt (fun t : ℝ => shellLineTranslate t f₁) df₁ 0 →
      HasDerivAt (fun t : ℝ => shellLineTranslate t f₂) df₂ 0 →
      ∀ (L Rx Ex hx : Hx) (A₀ Ib pb₀ pb Cb Sb Zenergy : ℝ),
      0 ≤ Ib → 0 ≤ Cb → 0 ≤ Sb →
      let Rres : Lp (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) 2
          (volume : Measure ℝ) →L[ℝ] Hx :=
        LpToLpRestrictCLM ℝ (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) ℝ
          (volume : Measure ℝ) 2 (Ioc a b)
      let U := Rres df₁
      let F := Rres f₁
      let V := Rres f₂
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
      HasDerivAt (fun t => joinedNativePhaseTranslate a b S Ω t U) (Rres df₂) 0 →
      hx = X + (Q + Jd) + Ex →
      ‖F‖ ≤ (4 * c.K / ε) * ‖U‖ →
      ⟪X, M⟫_ℝ - pb₀ ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
        (c.lam / c.K / 5) * ‖V‖ ^ 2 + (c.lam / 8) * A₀ ^ 2) →
      (∀ r ∈ Ioc a b, ∀ z, |p r z| ≤ D * ε) →
      (∀ r ∈ Ioc a b, ∀ z, |dφ r z| ≤ D * ε) →
      (∀ r ∈ Ioc a b, ∀ z, |deriv p r z| ≤ Dnorm * ε) →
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
        ‖hx‖ + Cb * Sb) / (1 / 32)
    := by
  obtain ⟨Nmin, hmin, hN⟩ :=
    eventually_joined_basic_B_of_transferred_principal_inputs (E := E) I m hS hα hα₁ v₀ y χ hχ
      hχb hzero x hx₀ hx₁ hx₂ hC hRc hΔ hQc hDload hDnorm₀ hDnorm hCx hCbErr hCt hloss
  refine ⟨Nmin, hmin, fun N hlarge => ?_⟩
  filter_upwards [hN N hlarge, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε hε₀
  intro he c a b Hx χs B p hp hpc hps hsupp hk hcov A Dφ u v load Ω cutoffs hcutoffs
    hA hu hs τ hτ hτs j hj dφ hdφ hdφc hfirst hsmooth hsecond f₁ df₁ f₂ df₂ hf₁ hf₂
    L Rx Ex hx A₀ Ib pb₀ pb Cb Sb Zenergy hIb hCb hSb Rres U F V
    avg avgD P P' W S₀ l u₀ MV M Ztest Q Jd X E₀ ℬ
    hUφ heq hF hbase hpD hdφD hp'Bound hABound hDiv hBall hdefect hcore
    ρb H dScale hH width δ hwidth hδ hdScale hd₀ BerrOp OerrOp e tb iso qerr test err
    hEx hpb henergy herrx herrb herrt
  have hKc : 1 ≤ radialCut ε :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos he hε₀.2.le (by norm_num)
  have hK₀ : 0 < c.K := zero_lt_one.trans_le hKc
  have hlam : 0 < c.lam := Real.rpow_pos_of_pos he _
  have hlen : c.eps * (c.xc - a) / c.K ≤ 4 := by
    change ε * ((radialCut ε - 1) / ε - (-3 * radialCut ε / ε)) / radialCut ε ≤ 4
    rw [← sub_div, mul_comm ε, div_mul_cancel₀ _ he.ne']
    apply (div_le_iff₀ hK₀).2
    change _ ≤ 4 * radialCut ε
    linarith
  have hbuf : ∀ x ∈ Ioc a c.xc, p x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a c.xc :=
    fun x _ hpx t ht => joinedNative_radialSupport_buffer he hτs (hsupp x hpx).1
      (hsupp x hpx).2 ht
  have hprimitive : P (avgD F) = P (avg U) :=
    joinedCoefficientMul_averageDeriv_eq hτ hp.continuous hpc hbuf f₁ df₁ hf₁
  have hEta := abs_inner_joinedCoefficientMul_divergence_eta_le (S := S) (τ := τ) c he.le hK₀
    hlam.le hlen hτ Ω hp.continuous hpc hdφ hdφc hbuf hD hC₂ hpD hdφD hfirst hsmooth hsecond
    hC₁ hCk U f₂ df₂ hf₂ hUφ
  have hpBound : ∀ r ∈ Ioc a b, ∀ z, |p r z| ≤ C * ε := fun r hr z =>
    (hpD r hr z).trans (mul_le_mul_of_nonneg_right hDC he.le)
  exact hε he p hp hpc hps hk hcov A Dφ u v load Ω cutoffs hcutoffs hA hu hs τ hτ j hj
    U V F L Rx Ex hx A₀ Ib pb₀ pb Cb Sb Zenergy hIb hCb hSb heq hF hbase hpBound hp'Bound
    hprimitive hEta hABound hDiv hBall hdefect hcore ρb H dScale hH width δ hwidth hδ
    hdScale hd₀ BerrOp OerrOp e tb hEx hpb henergy herrx herrb herrt

end NLW
