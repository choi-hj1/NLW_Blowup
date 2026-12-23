module

public import NLW.Radial.JoinedBasicBActual

import all NLW.Radial.JoinedCoefficientProfiles

/-! # The temporal, mass and defect pairings of (5.40) for the actual coefficient

Section 5.4, (5.40), (5.37). For the native interior coefficient `P = joinedCoefficientMul p` of a
transverse profile `p`, the three energy pairings of the divergence terms with the temporal test `η
V`, with `∂ₓV = D₀U`, and the mass test `ελF` are bounded as in step 2 of the proof of Proposition
5.7: integrate once in `x`, commute `η` through the average, and integrate by parts along the phase
flow. The field enters only through its strong radial and phase jets.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace NLW

section Coefficient

variable {a b S τ : ℝ}
local notation "Y" => OuterTorus × UnitSphere
local notation "μ" => joinedAngularArea S • outerTransverseMeasure
local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- The native coefficient multiplier is the fibre multiplier of its slice profile. -/
private theorem joinedCoefficientMul_eq_fibre {p : ℝ → C(Y, ℝ)} (hp : Continuous p)
    (hc : HasCompactSupport p) :
    joinedCoefficientMul a b S p hp hc =
      joinedNativeFibreMul (s := Ioc a b) measurableSet_Ioc (joinedCoefficientSliceMul S ∘ p)
        ((joinedCoefficientSliceMul S).continuous.comp hp)
        (hc.comp_left (joinedCoefficientSliceMul S).map_zero) := rfl

private theorem joinedCoefficientMul_congr {p q : ℝ → C(Y, ℝ)} (h : p = q)
    (hp : Continuous p) (hpc : HasCompactSupport p) (hq : Continuous q)
    (hqc : HasCompactSupport q) :
    joinedCoefficientMul a b S p hp hpc = joinedCoefficientMul a b S q hq hqc := by
  subst h
  rfl

/-- Section 5.4, (5.40): a pointwise transverse bound on the radial support bounds the native
coefficient multiplier, without requiring support inside the shell. -/
theorem norm_joinedCoefficientMul_le_of_bound {p : ℝ → C(Y, ℝ)} (hp : Continuous p)
    (hc : HasCompactSupport p) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Ioc a b, ∀ z, |p x z| ≤ M) :
    ‖joinedCoefficientMul a b S p hp hc‖ ≤ M := by
  rw [joinedCoefficientMul_eq_fibre]
  exact norm_joinedNativeFibreMul_le measurableSet_Ioc _ _ hM fun x hx =>
    norm_joinedCoefficientSliceMul_le S (p x) hM fun z => by
      rw [Real.norm_eq_abs]
      exact hbound x hx z

/-- The phase displacement on the transverse variables. -/
private noncomputable def joinedPhaseShiftMap (Ω : ℝ × ℝ) (t : ℝ) : C(Y, Y) :=
  ⟨fun z => (z.1 + outerPhaseShift Ω t, z.2),
    (continuous_fst.add continuous_const).prodMk continuous_snd⟩

/-- The phase translate of a transverse profile. -/
private noncomputable def joinedPhaseShiftedProfile (Ω : ℝ × ℝ) (p : ℝ → C(Y, ℝ)) (t : ℝ) :
    ℝ → C(Y, ℝ) :=
  (fun F : C(Y, ℝ) => F.comp (joinedPhaseShiftMap Ω t)) ∘ p

private theorem continuous_joinedPhaseShiftedProfile (Ω : ℝ × ℝ) {p : ℝ → C(Y, ℝ)}
    (hp : Continuous p) (t : ℝ) : Continuous (joinedPhaseShiftedProfile Ω p t) :=
  (ContinuousMap.continuous_precomp _).comp hp

private theorem hasCompactSupport_joinedPhaseShiftedProfile (Ω : ℝ × ℝ) {p : ℝ → C(Y, ℝ)}
    (hc : HasCompactSupport p) (t : ℝ) : HasCompactSupport (joinedPhaseShiftedProfile Ω p t) :=
  hc.comp_left (ContinuousMap.zero_comp _)

private theorem joinedPhaseShiftedProfile_zero (Ω : ℝ × ℝ) (p : ℝ → C(Y, ℝ)) :
    joinedPhaseShiftedProfile Ω p 0 = p := by
  funext x
  ext z
  have hz₀ : outerPhaseShift Ω 0 = 0 := by simp [outerPhaseShift]
  simp only [joinedPhaseShiftedProfile, joinedPhaseShiftMap, Function.comp_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, hz₀, add_zero, Prod.mk.eta]

local notation "H" => Lp Vx 2 (volume : Measure ℝ)

/-- Section 5.4, (5.40): the temporal divergence pairing for the actual interior coefficient. The
phase derivative of the coefficient is bounded by `Dε`, as is the coefficient; `V = R f` is the
restriction of a full-line field `f` whose radial derivative `df` restricts to the phase derivative
of `U`. The two costs are `Cελ‖U‖²` and `Cε‖η'‖‖U‖‖R f‖`, where `‖R f‖ = ‖V‖`, as in step 2 of the
proof of Proposition 5.7. -/
theorem abs_inner_joinedCoefficientMul_divergence_eta_le
    (c : OuterCoefficients) (he : 0 ≤ c.eps) (hK : 0 < c.K) (hlam : 0 ≤ c.lam)
    (hlen : c.eps * (c.xc - a) / c.K ≤ 4) (hτ : τ ≠ 0) (Ω : ℝ × ℝ)
    {p d : ℝ → C(Y, ℝ)} (hp : Continuous p) (hpc : HasCompactSupport p)
    (hd : Continuous d) (hdc : HasCompactSupport d)
    (hbuf : ∀ x ∈ Ioc a c.xc, p x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a c.xc)
    {D C C₂ : ℝ} (hD : 0 ≤ D) (hC₂ : 0 ≤ C₂)
    (hpn : ∀ x ∈ Ioc a c.xc, ∀ z, |p x z| ≤ D * c.eps)
    (hdn : ∀ x ∈ Ioc a c.xc, ∀ z, |d x z| ≤ D * c.eps)
    (hfirst : ∀ x (z : Y), HasDerivAt (fun t => p x (z.1 + outerPhaseShift Ω t, z.2)) (d x z) 0)
    (hsmooth : ∀ x (z : Y), ContDiff ℝ 2 (fun t => p x (z.1 + outerPhaseShift Ω t, z.2)))
    (hsecond : ∀ x (z : Y) t,
      ‖deriv (deriv (fun s => p x (z.1 + outerPhaseShift Ω s, z.2))) t‖ ≤ C₂)
    (hC₁ : D * 5 / 2 ≤ C) (hCk : D * (∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v|) ≤ C)
    (U : JoinedPhysicalShellScalarL2 a c.xc S) (f df : H)
    (hf : HasDerivAt (fun t : ℝ => shellLineTranslate t f) df 0) :
    let R : H →L[ℝ] JoinedPhysicalShellScalarL2 a c.xc S :=
      LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a c.xc)
    let P := joinedCoefficientMul a c.xc S p hp hpc
    HasDerivAt (fun t => joinedNativePhaseTranslate a c.xc S Ω t U) (R df) 0 →
    |⟪joinedShellAverageDeriv a c.xc S τ (P (joinedShellAverage a c.xc S τ U)),
        joinedShellEta a c.xc S c (R f)⟫_ℝ| ≤
      C * c.eps * c.lam * ‖U‖ ^ 2 + C * c.eps * (c.eps * c.lam / c.K) * ‖U‖ * ‖R f‖ := by
  intro R P hU
  let A := joinedCoefficientSliceMul S
  let q := joinedPhaseShiftedProfile Ω p
  let Pt : ℝ → JoinedPhysicalShellScalarL2 a c.xc S →L[ℝ] JoinedPhysicalShellScalarL2 a c.xc S :=
    fun t => joinedCoefficientMul a c.xc S (q t) (continuous_joinedPhaseShiftedProfile Ω hp t)
      (hasCompactSupport_joinedPhaseShiftedProfile Ω hpc t)
  let dP := joinedCoefficientMul a c.xc S d hd hdc
  have hPt0 : Pt 0 = P :=
    joinedCoefficientMul_congr (joinedPhaseShiftedProfile_zero Ω p) _ _ _ _
  have hPt : HasDerivAt Pt dP 0 :=
    hasDerivAt_joinedCoefficientMul_phase q d (continuous_joinedPhaseShiftedProfile Ω hp)
      (hasCompactSupport_joinedPhaseShiftedProfile Ω hpc) hd hdc hC₂ hfirst hsmooth hsecond
  have hDe : 0 ≤ D * c.eps := mul_nonneg hD he
  have hdP : ‖dP‖ ≤ D * c.eps := norm_joinedCoefficientMul_le_of_bound hd hdc hDe hdn
  have hcov : ∀ t u, joinedNativePhaseTranslate a c.xc S Ω t (P u) =
      Pt t (joinedNativePhaseTranslate a c.xc S Ω t u) := fun t u =>
    joinedNativePhaseTranslate_joinedCoefficientMul Ω t hp hpc _ _ (fun _ _ => rfl) u
  have hbuf' : ∀ x ∈ Ioc a c.xc, (A ∘ p) x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a c.xc :=
    fun x hx hne => hbuf x hx fun h => hne (by simp only [Function.comp_apply, h, map_zero])
  have hsym : ∀ x ∈ Ioc a c.xc, ∀ u v, ⟪(A ∘ p) x u, v⟫_ℝ = ⟪u, (A ∘ p) x v⟫_ℝ :=
    fun x _ u v => inner_joinedNativeTransverseMul μ (ContinuousMap.toLp ∞ μ ℝ (p x)) u v
  have hnorm : ∀ x ∈ Ioc a c.xc, ‖(A ∘ p) x‖ ≤ D * c.eps := fun x hx =>
    norm_joinedCoefficientSliceMul_le S (p x) hDe fun z => by
      rw [Real.norm_eq_abs]
      exact hpn x hx z
  exact abs_inner_joinedNativeFibre_divergence_eta_le c he hK hlam hlen hτ
    ((joinedCoefficientSliceMul S).continuous.comp hp)
    (hpc.comp_left (joinedCoefficientSliceMul S).map_zero) hbuf' hsym hD hnorm hC₁ hCk Ω U f df hf
    Pt dP hPt0 hPt hdP hcov hU

/-- Section 5.4, (5.40): the mass pairing of the divergence term for the actual interior
coefficient, for `U = R df` and `F = R f` with `df` the strong radial derivative of the full-line
field `f`. No zero joining trace is used. -/
theorem abs_inner_joinedCoefficientMul_divergence_mass_le (hτ : τ ≠ 0)
    {p : ℝ → C(Y, ℝ)} (hp : Continuous p) (hpc : HasCompactSupport p)
    (hbuf : ∀ x ∈ Ioc a b, p x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b)
    {ε lam D : ℝ} (he : 0 ≤ ε) (hlam : 0 ≤ lam) (hD : 0 ≤ D)
    (hpn : ∀ x ∈ Ioc a b, ∀ z, |p x z| ≤ D * ε) (f df : H)
    (hf : HasDerivAt (fun t : ℝ => shellLineTranslate t f) df 0) :
    let R : H →L[ℝ] Hx := LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
    let P := joinedCoefficientMul a b S p hp hpc
    |⟪joinedShellAverageDeriv a b S τ (P (joinedShellAverage a b S τ (R df))),
        (ε * lam) • R f⟫_ℝ| ≤ D * ε ^ 2 * lam * ‖R df‖ ^ 2 := by
  intro R P
  let A := joinedCoefficientSliceMul S
  have hbuf' : ∀ x ∈ Ioc a b, (A ∘ p) x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b :=
    fun x hx hne => hbuf x hx fun h => hne (by simp only [Function.comp_apply, h, map_zero])
  have hF : P (joinedShellAverageDeriv a b S τ (R f)) =
      P (joinedShellAverage a b S τ (R df)) := by
    change joinedCoefficientMul a b S p hp hpc _ = joinedCoefficientMul a b S p hp hpc _
    rw [joinedCoefficientMul_eq_fibre]
    exact joinedNativeFibreMul_averageDeriv_eq ((joinedCoefficientSliceMul S).continuous.comp hp)
      (hpc.comp_left (joinedCoefficientSliceMul S).map_zero) hτ hbuf' f df hf
  exact abs_inner_joinedShell_divergence_mass_le (inner_joinedCoefficientMul_comm hp hpc) hF
    he hlam (norm_joinedCoefficientMul_le_of_bound hp hpc (mul_nonneg hD he) hpn)

end Coefficient

section Actual

variable {S τ : ℝ}
local notation "Y" => OuterTorus × UnitSphere
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)
local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "H" => Lp Vx 2 (volume : Measure ℝ)

/-- Section 5.4, (5.40), (5.37) for the actual outer coefficients `radialOuterCoefficients ε ℓ α v₀`
and the actual interior coefficient `P = joinedCoefficientMul p`. Compared with
`joined_basic_B_of_joinedCoefficientMul`, the temporal, mass and defect pairings `hEta`, `hMass`,
`hJ`, the temporal multiplier bound `hM` and the damping bound are proved. The field is `F = R f₁`,
`U = F_x = R df₁`, `V = R f₂`, with `df₁, df₂` the strong radial derivatives of the full-line fields
`f₁, f₂` and `D₀U = R df₂`. The coefficient `p` is supported in `1/2 ≤ κ ≤ K/2` and is `O(ε)`
together with its radial and phase derivatives, as in (5.7). This route keeps the load realization
`B(l) = load + Rl(B u₀)` of `joined_basic_B_of_joinedCoefficientMul`; the paired-defect route is
`eventually_joined_basic_B_of_transferred_principal_actualEnergy`. -/
theorem joined_basic_B_of_joinedCoefficientMul_actualEnergy {ι : Type*} (I : Finset ι)
    (hS : 0 < S) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A Dφ W : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (u v : ι → C(OuterTorus, PlaneL2)) (load : OuterTorus → ι → PlaneL2)
    (Rl : OuterTorus → ι → PlaneL2 →L[ℂ] PlaneL2) (Ω : ℝ × ℝ)
    (hA : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (Dφ i θ) 0)
    (hu : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0)
    (hs : ∀ i ∈ I, ∀ θ x y, ⟪A i θ x, y⟫_ℂ = ⟪x, A i θ y⟫_ℂ)
    (hτ : τ ≠ 0) {ε ℓ α : ℝ} (v₀ : ℝ → ℝ) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hKc : 1 ≤ radialCut ε) (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 4)
    (hτs : ε * |τ| < min (3 * radialCut ε - 1 / 2) (radialCut ε / 2))
    {p dφ : ℝ → C(Y, ℝ)} (hp : ContDiff ℝ 2 p) (hpc : HasCompactSupport p)
    (hps : tsupport p ⊆ Ioc (-3 * radialCut ε / ε) ((radialCut ε - 1) / ε))
    (hsupp : ∀ x, p x ≠ 0 → 1 / 2 ≤ 1 + ε * x ∧ 1 + ε * x ≤ radialCut ε / 2)
    (hdφ : Continuous dφ) (hdφc : HasCompactSupport dφ)
    {D C C₂ : ℝ} (hD : 0 ≤ D) (hC₂ : 0 ≤ C₂)
    (hpn : ∀ x ∈ Ioc (-3 * radialCut ε / ε) ((radialCut ε - 1) / ε), ∀ z, |p x z| ≤ D * ε)
    (hdpn : ∀ x ∈ Ioc (-3 * radialCut ε / ε) ((radialCut ε - 1) / ε), ∀ z,
      |deriv p x z| ≤ D * ε)
    (hdφn : ∀ x ∈ Ioc (-3 * radialCut ε / ε) ((radialCut ε - 1) / ε), ∀ z, |dφ x z| ≤ D * ε)
    (hfirst : ∀ x (z : Y), HasDerivAt (fun t => p x (z.1 + outerPhaseShift Ω t, z.2))
      (dφ x z) 0)
    (hsmooth : ∀ x (z : Y), ContDiff ℝ 2 (fun t => p x (z.1 + outerPhaseShift Ω t, z.2)))
    (hsecond : ∀ x (z : Y) t,
      ‖deriv (deriv (fun s => p x (z.1 + outerPhaseShift Ω s, z.2))) t‖ ≤ C₂)
    {j m N : ℕ} (hj : j ≤ m)
    (hC₁ : D * 5 / 2 ≤ C) (hCk : D * (∫ w : ℝ, ‖deriv joinedShellKernel w‖ * |w|) ≤ C)
    (hCD : D ≤ C) (hCm : 5 * (m : ℝ) * D ≤ C)
    (f₁ df₁ f₂ df₂ : H)
    (hf₁ : HasDerivAt (fun t : ℝ => shellLineTranslate t f₁) df₁ 0)
    (hf₂ : HasDerivAt (fun t : ℝ => shellLineTranslate t f₂) df₂ 0)
    {X L Rx Ex hx : JoinedPhysicalShellScalarL2 (-3 * radialCut ε / ε)
      ((radialCut ε - 1) / ε) S}
    {Cwave rWave A₀ Ib pb₀ pb Cb Sb B₀ d r r₂ : ℝ}
    (hCwave : 0 ≤ Cwave) (hrw : 0 ≤ rWave) (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb) (hSb : 0 ≤ Sb)
    (hB₀ : 0 ≤ B₀) (hd : 0 ≤ d) (hr : 0 ≤ r) (hr₂ : 0 ≤ r₂) :
    let a := -3 * radialCut ε / ε
    let b := (radialCut ε - 1) / ε
    let c := radialOuterCoefficients ε ℓ α v₀
    let lam := c.lam
    let K := c.K
    let Rres : H →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
      LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
    let U := Rres df₁
    let F := Rres f₁
    let V := Rres f₂
    let MV := joinedShellEta a b S c V
    let avg := joinedShellAverage a b S τ
    let Q := joinedShellAverageDeriv a b S τ
      (joinedCoefficientMul a b S p hp.continuous hpc (avg U))
    let Jd := (j : ℝ) • joinedSmoothedDefect avg
      (joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv) U
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
    let l := joinedNativePhaseSliceLine a b S (avg L)
    let u₀ := joinedNativePhaseSliceLine a b S (avg U)
    let T := ε • joinedPairingMultiplier avg S₀ U
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A₀ ^ 2)
    let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
    let M := joinedPhaseShellMul S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv
    HasDerivAt (fun t => joinedNativePhaseTranslate a b S Ω t U) (Rres df₂) 0 →
    ‖F‖ ≤ (4 * K / ε) * ‖U‖ →
    X = L + Rx + (-(ε * c.B)) • U → hx = X + (Q + Jd) + Ex →
    ⟪X, U + (MV + (ε * lam) • F)⟫_ℝ - pb₀ ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
      (lam / K / 5) * ‖V‖ ^ 2 + (lam / 8) * A₀ ^ 2) →
    outerZeroOrderBudget ε lam K C Cwave (((m : ℝ) + 1 / 2) * r₂) rWave m N ≤ 1 / 16 →
    r + B₀ * d ≤ Cwave * ((j : ℝ) + 1 / 2) / Real.sqrt N + rWave →
    (∀ θ, ∀ i ∈ I, ‖A i θ‖ ≤ B₀) →
    (∀ θ, ‖M θ - joinedActualWaveChartFamily I B (fun i => (ε : ℂ) • W i) θ‖ ≤ ε * r₂) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖Rl θ i‖ ≤ d ∧
      B i (l θ) = load θ i + Rl θ i (B i (u₀ θ))) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      |(⟪load θ i, A i θ (B i (u₀ θ))⟫_ℂ).re +
        ((j : ℝ) + 1 / 2) * (⟪W i θ (B i (u₀ θ)), B i (u₀ θ)⟫_ℂ).re -
        joinedWaveTransferFluxJet A Dφ u v i θ / 2| ≤ r * ‖B i (u₀ θ)‖ ^ 2) →
    ‖S₀‖ ≤ C →
    (|⟪Rx + (Q + Jd), T⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2) →
    (|⟪Ex, U + (MV + (ε * lam) • F) + T⟫_ℝ| ≤ E₀ / 64) →
    (|pb - pb₀| ≤ E₀ / 64) →
    (|pb| ≤ Cb * Sb * ℬ) →
    ε * ℬ ≤ ((1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖) * ‖hx‖ + Cb * Sb) /
      (1 / 32) := by
  intro a b c lam K Rres U F V MV avg Q Jd B S₀ l u₀ T E₀ ℬ M hU hF hX heq hbase hbudget hwave
    hAb hsm hsph hcone hS₀ hDiv hErr hxball hBall
  have hK₀ : 0 < c.K := zero_lt_one.trans_le hKc
  have hlam : 0 < lam := Real.rpow_pos_of_pos he _
  have hlen : c.eps * (c.xc - a) / c.K ≤ 4 := by
    change ε * ((radialCut ε - 1) / ε - (-3 * radialCut ε / ε)) / radialCut ε ≤ 4
    rw [← sub_div, mul_comm ε, div_mul_cancel₀ _ he.ne']
    apply (div_le_iff₀ hK₀).2
    change _ ≤ 4 * radialCut ε
    linarith
  have hbuf : ∀ x ∈ Ioc a c.xc, p x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a c.xc :=
    fun x _ hpx t ht => joinedNative_radialSupport_buffer he hτs (hsupp x hpx).1
      (hsupp x hpx).2 ht
  have hEta := abs_inner_joinedCoefficientMul_divergence_eta_le (S := S) (τ := τ) c he.le hK₀
    hlam.le hlen hτ Ω hp.continuous hpc hdφ hdφc hbuf hD hC₂ hpn hdφn hfirst hsmooth hsecond
    hC₁ hCk U f₂ df₂ hf₂ hU
  have hMass₀ := abs_inner_joinedCoefficientMul_divergence_mass_le (S := S) (a := a) (b := b)
    hτ hp.continuous hpc hbuf he.le hlam.le hD hpn f₁ df₁ hf₁ (lam := lam)
  have hMass : |⟪Q, (ε * lam) • F⟫_ℝ| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2 :=
    hMass₀.trans (by gcongr)
  have hJ := abs_inner_joinedShell_defect_local_le (τ := τ) c he.le hK₀ hlam.le hlen
    (joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv)
    (norm_joinedCoefficientMul_le_of_bound _ _ (mul_nonneg hD he.le) hdpn) hj hCm U V F
  have hM : ‖MV‖ ≤ 5 * lam * ‖V‖ := norm_joinedShellEta_radialOuterCoefficients_le v₀ he hKc V
  have hDamp : |c.B| * ‖S₀‖ ≤ C :=
    (abs_radialOuterCoefficients_B_mul_norm_le ε ℓ hα hα₁ v₀ S₀).trans hS₀
  exact joined_basic_B_of_joinedCoefficientMul (τ := τ) I hS y χ hχ hχb hk A Dφ W u v load Rl Ω
    hA hu hs hτ hp hpc hps rfl rfl he he₁ hlam hKc (hD.trans hCD) hCwave hrw hIb hCb hSb hB₀ hd
    hr hr₂ hj hF hM hX heq hbase hEta hMass hJ hbudget hwave hAb hsm hsph hcone hDamp hDiv hErr
    hxball hBall

end Actual

end NLW
