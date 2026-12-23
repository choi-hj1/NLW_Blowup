module

public import NLW.Radial.JoinedTransferredPrincipal
public import NLW.Radial.JoinedSphericalCore

/-! # Angular packets of the transferred principal multiplier

Proposition 5.7, (5.40), and Lemma 5.5, step 3 of the proof. The chart operators `Wᵢ θ = ε⁻¹ Tᵢ M θ
Tᵢ†` of `joined_basic_B_of_joinedCoefficientMul_of_transferredPrincipal` act on chart fields as
multiplication by `ε⁻¹ q̃` (`joinedTransferredPrincipal_apply_ae`). The separated-cone remainder of
`JoinedSphericalCore` consumes a splitting `Wᵢ θ = ∑ₖ Vₖ` into angular packets.

Here the packets are `Vₖ = Wᵢ θ ∘ Πₖ` for an arbitrary resolution of the identity `∑ₖ Πₖ = 1`
indexed by the angular cones `AngularIndex N`; the sum identity is then exact (no remainder), and on
chart fields `ε ∑ₖ Vₖ` is the multiplication by `q̃`. With this choice the conjunct `W i θ = ∑ₖ V k`
of the cone data is discharged, and the cone inequality is transported to the quadratic form of the
phase multiplication used by (5.40).

What is not proved here: the analytic packet estimates of the cone data
(the planar comparison `hF` with gain `ε ^ (7 / 8)` and the projected bound
`JoinedConeProjectedBound`) for a concrete frequency partition; these remain
hypotheses, as does the chart load realization (`hsph`).
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "SW" => 𝓢(Space, ℂ)
local notation "EndS" => Module.End ℂ 𝓢(Space, ℂ)
local notation "jw" => shellWaveEmbedding

section Packets

/-- The `k`-th angular packet `T ∘ Πₖ` of an operator `T` along a family
`Π : AngularIndex N → Op` of frequency cutoffs. -/
@[expose] noncomputable def joinedPrincipalPacket {N : ℕ} (T : Op) (Pk : AngularIndex N → Op)
    (k : AngularIndex N) : Op :=
  T ∘L Pk k

/-- Lemma 5.5: along a resolution of the identity the angular packets of an operator sum to the
operator, with no remainder. -/
theorem sum_joinedPrincipalPacket {N : ℕ} (T : Op) (Pk : AngularIndex N → Op)
    (hPk : ∑ k, Pk k = ContinuousLinearMap.id ℂ L²) :
    ∑ k, joinedPrincipalPacket T Pk k = T := by
  calc ∑ k, joinedPrincipalPacket T Pk k = T * ∑ k, Pk k := by
        rw [Finset.mul_sum]; rfl
    _ = T := by
        rw [hPk]
        exact ContinuousLinearMap.comp_id T

end Packets

variable {S : ℝ}
local notation "Y" => OuterTorus × UnitSphere
local notation "μz" => Measure.prod (physicalSphereArea S) (volume : Measure ℝ)
local notation "Shell" => Lp ℂ 2 (Measure.prod (physicalSphereArea S) (volume : Measure ℝ))

/-- Proposition 5.7, (5.40), Lemma 5.5: on fields supported in the chart hemisphere, `ε` times the
sum of the angular packets of the transferred principal multiplier is the planar multiplication by
the chart profile `q̃`. -/
theorem sum_joinedPrincipalPacket_transferredPrincipal_ae {N : ℕ} (hS : 0 < S)
    (y : UnitSphere) {q : ℝ → C(Y, ℝ)} (hq : Continuous q) (hqc : HasCompactSupport q)
    {ε : ℝ} (hε : ε ≠ 0) (θ : OuterTorus) (Pk : AngularIndex N → Op)
    (hPk : ∑ k, Pk k = ContinuousLinearMap.id ℂ L²) (u : Shell)
    (hu : ∀ᵐ z ∂μz, z.1 ∉ frameChartUnitHemisphere y → u z = 0) :
    (ε : ℂ) • (∑ k, joinedPrincipalPacket (joinedTransferredPrincipal hS y q hq hqc ε θ) Pk k)
        (l2ShellWaveChart hS y u)
      =ᵐ[volume] fun v => joinedChartPhaseProfile S y q θ v * l2ShellWaveChart hS y u v := by
  rw [sum_joinedPrincipalPacket _ Pk hPk]
  exact joinedTransferredPrincipal_apply_ae hS y hq hqc hε θ u hu

/-- Proposition 5.7, (5.40), and Lemma 5.5, step 3 of the proof (separated cones): the chart
cancellation premise (`hcone`) for the transferred principal multipliers, from order-zero
smooth-core cone data whose packets are `Wᵢ θ ∘ Πₖ` for a resolution of the identity `Πₖ`. The
packet-sum conjunct of `ae_joinedConeRemainder_le_at` is discharged by `sum_joinedPrincipalPacket`.
-/
theorem ae_joinedTransferredPrincipal_cone_le_of_packets {ι : Type*} (I : Finset ι)
    (hS : 0 < S) (y : ι → UnitSphere) {q : ℝ → C(Y, ℝ)} (hq : Continuous q)
    (hqc : HasCompactSupport q) {N j : ℕ} {ε R Δ Q r : ℝ}
    (A D : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, L²))
    (w load : OuterTorus → ι → L²) (Pk : OuterTorus → ι → AngularIndex N → Op)
    (hPk : ∀ θ, ∀ i ∈ I, ∑ k, Pk θ i k = ContinuousLinearMap.id ℂ L²)
    (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ) (hr : joinedConeLocalCost ε j N R Δ Q ≤ r)
    (hchart : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      let V := joinedPrincipalPacket (joinedTransferredPrincipal hS (y i) q hq hqc ε θ) (Pk θ i)
      ∃ (X M K M₁ G : EndS) (F₀ : Op) (P : AngularIndex N → Op) (z f : SW),
        (∀ z', D i θ (jw z') = jw ((X * M₁ * X) z')) ∧
        (∀ z', F₀ (jw z') = jw (G z')) ∧
        WaveGainAt 0 0 (Δ * ε ^ (7 / 8 : ℝ))
          (waveTestCommutator X M K 0 - X * M₁ * X - G) ∧
        ‖F₀ - ((-2 * ((j : ℝ) + 1 / 2) : ℝ) : ℂ) •
          (∑ k : AngularIndex N, (V k - P k * V k * P k))‖ ≤ R * ε ^ (7 / 8 : ℝ) ∧
        JoinedConeProjectedBound P V (joinedConeFormCost N Q ε) ∧
        (∀ a b, ⟪jw (X a), jw b⟫_ℂ = ⟪jw a, jw (X b)⟫_ℂ) ∧
        (∀ a b, ⟪jw (M a), jw b⟫_ℂ = ⟪jw a, jw (M b)⟫_ℂ) ∧
        (∀ a b, ⟪jw (K a), jw b⟫_ℂ = ⟪jw a, jw (K b)⟫_ℂ) ∧
        Commute X K ∧ M (K (X f + Complex.I • z)) = 0 ∧
        w θ i = jw z ∧ u i θ = jw z ∧ A i θ (jw z) = jw ((X * M * X) z) ∧
        load θ i = v i θ - (1 / 4 : ℂ) • jw (K f)) :
    ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      |(⟪load θ i, A i θ (w θ i)⟫_ℂ).re +
        ((j : ℝ) + 1 / 2) *
          (⟪joinedTransferredPrincipal hS (y i) q hq hqc ε θ (w θ i), w θ i⟫_ℂ).re -
        joinedWaveTransferFluxJet A D u v i θ / 2| ≤ r * ‖w θ i‖ ^ 2 := by
  refine ae_joinedConeRemainder_le_at I A D
    (fun i => joinedTransferredPrincipal hS (y i) q hq hqc ε) u v w load hε hΔ hr ?_
  filter_upwards [hchart] with θ hθ i hi
  obtain ⟨X, M, K, M₁, G, F₀, P, z, f, hD, hG, hg, hF, hP, hX, hM, hK, hXK, hf, hw, huz,
    hAz, hl⟩ := hθ i hi
  exact ⟨X, M, K, M₁, G, F₀, P, _, z, f, hD, hG, hg, hF, hP,
    (sum_joinedPrincipalPacket _ (Pk θ i) (hPk θ i hi)).symm, hX, hM, hK, hXK, hf, hw, huz,
    hAz, hl⟩

section Actual

variable {a b τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)

/-- Proposition 5.7, (5.40), with Lemma 5.5 and (5.7): the paired energy inequality for the actual
coefficient with the transferred principal multipliers, where the chart cancellation premise
(`hcone`) is replaced by order-zero smooth-core cone data whose angular packets are `Wᵢ θ ∘ Πₖ` for
a resolution of the identity `Πₖ` (the packet sum is discharged). Still assumed: the load
realization (`hsph`), the planar packet comparison and projected bound inside the cone data, and the
energy budgets. -/
theorem joined_basic_B_of_joinedCoefficientMul_of_principalPackets {ι : Type*} (I : Finset ι)
    (hS : 0 < S) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A Dφ : ι → C(OuterTorus, PlaneL2 →L[ℂ] PlaneL2))
    (u v : ι → C(OuterTorus, PlaneL2)) (load : OuterTorus → ι → PlaneL2)
    (Rl : OuterTorus → ι → PlaneL2 →L[ℂ] PlaneL2) (Ω : ℝ × ℝ)
    (hA : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (Dφ i θ) 0)
    (hu : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0)
    (hs : ∀ i ∈ I, ∀ θ x y, ⟪A i θ x, y⟫_ℂ = ⟪x, A i θ y⟫_ℂ)
    (hτ : τ ≠ 0) {p : ℝ → C(Y, ℝ)} (hp : ContDiff ℝ 2 p) (hpc : HasCompactSupport p)
    (hps : tsupport p ⊆ Ioc a b)
    {U V F MV X L Rx Q Jd Ex hx : Hx}
    {ε lam K Bd C Cwave rWave A₀ Ib pb₀ pb Cb Sb B₀ d r : ℝ} {j m N : ℕ}
    (hQ : Q = joinedShellAverageDeriv a b S τ
      (joinedCoefficientMul a b S p hp.continuous hpc (joinedShellAverage a b S τ U)))
    (hJd : Jd = (j : ℝ) • joinedSmoothedDefect (joinedShellAverage a b S τ)
      (joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv) U)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hrw : 0 ≤ rWave)
    (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb) (hSb : 0 ≤ Sb)
    (hB₀ : 0 ≤ B₀) (hd : 0 ≤ d) (hr : 0 ≤ r) (hj : j ≤ m)
    (hF : ‖F‖ ≤ (4 * K / ε) * ‖U‖) (hM : ‖MV‖ ≤ 5 * lam * ‖V‖)
    (hX : X = L + Rx + (-(ε * Bd)) • U) (heq : hx = X + (Q + Jd) + Ex)
    (hbase : ⟪X, U + (MV + (ε * lam) • F)⟫_ℝ - pb₀ ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
      (lam / K / 5) * ‖V‖ ^ 2 + (lam / 8) * A₀ ^ 2))
    (hEta : |⟪Q, MV⟫_ℝ| ≤ C * ε * lam * ‖U‖ ^ 2 + C * ε * (ε * lam / K) * ‖U‖ * ‖V‖)
    (hMass : |⟪Q, (ε * lam) • F⟫_ℝ| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2)
    (hJ : |⟪Jd, MV + (ε * lam) • F⟫_ℝ| ≤ C * ε * lam * ‖U‖ * ‖V‖ +
      C * ε ^ 2 * lam * ‖U‖ * ‖F‖)
    (hbudget : outerZeroOrderBudget ε lam K C Cwave 0 rWave m N ≤
      1 / 16)
    (hwave : r + B₀ * d ≤ Cwave * ((j : ℝ) + 1 / 2) / Real.sqrt N + rWave)
    (hAb : ∀ θ, ∀ i ∈ I, ‖A i θ‖ ≤ B₀)
    (hzero : ∀ i z, z.1 ∉ frameChartUnitHemisphere (y i) → χ i z = 0)
    (Pk : OuterTorus → ι → AngularIndex N → PlaneL2 →L[ℂ] PlaneL2)
    (hPk : ∀ θ, ∀ i ∈ I, ∑ k, Pk θ i k = ContinuousLinearMap.id ℂ PlaneL2)
    {Rc Δc Qc : ℝ} (hΔ : 0 ≤ Δc) (hrc : joinedConeLocalCost ε j N Rc Δc Qc ≤ r)
    (hcov : ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ),
      z.2 ∈ Ioc a b → ∑ i ∈ I, (χ i z) ^ 2 = 1) :
    let avg := joinedShellAverage a b S τ
    let B := fun i => l2ChartMap (l2ShellWaveChart hS (y i)) (χ i) (hχ i) (hχb i)
    let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
    let l := joinedNativePhaseSliceLine a b S (avg L)
    let u₀ := joinedNativePhaseSliceLine a b S (avg U)
    let T := ε • joinedPairingMultiplier avg S₀ U
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A₀ ^ 2)
    let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖Rl θ i‖ ≤ d ∧
      B i (l θ) = load θ i + Rl θ i (B i (u₀ θ))) →
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      let V := joinedPrincipalPacket (joinedTransferredPrincipal hS (y i) (deriv p)
        (hp.continuous_deriv (by norm_num)) hpc.deriv ε θ) (Pk θ i)
      ∃ (X M K M₁ G : EndS) (F₀ : PlaneL2 →L[ℂ] PlaneL2) (P : AngularIndex N → PlaneL2 →L[ℂ] PlaneL2)
          (z f : SW),
        (∀ z', Dφ i θ (jw z') = jw ((X * M₁ * X) z')) ∧
        (∀ z', F₀ (jw z') = jw (G z')) ∧
        WaveGainAt 0 0 (Δc * ε ^ (7 / 8 : ℝ))
          (waveTestCommutator X M K 0 - X * M₁ * X - G) ∧
        ‖F₀ - ((-2 * ((j : ℝ) + 1 / 2) : ℝ) : ℂ) •
          (∑ k : AngularIndex N, (V k - P k * V k * P k))‖ ≤ Rc * ε ^ (7 / 8 : ℝ) ∧
        JoinedConeProjectedBound P V (joinedConeFormCost N Qc ε) ∧
        (∀ a b, ⟪jw (X a), jw b⟫_ℂ = ⟪jw a, jw (X b)⟫_ℂ) ∧
        (∀ a b, ⟪jw (M a), jw b⟫_ℂ = ⟪jw a, jw (M b)⟫_ℂ) ∧
        (∀ a b, ⟪jw (K a), jw b⟫_ℂ = ⟪jw a, jw (K b)⟫_ℂ) ∧
        Commute X K ∧ M (K (X f + Complex.I • z)) = 0 ∧
        B i (u₀ θ) = jw z ∧ u i θ = jw z ∧ A i θ (jw z) = jw ((X * M * X) z) ∧
        load θ i = v i θ - (1 / 4 : ℂ) • jw (K f)) →
    |Bd| * ‖S₀‖ ≤ C →
    (|⟪Rx + (Q + Jd), T⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2) →
    (|⟪Ex, U + (MV + (ε * lam) • F) + T⟫_ℝ| ≤ E₀ / 64) →
    (|pb - pb₀| ≤ E₀ / 64) →
    (|pb| ≤ Cb * Sb * ℬ) →
    ε * ℬ ≤ ((1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖) * ‖hx‖ + Cb * Sb) /
      (1 / 32) := by
  intro avg B S₀ l u₀ T E₀ ℬ hR hpack
  have hc := ae_joinedTransferredPrincipal_cone_le_of_packets I hS y
    (hp.continuous_deriv (by norm_num)) hpc.deriv A Dφ u v (fun θ i => B i (u₀ θ)) load Pk hPk
    hε.le hΔ hrc hpack
  exact joined_basic_B_of_joinedCoefficientMul_of_transferredPrincipal I hS y χ hχ hχb hk A Dφ
    u v load Rl Ω hA hu hs hτ hp hpc hps hQ hJd hε hε₁ hlam hK hC hCwave hrw hIb hCb hSb hB₀ hd hr
    hj hF hM hX heq hbase hEta hMass hJ hbudget hwave hAb hzero hcov hR (by
      filter_upwards [hc] with θ hθ i hi
      have h := hθ i hi
      rw [inner_joinedTransferredPrincipal_l2ChartMap hS (y i) (χ i) (hχ i) (hχb i) (hzero i)] at h
      exact h)

end Actual

end NLW
