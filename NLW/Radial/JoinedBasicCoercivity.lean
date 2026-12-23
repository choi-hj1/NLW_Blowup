module

public import NLW.Radial.JoinedWavePairing
public import NLW.Angular.ChartOperators
public import NLW.Angular.ChartIsometry
public import NLW.Radial.JoinedConcreteOperator
public import NLW.Radial.ZeroOrderAbsorption

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joined basic coercivity

Section 5.4, (5.40): finite planar cone assembly, summation of localized quadratic errors, averaging
of the signed wave test, and absorption in the joined energy. The physical identification of the
joint chart correction with the shell, including its conjugated differential expression, is not part
of the results below.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace SchwartzMap

namespace NLW

section Planar

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "p" => schwartzWaveSeminorm
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The two-order bound and the radial commutator bound both sum over the
cone directions, before inserting the chart cutoffs and the momenta. -/
theorem wave_gain_coneDirectionSum {ι : Type*} (I : Finset ι)
    (x : Space) (s k₁ k₂ : ι → ℝ) (J : ι → Space → ℝ) (P : ι → End)
    (b d l : ι → ℝ)
    (hn : ∀ i ∈ I, 0 ≤ b i ∧ 0 ≤ d i ∧ 0 ≤ l i)
    (hJ : ∀ i ∈ I, ∀ ξ, J i ξ ∈ Icc (0 : ℝ) 1)
    (hJt : ∀ i ∈ I, (Complex.ofReal ∘ J i).HasTemperateGrowth)
    (hLt : ∀ i ∈ I, (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)).HasTemperateGrowth)
    (hL : ∀ i ∈ I, ∀ ξ,
      ‖waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i) ξ‖ ≤ l i * sobolevWeight (-2) ξ)
    (hP : ∀ i ∈ I, WaveGain p 0 (b i) (P i)) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    let M := ∑ i ∈ I, waveConeDirectionMultiplier (s i) (k₁ i) (k₂ i) (J i) (P i)
    (∀ i ∈ I, WaveGain p 0 (d i) (X * P i - P i * X)) →
    WaveGain p 2 (∑ i ∈ I, 2 * 2 * b i * l i) M ∧
      WaveGain p 2 (∑ i ∈ I, 2 * 2 * d i * l i) (X * M - M * X) := by
  dsimp only
  intro hXP
  have h i (hi : i ∈ I) := wave_gain_coneDirectionMultiplier x
    (hn i hi).1 (hn i hi).2.1 (hn i hi).2.2 (hJ i hi) (hJt i hi) (hLt i hi)
    (hL i hi) (hP i hi) (hXP i hi)
  refine ⟨WaveGain.sum I _ _ (fun i hi => (h i hi).1), ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact WaveGain.sum I _ _ fun i hi => (h i hi).2

end Planar

section Transfer

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²

/-- Transfer the signed planar cancellation and the metric/cutoff operator
errors by the same chart maps. The square-sum hypothesis prevents a loss
proportional to the number of physical charts. This does not identify the
transferred operator with a differential commutator on the shell. -/
theorem abs_re_inner_chartWaveCancellation_add_le (I : Finset ι)
    (B : ι → H →L[ℂ] L²) (F E W P : ι → Op) {σ r δ q : ℝ} (hbudget : 0 ≤ (r + δ) / 2 + |σ| * q)
    (hB : ∀ u, ∑ i ∈ I, ‖B i u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (hF : ∀ i ∈ I, ‖F i - ((-2 * σ : ℝ) : ℂ) • (W i - P i)‖ ≤ r)
    (hE : ∀ i ∈ I, ‖E i‖ ≤ δ) (u : H)
    (hP : ∀ i ∈ I, ‖⟪P i (B i u), B i u⟫_ℂ‖ ≤ q * ‖B i u‖ ^ 2) :
    |(⟪chartOperatorSum I B (fun i => F i + E i) u, u⟫_ℂ).re / 2 +
      σ * (⟪chartOperatorSum I B W u, u⟫_ℂ).re| ≤
        ((r + δ) / 2 + |σ| * q) * ‖u‖ ^ 2 := by
  have hlocal (i : ι) (hi : i ∈ I) :=
    abs_re_inner_waveCancellation_add_le (F := F i + E i) (σ := σ) (r := r + δ)
      (show ‖F i + E i - ((-2 * σ : ℝ) : ℂ) • (W i - P i)‖ ≤ r + δ by
        rw [add_comm (F i), add_sub_assoc]
        exact (norm_add_le _ _).trans ((add_le_add (hE i hi) (hF i hi)).trans_eq (add_comm _ _)))
      (hP i hi)
  rw [inner_chartOperatorSum, inner_chartOperatorSum]
  change |Complex.re (∑ i ∈ I, _) / 2 + σ * Complex.re (∑ i ∈ I, _)| ≤ _
  simp only [Complex.re_sum, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, ((r + δ) / 2 + |σ| * q) * ‖B i u‖ ^ 2 :=
      Finset.sum_le_sum fun i hi => by simpa only [div_eq_mul_inv] using hlocal i hi
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hB u) hbudget

/-- Use the density-weighted physical sphere charts on a product retaining
an auxiliary coordinate (for example the radial coordinate). A contractive
Euclidean coordinate map after the sphere chart and disjoint physical
cutoffs give the square-sum bound used by the signed chart estimate. -/
theorem abs_re_inner_physicalChartWaveCancellation_add_le {γ : Type*}
    [MeasurableSpace γ] (ρ : Measure γ) [SFinite ρ] {S : ℝ} (hS : 0 < S)
    (I : Finset ι) (y : ι → UnitSphere)
    (T : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).prod ρ) →L[ℂ] L²) (hT : ‖T‖ ≤ 1)
    (χ : ι → UnitSphere × γ → ℝ) (hχ : ∀ i, Measurable (χ i))
    (hχb : ∀ i w, |χ i w| ≤ 1)
    (hdisj : (↑I : Set ι).PairwiseDisjoint (fun i => Function.support (χ i)))
    (F E W P : ι → Op) {σ r δ q : ℝ} (hbudget : 0 ≤ (r + δ) / 2 + |σ| * q)
    (hF : ∀ i ∈ I, ‖F i - ((-2 * σ : ℝ) : ℂ) • (W i - P i)‖ ≤ r)
    (hE : ∀ i ∈ I, ‖E i‖ ≤ δ) (u : Lp ℂ 2 ((physicalSphereArea S).prod ρ)) :
    let B := fun i => l2ChartMap (T ∘L l2PhysicalFrameChartProd ρ hS (y i)) (χ i) (hχ i) (hχb i)
    (∀ i ∈ I, ‖⟪P i (B i u), B i u⟫_ℂ‖ ≤ q * ‖B i u‖ ^ 2) →
    |(⟪chartOperatorSum I B (fun i => F i + E i) u, u⟫_ℂ).re / 2 +
      σ * (⟪chartOperatorSum I B W u, u⟫_ℂ).re| ≤
        ((r + δ) / 2 + |σ| * q) * ‖u‖ ^ 2 := by
  intro B hP
  have hchart (i : ι) : ‖l2PhysicalFrameChartProd ρ hS (y i)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul, norm_l2PhysicalFrameChartProd, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
      (eLpNorm_mono_measure v Measure.restrict_le_self)
  have hcomp (i : ι) : ‖T ∘L l2PhysicalFrameChartProd ρ hS (y i)‖ ≤ 1 :=
    (T.opNorm_comp_le _).trans (by
      simpa only [one_mul] using mul_le_mul hT (hchart i) (norm_nonneg _) zero_le_one)
  have hB : ∀ v, ∑ i ∈ I, ‖B i v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    sum_norm_sq_l2ChartMap_le I _ (fun i _ => hcomp i) χ hχ hχb hdisj
  exact abs_re_inner_chartWaveCancellation_add_le I B F E W P hbudget hB hF hE u hP

end Transfer

section Averaging

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Averaging both slots is essential: the wave residual is evaluated at
`Π U` and the wave source term is paired using `Π W Π`, not `W`. The two
differential expressions must therefore commute with the average to apply
this calculation to a wave equation. -/
theorem abs_inner_joinedPairingMultiplier_wave_le {Pi S₀ W : H →L[ℝ] H}
    (hPi : ∀ x y, ⟪Pi x, y⟫_ℝ = ⟪x, Pi y⟫_ℝ) (hPin : ‖Pi‖ ≤ 1)
    {L U : H} {σ r : ℝ} (hr : 0 ≤ r)
    (hWave : |⟪Pi L, S₀ (Pi U)⟫_ℝ + σ * ⟪W (Pi U), Pi U⟫_ℝ| ≤ r * ‖Pi U‖ ^ 2) :
    |⟪L, joinedPairingMultiplier Pi S₀ U⟫_ℝ +
      σ * ⟪joinedPairingMultiplier Pi W U, U⟫_ℝ| ≤ r * ‖U‖ ^ 2 := by
  change |⟪L, Pi (S₀ (Pi U))⟫_ℝ + σ * ⟪Pi (W (Pi U)), U⟫_ℝ| ≤ _
  rw [← hPi L, hPi (W (Pi U))]
  exact hWave.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((Pi.le_opNorm U).trans
      (mul_le_of_le_one_left (norm_nonneg _) hPin)) 2) hr)

/-- The damping term paired against the additional averaged test costs two
powers of `ε`; the leading damping remains in the local outer energy. -/
theorem abs_inner_joinedPairingMultiplier_damping_le {Pi S₀ B : H →L[ℝ] H}
    (hPi : ∀ x y, ⟪Pi x, y⟫_ℝ = ⟪x, Pi y⟫_ℝ) (hPin : ‖Pi‖ ≤ 1) (ε : ℝ) (U : H) :
    |⟪(-ε) • B U, ε • joinedPairingMultiplier Pi S₀ U⟫_ℝ| ≤
      (‖B‖ * ‖S₀‖) * ε ^ 2 * ‖U‖ ^ 2 := by
  have hn (u : H) : ‖Pi u‖ ≤ ‖u‖ := (Pi.le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg _) hPin)
  have hb : |⟪Pi (B U), S₀ (Pi U)⟫_ℝ| ≤ (‖B‖ * ‖S₀‖) * ‖U‖ ^ 2 := calc
    _ ≤ ‖Pi (B U)‖ * ‖S₀ (Pi U)‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖B‖ * ‖U‖) * (‖S₀‖ * ‖U‖) := mul_le_mul
      ((hn _).trans (B.le_opNorm _)) ((S₀.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _))) (norm_nonneg _) (by positivity)
    _ = _ := by ring
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, neg_mul, ← pow_two,
    abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε)]
  change ε ^ 2 * |⟪B U, Pi (S₀ (Pi U))⟫_ℝ| ≤ _
  rw [← hPi (B U)]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg ε)).trans_eq (by ring)

end Averaging

/-- Section 5.4, (5.40), signed energy assembly on a field with the smooth multiplier identities.
`hbase` is the joined local pairing bound with the interface terms already canceled; the remaining
two costs are absorbed on different energy scales. The output has the positive sign convention of
`JoinedPairedEnergy`. -/
theorem joined_basic_coercive_of_pairing_bounds
    {ε lam K U V G baseBall baseOuter Iball outerCorrection smallError budget d rhsPair : ℝ}
    (hε : 0 ≤ ε) (hlam : 0 ≤ lam) (hK : 0 < K) (hb : 0 ≤ Iball)
    (hbase : baseOuter - baseBall ≤ -Iball -
      ε * (7 / 30 * U ^ 2 + (lam / K / 5) * V ^ 2 + (lam / 8) * G ^ 2))
    (houterCorrection : outerCorrection ≤ budget *
      (ε * (U ^ 2 + (lam / K) * V ^ 2 + lam * G ^ 2)))
    (hbudget : budget ≤ 1 / 16)
    (hsmall : smallError ≤ (1 / 16 - d) *
      (Iball + ε * (U ^ 2 + (lam / K) * V ^ 2 + lam * G ^ 2)))
    (heq : rhsPair = baseBall - (baseOuter + outerCorrection + smallError)) :
    d * (Iball + ε * (U ^ 2 + (lam / K) * V ^ 2 + lam * G ^ 2)) ≤ rhsPair := by
  let Ix := ε * (U ^ 2 + (lam / K) * V ^ 2 + lam * G ^ 2)
  have hx : 0 ≤ Ix := by dsimp [Ix]; positivity
  have hout := mul_le_mul_of_nonneg_right hbudget hx
  have hmargin := outer_coercivity_common_margin (U := U) (V := V) (G := G) hε hlam hK
  change (1 / 8 : ℝ) * Ix ≤ _ at hmargin
  change outerCorrection ≤ budget * Ix at houterCorrection
  change smallError ≤ (1 / 16 - d) * (Iball + Ix) at hsmall
  change d * (Iball + Ix) ≤ rhsPair
  rw [sub_mul, mul_add (1 / 16 : ℝ)] at hsmall
  linarith only [hb, hbase, hout, houterCorrection, hmargin, hsmall, heq]

/-- Section 5.4, (5.40), assembly from individual averaged outer tests. The radial and wave pairings
need only be close to opposite copies of the same quadratic form; neither is required to be small on
its own. -/
theorem joined_basic_coercive_of_zero_order_pairings
    {ε lam K C Cwave rRadial rWave U V A F w : ℝ} {m N : ℕ}
    {pb px Ib radial wave eta mass j damp div err d rhsPair : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hrRadial : 0 ≤ rRadial) (hrWave : 0 ≤ rWave)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hF : F ≤ (4 * K / ε) * U)
    (hIb : 0 ≤ Ib)
    (hbase : px - pb ≤ -Ib - ε * (7 / 30 * U ^ 2 + (lam / K / 5) * V ^ 2 + (lam / 8) * A ^ 2))
    (hRadial : |radial - w| ≤ ε * rRadial * U ^ 2)
    (hWave : |wave + w| ≤ ε * (Cwave * (m + 1) / Real.sqrt N + rWave) * U ^ 2)
    (hEta : |eta| ≤ C * ε * lam * U ^ 2 + C * ε * (ε * lam / K) * U * V)
    (hMass : |mass| ≤ C * ε ^ 2 * lam * U ^ 2)
    (hJ : |j| ≤ C * ε * lam * U * V + C * ε ^ 2 * lam * U * F)
    (hDamp : |damp| ≤ C * ε ^ 2 * U ^ 2) (hDiv : |div| ≤ C * ε ^ 2 * U ^ 2)
    (hbudget : outerZeroOrderBudget ε lam K C Cwave rRadial rWave m N ≤ 1 / 16)
    (herr : err ≤ (1 / 16 - d) * (Ib + ε * (U ^ 2 + (lam / K) * V ^ 2 + lam * A ^ 2)))
    (heq : rhsPair = pb - (px + (radial + wave + eta + mass + j + damp + div) + err)) :
    d * (Ib + ε * (U ^ 2 + (lam / K) * V ^ 2 + lam * A ^ 2)) ≤ rhsPair :=
  joined_basic_coercive_of_pairing_bounds hε.le hlam.le (zero_lt_one.trans_le hK) hIb hbase
    (outer_zero_order_error_le hε hε₁ hlam hK hC hCwave hrRadial hrWave hU hV hF
      hRadial hWave hEta hMass hJ hDamp hDiv) hbudget herr heq

/-- Section 5.4, the conversion from the absorbed energy to (5.40). The two upper bounds are the
source pairing bounds against the physical ball and corrected shell tests, respectively. -/
theorem joined_basic_B_of_source_bounds {ε d Iball Iouter Bb Bx hb hx pb px : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hIb : 0 ≤ Iball) (hIx : 0 ≤ Iouter)
    (hBb : 0 ≤ Bb) (hBx : 0 ≤ Bx) (hhb : 0 ≤ hb) (hhx : 0 ≤ hx)
    (hpair : d * (Iball + Iouter) ≤ pb - px)
    (hpb : |pb| ≤ Bb * hb * Real.sqrt (Iball + Iouter))
    (hpx : |px| ≤ Bx * hx * Real.sqrt (Iball + Iouter)) :
    let B := (Real.sqrt ε)⁻¹ * Real.sqrt (Iball + Iouter)
    ε * B ≤ (Real.sqrt ε / d) * (Bx * hx + Bb * hb) := by
  dsimp only
  have hE : 0 ≤ Iball + Iouter := add_nonneg hIb hIx
  have hS : 0 ≤ Bx * hx + Bb * hb := by positivity
  have hmul : d * (Iball + Iouter) ≤ (Bx * hx + Bb * hb) * Real.sqrt (Iball + Iouter) := by
    rw [add_mul]
    linarith only [hpair, hpb, hpx, le_abs_self pb, neg_le_abs px]
  have hnorm : d * Real.sqrt (Iball + Iouter) ≤ Bx * hx + Bb * hb := by
    by_cases hzero : Iball + Iouter = 0
    · simpa only [hzero, Real.sqrt_zero, mul_zero] using hS
    · have hr : 0 < Real.sqrt (Iball + Iouter) := Real.sqrt_pos.2 (lt_of_le_of_ne hE (Ne.symm hzero))
      apply le_of_mul_le_mul_right _ hr
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hE]
      exact hmul
  have he : ε * (Real.sqrt ε)⁻¹ = Real.sqrt ε := calc
    _ = (Real.sqrt ε) ^ 2 * (Real.sqrt ε)⁻¹ := by rw [Real.sq_sqrt hε.le]
    _ = _ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hε).ne', mul_one]
  rw [← mul_assoc, he, div_mul_eq_mul_div, le_div_iff₀ hd]
  calc
    _ = Real.sqrt ε * (d * Real.sqrt (Iball + Iouter)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg ε)

section Weak

variable {R a b S ε s t : ℝ} {Ω : ℝ × ℝ} {J : Type*}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}
local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "Q" => JoinedCollarEquationTest ε Ω s t

/-- Section 5.4, (5.40): reduce the weak `hcoer` input to separate multiplier, error, and norm
bounds on a core. This theorem does not assert that a core with these bounds has been realized for
the physical collar forms. -/
theorem joined_pairedCoercive_of_core_pairing_bounds {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hab : a < b) (test : J → Energy →L[ℝ] ℝ)
    (lhs : Q → Energy →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (pair : Src →L[ℝ] Energy →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (h₀ : ∀ f q, lhs q (G f : Energy) = rhs q f)
    (source : W →ₗ[ℝ] Src) (energy : W →ₗ[ℝ] Energy)
    (hGs : ∀ v, (G (source v) : Energy) = energy v) (hdense : DenseRange source)
    (huniq : ∀ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      (∀ q, lhs q u = 0) → u = 0)
    {lam K budget d k : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam) (hK : 0 < K) (hd : 0 < d)
    (Ib U V A pb px corr err : W → ℝ)
    (hb : ∀ v, 0 ≤ Ib v)
    (hbase : ∀ v, px v - pb v ≤ -Ib v - ε *
      (7 / 30 * U v ^ 2 + (lam / K / 5) * V v ^ 2 + (lam / 8) * A v ^ 2))
    (hcorr : ∀ v, corr v ≤ budget * (ε * (U v ^ 2 + (lam / K) * V v ^ 2 + lam * A v ^ 2)))
    (hbudget : budget ≤ 1 / 16)
    (herr : ∀ v, err v ≤ (1 / 16 - d) *
      (Ib v + ε * (U v ^ 2 + (lam / K) * V v ^ 2 + lam * A v ^ 2)))
    (hcompare : ∀ v, k * ‖energy v‖ ^ 2 ≤
      Ib v + ε * (U v ^ 2 + (lam / K) * V v ^ 2 + lam * A v ^ 2))
    (hpair : ∀ v, pair (source v) (energy v) = pb v - (px v + corr v + err v)) :
    ∀ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab), ∀ g,
      (∀ q, lhs q u = rhs q g) → (d * k) * ‖u‖ ^ 2 ≤ pair g u := by
  apply pairedCoercive_of_denseRange _ lhs rhs pair G h₀ source energy hGs hdense _ huniq
  intro v
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hcompare v) hd.le).trans
    (joined_basic_coercive_of_pairing_bounds hε hlam hK (hb v) (hbase v) (hcorr v)
      hbudget (herr v) (hpair v))

/-- A fixed collar cannot supply positive full-domain coercivity if some
source invisible to its tests has a nonzero image under the full-domain
solver. In particular, solvability for all tested right-hand sides does
not give the uniqueness needed to upgrade a core bound. -/
theorem not_joined_pairedCoercive_of_invisible_source
    (hab : a < b) (test : J → Energy →L[ℝ] ℝ)
    (lhs : Q → Energy →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (pair : Src →L[ℝ] Energy →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (h₀ : ∀ f q, lhs q (G f : Energy) = rhs q f)
    {f : Src} (hinvisible : ∀ q, rhs q f = 0) (hne : (G f : Energy) ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    ¬ (∀ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab), ∀ g,
      (∀ q, lhs q u = rhs q g) → c * ‖u‖ ^ 2 ≤ pair g u) := by
  intro hcoer
  have h := hcoer (G f) (G f).2 0 (fun q => by rw [h₀, hinvisible, map_zero])
  rw [map_zero] at h
  change c * ‖(G f : Energy)‖ ^ 2 ≤ 0 at h
  exact (not_le_of_gt (mul_pos hc (pow_pos (norm_pos_iff.mpr hne) 2))) h

end Weak

end NLW
