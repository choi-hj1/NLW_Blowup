module

public import NLW.Acoustic.GraphFixedPointSelection
public import NLW.Acoustic.GraphJoinPhysicalAssembly
public import NLW.Acoustic.GraphJoinPotentialMoments
public import NLW.Acoustic.GraphTrialResidualGrowth

import NLW.Acoustic.GraphCorrectedSourceDecay
import NLW.Acoustic.GraphJoinMetricData
import NLW.Acoustic.GraphJoinActualPotential
import NLW.Scalar.JoinWaveSymbols
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.JoinWaveNonlinearData
import NLW.Scalar.SmoothSchedule

/-! # The fixed-point endpoint of the regular graph join

The complementary correction gives all local spatial Sobolev orders on the
same tail as the source fixed point. The plateau equation then restricts to
the inner source cylinder with the original selected representatives.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "λ₀" => japaneseBracket

section Sobolev

variable {p : ℕ} {h δ C t₀ S a : ℝ} {A t K : ℕ → ℝ}
  {hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop}

local notation "H" => sourceScheduleScale h δ
local notation "levels" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
local notation "Δ" => smoothStageIncrement A t δ
local notation "f₀" => (fun s : ℝ ↦ 100 * δ * s)
local notation "plus" => sourcePlusWeight levels K Δ f₀ H C
local notation "decode" => sourceDecode H (sourceFullExponent levels Δ f₀) plus
local notation "U" => backwardWaveWeight h δ (100 * δ) A t
local notation "Decay" => (fun n u ↦ scalarTailDecay H λ₀ n a volume u)

/-- On every late tail, the raw corrected branches of the decoded fixed point
give all local Sobolev orders for both original Fourier representatives. -/
theorem RegularGraphSourceData.selected_sobolev_of_nonproduct_fixedPoint
    {graph : RegularGraphTrial h δ t₀}
    (src : RegularGraphSourceData p h δ C t₀ levels K Δ graph)
    (sel : GraphRegularSelection h δ C t₀ levels K Δ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (ht : ∀ i, 0 < t i) (htail : ∀ s ≥ S, (↑(p + 1) : ℝ) * H s ^ 2 ≤ 1 ∧
      1 ≤ Real.log (H s)⁻¹)
    (hSa : S ≤ a) (ht₀a : t₀ ≤ a)
    (hΔ : ∀ᵐ s ∂ν[t₀], ∀ i ∈ levels s, 0 ≤ Δ i s)
    {F F' : E[a]} (hEq : ∀ᵐ x ∂sourceTailMeasure a, decode F x =
      src.R x - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (src.c l) (sel.q a)
        (fun _ : Fin l ↦ F) x)
    (cutoff : TerminalGraphCutoff H a)
    {w dw z dz comm : ST → ℂ} {v : ℝ → Space → ℂ}
    (hw : Measurable w) (hdw : Measurable dw) (hz : Measurable z) (hdz : Measurable dz)
    (hv : Measurable (uncurry v))
    (hw₂ : MemLp w 2 (sourceTailMeasure a))
    (hwHigh : Decay 0 ({x : ST | (H x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}.indicator w))
    (hdwNeg : ∀ J : Set ℝ, J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • dw x) 2 ((volume.restrict J).prod volume))
    (hz₄ : MemLp (fun x : ST ↦ (U 0 x.1 * d4 (H x.1) (λ₀ x.2)) • z x) 2 (sourceTailMeasure a))
    (hdz₃ : MemLp (fun x : ST ↦ (U 0 x.1 * (d4 (H x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x)
      2 (sourceTailMeasure a))
    (hvMoment : ∀ n : ℕ, ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ᵐ s ∂ν[a],
      Integrable (fun η ↦ λ₀ η ^ n * ‖v s η‖) ∧
      (∫ η, λ₀ η ^ n * ‖v s η‖) ≤ M * H s ^ (-L))
    (hcomm : ∀ n : ℕ, 4 ≤ n → Decay n comm)
    (hcorrect : ∀ᵐ x ∂sourceTailMeasure a, decode F' x = decode F x - comm x -
      complexConvolution (v x.1) (fun ξ ↦ z (x.1, ξ)) x.2)
    (hgain : ∀ n : ℕ, 4 ≤ n →
      Decay n (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • decode F' x) →
      Decay (n + 1) z ∧ Decay n dz)
    (hqrep : ∀ᵐ x ∂sourceTailMeasure a, sel.q a F x.1 x.2 =
      scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) w x.1 x.2 +
        scalarSpatialCutoffFourier cutoff.χ z x.1 x.2)
    (hdqrep : ∀ᵐ x ∂sourceTailMeasure a, sel.q' a F x.1 x.2 =
      (scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) dw x.1 x.2 +
        scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.dps y + cutoff.des y) w x.1 x.2) +
        scalarSpatialCutoffFourier cutoff.χ dz x.1 x.2) :
    (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n • sel.q a F x.1 x.2) 2 ((volume.restrict J).prod volume)) ∧
    (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n • sel.q' a F x.1 x.2) 2 ((volume.restrict J).prod volume)) := by
  have hA : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs
  have ha := ht₀.trans ht₀a
  have hlog : 0 < Real.log (H a)⁻¹ := zero_lt_one.trans_le (htail a hSa).2
  have hμ : ν[a] ≤ ν[t₀] := timeTailMeasure_antitone ht₀a
  have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure a) ν[a] :=
    Measure.quasiMeasurePreserving_fst
  have htime : ∀ᵐ x ∂sourceTailMeasure a, x.1 ∈ Ioi a :=
    hfst.ae (ae_restrict_mem measurableSet_Ioi)
  have hpos : ∀ᵐ x ∂sourceTailMeasure a, 0 < H x.1 ∧ H x.1 < 1 ∧ 0 < plus x := by
    filter_upwards [htime] with x hx
    have hscale : 0 < H x.1 := mul_pos hh (Real.exp_pos _)
    have hxlog : 0 < Real.log (H x.1)⁻¹ :=
      zero_lt_one.trans_le (htail _ (hSa.trans hx.le)).2
    rw [Real.log_inv, Left.neg_pos_iff] at hxlog
    exact ⟨hscale, (Real.log_neg_iff hscale).mp hxlog, Real.exp_pos _⟩
  have hweight : ∀ᵐ x ∂sourceTailMeasure a, 1 ≤ sourceTimeWeight H x.1 * plus x := by
    filter_upwards [htime, hfst.ae (ae_mono hμ hΔ)] with x hx hinc
    exact one_le_sourceTimeWeight_mul_sourcePlusWeight x.2 hδ.le (ha.trans hx.le)
      (htail _ (hSa.trans hx.le)).2 hinc
  have hdata := src.joinWaveNonlinearData sel hh hh₁ hδ ht₀
    (measurable_smoothStageIncrement_active ht hs δ) hΔ ht₀a F
  have hEq' := hEq
  rw [funext (sourceFullExponent_eq_smoothLevelLimit ht hs (100 * δ) δ)] at hEq'
  have hsource := graphJoin_projected_corrected_source_decay_of_nonproduct_fixedPoint
    hh hh₁ hδ ha ht hA hs hlog (htail a hSa).1 cutoff
    hdata hw hz hdz hv hw₂ hwHigh hz₄ hdz₃ hvMoment hcomm hqrep
    hpos hweight hEq' hcorrect hgain
  exact graphJoin_selected_sobolev_of_projected_source hh hδ ht hA hlog cutoff
    hw hdw hz hdz hw₂ hdwNeg hz₄ hdz₃ hgain hqrep hdqrep hsource

end Sobolev

/-- The inner source cylinder keeps the physical trial of the join plateau. -/
@[expose] noncomputable def RegularGraphTrial.joinInnerSourceTrial {h δ t₀ : ℝ}
    (graph : RegularGraphTrial h δ t₀) : RegularGraphTrial h δ t₀ :=
  graph.joinPlateauTrial.restrictBall graph.joinGeometry.one_lt_r₀
    (graph.joinGeometry.r₀_lt_r₁.le.trans graph.joinPlateauTrial_radius.ge)

/-- Restrict a plateau join to the inner source ball and synchronize its base
tail with the source data. The indexed tail and its Fourier fields stay fixed. -/
@[expose] noncomputable def RegularGraphJoin.restrictToInnerSourceTail
    {p : ℕ} {h δ C t₀ b a γ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    {A t : ℕ → ℝ} {graph : RegularGraphTrial h δ t₀}
    {sel : GraphRegularSelection h δ C t₀ levels K Δ} {F : E[a]}
    {cutoff : TerminalGraphCutoff (sourceScheduleScale h δ) a} {v : ℝ → Space → ℂ}
    (join : RegularGraphJoin p h δ C t₀ levels K Δ graph.joinPlateauTrial sel γ A t a F cutoff v)
    (hb : t₀ ≤ b) :
    RegularGraphJoin p h δ C b levels K Δ (graph.joinInnerSourceTrial.rebase hb) (sel.rebase hb)
      γ A t a F cutoff v :=
  (join.restrictBall graph.joinGeometry.one_lt_r₀
    (graph.joinGeometry.r₀_lt_r₁.le.trans graph.joinPlateauTrial_radius.ge)).rebase hb

section PhysicalBranches

open scoped ComplexConjugate ContDiff FourierTransform SchwartzMap

local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)

local notation "localized[" g "," U "]" =>
  TemporalFourierCoefficient.applyCutoff
    (temporalPhysicalCutoffCoefficient (GraphJoinCutoffGeometry.χ₁ g)) U

/-- The logarithmic threshold delay gives the pointwise cap used in the high
tail estimate of the localized temporal branch. -/
theorem graphJoin_threshold_cap_of_delay
    {h δ : ℝ} {A K : ℕ → ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hK : ∀ i, 0 ≤ K i)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i))
    (i : ℕ) (s : ℝ) (hi : A i - Real.sqrt (A i) ≤ s) :
    K i ≤ Real.log (sourceScheduleScale h δ s)⁻¹ ^ (1 / 16 : ℝ) := by
  have hpow : K i ^ 16 ≤ Real.log (sourceScheduleScale h δ s)⁻¹ := by
    have hstage := (div_le_iff₀ hδ).mp ((hdelay i).trans hi)
    rw [log_inv_sourceScheduleScale hh, mul_comm δ s]
    exact sub_le_iff_le_add.mp hstage
  calc
    K i = (K i ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
      simpa only [one_div, Nat.cast_ofNat] using
        (Real.pow_rpow_inv_natCast (hK i) (by decide : (16 : ℕ) ≠ 0)).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (hK i) _) hpow (by norm_num)

/-- A logarithm bounded below by one supplies the strict threshold needed to
decode the backward wave. -/
theorem graphJoin_log_div_lt_of_one_le_log_inv
    {h δ a : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hlog : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹) : Real.log h / δ < a := by
  apply (div_lt_iff₀ hδ).2
  rw [log_inv_sourceScheduleScale hh, Real.log_inv] at hlog
  linarith only [hlog]



/-- The physical low and complementary branches give the potential moments
and all local Sobolev orders of the fixed-point representatives. The five
convolutions are the ones supplied by the signed selection. -/
theorem RegularGraphTrial.physical_branch_sobolev_of_nonproduct_fixedPoint
    {p : ℕ} {h δ t₀ Cb : ℝ}
    {E G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    (graph : RegularGraphTrial h δ t₀) {η : ℝ} (hη : 0 < η)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ Cb)
    (hP : ContDiff ℝ ∞ graph.P) (hH : ∀ s > t₀, sourceScheduleScale h δ s ≤ 1)
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hphase : graph.ψ = fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q))
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ C)
    (Qwave : (E × ℝ) × ST →L[ℝ] Y) {Pwave : Y → ℝ} {wave : ℕ → Y → ℝ}
    (hangle : ∀ q, Pwave (Qwave q) = graph.P q.1.2)
    (hprofile : graph.V = graphTrialSmoothedProfile Qwave Pwave wave ∘ graphTrialClock rate h δ)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ C)
    {A t K : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hAn : ∀ i, 0 ≤ A i)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hK : ∀ i, 0 ≤ K i) (hKdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i))
    {S₀ a b : ℝ} (hb : t₀ ≤ b) (hb₀ : 0 ≤ b) (hba : b ≤ a)
    (ha₀a : t₀ + 2 * η ≤ a) (hSa : S₀ ≤ a)
    (htail : ∀ s ≥ S₀, (↑(p + 1) : ℝ) * sourceScheduleScale h δ s ^ 2 ≤ 1 ∧
      1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹) :
    show Prop from by
      exact (
        let scale := sourceScheduleScale h δ
        let bδ := graphTrialDensityRate p δ
        let g := graph.joinGeometry
        let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
        let hrR := graph.joinCoefficientRadius_lt
        let B := graphGlobalDrift t₀ η hr hrR graph.ψ
        let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
        let W₀ := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V scale
          (fun s ↦ graph.P (1 / (δ * scale s)))
        let V₀ := fun s ↦ (p : ℝ) * graph.P (1 / (δ * scale s)) ^ (p - 1)
        let dbase : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦ if i = j then 1 else 0
        let hB := (graph.joinGeometry_metric_smooth hη).1
        let hd := (graph.joinGeometry_metric_smooth hη).2
        let hA := tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs
        let hlog := graphJoin_log_div_lt_of_one_le_log_inv hh hδ (htail a hSa).2
        let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
        let Δ := smoothStageIncrement A t δ
        let plus := sourcePlusWeight levels K Δ (fun s ↦ 100 * δ * s) scale Cb
        let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
        let weighted := sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * Cb)
        let backWeight := backwardWaveWeight h δ (100 * δ) A t
        ∀ (src : RegularGraphSourceData p h δ Cb b levels K Δ (graph.joinInnerSourceTrial.rebase hb))
          (sel : GraphRegularSelection h δ Cb t₀ levels K Δ)
          (Rcorr Qhigh : L[a] →L[ℝ] L[a]) (Ghigh : L[a] →L[ℝ] (L[a] × L[a])),
        (closure (range (fun z : backwardWaveTestSpace ↦
          (backwardWaveEncodedRealLinear (γ := 100 * δ) bδ hB hd hh hδ ht
            hA hlog z,
            (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht
              hA hlog z,
              backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht
                hA hlog z)))) =
          (fun y ↦ Ghigh y).graph) →
        ∀ (S : E[a] →L[ℝ] E[a]) (F : E[a]) (velocity : E[a] → ST → ℂ),
        let χ := fun x : Space ↦ (g.ψ x).re
        let u := Rcorr ((graphJoinSourceEquiv a).symm F)
        let F' := graphJoinSourceEquiv a u
        let z := backwardDecode backWeight 0 (Ghigh (Qhigh u)).1
        let dz := backwardDecode backWeight 1 (Ghigh (Qhigh u)).2
        let f' := weightedTemporalJoinSourceEncode (K := K) (C_b := Cb) hs ht hh hh₁ hδ (hb₀.trans hba) F'
        let low := fun x ↦ (minus x)⁻¹ • S f' x
        let w := localized[g,low]
        let dw := velocity f'
        let comm := joinGraphLowError g.ψ g.ρ h δ (-bδ) B d (curry W₀) 0 0 dbase 0 w dw
        let pre := graphJoinUncutPair g.ρ h δ w dw z dz
        let v : ℝ → Space → ℂ := fun s ↦ 𝓕 (joinWavePhysicalCoefficient scale χ V₀ W₀ s)
        Measurable dw →
        MemLp (weighted 0 w) 2 (sourceTailMeasure a) →
        MemLp (weighted 1 dw) 2 (sourceTailMeasure a) →
        (∀ src : L[a], Qhigh src =ᵐ[backwardSourceMeasure a] backwardEncode backWeight 1
          (joinBackwardSource g.ρ h δ (sourceDecode scale (smoothLevelLimit (100 * δ) (δ / 32) A t) plus src))) →
        (let decodeBack := sourceDecode scale (smoothLevelLimit (100 * δ) (δ / 32) A t) plus
          let E := joinWavePotential scale (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
            (fun s x ↦ (W₀ (s, x) : ℂ)) z
          decodeBack u =ᵐ[backwardSourceMeasure a] decodeBack ((graphJoinSourceEquiv a).symm F) - (comm + E)) →
        (uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.1) →
        (uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.2) →
        (∀ u ∈ ({(fun x ↦ joinLowSymbol g.ρ h δ x * w x),
            (fun x ↦ joinLowSymbol g.ρ h δ x * dw x),
            (fun x ↦ joinLowSymbolDt g.ρ h δ x * w x), z, dz} : Set (ST → ℂ)),
          ∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (g.ψ : Space → ℂ) y * u (x.1, x.2 - y))) →
        (∀ n : ℕ, 4 ≤ n → scalarTailDecay scale λ₀ n a volume comm) →
        (∀ᵐ x ∂sourceTailMeasure a,
          sourceDecode scale (sourceFullExponent levels Δ (fun s ↦ 100 * δ * s)) plus F x =
            src.R x - ∑ l ∈ Finset.Icc 2 p, nonproductProfile scale (src.c l) (sel.q a)
              (fun _ : Fin l ↦ F) x) →
        Measurable (uncurry v) ∧
        (∀ n : ℕ, ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ᵐ s ∂ν[a],
          Integrable (fun ξ ↦ λ₀ ξ ^ n * ‖v s ξ‖) ∧
          (∫ ξ, λ₀ ξ ^ n * ‖v s ξ‖) ≤ M * scale s ^ (-L)) ∧
        (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
          MemLp (fun x : ST ↦ λ₀ x.2 ^ n • sel.q a F x.1 x.2) 2 ((volume.restrict J).prod volume)) ∧
        (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
          MemLp (fun x : ST ↦ λ₀ x.2 ^ n • sel.q' a F x.1 x.2) 2 ((volume.restrict J).prod volume))
      ) := by
  intro result
  dsimp (config := { zeta := false }) only [result]
  intro scale bδ g hr hrR B d W₀ V₀ dbase hB hd hA hlog levels Δ plus minus weighted backWeight
    src sel Rcorr Qhigh Ghigh hgraph S F velocity χ u F' z dz f' low w dw comm pre v
    hdwm hw hdw hQhigh hNeumann hsel hsel' hInt hcomm hEq
  have ha := hb₀.trans hba
  let symbols := joinWaveTailSymbolBounds_of_log g.ρ g.kernel_plateau hh hδ (htail a hSa).2
  have hfixed := (graph_trial_evaluated_graph_jets (R := graph.r) rate hh hH L hf hbd).2.1.1
  have hgrowing := (graph_trial_evaluated_graph_jets (R := graph.r) rate hh hH L hf hbd).2.2.1
  rw [← hphase] at hfixed hgrowing
  simp only [neg_div] at hgrowing
  obtain ⟨M₀, hPbound⟩ :=
    (graph.periodic.isBounded_of_continuous graph.period_pos.ne' hP.continuous).exists_norm_le
  have hPabs (θ : ℝ) : |graph.P θ| ≤ M₀ :=
    hPbound _ (mem_range_self θ)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hPabs 0)
  have hfast (s : ℝ) : acousticFastPhase h δ s = 1 / (δ * scale s) :=
    acoustic_fast_phase_eq_inv_scale hδ.ne' s
  have hprofileJets := graph_trial_evaluated_profile_jets (R := graph.r) rate hh hH
    Qwave hangle hM₀ hPabs hwave hwaveBd
  dsimp only at hprofileJets
  simp only [← hprofile, hfast, neg_div] at hprofileJets
  obtain ⟨hVlow, herrLow, hVall, herrAll⟩ := hprofileJets
  obtain ⟨_, _, _, _, _, _, _, D₀, D₁, hD₀, hD₁, hcoeff⟩ :=
    graph.joinGeometry_actual_potential p hh hδ hη (a₀ := t₀ + 2 * η) le_rfl hH hP
      hfixed hgrowing hVlow herrLow hVall herrAll
  obtain ⟨hv, hvMom⟩ := graph.join_potential_fourier_moments p hh hδ hH hP
    hfixed hgrowing hVlow herrLow hVall herrAll hη ha₀a
  have hχc : HasCompactSupport χ := g.outer_compact.comp_left Complex.zero_re
  have hvMoment (n : ℕ) : ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ᵐ s ∂ν[a],
      Integrable (fun ξ ↦ λ₀ ξ ^ n * ‖v s ξ‖) ∧
      (∫ ξ, λ₀ ξ ^ n * ‖v s ξ‖) ≤ M * scale s ^ (-L) := by
    obtain ⟨M, hL, hM, hMoment⟩ := hvMom n
    exact ⟨_, M, hL, hM, hMoment⟩
  refine ⟨hv, hvMoment, ?_⟩
  obtain ⟨_, _, hsym, hBbase, hdbase, hKset, hBout, hdout, M, ell, Jβ, Jg, hM, hell,
    hJβ, hJg, hmetric⟩ := graph.exists_joinGeometry_metric_data hη hh hH rate L hphase hf hbd
  obtain ⟨_, _, _, hβc, hgc, hβjet, hgjet, hgdjet, helliptic, hβgrow, hggrow⟩ :=
    hmetric (a₀ := t₀ + 2 * η) le_rfl
  have hlowM : Measurable low :=
    (measurable_weightedLevelFrequencyWeight ht hs K (100 * δ) h δ Cb).inv.smul
      (Lp.stronglyMeasurable (S f')).measurable
  have hwm : Measurable w := by
    let cut := temporalPhysicalCutoffCoefficient g.χ₁
    have hconv := measurable_complexConvolution (f := curry cut.kernel) (g := curry low)
      cut.measurable_kernel hlowM
    change Measurable (fun x : ST ↦ complexConvolution
      (fun y ↦ (𝓕 g.χ₁ : 𝓢(Space, ℂ)) y) (fun y ↦ low (x.1, y)) x.2) at hconv
    have he : cut.applyCutoff low = fun x : ST ↦ complexConvolution
        (fun y ↦ (𝓕 g.χ₁ : 𝓢(Space, ℂ)) y) (fun y ↦ low (x.1, y)) x.2 := by
      funext x
      simp only [cut, TemporalFourierCoefficient.applyCutoff, temporalFourierProduct,
        temporalPhysicalCutoffCoefficient, one_mul, zero_mul, zero_add]
    change Measurable (cut.applyCutoff low)
    exact he.symm ▸ hconv
  obtain ⟨hw₂, hwHigh, hdwNeg⟩ := graphJoin_low_integrability hs ht hh hδ ha
    (zero_le_one.trans hCb) (graphJoin_threshold_cap_of_delay hh hδ hK hKdelay) hwm hdwm hw hdw
  have hW (j : ℤ) : Measurable (backWeight j) := measurable_backwardWaveWeight ht hA j
  have hMeas (j : ℤ) (f : L[a]) : Measurable (backwardDecode backWeight j f) :=
    (measurable_backwardTotalWeight (loss := j) fun i _ ↦ hW i.2).inv.smul
      (Lp.stronglyMeasurable f).measurable
  have hzM : Measurable z := hMeas 0 _
  have hdzM : Measurable dz := hMeas 1 _
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure
    (γ := 100 * δ) (A := A) (t := t) hh hδ hlog
  obtain ⟨hz₄, hdz₃, _⟩ :=
    backwardDecode_d4_memLp_and_lpNorm_le (fun i _ ↦ hW i.2) hpos (Ghigh (Qhigh u))
  have htoJoint {g : ST → ℂ} (hg : MemLp g 2 (backwardSourceMeasure a)) :
      MemLp g 2 (sourceTailMeasure a) :=
    (backwardSourceMeasure_eq_sourceTailMeasure a) ▸ hg
  have hcorrect := graphJoin_corrected_forcing_ae hs hh hδ ht hA hlog hχc hD₀ hD₁ (hcoeff a ha₀a)
    F u hzM hz₄ hNeumann
  have hgain := terminalGraphCutoff_backward_gain_of_physical_jets hB hd (fun _ ↦ 0)
    dbase hBbase hdbase hKset hBout hdout hh hδ ht hA ha₀a hlog bδ hM hell
    hβc hgc hβjet hgjet hgdjet hsym helliptic hJβ hJg hβgrow hggrow
    g.ψ g.ρ g.kernel_even g.kernel_real symbols plus Qhigh Ghigh
    hgraph hQhigh hs F' u (graphJoinSourceEquiv_apply_ae u).symm
  obtain ⟨hqrep, hdqrep⟩ :=
    graphJoin_cutoff_representations hh g.ψ g.ρ g.kernel_even g.kernel_real symbols w dw z dz hInt
  have hΔ : ∀ᵐ s ∂ν[b], ∀ i ∈ levels s, 0 ≤ Δ i s :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun s (hs' : s ∈ Ioi b) i hi ↦
      (smooth_schedule_active_bounds ht hAn hs hh hh₁ hδ (hb₀.trans hs'.le) hKdelay i hi).1
  exact src.selected_sobolev_of_nonproduct_fixedPoint (sel.rebase hb) hh hh₁ hδ hb₀ ht htail hSa hba
    hΔ hEq (terminalGraphCutoff_of_joinWaveSymbols g.ψ hh symbols) hwm hdwm hzM hdzM hv
    hw₂ hwHigh hdwNeg (htoJoint hz₄) (htoJoint hdz₃) hvMoment hcomm hcorrect hgain
    (hsel.trans hqrep) (hsel'.trans hdqrep)


section SelectionBase

variable {h δ C b t₀ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

/-- A selection on tails beginning at or after `b` can be viewed at an earlier
trial base. The earlier indexed operators are zero, and every operator and
Fourier representative at or after `b` is the given one. -/
@[expose] noncomputable def GraphRegularSelection.extendEarlier
    (sel : GraphRegularSelection h δ C b levels K Δ) (t₀ : ℝ) :
    GraphRegularSelection h δ C t₀ levels K Δ := by
  classical
  refine
    { q := fun a ↦ if b ≤ a then sel.q a else fun _ _ _ ↦ 0
      q' := fun a ↦ if b ≤ a then sel.q' a else fun _ _ _ ↦ 0
      Q := fun a ↦ if b ≤ a then sel.Q a else 0
      P := fun a ↦ if b ≤ a then sel.P a else fun _ _ ↦ 0
      P' := fun a ↦ if b ≤ a then sel.P' a else fun _ _ ↦ 0
      Dq := max sel.Dq 0
      measurable_q := ?_
      measurable_q' := ?_
      weighted_rep := ?_
      conj_reflection := ?_
      regular_bound := ?_
      locallyIntegrable_field := ?_
      locallyIntegrable_derivative := ?_
      field_rep := ?_
      derivative_rep := ?_
      weak_derivative := ?_ }
  · intro a _ F
    by_cases ha : b ≤ a
    · simpa only [ite_eq_left ha] using sel.measurable_q a ha F
    · simpa only [ite_eq_right ha, uncurry_def] using
        (measurable_const : Measurable (fun _ : ST ↦ (0 : ℂ)))
  · intro a _ F
    by_cases ha : b ≤ a
    · simpa only [ite_eq_left ha] using sel.measurable_q' a ha F
    · simpa only [ite_eq_right ha, uncurry_def] using
        (measurable_const : Measurable (fun _ : ST ↦ (0 : ℂ)))
  · intro a _ F
    by_cases ha : b ≤ a
    · simpa only [ite_eq_left ha] using sel.weighted_rep a ha F
    · simpa only [ite_eq_right ha, zero_apply, smul_zero, Pi.zero_def] using
        Lp.coeFn_zero ℂ 2 (sourceTailMeasure a)
  · intro a _ F
    by_cases ha : b ≤ a
    · simpa only [ite_eq_left ha] using sel.conj_reflection a ha F
    · simp only [ite_eq_right ha, zero_apply]
      exact (jointConjReflection (ν[a])).map_zero
  · intro a _ F
    by_cases ha : b ≤ a
    · simp only [ite_eq_left ha]
      obtain ⟨hMem, hbound⟩ := sel.regular_bound a ha F
      exact ⟨hMem, hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
    · simp only [ite_eq_right ha, zero_apply, smul_zero, norm_zero,
        zero_add]
      refine ⟨MemLp.zero', ?_⟩
      change lpNorm (0 : ST → ℂ) 2 (sourceTailMeasure a) ≤ _
      rw [lpNorm_zero]
      exact mul_nonneg (le_max_right sel.Dq 0) (norm_nonneg F)
  · intro a _ F
    by_cases ha : b ≤ a
    · simpa only [ite_eq_left ha] using sel.locallyIntegrable_field a ha F
    · simpa only [ite_eq_right ha] using
        (locallyIntegrableOn_zero (s := Ioi a) (μ := volume)
          (ε'' := Lp ℂ 2 (volume : Measure Space)))
  · intro a _ F
    by_cases ha : b ≤ a
    · simpa only [ite_eq_left ha] using sel.locallyIntegrable_derivative a ha F
    · simpa only [ite_eq_right ha] using
        (locallyIntegrableOn_zero (s := Ioi a) (μ := volume)
          (ε'' := Lp ℂ 2 (volume : Measure Space)))
  · intro a _ F
    by_cases ha : b ≤ a
    · simpa only [ite_eq_left ha] using sel.field_rep a ha F
    · refine ae_of_all _ fun _ ↦ ?_
      simpa only [ite_eq_right ha, smul_zero, Pi.zero_def] using Lp.coeFn_zero ℂ 2 (volume : Measure Space)
  · intro a _ F
    by_cases ha : b ≤ a
    · simpa only [ite_eq_left ha] using sel.derivative_rep a ha F
    · refine ae_of_all _ fun _ ↦ ?_
      simpa only [ite_eq_right ha, smul_zero, Pi.zero_def] using Lp.coeFn_zero ℂ 2 (volume : Measure Space)
  · intro a _ F φ hφ hc hs
    by_cases ha : b ≤ a
    · simpa only [ite_eq_left ha] using sel.weak_derivative a ha F φ hφ hc hs
    · simp only [ite_eq_right ha, smul_zero, integral_zero, neg_zero]

/-- The two late Fourier representatives are preserved by extending the index
set to earlier times. -/
theorem GraphRegularSelection.extendEarlier_fields
    (sel : GraphRegularSelection h δ C b levels K Δ) {a : ℝ} (ha : b ≤ a) (F : E[a]) :
    (sel.extendEarlier t₀).q a F = sel.q a F ∧
      (sel.extendEarlier t₀).q' a F = sel.q' a F := by
  classical
  constructor <;> simp only [GraphRegularSelection.extendEarlier, ite_eq_left ha]

end SelectionBase

/-- A join depends on a selection only through its two Fourier representatives
at the source and indexed tail under consideration. -/
@[expose] noncomputable def RegularGraphJoin.congrFields
    {p : ℕ} {h δ C b a γ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    {A t : ℕ → ℝ} {graph : RegularGraphTrial h δ b}
    {sel sel' : GraphRegularSelection h δ C b levels K Δ} {F : E[a]}
    {cutoff : TerminalGraphCutoff (sourceScheduleScale h δ) a} {v : ℝ → Space → ℂ}
    (join : RegularGraphJoin p h δ C b levels K Δ graph sel γ A t a F cutoff v)
    (hq : sel.q a F = sel'.q a F) (hdq : sel.q' a F = sel'.q' a F) :
    RegularGraphJoin p h δ C b levels K Δ graph sel' γ A t a F cutoff v :=
  { join with
    field_rep := by
      rw [← hq]
      exact join.field_rep
    derivative_rep := by
      rw [← hdq]
      exact join.derivative_rep
    weak_graph_equation := by
      rw [← hq, ← hdq]
      exact join.weak_graph_equation }

/-- For the signed temporal and backward branches, the decoded fixed point on
each sufficiently late tail has a join on the inner source ball. Applying
the forward graph theorem there gives smooth compactly supported blowup data. -/
theorem RegularGraphTrial.exists_forward_blowup_of_signed_branches
    {p : ℕ} {h δ t₀ Cb : ℝ}
    {E G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    (graph : RegularGraphTrial h δ t₀) {η : ℝ} (hη : 0 < η)
    (b₀ : ℕ → ℝ) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ Cb)
    (hp : 1 < p) (hP : ContDiff ℝ ∞ graph.P) (hH : ∀ s > t₀, sourceScheduleScale h δ s ≤ 1)
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hphase : graph.ψ = fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q))
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ C)
    (Qwave : (E × ℝ) × ST →L[ℝ] Y) {Pwave : Y → ℝ} {wave : ℕ → Y → ℝ}
    (hangle : ∀ q, Pwave (Qwave q) = graph.P q.1.2)
    (hprofile : graph.V = graphTrialSmoothedProfile Qwave Pwave wave ∘ graphTrialClock rate h δ)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ C) :
    show Prop from by
      exact (
        let scale := sourceScheduleScale h δ
        let bδ := graphTrialDensityRate p δ
        let g := graph.joinGeometry
        let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
        let hrR := graph.joinCoefficientRadius_lt
        let B := graphGlobalDrift t₀ η hr hrR graph.ψ
        let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
        let W₀ := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V scale
          (fun s ↦ graph.P (1 / (δ * scale s)))
        let V₀ := fun s ↦ (p : ℝ) * graph.P (1 / (δ * scale s)) ^ (p - 1)
        let dbase : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦ if i = j then 1 else 0
        let hB := (graph.joinGeometry_metric_smooth hη).1
        let hd := (graph.joinGeometry_metric_smooth hη).2
        ∃ delay : ℕ → ℝ, (∀ i, b₀ i ≤ delay i) ∧
        ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hAn : ∀ i, 0 ≤ A i)
          (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
        Monotone (fun i ↦ A i - Real.sqrt (A i)) →
        (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
        (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
        (∀ i, 0 ≤ K i) →
        (∀ i, 10 ^ 5 * (p : ℝ) * Cb ^ 4 * K i < K (i + 1)) →
        let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
        let Δ := smoothStageIncrement A t δ
        let plus := sourcePlusWeight levels K Δ (fun s ↦ 100 * δ * s) scale Cb
        let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
        let weighted := sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * Cb)
        let backWeight := backwardWaveWeight h δ (100 * δ) A t
        let hA := tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs
        ∀ {b branchStart : ℝ} (hb : t₀ ≤ b) (hb₀ : 0 ≤ b)
          (src : RegularGraphSourceData p h δ Cb b levels K Δ (graph.joinInnerSourceTrial.rebase hb))
          (sel : GraphRegularSelection h δ Cb b levels K Δ),
        (∀ a ≥ max b branchStart, ∀ (ha : 0 ≤ a) (hlog : Real.log h / δ < a),
        ∃ (Rcorr Qhigh : L[a] →L[ℝ] L[a]) (Ghigh : L[a] →L[ℝ] (L[a] × L[a]))
          (S : E[a] →L[ℝ] E[a]) (velocity : E[a] → ST → ℂ),
        (closure (range (fun z : backwardWaveTestSpace ↦
          (backwardWaveEncodedRealLinear (γ := 100 * δ) bδ hB hd hh hδ ht hA hlog z,
            (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA hlog z,
              backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA hlog z)))) =
          (fun y ↦ Ghigh y).graph) ∧
        (∀ f : L[a], joint_hermitian_ae (backwardSourceMeasure a) f → joint_hermitian_ae (backwardSourceMeasure a) (Rcorr f)) ∧
        (∀ f : E[a], S (jointConjReflection ν[a] f) = jointConjReflection ν[a] (S f)) ∧
        (∀ (test : weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius)) f,
          let adj := weightedLevelWaveAdjoint (Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius)
            (V := fun q : ST ↦ W₀ q + scale q.1 ^ (-2 : ℤ) * V₀ q.1) hB (contDiff_backwardHalfDivergenceShift hB (-bδ)) hd
          let l := fun q ↦ ((minus q)⁻¹ • S f q) * conj (weightedLevelTestFourier (adj test) q)
          let r := fun q ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus q • f q) *
            conj (weightedLevelTestFourier (test : ST → ℝ) q)
          Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
            (∫ q, (l q).re ∂sourceTailMeasure a) = ∫ q, (r q).re ∂sourceTailMeasure a) ∧
        ∀ F : E[a],
        let χ := fun x : Space ↦ (g.ψ x).re
        let u := Rcorr ((graphJoinSourceEquiv a).symm F)
        let F' := graphJoinSourceEquiv a u
        let z := backwardDecode backWeight 0 (Ghigh (Qhigh u)).1
        let dz := backwardDecode backWeight 1 (Ghigh (Qhigh u)).2
        let f' := weightedTemporalJoinSourceEncode (K := K) (C_b := Cb) hs ht hh hh₁ hδ ha F'
        let low := fun x ↦ (minus x)⁻¹ • S f' x
        let w := localized[g,low]
        let dw := velocity f'
        let q := jointSpatialSlice w
        let dq := jointSpatialSlice (temporalHnegTwoProfile dw)
        let comm := joinGraphLowError g.ψ g.ρ h δ (-bδ) B d (curry W₀) 0 0 dbase 0 w dw
        let pre := graphJoinUncutPair g.ρ h δ w dw z dz
        Measurable dw ∧
        (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
          (∫ s, deriv φ s • backwardBesselLower 2 (q s)) = -(∫ s, φ s • dq s)) ∧
        MemLp (weighted 0 w) 2 (sourceTailMeasure a) ∧
        MemLp (weighted 1 dw) 2 (sourceTailMeasure a) ∧
        (∀ src : L[a], Qhigh src =ᵐ[backwardSourceMeasure a] backwardEncode backWeight 1
          (joinBackwardSource g.ρ h δ (sourceDecode scale (smoothLevelLimit (100 * δ) (δ / 32) A t) plus src))) ∧
        (let decodeBack := sourceDecode scale (smoothLevelLimit (100 * δ) (δ / 32) A t) plus
          let E := joinWavePotential scale (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
            (fun s x ↦ (W₀ (s, x) : ℂ)) z
          decodeBack u =ᵐ[backwardSourceMeasure a] decodeBack ((graphJoinSourceEquiv a).symm F) - (comm + E)) ∧
        (uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.1) ∧
        (uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.2) ∧
        (∀ u ∈ ({(fun x ↦ joinLowSymbol g.ρ h δ x * w x),
          (fun x ↦ joinLowSymbol g.ρ h δ x * dw x),
          (fun x ↦ joinLowSymbolDt g.ρ h δ x * w x), z, dz} : Set (ST → ℂ)),
          ∀ᵐ x ∂sourceTailMeasure a,
            Integrable (fun y ↦ 𝓕 (g.ψ : Space → ℂ) y * u (x.1, x.2 - y))) ∧
        (∀ n : ℕ, 4 ≤ n → scalarTailDecay scale λ₀ n a volume comm)) →
        ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
          ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
          ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
          0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
          (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
            T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
            ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
          (∀ L η : ℝ, 0 < η →
            ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, L < |u t x|)) := by
  intro result
  dsimp (config := { zeta := false }) only [result]
  intro scale bδ g hr hrR B d W₀ V₀ dbase hB hd
  obtain ⟨delay, hdelay, hplateau⟩ :=
    graph.exists_join_on_joinPlateau_of_finite_branches hη b₀ hh hh₁ hδ hCb hp hP hH
      rate L hphase hf hbd Qwave hangle hprofile hwave hwaveBd
  refine ⟨delay, hdelay, ?_⟩
  intro A t K ht hAn hs hmono hstage hKdelay hK hgap
    levels Δ plus minus weighted backWeight hA b branchStart hb hb₀ src sel hbranches
  obtain ⟨T, hT, _, hphysical⟩ := hplateau A t K ht hAn hs hmono hstage hKdelay
  obtain ⟨S₀, hlate⟩ := eventually_atTop.mp
    (eventually_sourceScheduleScale_small_and_log_ge_one p hh hδ)
  let selTrial := sel.extendEarlier t₀
  let start := max (max b branchStart) (max T S₀)
  have hActive := measurable_smoothStageIncrement_active ht hs δ
  have hSchedule : ∀ᵐ s ∂ν[b], ∀ i ∈ levels s,
      0 ≤ Δ i s ∧ Δ i s ≤ δ * s / 32 ∧
        Δ i s ≤ Real.log (scale s)⁻¹ / 32 ∧ K i ≤ Real.log (scale s)⁻¹ ^ (1 / 16 : ℝ) :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun s (hs' : s ∈ Ioi b) ↦
      smooth_schedule_active_bounds ht hAn hs hh hh₁ hδ (hb₀.trans hs'.le) hKdelay
  have hΔ : ∀ᵐ s ∂ν[b], ∀ i ∈ levels s, 0 ≤ Δ i s ∧ Δ i s ≤ (δ / 32) * s :=
    hSchedule.mono fun s hs' i hi ↦
      ⟨(hs' i hi).1, (hs' i hi).2.1.trans_eq (div_mul_eq_mul_div δ 32 s).symm⟩
  have hCap : ∀ᵐ s ∂ν[b], ∀ i ∈ levels s, K i ≤ Real.log (scale s)⁻¹ ^ (1 / 16 : ℝ) :=
    hSchedule.mono fun _ hs' i hi ↦ (hs' i hi).2.2.2
  have hjoined (a : ℝ) (haStart : start ≤ a) (F : E[a])
      (hFreal : F ∈ jointHermitianSubspace (ν[a]))
      (hEq : ∀ᵐ x ∂sourceTailMeasure a,
        sourceDecode scale (sourceFullExponent levels Δ (fun s ↦ 100 * δ * s)) plus F x =
          src.R x - ∑ l ∈ Finset.Icc 2 p, nonproductProfile scale (src.c l) (sel.q a)
            (fun _ : Fin l ↦ F) x) :
      ∃ (cutoff : TerminalGraphCutoff scale a) (v : ℝ → Space → ℂ),
        Measurable (uncurry v) ∧
        (∀ n : ℕ, ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ᵐ s ∂ν[a],
          Integrable (fun ξ ↦ λ₀ ξ ^ n * ‖v s ξ‖) ∧
          (∫ ξ, λ₀ ξ ^ n * ‖v s ξ‖) ≤ M * scale s ^ (-L)) ∧
        Nonempty (RegularGraphJoin p h δ Cb b levels K Δ (graph.joinInnerSourceTrial.rebase hb)
          sel (100 * δ) A t a F cutoff v) ∧
        (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
          MemLp (fun x : ST ↦ λ₀ x.2 ^ n • sel.q a F x.1 x.2) 2 ((volume.restrict J).prod volume)) ∧
        (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
          MemLp (fun x : ST ↦ λ₀ x.2 ^ n • sel.q' a F x.1 x.2) 2 ((volume.restrict J).prod volume)) := by
    have hba : b ≤ a := ((le_max_left b branchStart).trans (le_max_left _ _)).trans haStart
    have hBranch : branchStart ≤ a := ((le_max_right b branchStart).trans (le_max_left _ _)).trans haStart
    have hTa : T ≤ a := ((le_max_left T S₀).trans (le_max_right _ _)).trans haStart
    have hSa : S₀ ≤ a := ((le_max_right T S₀).trans (le_max_right _ _)).trans haStart
    have ha₀a : t₀ + 2 * η ≤ a := (le_max_right _ _).trans (hT.trans hTa)
    have ha := hb₀.trans hba
    have hlog := graphJoin_log_div_lt_of_one_le_log_inv hh hδ (hlate a hSa).2
    have hF := (mem_jointHermitianSubspace_iff F).mp hFreal
    obtain ⟨Rcorr, Qhigh, Ghigh, S, velocity, hgraph, hRcorr, hS, hPair, hraw⟩ :=
      hbranches a (max_le hba hBranch) ha hlog
    obtain ⟨hdwm, htime, hw, hdw, hQhigh, hNeumann, hsel, hsel', hInt, hcomm⟩ := hraw F
    obtain ⟨hqSame, hdqSame⟩ := sel.extendEarlier_fields (t₀ := t₀) hba F
    have hqMap : (sel.extendEarlier t₀).q a = sel.q a :=
      funext fun G ↦ (sel.extendEarlier_fields (t₀ := t₀) hba G).1
    have hEqTrial := hEq
    rw [← hqMap] at hEqTrial hsel
    rw [← hdqSame] at hsel'
    obtain ⟨hv, hMoment, hq, hdq⟩ :=
      RegularGraphTrial.physical_branch_sobolev_of_nonproduct_fixedPoint
        graph hη hh hh₁ hδ hCb hP hH rate L hphase hf hbd Qwave hangle hprofile hwave hwaveBd
        ht hAn hs hK hKdelay hb hb₀ hba ha₀a hSa hlate src selTrial
        Rcorr Qhigh Ghigh hgraph S F velocity hdwm hw hdw hQhigh hNeumann hsel hsel' hInt hcomm hEqTrial
    obtain ⟨join, _⟩ := hphysical hTa ha hlog hA selTrial Rcorr Qhigh Ghigh
      hgraph hRcorr S hS hPair F hF velocity hdwm htime hw hdw hQhigh hNeumann hsel hsel'
    have hjoin := (join.restrictToInnerSourceTail hb).congrFields (sel' := sel) hqSame hdqSame
    exact ⟨_, _, hv, hMoment, ⟨hjoin⟩,
      by simpa only [selTrial, hqSame] using hq, by simpa only [selTrial, hdqSame] using hdq⟩
  refine exists_forward_blowup_of_regular_graph_fixed_point hp hh hh₁ hδ hb₀ hCb hK hgap
    hActive hΔ hCap (graph.joinInnerSourceTrial.rebase hb) src sel
    (γ := 100 * δ) ht hA (joinStart := start) ?_
  intro a ha F _ hF hEq
  obtain ⟨cutoff, v, hv, hMoment, hjoin, _, _⟩ := hjoined a ha F hF hEq
  exact ⟨cutoff, v, hv, hMoment, hjoin⟩

end PhysicalBranches

end NLW
