module

public import NLW.Acoustic.GraphRegularSelection
public import NLW.Scalar.JoinWaveSymbols

import NLW.Scalar.JoinedErrorWeights
import NLW.Scalar.SmoothSchedule
import Mathlib.Tactic.Positivity

/-! # The actual terminal cutoff for the regular graph join -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "λ₀" => japaneseBracket
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "Lp[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)

private theorem ae_graphJoin_on_tail (a : ℝ) :
    ∀ᵐ x ∂sourceTailMeasure a, x.1 ∈ Ioi a := by
  rw [sourceTailMeasure]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

/-- The outer cutoff is independent of the kernel cutoff. Off the open time
tail the low and error symbols are extended by one and minus one, and their
first derivative symbols by zero. -/
noncomputable def terminalGraphCutoff_of_joinWaveSymbols (ψ : 𝓢(Space, ℂ))
    {ρ : 𝓢(Space, ℂ)} {h δ a : ℝ} (hh : 0 < h)
    (symbols : JoinWaveTailSymbolBounds ρ h δ a) :
    TerminalGraphCutoff (sourceScheduleScale h δ) a := by
  classical
  let H := sourceScheduleScale h δ
  let ps (x : ST) := if x.1 ∈ Ioi a then joinSymbol h δ x else 1
  let es (x : ST) := if x.1 ∈ Ioi a then (joinError ρ h δ x.1 x.2).re else -1
  let dps (x : ST) := if x.1 ∈ Ioi a then symbols.cutoffDt x else 0
  let des (x : ST) := if x.1 ∈ Ioi a then symbols.errorDt x else 0
  have hm : MeasurableSet {x : ST | x.1 ∈ Ioi a} := measurableSet_Ioi.preimage measurable_fst
  have hi (x : ST) (j : ℕ) : 0 ≤ H x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _)
      (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos _).le _))
  refine
    { χ := ψ
      ps := ps
      es := es
      dps := dps
      des := des
      measurable_ps := (measurable_joinSymbol h δ).ite hm measurable_const
      measurable_es := (Complex.continuous_re.measurable.comp (measurable_joinError ρ h δ)).ite
        hm measurable_const
      measurable_dps := symbols.measurable_cutoffDt.ite hm measurable_const
      measurable_des := symbols.measurable_errorDt.ite hm measurable_const
      complement_bound := ⟨1, ?_⟩
      corrected_complement_bound := ?_
      complement_eq_zero := ?_
      error_decay := ?_
      symbol_decay := ?_
      time_symbol_decay := ?_ }
  · intro x
    by_cases hx : x.1 ∈ Ioi a
    · have hp := joinSymbol_mem_Icc (h := h) (δ := δ) x
      simpa only [ps, ite_eq_left hx, Real.norm_of_nonneg (sub_nonneg.mpr hp.2)] using
        sub_le_self (1 : ℝ) hp.1
    · simp only [ps, ite_eq_right hx, sub_self, norm_zero, zero_le_one]
  · obtain ⟨B, _, hb⟩ := symbols.complement_bound
    refine ⟨B, ?_⟩
    filter_upwards [hb, ae_graphJoin_on_tail a] with x hx ht
    simpa only [ps, es, ite_eq_left ht] using hx
  · intro x hx
    by_cases ht : x.1 ∈ Ioi a
    · simpa only [ps, ite_eq_left ht] using symbols.complement_support x ht hx
    · simp only [ps, ite_eq_right ht, sub_self]
  · intro N j
    obtain ⟨C, hC, hc⟩ := symbols.error_decay N j
    refine ⟨C, hC, ?_⟩
    filter_upwards [hc, ae_graphJoin_on_tail a] with x hx ht
    simpa only [es, ite_eq_left ht] using hx
  · intro j
    obtain ⟨C, hC, hc⟩ := symbols.localized_bound j
    refine ⟨C, hC, fun x ↦ ?_⟩
    by_cases hx : x.1 ∈ Ioi a
    · simpa only [ps, es, ite_eq_left hx] using hc x hx
    · simpa only [ps, es, ite_eq_right hx, add_neg_cancel, norm_zero, mul_assoc] using
        mul_nonneg hC (hi x j)
  · intro j
    obtain ⟨C, hC, hc⟩ := symbols.localized_dt_bound j
    refine ⟨C, hC, fun x ↦ ?_⟩
    by_cases hx : x.1 ∈ Ioi a
    · simpa only [dps, des, ite_eq_left hx] using hc x hx
    · simpa only [dps, des, ite_eq_right hx, add_zero, norm_zero, mul_assoc] using
        mul_nonneg hC (hi x j)

/-- The cutoff has its stated outer factor and actual symbols on the time tail. -/
theorem terminalGraphCutoff_of_joinWaveSymbols_tail
    (ψ : 𝓢(Space, ℂ)) {ρ : 𝓢(Space, ℂ)} {h δ a : ℝ} (hh : 0 < h)
    (symbols : JoinWaveTailSymbolBounds ρ h δ a) :
    let cutoff := terminalGraphCutoff_of_joinWaveSymbols ψ hh symbols
    cutoff.χ = ψ ∧ ∀ x : ST, x.1 ∈ Ioi a →
      cutoff.ps x = joinSymbol h δ x ∧ cutoff.es x = (joinError ρ h δ x.1 x.2).re ∧
      cutoff.dps x = joinSymbolDt h δ x ∧
      cutoff.des x = (deriv (fun s ↦ joinError ρ h δ s x.2) x.1).re := by
  refine ⟨rfl, fun x hx ↦ ?_⟩
  simp only [terminalGraphCutoff_of_joinWaveSymbols, ite_eq_left hx, true_and]
  exact ⟨symbols.cutoffDt_eq x hx, symbols.errorDt_eq x hx⟩

/-- One sufficiently late threshold gives actual cutoffs on every subsequent
tail. The kernel and outer factors may be chosen independently. -/
theorem exists_late_terminalGraphCutoff_of_join (ψ ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (a₀ : ℝ) :
    ∃ aStar ≥ a₀, ∀ a ≥ aStar,
      ∃ symbols : JoinWaveTailSymbolBounds ρ h δ a,
        (terminalGraphCutoff_of_joinWaveSymbols ψ hh symbols).χ = ψ := by
  obtain ⟨aStar, ha, hsymbols⟩ := exists_joinWaveTailSymbolBounds ρ hρ hh hδ a₀
  refine ⟨aStar, ha, fun a ha' ↦ ?_⟩
  obtain ⟨symbols⟩ := hsymbols a ha'
  exact ⟨symbols, rfl⟩

/-- The projected corrected forcing of the graph cutoff is the actual
complementary Fourier source on the open tail. -/
theorem terminalGraphCutoff_joinBackwardSource_ae
    (ψ : 𝓢(Space, ℂ)) {ρ : 𝓢(Space, ℂ)} (hρeven : Function.Even ρ)
    (hρreal : ∀ x, (ρ x).im = 0)
    {h δ a : ℝ} (hh : 0 < h) (symbols : JoinWaveTailSymbolBounds ρ h δ a) (F : ST → ℂ) :
    let cutoff := terminalGraphCutoff_of_joinWaveSymbols ψ hh symbols
    (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • F x) =ᵐ[sourceTailMeasure a]
      joinBackwardSource ρ h δ F := by
  intro cutoff
  rw [joinBackwardSource_eq_real_complement ρ hρeven hρreal]
  filter_upwards [ae_graphJoin_on_tail a] with x hx
  obtain ⟨hp, he, _, _⟩ := (terminalGraphCutoff_of_joinWaveSymbols_tail ψ hh symbols).2 x hx
  rw [hp, he]

/-- The real graph symbols give the same localized Fourier field and velocity
as the physical complex multipliers, under the same outer cutoff. -/
theorem terminalGraphCutoff_joinField_velocity
    (ψ : 𝓢(Space, ℂ)) {ρ : 𝓢(Space, ℂ)} (hρeven : Function.Even ρ)
    (hρreal : ∀ x, (ρ x).im = 0)
    {h δ a : ℝ} (hh : 0 < h) (symbols : JoinWaveTailSymbolBounds ρ h δ a)
    (w dw z dz : ST → ℂ) {x : ST} (hx : x.1 ∈ Ioi a) :
    let cutoff := terminalGraphCutoff_of_joinWaveSymbols ψ hh symbols
    let P := fun q : ST ↦ localizedJoinSymbol ρ h δ q.1 q.2
    let Pt := fun q : ST ↦ (joinSymbolDt h δ q : ℂ) +
      deriv (fun s ↦ joinError ρ h δ s q.2) q.1
    (scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) w x.1 x.2 +
      scalarSpatialCutoffFourier cutoff.χ z x.1 x.2 =
      scalarSpatialCutoffFourier ψ (P * w) x.1 x.2 + scalarSpatialCutoffFourier ψ z x.1 x.2) ∧
    ((scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) dw x.1 x.2 +
      scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.dps y + cutoff.des y) w x.1 x.2) +
      scalarSpatialCutoffFourier cutoff.χ dz x.1 x.2 =
      (scalarSpatialCutoffFourier ψ (P * dw) x.1 x.2 +
        scalarSpatialCutoffFourier ψ (Pt * w) x.1 x.2) + scalarSpatialCutoffFourier ψ dz x.1 x.2) := by
  intro cutoff P Pt
  have hχ : cutoff.χ = ψ := rfl
  have hP (f : ST → ℂ) :
      scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) f x.1 x.2 =
        scalarSpatialCutoffFourier ψ (P * f) x.1 x.2 := by
    rw [hχ]
    unfold scalarLocalizedMultiplier scalarSpatialCutoffFourier
    congr 1
    funext ξ
    obtain ⟨hp, he, _, _⟩ := (terminalGraphCutoff_of_joinWaveSymbols_tail ψ hh symbols).2 (x.1, ξ) hx
    change (cutoff.ps (x.1, ξ) + cutoff.es (x.1, ξ)) • f (x.1, ξ) =
      localizedJoinSymbol ρ h δ x.1 ξ * f (x.1, ξ)
    rw [hp, he, localizedJoinSymbol, Complex.real_smul, Complex.ofReal_add, ofReal_re_joinError hρeven hρreal]
  have hPt (f : ST → ℂ) :
      scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.dps y + cutoff.des y) f x.1 x.2 =
        scalarSpatialCutoffFourier ψ (Pt * f) x.1 x.2 := by
    rw [hχ]
    unfold scalarLocalizedMultiplier scalarSpatialCutoffFourier
    congr 1
    funext ξ
    obtain ⟨_, _, hp, he⟩ := (terminalGraphCutoff_of_joinWaveSymbols_tail ψ hh symbols).2 (x.1, ξ) hx
    change (cutoff.dps (x.1, ξ) + cutoff.des (x.1, ξ)) • f (x.1, ξ) =
      ((joinSymbolDt h δ (x.1, ξ) : ℂ) + deriv (fun s ↦ joinError ρ h δ s ξ) x.1) * f (x.1, ξ)
    have hr := ofReal_re_iteratedDeriv_joinError (h := h) (δ := δ) (a := x.1) hρeven hρreal 1 ξ
    simp only [iteratedDeriv_one] at hr
    rw [hp, he, Complex.real_smul, Complex.ofReal_add, hr]
  rw [hP w, hP dw, hPt w, hχ]
  exact ⟨rfl, rfl⟩

/-- The gain for the graph cutoff uses the very same physical inverse and
encoded corrected source as the complementary branch. -/
theorem terminalGraphCutoff_backward_gain_of_physical_jets
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ)
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    {K : Set Space} (hK : IsCompact K)
    (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s)
    {h δ a₀ a M ell : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha₀ : a₀ ≤ a) (ha : Real.log h / δ < a) (b : ℝ)
    (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ t ∈ Ioi a₀, ∀ i, ‖Bbase t i‖ ≤ M)
    (hgc : ∀ t ∈ Ioi a₀, ∀ i j, ‖dbase i j t‖ ≤ M ∧ ‖deriv (dbase i j) t‖ ≤ M)
    (hβjet : ∀ t ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤ M)
    (hgjet : ∀ t ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - dbase i j t) x‖ ≤ M)
    (hgdjet : ∀ t ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (t, y) (1, 0) - deriv (dbase i j) t) x‖ ≤ M)
    (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (helliptic : ∀ t ∈ Ioi a₀, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (t, x) * (z i * z j))
    {Jβ Jg : ℕ → ℝ} (hJβ : ∀ n, 0 ≤ Jβ n) (hJg : ∀ n, 0 ≤ Jg n)
    (hβgrow : ∀ t ∈ Ioi a₀, ∀ i n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤
        Jβ n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2))
    (hggrow : ∀ t ∈ Ioi a₀, ∀ i j n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - dbase i j t) x‖ ≤
        Jg n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2))
    (ψ ρ : 𝓢(Space, ℂ)) (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (symbols : JoinWaveTailSymbolBounds ρ h δ a) (plus : ST → ℝ)
    (Q : Lp[a] →L[ℝ] Lp[a]) (G : Lp[a] →L[ℝ] (Lp[a] × Lp[a]))
    (hgraph : closure (range (fun w : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht hA ha w,
        (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA ha w,
          backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA ha w)))) =
      (fun y ↦ G y).graph)
    (hQae : ∀ u : Lp[a], Q u =ᵐ[backwardSourceMeasure a]
      backwardEncode (backwardWaveWeight h δ (100 * δ) A t) 1
        (joinBackwardSource ρ h δ (sourceDecode (sourceScheduleScale h δ)
          (smoothLevelLimit (100 * δ) (δ / 32) A t) plus u)))
    (hstarts : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (F' : E[a]) (u : Lp[a]) (hu : (u : ST → ℂ) =ᵐ[sourceTailMeasure a] (F' : ST → ℂ)) :
    let cutoff := terminalGraphCutoff_of_joinWaveSymbols ψ hh symbols
    let H := sourceScheduleScale h δ
    let f := sourceFullExponent (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hstarts)
      (smoothStageIncrement A t δ) (fun s ↦ 100 * δ * s)
    let W := backwardWaveWeight h δ (100 * δ) A t
    let z := backwardDecode W 0 (G (Q u)).1
    let dz := backwardDecode W 1 (G (Q u)).2
    ∀ n : ℕ, 4 ≤ n →
      scalarTailDecay H λ₀ n a volume (fun x ↦ (1 - cutoff.ps x - cutoff.es x) •
        sourceDecode H f plus F' x) →
      scalarTailDecay H λ₀ (n + 1) a volume z ∧ scalarTailDecay H λ₀ n a volume dz := by
  intro cutoff H f W z dz n _ hn
  have hf : f = smoothLevelLimit (100 * δ) (δ / 32) A t :=
    funext (sourceFullExponent_eq_smoothLevelLimit ht hstarts (100 * δ) δ)
  rw [hf] at hn
  apply joinWaveSolution_tailDecay_gain hB hd Bbase dbase hBbase hdbase hK hB_out hd_out
    hh hδ ht hA ha₀ ha b hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic hJβ hJg hβgrow hggrow
    ρ plus Q G hgraph hQae n u
  have hsrc := terminalGraphCutoff_joinBackwardSource_ae ψ hρeven hρreal hh symbols
    (sourceDecode H (smoothLevelLimit (100 * δ) (δ / 32) A t) plus F')
  apply hn.congr (hsrc.trans ?_)
  filter_upwards [hu] with x hx
  simp only [joinBackwardSource, sourceDecode, H, hx]

end NLW
