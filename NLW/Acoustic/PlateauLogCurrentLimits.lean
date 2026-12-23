module

public import NLW.Acoustic.GraphJoinPlateauVanishing

/-! # Logarithmic current limits for plateau face stationarity

Steps 1 and 2 of the proof of Proposition 8.1, for the sequences of Section 8.11.

This module constructs `GraphJoinPlateauBandTransport`,
`GraphJoinPlateauFiniteTransport`, and `GraphJoinPlateauFaceTransport` with the
`stationary` obligations discharged on both the basic signed extraction and the
large-shift `GraphJoinFailureSequence` extraction:

* `tendsto_log_inv_div_atTop`: divergence of `log (1 / h m) / α` for any
  positive scale sequence `h m → 0` and `α > 0`.
* `eq_zero_of_polarized_band_balance`: double-limit vanishing of a transport
  integral from a polarized band balance `Vp - Vs + trans + top + repl + rem = 0`
  with ordered principal limits, vanishing transition and remainder rows, a
  `D / N m` top cutoff bound, and a `c J + r J m` replacement bound.
* `eq_zero_of_finite_gap_balance`: double-limit vanishing of a finite-magnitude
  transport integral from a finite-scale balance with ordered principal and
  error limits and finite transition-gap nullity.
* `eq_zero_of_basic_polarized_diagonal_balance`: combines the exact damped
  diagonal difference identity `graph_join_basic_diagonal_difference_with_damping`
  with the ordered band-limit passage.
* `GraphJoinPlateauBandTransportData.toBandTransport` and
  `GraphJoinPlateauFiniteTransportData.toFiniteTransport`: construct the
  actual transport structures with `stationary` proved rather than assumed.
* `GraphJoinPlateauFaceTransportData.toFaceTransport` and
  `GraphJoinPlateauVanishingInputsNoStationary.toVanishingInputs`: discharge
  both `band.stationary` and `finite.stationary` for both extractions in
  `GraphJoinPlateauVanishing.graph_join_plateau_limit_measures_vanish_of_face_transport`.
* `graph_join_plateau_limit_measures_vanish_of_log_current_limits`: restates
  `graph_join_plateau_limit_measures_vanish_of_face_transport` with the
  `band.stationary` and `finite.stationary` fields removed from both branches
  of `I.trial`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology NNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "Ray" => (Fin 11 → ℝ)
local notation "Field" => (Ray → ℝ →ᵃ[ℝ] (Ray × ℝ))
local notation "CT" => ScalarCoordinates 3
local notation "ν" => highSignedShiftMeasure
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

section OrderedLimits

/-- For any positive scale sequence tending to `0` and any `α > 0`, the
normalized logarithm `log (1 / h m) / α` diverges to `+∞`. -/
theorem tendsto_log_inv_div_atTop {h : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hpos : ∀ m, 0 < h m) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun m ↦ Real.log (1 / h m) / α) atTop atTop := by
  have hk : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, .of_forall hpos⟩
  simpa only [one_div, Real.log_inv, Function.comp_apply] using
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hk)).atTop_div_const hα

/-- Step 2 of the proof of Proposition 8.1: double-limit vanishing for a polarized band balance
whose principal row is written as a difference `Vp - Vs` of the slow and free current pairings. -/
theorem eq_zero_of_polarized_band_balance
    {Vp Vs trans top repl rem r : ℕ → ℕ → ℝ} {vp vs c N : ℕ → ℝ} {D L : ℝ}
    (hVp : ∀ J, Tendsto (Vp J) atTop (𝓝 (vp J)))
    (hVs : ∀ J, Tendsto (Vs J) atTop (𝓝 (vs J)))
    (hlim : Tendsto (fun J ↦ vp J - vs J) atTop (𝓝 L))
    (hbal : ∀ J, ∀ᶠ m in atTop,
      (Vp J m - Vs J m) + trans J m + top J m + repl J m + rem J m = 0)
    (htrans : ∀ J, Tendsto (trans J) atTop (𝓝 0))
    (hN : Tendsto N atTop atTop)
    (htop : ∀ J, ∀ᶠ m in atTop, |top J m| ≤ D / N m)
    (hc : Tendsto c atTop (𝓝 0))
    (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (hrepl : ∀ J, ∀ᶠ m in atTop, |repl J m| ≤ c J + r J m)
    (hrem : ∀ J, Tendsto (rem J) atTop (𝓝 0)) :
    L = 0 :=
  eq_zero_of_logBand_balance (fun J ↦ (hVp J).sub (hVs J)) hlim hbal htrans hN htop hc hr hrepl hrem

/-- Step 1 of the proof of Proposition 8.1: double-limit vanishing on a finite-magnitude face from a
finite-scale balance with ordered principal and error limits and finite transition-gap nullity. -/
theorem eq_zero_of_finite_gap_balance
    {V gap err s : ℕ → ℕ → ℝ} {v g e : ℕ → ℝ} {L : ℝ}
    (hV : ∀ J, Tendsto (V J) atTop (𝓝 (v J)))
    (hv : Tendsto v atTop (𝓝 L))
    (hbal : ∀ J, ∀ᶠ m in atTop, V J m + gap J m + err J m = 0)
    (hgap : ∀ J, Tendsto (gap J) atTop (𝓝 (g J)))
    (hg : Tendsto g atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ J, Tendsto (s J) atTop (𝓝 0))
    (herr : ∀ J, ∀ᶠ m in atTop, |err J m| ≤ e J + s J m) :
    L = 0 := by
  have hb (J : ℕ) : |v J| ≤ |g J| + e J := by
    have hlim : Tendsto (fun m ↦ |gap J m| + (e J + s J m)) atTop (𝓝 (|g J| + e J)) := by
      simpa only [add_zero] using (hgap J).abs.add (tendsto_const_nhds.add (hs J))
    refine le_of_tendsto_of_tendsto (hV J).abs hlim ?_
    filter_upwards [hbal J, herr J] with m hbm hem
    have hEq : V J m = -(gap J m + err J m) := by linarith only [hbm]
    rw [hEq, abs_neg]
    have htri := abs_add_le (gap J m) (err J m)
    linarith only [htri, hem]
  have hge : Tendsto (fun J ↦ |g J| + e J) atTop (𝓝 0) := by
    simpa only [abs_zero, add_zero] using hg.abs.add he
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto hv.abs hge (Eventually.of_forall hb))

/-- (8.34), basic signed diagonal balance combined with the ordered band-limit passage: derives
vanishing of the limiting transport integral `L` from the exact damped diagonal difference identity
`graph_join_basic_diagonal_difference_with_damping`. -/
theorem eq_zero_of_basic_polarized_diagonal_balance
    {q qt : ℕ → ℕ → ℝ → Space → Space → ℂ}
    {u v Fu Fv Du Dv P Lu Lv : ℕ → ℕ → ST → ℂ} {cShift : ℝ}
    (hν : Measure.map (fun z : Space ↦ -z) ν = ν)
    (hq : ∀ J m t z ξ, star (q J m t (-z) ξ) = q J m t z ξ)
    {trans top repl rem r : ℕ → ℕ → ℝ} {vlim cErr N : ℕ → ℝ} {D L : ℝ}
    (hbal_u : ∀ J, ∀ᶠ m in atTop,
      let I := graphJoinMidpointPairing ν (q J m)
      let Jt := graphJoinMidpointPairing ν (qt J m)
      let bu := (-(cShift : ℂ)) • (u J m - v J m)
      (Jt (u J m) (u J m)).re + 2 * (I (Du J m) (u J m)).im - 2 * (I (Fu J m) (u J m)).im -
        2 * (I (P J m) (u J m)).im + 2 * (I (Lu J m + bu) (u J m)).re = 0)
    (hbal_v : ∀ J, ∀ᶠ m in atTop,
      let I := graphJoinMidpointPairing ν (q J m)
      let Jt := graphJoinMidpointPairing ν (qt J m)
      let bv := (-(cShift : ℂ)) • (v J m - u J m)
      (Jt (v J m) (v J m)).re + 2 * (I (Dv J m) (v J m)).im + 2 * (I (Fv J m) (v J m)).im +
        2 * (I (P J m) (v J m)).im + 2 * (I (Lv J m + bv) (v J m)).re = 0)
    (hint : ∀ J, ∀ᶠ m in atTop,
      let Int (a b : ST → ℂ) :=
        Integrable (highPhysicalMidpointKernel id (q J m) a b) (Measure.prod ν MST)
      Int (u J m) (u J m) ∧ Int (v J m) (u J m) ∧ Int (u J m) (v J m) ∧ Int (v J m) (v J m) ∧
      Int (Lu J m) (u J m) ∧ Int (Lv J m) (v J m) ∧ Int (P J m) (u J m) ∧ Int (P J m) (v J m))
    {V : ℕ → ℕ → ℝ}
    (hsplit : ∀ J, ∀ᶠ m in atTop,
      let I := graphJoinMidpointPairing ν (q J m)
      let Jt := graphJoinMidpointPairing ν (qt J m)
      (Jt (u J m) (u J m)).re - (Jt (v J m) (v J m)).re +
        2 * ((I (Du J m) (u J m)).im - (I (Dv J m) (v J m)).im) -
        2 * ((I (Fu J m) (u J m)).im + (I (Fv J m) (v J m)).im) +
        2 * ((I (Lu J m) (u J m)).re - (I (Lv J m) (v J m)).re) -
        2 * cShift * ((I (u J m) (u J m)).re - (I (v J m) (v J m)).re) -
        2 * (I (P J m) (u J m + v J m)).im =
      V J m + trans J m + top J m + repl J m + rem J m)
    (hV : ∀ J, Tendsto (V J) atTop (𝓝 (vlim J)))
    (hvlim : Tendsto vlim atTop (𝓝 L))
    (htrans : ∀ J, Tendsto (trans J) atTop (𝓝 0))
    (hN : Tendsto N atTop atTop)
    (htop : ∀ J, ∀ᶠ m in atTop, |top J m| ≤ D / N m)
    (hcErr : Tendsto cErr atTop (𝓝 0))
    (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (hrepl : ∀ J, ∀ᶠ m in atTop, |repl J m| ≤ cErr J + r J m)
    (hrem : ∀ J, Tendsto (rem J) atTop (𝓝 0)) :
    L = 0 := by
  refine eq_zero_of_logBand_balance hV hvlim ?_ htrans hN htop hcErr hr hrepl hrem
  intro J
  filter_upwards [hbal_u J, hbal_v J, hint J, hsplit J] with m hu hv hi hs
  have hd := graph_join_basic_diagonal_difference_with_damping cShift hν (hq J m)
    hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2.1
    hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2 hu hv
  linarith only [hd, hs]

end OrderedLimits

section DischargedTransport

/-- Band transport data with `GraphJoinPlateauBandTransport.stationary` replaced
by the polarized band balance and ordered principal and error limits. -/
structure GraphJoinPlateauBandTransportData (μ : Measure Ray) (δ c : ℝ) where
  K : Set Ray
  compact : IsCompact K
  A : Field
  continuous_field : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2)
  injective_control : ∀ x, A x 1 ≠ A x 0
  e : Ray → ℝ
  continuous_error : Continuous e
  radial : ∀ x w, x 10 = 1 → (A x w).1 10 = (δ + e x) * w
  action : ∀ x w, (A x w).2 = (2 * c + e x) * w
  u : Ray → ℝ
  measurable_control : AEMeasurable u μ
  support_control : ∀ᵐ x ∂μ, x ∈ K ∧ x 10 = 1 ∧ |u x| ≤ 1
  N : ℕ → ℝ
  tendsto_log : Tendsto N atTop atTop
  Vp : (Ray → ℝ) → ℕ → ℕ → ℝ
  Vs : (Ray → ℝ) → ℕ → ℕ → ℝ
  trans : (Ray → ℝ) → ℕ → ℕ → ℝ
  top : (Ray → ℝ) → ℕ → ℕ → ℝ
  repl : (Ray → ℝ) → ℕ → ℕ → ℝ
  rem : (Ray → ℝ) → ℕ → ℕ → ℝ
  vp : (Ray → ℝ) → ℕ → ℝ
  vs : (Ray → ℝ) → ℕ → ℝ
  cErr : (Ray → ℝ) → ℕ → ℝ
  rErr : (Ray → ℝ) → ℕ → ℕ → ℝ
  Dtop : (Ray → ℝ) → ℝ
  balance : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
    (Vp f J m - Vs f J m) + trans f J m + top f J m + repl f J m + rem f J m = 0
  tendsto_slow_principal : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J,
    Tendsto (Vp f J) atTop (𝓝 (vp f J))
  tendsto_free_principal : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J,
    Tendsto (Vs f J) atTop (𝓝 (vs f J))
  tendsto_principal_outer : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
    Tendsto (fun J ↦ vp f J - vs f J) atTop
      (𝓝 (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ))
  tendsto_transition : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J,
    Tendsto (trans f J) atTop (𝓝 0)
  top_bound : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
    |top f J m| ≤ Dtop f / N m
  tendsto_repl_outer : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
    Tendsto (cErr f) atTop (𝓝 0)
  tendsto_repl_inner : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J,
    Tendsto (rErr f J) atTop (𝓝 0)
  repl_bound : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
    |repl f J m| ≤ cErr f J + rErr f J m
  tendsto_remainder : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J,
    Tendsto (rem f J) atTop (𝓝 0)
  T : Set (TorusRayPhase Space)
  Z : TorusRayPhase Space → ℝ →ᵃ[ℝ] TorusRayPhase Space
  Φ : Ray → TorusRayPhase Space
  smooth_coordinates : ∀ x ∈ K, ContDiffAt ℝ 1 Φ x
  maps_coordinates : MapsTo Φ K T
  intertwine : ∀ x ∈ K, ∀ w, |w| ≤ 1 → fderiv ℝ Φ x (A x w).1 = Z (Φ x) w
  geometry : TorusBandGeometry T Z 1

/-- Construct `GraphJoinPlateauBandTransport` from polarized band balances and
ordered limits, discharging `band.stationary`. -/
def GraphJoinPlateauBandTransportData.toBandTransport {μ : Measure Ray} {δ c : ℝ}
    (d : GraphJoinPlateauBandTransportData μ δ c) :
    GraphJoinPlateauBandTransport μ δ c where
  K := d.K
  compact := d.compact
  A := d.A
  continuous_field := d.continuous_field
  injective_control := d.injective_control
  e := d.e
  continuous_error := d.continuous_error
  radial := d.radial
  action := d.action
  u := d.u
  measurable_control := d.measurable_control
  support_control := d.support_control
  stationary := fun f hf ↦ eq_zero_of_polarized_band_balance
    (d.tendsto_slow_principal f hf) (d.tendsto_free_principal f hf)
    (d.tendsto_principal_outer f hf) (d.balance f hf) (d.tendsto_transition f hf)
    d.tendsto_log (d.top_bound f hf) (d.tendsto_repl_outer f hf)
    (d.tendsto_repl_inner f hf) (d.repl_bound f hf) (d.tendsto_remainder f hf)
  T := d.T
  Z := d.Z
  Φ := d.Φ
  smooth_coordinates := d.smooth_coordinates
  maps_coordinates := d.maps_coordinates
  intertwine := d.intertwine
  geometry := d.geometry

/-- Finite-magnitude transport data with
`GraphJoinPlateauFiniteTransport.stationary` replaced by a finite-scale balance,
ordered principal and error limits, and finite transition-gap nullity. -/
structure GraphJoinPlateauFiniteTransportData (μ : Measure Ray) (δ c : ℝ) where
  K : Set Ray
  compact : IsCompact K
  k₀ : ℝ
  positive_magnitude : 0 < k₀
  magnitude_lower : ∀ x ∈ K, k₀ ≤ x 10
  A : Field
  continuous_field : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2)
  e : Ray → ℝ
  radial : ∀ x ∈ K, ∀ w, (A x w).1 10 = x 10 * ((δ + e x) * w)
  action : ∀ x w, (A x w).2 = (2 * c + e x) * w
  u : Ray → ℝ
  bound : ℝ
  measurable_control : AEMeasurable u μ
  support_control : ∀ᵐ x ∂μ, x ∈ K ∧ |u x| ≤ bound
  V : (Ray → ℝ) → ℕ → ℕ → ℝ
  gap : (Ray → ℝ) → ℕ → ℕ → ℝ
  err : (Ray → ℝ) → ℕ → ℕ → ℝ
  v : (Ray → ℝ) → ℕ → ℝ
  g : (Ray → ℝ) → ℕ → ℝ
  eErr : (Ray → ℝ) → ℕ → ℝ
  sErr : (Ray → ℝ) → ℕ → ℕ → ℝ
  balance : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
    V f J m + gap f J m + err f J m = 0
  tendsto_principal_inner : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J,
    Tendsto (V f J) atTop (𝓝 (v f J))
  tendsto_principal_outer : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
    Tendsto (v f) atTop
      (𝓝 (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ))
  tendsto_gap_inner : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J,
    Tendsto (gap f J) atTop (𝓝 (g f J))
  tendsto_gap_outer : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
    Tendsto (g f) atTop (𝓝 0)
  tendsto_err_outer : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
    Tendsto (eErr f) atTop (𝓝 0)
  tendsto_err_inner : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J,
    Tendsto (sErr f J) atTop (𝓝 0)
  err_bound : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
    |err f J m| ≤ eErr f J + sErr f J m
  growth : ∀ (L : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
    LipschitzWith L x → MapsTo x univ K → Measurable w →
    (∀ᵐ t ∂volume, |w t| ≤ bound ∧ HasDerivAt x (A (x t) (w t)).1 t) →
    0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop

/-- Construct `GraphJoinPlateauFiniteTransport` from a finite-scale balance with
ordered principal and error limits and finite transition-gap nullity,
discharging `finite.stationary`. -/
def GraphJoinPlateauFiniteTransportData.toFiniteTransport {μ : Measure Ray} {δ c : ℝ}
    (d : GraphJoinPlateauFiniteTransportData μ δ c) :
    GraphJoinPlateauFiniteTransport μ δ c where
  K := d.K
  compact := d.compact
  k₀ := d.k₀
  positive_magnitude := d.positive_magnitude
  magnitude_lower := d.magnitude_lower
  A := d.A
  continuous_field := d.continuous_field
  e := d.e
  radial := d.radial
  action := d.action
  u := d.u
  bound := d.bound
  measurable_control := d.measurable_control
  support_control := d.support_control
  stationary := fun f hf ↦ eq_zero_of_finite_gap_balance
    (d.tendsto_principal_inner f hf) (d.tendsto_principal_outer f hf)
    (d.balance f hf) (d.tendsto_gap_inner f hf) (d.tendsto_gap_outer f hf)
    (d.tendsto_err_outer f hf) (d.tendsto_err_inner f hf) (d.err_bound f hf)
  growth := d.growth

/-- Face transport data with both `band.stationary` and `finite.stationary`
replaced by polarized balance and ordered-limit data. -/
structure GraphJoinPlateauFaceTransportData (outer δ c : ℝ)
    (p m : Measure (Carrier outer)) where
  φ : ℝ → ℝ≥0
  ψ : ℕ → ℝ → ℝ≥0
  measurable_band : Measurable φ
  measurable_finite : ∀ j, Measurable (ψ j)
  band_le_one : ∀ t, φ t ≤ 1
  finite_le_one : ∀ j t, ψ j t ≤ 1
  band : GraphJoinPlateauBandTransportData
    (logFaceRescaledMeasure (p + m) (graphJoinInfiniteFrequencyFace outer)
      (fun x ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val) (fun x ↦ φ x.val.2.2.2.2)) δ c
  finite : ∀ j, GraphJoinPlateauFiniteTransportData
    (logFaceRescaledMeasure (p + m) (graphJoinFiniteLogFace outer)
      (fun x ↦ graphJoinRayCoordinates graphJoinCompactMagnitude x.val)
      (fun x ↦ ψ j x.val.2.2.2.1)) δ c
  tubes : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ,
    ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ] x,
      Nonempty (GraphJoinRayTube outer p m D)

/-- Construct `GraphJoinPlateauFaceTransport` with both `band.stationary` and
`finite.stationary` discharged. -/
def GraphJoinPlateauFaceTransportData.toFaceTransport {outer δ c : ℝ}
    {p m : Measure (Carrier outer)}
    (d : GraphJoinPlateauFaceTransportData outer δ c p m) :
    GraphJoinPlateauFaceTransport outer δ c p m where
  φ := d.φ
  ψ := d.ψ
  measurable_band := d.measurable_band
  measurable_finite := d.measurable_finite
  band_le_one := d.band_le_one
  finite_le_one := d.finite_le_one
  band := d.band.toBandTransport
  finite := fun j ↦ (d.finite j).toFiniteTransport
  tubes := d.tubes

/-- Steps 1 and 2 of the proof of Proposition 8.1: vanishing of both sign measures from
`GraphJoinPlateauFaceTransportData`. -/
theorem GraphJoinPlateauFaceTransportData.sign_measures_eq_zero {outer δ c : ℝ}
    {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (d : GraphJoinPlateauFaceTransportData outer δ c p m) (hc : 0 < 2 * c - δ)
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) :
    p = 0 ∧ m = 0 :=
  d.toFaceTransport.sign_measures_eq_zero hc hfaces

/-- Specialization of band stationarity on the actual large-shift
`GraphJoinFailureSequence` using `logFaceBand_stationary_of_explicit_row_limits`. -/
def GraphJoinFailureSequence.bandTransport_of_explicit_row_limits
    {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : Angles} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)
    {φ : ℝ → ℝ≥0} {K : Set Ray} (hK : IsCompact K) {A : Field}
    (hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2)) (hinj : ∀ x, A x 1 ≠ A x 0)
    {e : Ray → ℝ} (he : Continuous e)
    (hrad : ∀ x w, x 10 = 1 → (A x w).1 10 = (δ + e x) * w)
    (hact : ∀ x w, (A x w).2 = (2 * S.cStar + e x) * w)
    {u : Ray → ℝ} (hu : AEMeasurable u (S.logFaceBandMeasure φ))
    (hsupp : ∀ᵐ x ∂S.logFaceBandMeasure φ, x ∈ K ∧ x 10 = 1 ∧ |u x| ≤ 1)
    {T : Set (TorusRayPhase Space)} {Z : TorusRayPhase Space → ℝ →ᵃ[ℝ] TorusRayPhase Space}
    {Φ : Ray → TorusRayPhase Space} (hΦ : ∀ x ∈ K, ContDiffAt ℝ 1 Φ x)
    (hΦT : MapsTo Φ K T)
    (hZ : ∀ x ∈ K, ∀ w, |w| ≤ 1 → fderiv ℝ Φ x (A x w).1 = Z (Φ x) w)
    (geom : TorusBandGeometry T Z 1)
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (w : ℕ → ℝ)
    (χ : ℕ → ℝ → ℝ) (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → SchwartzMap Space ℂ)
    (Q free slow : (Ray → ℝ) → WeylTestAmbient → ℝ)
    {v cErr : (Ray → ℝ) → ℕ → ℝ} {rErr : (Ray → ℝ) → ℕ → ℕ → ℝ} {Dtop : (Ray → ℝ) → ℝ} :
    let V f J m := S.bandComparisonPrincipal hn hα J w m (χ m) (free f) (slow f)
    let trans f J m := S.bandTransitionRow hn hα J w (Q f) m (χ m)
    let top f J m := S.bandTopRow hn hα J w (Q f) m (χ m)
    let repl f J m := S.bandReplacementRow hn hα J w (Q f) m (χ m) (V f J m)
    let rem f J m := S.bandRemainderRow hn hα J w (Q f) m (χ m) (b₁ m)
    (∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      V f J m + trans f J m + top f J m + repl f J m + rem f J m = 0) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (V f J) atTop (𝓝 (v f J))) →
    (∀ f, ContDiff ℝ ∞ f → Tendsto (v f) atTop
      (𝓝 (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂S.logFaceBandMeasure φ))) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (trans f J) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, |top f J m| ≤ Dtop f / S.bandLog α m) →
    (∀ f, ContDiff ℝ ∞ f → Tendsto (cErr f) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (rErr f J) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, |repl f J m| ≤ cErr f J + rErr f J m) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (rem f J) atTop (𝓝 0)) →
    GraphJoinPlateauBandTransport (S.logFaceBandMeasure φ) δ S.cStar := by
  intro V trans top repl rem hbal hV hv htrans htop hc hr hrepl hrem
  exact
    { K := K
      compact := hK
      A := A
      continuous_field := hA
      injective_control := hinj
      e := e
      continuous_error := he
      radial := hrad
      action := hact
      u := u
      measurable_control := hu
      support_control := hsupp
      stationary := S.logFaceBand_stationary_of_explicit_row_limits hn hα w χ b₁ Q free slow
        hbal hV hv htrans htop hc hr hrepl hrem
      T := T
      Z := Z
      Φ := Φ
      smooth_coordinates := hΦ
      maps_coordinates := hΦT
      intertwine := hZ
      geometry := geom }

end DischargedTransport

section DischargedConsumer

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Basic extraction face inputs with `band.stationary` and `finite.stationary`
discharged via `GraphJoinPlateauFaceTransportData`. -/
@[expose] def GraphJoinPlateauBasicFaceInputsNoStationary
    {outer δ c : ℝ} (ho : 0 < outer) (h : ℕ → ℝ) (v : ℕ → CT → ℂ)
    (D : ℕ → Fin 3 → CT → ℝ) (rate : Angles) (L₁ L₂ : ℝ)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) : Prop :=
    let H n := carrierScale (h n) δ
    let phase := graphJoinLargeRebasedPhase rate L₁ L₂ 0
    let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
    let T n := scalarSpatialFourier (scalarTransport (D n) (v n))
    let Y n (z : ST) := carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H n z.1) z.2 • T n z
    ∀ (σ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (p m : Measure (Carrier outer)),
      StrictMono σ → (∀ j, IsFiniteMeasure (μ j)) →
      IsFiniteMeasure p → IsFiniteMeasure m →
      p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) →
      (∀ A, p.real A - m.real A = -((weylMatrixMeasure μ A) 0 1).im) →
      (∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
          (graphSourceCutoff ho (lt_add_one outer))
          (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f phase
          (H (σ n)) (fun a ↦ max 1 (Real.log (1 / H (σ n) a)))
          (weylLpPolarization (Z (σ n)) (Y (σ n)) j)) atTop
          (𝓝 (∫ x : Carrier outer, f x ∂μ j))) →
      Nonempty (GraphJoinPlateauFaceTransportData outer δ c p m)

/-- Convert `GraphJoinPlateauBasicFaceInputsNoStationary` to
`GraphJoinPlateauBasicFaceInputs` by discharging both `band.stationary` and
`finite.stationary`. -/
theorem GraphJoinPlateauBasicFaceInputsNoStationary.toBasicFaceInputs
    {outer δ c : ℝ} {ho : 0 < outer} {h : ℕ → ℝ} {v : ℕ → CT → ℂ}
    {D : ℕ → Fin 3 → CT → ℝ} {rate : Angles} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hI : GraphJoinPlateauBasicFaceInputsNoStationary (δ := δ) (c := c) ho h v D rate L₁ L₂ Bcomp) :
    GraphJoinPlateauBasicFaceInputs (δ := δ) (c := c) ho h v D rate L₁ L₂ Bcomp := by
  intro σ μ p m hσ hμ hp hm hsplit hd hpair
  obtain ⟨d⟩ := hI σ μ p m hσ hμ hp hm hsplit hd hpair
  exact ⟨d.toFaceTransport⟩

/-- Version of `GraphJoinPlateauVanishingInputs` with `band.stationary` and
`finite.stationary` discharged on both the basic extraction and every
large-shift `GraphJoinFailureSequence`. -/
structure GraphJoinPlateauVanishingInputsNoStationary (p : ℕ) (rate : Angles)
    (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave) (L₁ L₂ δ : ℝ) {r : ℝ} (hr : 1 < r)
    (R ε : ℝ) (base : Slow → ℝ) (η : ℝ)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) : Prop where
  trial : ∀ (M : ℝ) (P g : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ)
    (t₀ h₀ b μ : ℝ),
    GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M P g corr wave t₀ h₀ b μ →
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (trialBallCoefficientExtension eG 2060 R base)
      (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
        graphTrialClock rate h δ
    let q := 1 + 15 * (r - 1) / 16
    let hq : 0 < q := by dsimp only [q]; linarith only [hr]
    let hqr : q < r := by dsimp only [q]; linarith only [hr]
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    let gm (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
    let a := t₀ + 2 * η
    let outer := 1 + 9 * (r - 1) / 10
    let houter : 0 < outer := by dsimp only [outer]; linarith only [hr]
    let c := graphTrialDensityRate p δ + 100 * δ
    let U := weightedLevelCompactTests
      (Ioi a ×ˢ closedBall (0 : Space) (r - (r - 1) / 8 + (r - 1) / 160))
    let residual (h : ℝ) (u : U) := scalarL2Norm (levelCoordinateTest
      (physicalLevelOperator (B h) (d h) (graphJoinPhysicalPotential h δ (W h) V) c u))
    (∀ (h : ℕ → ℝ) (u : ℕ → U),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
      Tendsto h atTop (𝓝 0) → Tendsto (fun n ↦ residual (h n) (u n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0) →
      GraphJoinPlateauBasicFaceInputsNoStationary (δ := δ) (c := c) houter h
        (fun n ↦ levelCoordinateTest (u n)) (fun n i ↦ B (h n) i ∘ levelPhysicalCoordinates)
        rate L₁ L₂ Bcomp) ∧
    (∀ (i : ℕ) (S : GraphJoinFailureSequence δ h₀ c (c + (i + 1 : ℕ) * (δ / 32)) a outer
      houter rate L₁ L₂ Bcomp F gm),
      Nonempty (GraphJoinPlateauFaceTransportData outer δ S.cStar S.μPlus S.μMinus))

/-- Convert `GraphJoinPlateauVanishingInputsNoStationary` to
`GraphJoinPlateauVanishingInputs` by discharging both `band.stationary` and
`finite.stationary` on both extractions. -/
theorem GraphJoinPlateauVanishingInputsNoStationary.toVanishingInputs
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {L₁ L₂ δ : ℝ} {r : ℝ} {hr : 1 < r} {R ε : ℝ} {base : Slow → ℝ} {η : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (I : GraphJoinPlateauVanishingInputsNoStationary p rate eG eW L₁ L₂ δ hr R ε base η Bcomp) :
    GraphJoinPlateauVanishingInputs p rate eG eW L₁ L₂ δ hr R ε base η Bcomp where
  trial := fun M P g corr wave t₀ h₀ b μ hData ↦ by
    have hI := I.trial M P g corr wave t₀ h₀ b μ hData
    refine ⟨fun h u hs ht hres hz ↦ (hI.1 h u hs ht hres hz).toBasicFaceInputs, ?_⟩
    intro i S
    obtain ⟨d⟩ := hI.2 i S
    exact ⟨d.toFaceTransport⟩

/-- Steps 1 and 2 of the proof of Proposition 8.1, for the sequences of Section 8.11: restatement of
`GraphJoinPlateauVanishing.graph_join_plateau_limit_measures_vanish_of_face_transport` with
`band.stationary` and `finite.stationary` discharged on both the basic and large-shift extractions
using polarized balances, ordered principal and error limits, and finite transition-gap nullity. -/
theorem graph_join_plateau_limit_measures_vanish_of_log_current_limits
    {p : ℕ} (hp : 7 ≤ p) (ho : Odd p) {rate : Angles} {eG : G ≃L[ℝ] Slow}
    {eW : Y ≃L[ℝ] Wave} {L₁ L₂ δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 1 < r)
    {R ε : ℝ} (hε : 0 < ε) {base : Slow → ℝ} {η : ℝ} (hη : 0 < η)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (I : GraphJoinPlateauVanishingInputsNoStationary p rate eG eW L₁ L₂ δ hr R ε base η Bcomp) :
    GraphJoinPlateauLimitMeasuresVanish p rate eG eW L₁ L₂ δ hr R ε base η Bcomp :=
  graph_join_plateau_limit_measures_vanish_of_face_transport hp ho hδ hr hε hη hκ hBcomp hell
    I.toVanishingInputs

end DischargedConsumer

end NLW
