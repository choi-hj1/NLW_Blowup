module

public import NLW.Acoustic.JoinedLinearLineArtificial
public import NLW.Acoustic.TiltedLineInverse
import all NLW.Acoustic.TimeLineOutwardInteriorSolve
import NLW.Radial.JoinedLinearDefsSmoothingBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The right inverse on the time line from the directional joined solution operators

Section 6.5, Theorem 3(ii). The extension of the interior operator from the joined problem
(`JoinedLinearLineArtificial`), the restriction to the orbits of the time by averaging on short
transverse segments, and the continuation across the light cone on the tilted levels are combined.
The conclusions are conditional: the directional solution operators of the joined problem, the
representation `LineSeed` of the linearization at the seed, and the geometry of the tilted levels
are hypotheses. The right inverse is `GraphCarrierTimeLineRightInverse`: for each source there is a
weak solution with a uniform bound; no linear solution operator is asserted.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

/-- Section 6.5, Theorem 3(ii), interior part: the extension of the linearization at the undamped
base profile from the ball of radius `S`, from the statement on the artificial extension. It assumes
the hypotheses on the base family and on the directions, and `TimeLineOutwardExtArtificialEstimate`.
-/
theorem timeLineOutwardInteriorExtension_of_artificial {q : JoinedParams} (hΩ : q.Ω.1 ≠ 0)
    (hirr : Irrational (q.Ω.2 / q.Ω.1)) {p : ℕ} {R ε' α S : ℝ} {base : ℝ → Slow → ℝ} (hR : 1 < R)
    (hS : 0 < S) (hlim : GraphJoinBaseFamilyC48Limit (q.ε⁻¹ • q.Ω) (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁,
      GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ R ε' (base δ)) {e : ℝ × ℝ}
    (he : planarDet q.lineDirection e ≠ 0)
    (h : TimeLineOutwardExtArtificialEstimate q.lineDirection e α S (conditionalBlowupRadius R)
      (fun z ↦ base 0 (z.1 • q.ε⁻¹ • q.Ω, z.2))) :
    TimeLineOutwardInteriorExtension q.lineDirection e α S (conditionalBlowupRadius R)
      (fun z ↦ base 0 (z.1 • q.ε⁻¹ • q.Ω, z.2)) := by
  obtain ⟨M, hM⟩ := exists_timeLineOutwardInterior_baseZero_bounds hlim hbase
  have hv := lineDirection_fst_ne_zero hΩ
  have hi := irrational_lineDirection hirr
  rw [lineDirection_eq] at hv hi he h ⊢
  exact exists_timeLineOutwardExt_operator_baseZero α hR hS hlim hbase hM hv hi he h

/-- The data of the directional joined problem for the extension of the linearization at a graph `φ`
beyond the radius `S` on the unit ball: a chart, continuous coefficients on the torus which are,
after symmetrization, the true linearization along the orbit for `|y| < r`, with `S < r ≤ R` and `S` less than the radius of
`κ = 1/2`, and which are represented by the joined problem with small operators of size `η`. All
the items are hypotheses on the seed and on its continuation beyond `|y| = r`; none is proved in the
modules `JoinedLinearLine`. -/
structure LineExtensionData (q : JoinedParams) (P₁ : Smooth) (e : ℝ × ℝ) (α S R : ℝ) (φ : ST → ℝ)
    (η : ℝ) : Prop where
  exists_seed : ∃ (c : LineChart q) (A : Q → Circle₂ × Space → ℝ) (r Λ m₀ : ℝ),
    S < r ∧ r ≤ R ∧ S < c.rad (-(1 / 2) / q.ε) ∧ 0 < m₀ ∧ (∀ a, Continuous (A a)) ∧
      LineTrue q.lineDirection e α r φ A ∧ LineSeed c P₁ A η Λ m₀

/-- Section 6.5, Theorem 3(ii), for fixed parameters: the right inverse on the time line for the
undamped base profile. Hypotheses: `1 < R` and the base family (`hlim`, `hbase`); the irrational
time direction; the wave `P₁` periodic and vanishing for `κ > K / 2`; the geometry `TiltedRadii` and
the uniform spacelike condition of the tilted levels; the data `LineExtensionData` of size `η > 0`
beyond the radius `S`; and directional solution operators of the joined problem of order `40`, with
one constant `C`, for all smooth operators of size `2 η` through order `44`. The last two are not
proved here, so the theorem itself is not proved here. The conclusion is uniformly bounded weak
solvability for each source, not a linear solution operator. -/
theorem graphCarrierTimeLineRightInverse_baseZero_of_lineExtension {q : JoinedParams} {P₁ : Smooth}
    (hΩ : q.Ω.1 ≠ 0) (hirr : Irrational (q.Ω.2 / q.Ω.1)) (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0) {p : ℕ}
    {R ε' α : ℝ} {base : ℝ → Slow → ℝ} (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit (q.ε⁻¹ • q.Ω) (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁,
      GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ R ε' (base δ)) {e : ℝ × ℝ}
    (he : planarDet q.lineDirection e ≠ 0) {τ : Slow → ℝ} {r₀ ρ₀ S' S σ a a' μ₀ : ℝ}
    (hgeom : TiltedRadii τ r₀ ρ₀ S' S σ a a') (hμ₀ : 0 < μ₀)
    (hspace : TimeLineOutwardContSpacelike α a (conditionalBlowupRadius R) μ₀
      (fun z ↦ τ (z.1 • q.ε⁻¹ • q.Ω, z.2)) (fun _ z ↦ base 0 (z.1 • q.ε⁻¹ • q.Ω, z.2)))
    {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    (hdata : LineExtensionData q P₁ e α S (conditionalBlowupRadius R)
      (fun z ↦ base 0 (z.1 • q.ε⁻¹ • q.Ω, z.2)) η)
    (hsolve : ∀ E : JoinedSmallOperator, E.LineSmall q 44 (2 * η) →
      Nonempty (DirectionalJoinedLinear q P₁ E 40 C)) :
    GraphCarrierTimeLineRightInverse α (conditionalBlowupRadius R)
      (fun _ z ↦ base 0 (z.1 • q.ε⁻¹ • q.Ω, z.2)) := by
  obtain ⟨c, A, r, Λ, m₀, hSr, hrR, hSc, hm₀, hA, htrue, hseed⟩ := hdata.exists_seed
  obtain ⟨hr₀, hr₀ρ, hρS', hS'S, -, -, -⟩ := hgeom.radii
  have hS : 0 < S := by linarith
  have hR₁ := one_lt_conditionalBlowupRadius hR
  have hart := timeLineOutwardExtArtificialEstimate_of_lineSeed hΩ hirr hP hP' hA hη hm₀ hC hseed
    hsolve hS hSr hrR hR₁.le hSc htrue
  exact graphCarrierTimeLineRightInverse_baseZero_of_tiltedExtension hR hlim hbase
    (lineDirection_fst_ne_zero hΩ) (irrational_lineDirection hirr) he hgeom hμ₀ hspace
    (timeLineOutwardInteriorExtension_of_artificial hΩ hirr hR hS hlim hbase he hart)

/-- Section 6.5, Theorem 3(ii), with the order of the parameters of Proposition 5.3. From the
statement `DirectionalJoinedLinearStatement 40 cW` there are exponents `B` and a threshold `Nmin`
such that for `N ≥ Nmin`, every class of waves, `ℓ > 0`, all small `ε`, every rounded odd exponent
`p`, the parameters `q` and every wave `P₁`, the following holds: for every base family and every
tilted geometry, the data `LineExtensionData` of size `ε ^ B / 2` beyond the radius `S` give, at the
undamped base profile, uniformly bounded weak solvability on the time line for each source
(`GraphCarrierTimeLineRightInverse`), not a linear solution operator. `Nmin` and `B` depend on the
numerical constant `cW`, which is fixed before `N`. The statement on the joined problem, the base
family, the geometry and the data are hypotheses. -/
theorem exists_timeLineRightInverse_of_directionalStatement {cW : ℝ}
    (hstat : DirectionalJoinedLinearStatement 40 cW) : ∃ B Nmin : ℕ, ∀ N ≥ Nmin,
      ∀ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
        |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ →
          q.α = 2 / ((p : ℝ) - 1) → ∀ P₁ : Smooth, q.IsWave 44 cW w P₁ →
            ∀ {R ε' : ℝ} {base : ℝ → Slow → ℝ}, 1 < R →
              GraphJoinBaseFamilyC48Limit (q.ε⁻¹ • q.Ω) (conditionalBlowupRadius R) base →
              (∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁,
                GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ R ε' (base δ)) →
              ∀ {e : ℝ × ℝ}, planarDet q.lineDirection e ≠ 0 →
              ∀ {τ : Slow → ℝ} {r₀ ρ₀ S' S σ a a' μ₀ : ℝ}, TiltedRadii τ r₀ ρ₀ S' S σ a a' →
                0 < μ₀ → TimeLineOutwardContSpacelike q.α a (conditionalBlowupRadius R) μ₀
                  (fun z ↦ τ (z.1 • q.ε⁻¹ • q.Ω, z.2)) (fun _ z ↦ base 0 (z.1 • q.ε⁻¹ • q.Ω, z.2)) →
                LineExtensionData q P₁ e q.α S (conditionalBlowupRadius R)
                  (fun z ↦ base 0 (z.1 • q.ε⁻¹ • q.Ω, z.2)) (ε ^ B / 2) →
                GraphCarrierTimeLineRightInverse q.α (conditionalBlowupRadius R)
                  (fun _ z ↦ base 0 (z.1 • q.ε⁻¹ • q.Ω, z.2)) := by
  obtain ⟨c, B, Nmin, h⟩ := hstat
  refine ⟨B, max Nmin 1, fun N hN w ℓ hℓ => ?_⟩
  filter_upwards [h N ((le_max_left _ _).trans hN) w ℓ hℓ, self_mem_nhdsWithin] with ε hε hε₀ p hp hpε
    q hq₁ hq₂ hq₃ P₁ hP R ε' base hR hlim hbase e he τ r₀ ρ₀ S' S σ a a' μ₀ hgeom hμ₀ hspace hdata
  have hε₁ : 0 < ε := hε₀
  have hN₀ : 0 < N := (Nat.one_pos).trans_le ((le_max_right _ _).trans hN)
  have hΩ : q.Ω = (2 * Real.pi)⁻¹ • angularTime N := hP.velocity
  have h₂ : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have hΩ₁ : q.Ω.1 ≠ 0 := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN₀
    rw [hΩ]
    change (2 * Real.pi)⁻¹ * (1 / (10 * (N : ℝ))) ≠ 0
    positivity
  have hirr : Irrational (q.Ω.2 / q.Ω.1) := by
    rw [hΩ]
    change Irrational ((2 * Real.pi)⁻¹ * (angularTime N).2 / ((2 * Real.pi)⁻¹ * (angularTime N).1))
    rw [mul_div_mul_left _ _ h₂]
    exact irrational_angular_time_ratio hN₀
  refine graphCarrierTimeLineRightInverse_baseZero_of_lineExtension hΩ₁ hirr hP.periodic
    (fun w hw => hP.eq_zero w (Or.inr hw)) hR hlim hbase he hgeom hμ₀ hspace
    (η := ε ^ B / 2) (C := ε⁻¹ ^ c) (by positivity) (by positivity) hdata fun E hE => ?_
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hE
  exact hε p hp hpε q hq₁ hq₂ hq₃ P₁ hP E hE

end NLW
