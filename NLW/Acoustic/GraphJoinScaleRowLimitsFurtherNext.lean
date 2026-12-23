module

public import NLW.Acoustic.GraphJoinScaleRowLimitsFurther

/-! # Total-pairing, operator-measurability, and energy-cap reductions for finite-scale row limits

Sections 8.9 and 8.11. `GraphJoinScaleRowLimitsFurther` removed the redundant nonnegativity
hypotheses from `GraphJoinScaleRowLimitsNext` and supplied helper lemmas for `AEStronglyMeasurable`
operator application and uniform slab-energy caps.

This module discharges the next directly removable inputs from
`GraphJoinScaleRowLimitsFurther`:

* `graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable`: derives
  `AEStronglyMeasurable` for `fun t ↦ T t (Z t)` from `AEStronglyMeasurable T`
  and `AEStronglyMeasurable Z` on `Ioc a b`.
* `graphJoin_uniform_energy_cap_of_signed_bounds`: builds the uniform slab
  energy cap `max (Ramp J) 0 ^ 2 * Lslab J ≤ max R₀ 0 ^ 2 * max L₀ 0` from
  separate uniform upper bounds `Ramp J ≤ R₀` and `Lslab J ≤ L₀` with
  `0 ≤ Lslab J`, without requiring sign hypotheses on `Ramp`, `R₀`, or `L₀`.
* `graphJoin_pairing_components_of_total`: derives the three-piece pairing
  decomposition `pV, pD, pR` and separate error sequences `ηV, ηD, ηR, rV, rD, rR`
  from a single combined comparison
  `|P J n - (V J n + D J n + R J n)| ≤ η J + r J n`.
* `graphJoinScaleFace_weak_stationarity_of_total_pairing`,
  `GraphJoinFailureSequence.scaleFace_weak_stationarity_of_total_pairing`, and
  `graphJoinScaleFaceTube_of_total_pairing`: restatements of the three main
  theorems of `GraphJoinScaleRowLimitsFurther` with:
  1. the four composed measurability hypotheses on `T_* J n t (Z J n t)`
     weakened to `AEStronglyMeasurable (T_* J n)`,
  2. the combined energy cap `M₀` replaced by separate upper bounds `R₀, L₀`,
  3. the three-piece pairing decomposition `pV, pD, pR` and separate error
     bounds `ηV, ηD, ηR, rV, rD, rR` replaced by a single total pairing
     comparison with error `η J + r J n`.

The remaining hypotheses are the approximating test family `qP, qM`, the exact
finite-scale row balance, the slab interval and amplitude/length bounds, the
measurability and operator-norm bounds on the slab operators `Tedge`, `Ttop`,
`Tdef`, `Trapid`, and the single total radian-pairing comparison.
-/

public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology NNReal InnerProductSpace ComplexConjugate

namespace NLW

local notation "FT" => ℝ × Space
local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)

section RowLimitFurtherNextHelpers

/-- Applying an `AEStronglyMeasurable` family of continuous linear maps to an
`AEStronglyMeasurable` vector function on `Ioc a b` preserves
`AEStronglyMeasurable`. -/
theorem graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} {Z : ℝ → E} {T : ℝ → E →L[ℂ] E}
    (hT : AEStronglyMeasurable T (volume.restrict (Ioc a b)))
    (hZ : AEStronglyMeasurable Z (volume.restrict (Ioc a b))) :
    AEStronglyMeasurable (fun t ↦ T t (Z t)) (volume.restrict (Ioc a b)) :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hT.prodMk hZ)

/-- Uniform slab-energy cap for nonnegative parts deduced from separate upper
bounds `Ramp J ≤ R₀` and `Lslab J ≤ L₀` with `0 ≤ Lslab J`, without sign
hypotheses on `Ramp`, `R₀`, or `L₀`. -/
theorem graphJoin_uniform_energy_cap_of_signed_bounds
    {Ramp Lslab : ℕ → ℝ} {R₀ L₀ : ℝ}
    (hRle : ∀ J, Ramp J ≤ R₀)
    (hL₀ : ∀ J, 0 ≤ Lslab J) (hLle : ∀ J, Lslab J ≤ L₀) :
    ∀ J, max (Ramp J) 0 ^ 2 * Lslab J ≤ max R₀ 0 ^ 2 * max L₀ 0 :=
  graphJoin_uniform_energy_cap_of_bounds
    (fun _ ↦ le_max_right _ _)
    (fun J ↦ max_le_max_right 0 (hRle J))
    hL₀
    (fun J ↦ (hLle J).trans (le_max_left _ _))

/-- A single total pairing comparison
`|P J n - (V J n + D J n + R J n)| ≤ η J + r J n` yields a three-component
decomposition `P = pV + pD + pR` with vanishing componentwise error bounds. -/
theorem graphJoin_pairing_components_of_total
    {P V D R : ℕ → ℕ → ℝ} {η : ℕ → ℝ} {r : ℕ → ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0))
    (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (hcmp : ∀ J, ∀ᶠ n in atTop, |P J n - (V J n + D J n + R J n)| ≤ η J + r J n) :
    ∃ (pV pD pR : ℕ → ℕ → ℝ) (ηV ηD ηR : ℕ → ℝ) (rV rD rR : ℕ → ℕ → ℝ),
      Tendsto ηV atTop (𝓝 0) ∧ Tendsto ηD atTop (𝓝 0) ∧ Tendsto ηR atTop (𝓝 0) ∧
      (∀ J, Tendsto (rV J) atTop (𝓝 0)) ∧
      (∀ J, Tendsto (rD J) atTop (𝓝 0)) ∧
      (∀ J, Tendsto (rR J) atTop (𝓝 0)) ∧
      (∀ J, ∀ᶠ n in atTop, P J n = pV J n + pD J n + pR J n) ∧
      (∀ J, ∀ᶠ n in atTop, |pV J n - V J n| ≤ ηV J + rV J n) ∧
      (∀ J, ∀ᶠ n in atTop, |pD J n - D J n| ≤ ηD J + rD J n) ∧
      (∀ J, ∀ᶠ n in atTop, |pR J n - R J n| ≤ ηR J + rR J n) := by
  refine ⟨fun J n ↦ P J n - D J n - R J n, D, R,
    η, fun _ ↦ 0, fun _ ↦ 0, r, fun _ _ ↦ 0, fun _ _ ↦ 0,
    hη, tendsto_const_nhds, tendsto_const_nhds,
    hr, fun _ ↦ tendsto_const_nhds, fun _ ↦ tendsto_const_nhds,
    fun _ ↦ Eventually.of_forall fun _ ↦ by ring,
    fun J ↦ (hcmp J).mono fun n hn ↦ ?_,
    fun _ ↦ Eventually.of_forall fun _ ↦ by simp,
    fun _ ↦ Eventually.of_forall fun _ ↦ by simp⟩
  have hEq : P J n - D J n - R J n - V J n = P J n - (V J n + D J n + R J n) := by ring
  simpa only [hEq] using hn

end RowLimitFurtherNextHelpers

section DischargedStationarityFurtherNext

/-- Localized weak stationarity on the finite-scale face (Proposition 8.6), restating
`graphJoinScaleFace_weak_stationarity_of_sign_free_bounds` with:
* composed measurability of `T_* J n t (Z J n t)` replaced by
  `AEStronglyMeasurable (T_* J n)`,
* the combined energy cap `M₀` replaced by separate upper bounds `R₀, L₀`,
* the three-component pairing decomposition `pV, pD, pR` and separate errors
  replaced by a single total pairing comparison with error `η J + r J n`. -/
theorem graphJoinScaleFace_weak_stationarity_of_total_pairing
    {outer : ℝ} {p m : Measure ↥(Carrier outer)}
    {D : Set ↥(Carrier outer)} (hD : MeasurableSet D)
    {k mom : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {δ c : ℝ}
    {ψ : ResolvedRayPhase Space → ℝ}
    {eP eM : ↥(Carrier outer) → Fin 12 → ℝ}
    (heP : Measurable eP) (heM : Measurable eM)
    {uP uM : (Fin 12 → ℝ) → ℝ}
    (hA : Continuous (fun z : (Fin 12 → ℝ) × ℝ ↦
      graphJoinScaleFaceField k mom Ω δ c ψ z.1 z.2))
    (huP : AEMeasurable uP ((p.restrict D).map eP))
    (huM : AEMeasurable uM ((m.restrict D).map eM))
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {zP zM : ℕ → FT → ℂ}
    (hpairP : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing B χ ρ q (phase n) (H n) (N n) (zP n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂p)))
    (hpairM : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing B χ ρ q (phase n) (H n) (N n) (zM n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂m)))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hrows : ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      let A := graphJoinScaleFaceField k mom Ω δ c ψ
      let FP := fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x
      let FM := fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x
      ∃ (qP qM : ℕ → WeylTestAmbient → ℝ) (MP MM : ↥(Carrier outer) → ℝ)
        (Vrow driftRow rootRow : ℕ → ℕ → ℝ)
        (aJ bJ hJ : ℕ → ℕ → ℝ) (Hloc : ℕ → ℕ → ℝ → ℝ)
        (Z : ℕ → ℕ → ℝ → E)
        (Tedge Ttop Tdef Trapid : ℕ → ℕ → ℝ → E →L[ℂ] E)
        (α Atop Ctop Crap Drap Ramp Lslab : ℕ → ℝ) (R₀ L₀ : ℝ)
        (εEdge εDef Brad η : ℕ → ℝ) (r : ℕ → ℕ → ℝ),
        let edgeRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tedge J n t (Z J n t)⟫_ℂ).re
        let topRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Ttop J n t (Z J n t)⟫_ℂ).re
        let defectRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tdef J n t (Z J n t)⟫_ℂ).re
        let rapidRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Trapid J n t (Z J n t)⟫_ℂ).re
        (∀ J, ContDiff ℝ ∞ (qP J) ∧ ContDiff ℝ ∞ (qM J)) ∧
        Integrable MP p ∧ Integrable MM m ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂p, ‖qP J x‖ ≤ MP x) ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂m, ‖qM J x‖ ≤ MM x) ∧
        (∀ᵐ x : Carrier outer ∂p,
          Tendsto (fun J ↦ qP J x) atTop (𝓝 (D.indicator (FP ∘ eP) x))) ∧
        (∀ᵐ x : Carrier outer ∂m,
          Tendsto (fun J ↦ qM J x) atTop (𝓝 (D.indicator (FM ∘ eM) x))) ∧
        (∀ J, ∀ᶠ n in atTop,
          Vrow J n + driftRow J n + rootRow J n + rapidRow J n +
            (edgeRow J n + topRow J n + defectRow J n) = 0) ∧
        (∀ J n, aJ J n ≤ bJ J n) ∧
        (∀ J n, bJ J n - aJ J n ≤ Lslab J) ∧
        (∀ J, Ramp J ≤ R₀) ∧ (∀ J, Lslab J ≤ L₀) ∧
        (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
        (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
        (∀ J, 0 < α J) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → 0 < Hloc J n t ∧ Hloc J n t ≤ hJ J n) ∧
        (∀ J n, AEStronglyMeasurable (Z J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Z J n t‖ ≤ Ramp J) ∧
        (∀ J n, AEStronglyMeasurable (Tedge J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (Ttop J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (Tdef J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (Trapid J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        Tendsto εEdge atTop (𝓝 0) ∧ Tendsto εDef atTop (𝓝 0) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tedge J n t‖ ≤ εEdge n) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tdef J n t‖ ≤ εDef n) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
          ‖Ttop J n t‖ ≤ Atop J * (Real.log (1 / Hloc J n t) / α J)⁻¹ +
            Ctop J * Hloc J n t ^ (1 - 1 / 100 : ℝ)) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
          ‖Trapid J n t‖ ≤ Brad J + Crap J * hJ J n ^ (1 - 1 / 100 : ℝ) +
            Drap J * hJ J n ^ (1 - 2 / 100 : ℝ)) ∧
        Tendsto Brad atTop (𝓝 0) ∧
        Tendsto η atTop (𝓝 0) ∧
        (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧
        (∀ J, ∀ᶠ n in atTop,
          |(graphJoinEvaluatedRadianPairing B χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
            graphJoinEvaluatedRadianPairing B χ ρ (qM J) (phase n) (H n) (N n) (zM n)) -
            (Vrow J n + driftRow J n + rootRow J n)| ≤ η J + r J n)) :
    ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).2 * f x ∂(p.restrict D).map eP) +
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).2 * f x ∂(m.restrict D).map eM) = 0 := by
  refine graphJoinScaleFace_weak_stationarity_of_sign_free_bounds (E := E) hD heP heM hA huP huM
    hpairP hpairM fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap, Ramp, Lslab, R₀, L₀,
    εEdge, εDef, Brad, η, r,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hL, hRle, hLle, hh, hh₀, hh₁,
    hα, hHloc, hZm, hZR, hTedge, hTtop, hTdef, hTrapid, hεEdge, hεDef,
    hBedge, hBdef, hBtop, hBrap, hBrad, hη, hr, hcmp⟩ := hrows f hf
  obtain ⟨pV, pD, pR, ηV, ηD, ηR, rV, rD, rR,
    hηV, hηD, hηR, hrV, hrD, hrR, hdecomp, hcmpV, hcmpD, hcmpR⟩ :=
    graphJoin_pairing_components_of_total hη hr hcmp
  refine ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap,
    fun J ↦ max (Ramp J) 0, Lslab, max R₀ 0 ^ 2 * max L₀ 0,
    εEdge, εDef, Brad, ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hL,
    graphJoin_uniform_energy_cap_of_signed_bounds hRle
      (fun J ↦ (sub_nonneg.mpr (hab J 0)).trans (hL J 0)) hLle,
    hh, hh₀, hh₁, hα, hHloc, hZm,
    fun J n t ht ↦ (hZR J n t ht).trans (le_max_left _ _),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTedge J n) (hZm J n),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTtop J n) (hZm J n),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTdef J n) (hZm J n),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTrapid J n) (hZm J n),
    hεEdge, hεDef, hBedge, hBdef, hBtop, hBrap, hBrad,
    hηV, hηD, hηR, hrV, hrD, hrR, hdecomp, hcmpV, hcmpD, hcmpR⟩

/-- Specialization of `graphJoinScaleFace_weak_stationarity_of_total_pairing` to the physical rows
of an actual `GraphJoinFailureSequence` (Proposition 8.6). -/
theorem GraphJoinFailureSequence.scaleFace_weak_stationarity_of_total_pairing
    {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
    {D : Set ↥(Carrier outer)} (hD : MeasurableSet D)
    {k mom : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {c : ℝ}
    {ψ : ResolvedRayPhase Space → ℝ}
    {eP eM : ↥(Carrier outer) → Fin 12 → ℝ}
    (heP : Measurable eP) (heM : Measurable eM)
    {uP uM : (Fin 12 → ℝ) → ℝ}
    (hA : Continuous (fun z : (Fin 12 → ℝ) × ℝ ↦
      graphJoinScaleFaceField k mom Ω δ c ψ z.1 z.2))
    (huP : AEMeasurable uP ((S.μPlus.restrict D).map eP))
    (huM : AEMeasurable uM ((S.μMinus.restrict D).map eM))
    {χ ρ : Space → ℝ} {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {zP zM : ℕ → FT → ℂ}
    (hpairP : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zP n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂S.μPlus)))
    (hpairM : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zM n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂S.μMinus)))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hrows : ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      let A := graphJoinScaleFaceField k mom Ω δ c ψ
      let FP := fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x
      let FM := fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x
      ∃ (qP qM : ℕ → WeylTestAmbient → ℝ) (MP MM : ↥(Carrier outer) → ℝ)
        (sym symt : ℕ → ℕ → ℝ → Space → Space → ℂ)
        (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → SchwartzMap Space ℂ)
        (aJ bJ hJ : ℕ → ℕ → ℝ) (Hloc : ℕ → ℕ → ℝ → ℝ)
        (Z : ℕ → ℕ → ℝ → E)
        (Tedge Ttop Tdef Trapid : ℕ → ℕ → ℝ → E →L[ℂ] E)
        (α Atop Ctop Crap Drap Ramp Lslab : ℕ → ℝ) (R₀ L₀ : ℝ)
        (εEdge εDef Brad η : ℕ → ℝ) (r : ℕ → ℕ → ℝ),
        let Vrow J n := graphJoinPhysicalPrincipalRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.k (S.σ n)) δ (symt J n)
        let driftRow J n := graphJoinPhysicalDriftRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.k (S.σ n)) δ (sym J n)
        let rootRow J n := graphJoinPhysicalRootRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.k (S.σ n)) δ (sym J n)
        let rapidRow J n := graphJoinPhysicalRapidRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.rapidPotential (S.σ n)) (S.k (S.σ n)) δ (sym J n)
        let lowerRow J n := graphJoinPhysicalLowerRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.rapidPotential (S.σ n)) (S.slowPotential (S.σ n))
          (S.k (S.σ n)) δ S.cStar (b₁ n) (sym J n)
        let edgeRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tedge J n t (Z J n t)⟫_ℂ).re
        let topRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Ttop J n t (Z J n t)⟫_ℂ).re
        let defectRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tdef J n t (Z J n t)⟫_ℂ).re
        let rapidOp J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Trapid J n t (Z J n t)⟫_ℂ).re
        (∀ J, ContDiff ℝ ∞ (qP J) ∧ ContDiff ℝ ∞ (qM J)) ∧
        Integrable MP S.μPlus ∧ Integrable MM S.μMinus ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂S.μPlus, ‖qP J x‖ ≤ MP x) ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂S.μMinus, ‖qM J x‖ ≤ MM x) ∧
        (∀ᵐ x : Carrier outer ∂S.μPlus,
          Tendsto (fun J ↦ qP J x) atTop (𝓝 (D.indicator (FP ∘ eP) x))) ∧
        (∀ᵐ x : Carrier outer ∂S.μMinus,
          Tendsto (fun J ↦ qM J x) atTop (𝓝 (D.indicator (FM ∘ eM) x))) ∧
        (∀ J, ∀ᶠ n in atTop,
          Vrow J n + driftRow J n + rootRow J n + rapidRow J n + lowerRow J n = 0) ∧
        (∀ J, ∀ᶠ n in atTop,
          edgeRow J n + topRow J n + defectRow J n = lowerRow J n) ∧
        (∀ J, ∀ᶠ n in atTop, rapidRow J n = rapidOp J n) ∧
        (∀ J n, aJ J n ≤ bJ J n) ∧
        (∀ J n, bJ J n - aJ J n ≤ Lslab J) ∧
        (∀ J, Ramp J ≤ R₀) ∧ (∀ J, Lslab J ≤ L₀) ∧
        (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
        (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
        (∀ J, 0 < α J) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → 0 < Hloc J n t ∧ Hloc J n t ≤ hJ J n) ∧
        (∀ J n, AEStronglyMeasurable (Z J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Z J n t‖ ≤ Ramp J) ∧
        (∀ J n, AEStronglyMeasurable (Tedge J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (Ttop J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (Tdef J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (Trapid J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        Tendsto εEdge atTop (𝓝 0) ∧ Tendsto εDef atTop (𝓝 0) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tedge J n t‖ ≤ εEdge n) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tdef J n t‖ ≤ εDef n) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
          ‖Ttop J n t‖ ≤ Atop J * (Real.log (1 / Hloc J n t) / α J)⁻¹ +
            Ctop J * Hloc J n t ^ (1 - 1 / 100 : ℝ)) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
          ‖Trapid J n t‖ ≤ Brad J + Crap J * hJ J n ^ (1 - 1 / 100 : ℝ) +
            Drap J * hJ J n ^ (1 - 2 / 100 : ℝ)) ∧
        Tendsto Brad atTop (𝓝 0) ∧
        Tendsto η atTop (𝓝 0) ∧
        (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧
        (∀ J, ∀ᶠ n in atTop,
          |(graphJoinEvaluatedRadianPairing Bcomp χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
            graphJoinEvaluatedRadianPairing Bcomp χ ρ (qM J) (phase n) (H n) (N n) (zM n)) -
            (Vrow J n + driftRow J n + rootRow J n)| ≤ η J + r J n)) :
    ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).2 * f x ∂(S.μPlus.restrict D).map eP) +
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).2 * f x ∂(S.μMinus.restrict D).map eM) = 0 := by
  refine S.scaleFace_weak_stationarity_of_sign_free_bounds (E := E) hD heP heM hA huP huM
    hpairP hpairM fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, sym, symt, b₁, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap, Ramp, Lslab, R₀, L₀,
    εEdge, εDef, Brad, η, r,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hsplit, hrapEq, hab, hL, hRle, hLle,
    hh, hh₀, hh₁, hα, hHloc, hZm, hZR, hTedge, hTtop, hTdef, hTrapid,
    hεEdge, hεDef, hBedge, hBdef, hBtop, hBrap, hBrad, hη, hr, hcmp⟩ := hrows f hf
  obtain ⟨pV, pD, pR, ηV, ηD, ηR, rV, rD, rR,
    hηV, hηD, hηR, hrV, hrD, hrR, hdecomp, hcmpV, hcmpD, hcmpR⟩ :=
    graphJoin_pairing_components_of_total hη hr hcmp
  refine ⟨qP, qM, MP, MM, sym, symt, b₁, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap,
    fun J ↦ max (Ramp J) 0, Lslab, max R₀ 0 ^ 2 * max L₀ 0,
    εEdge, εDef, Brad, ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hsplit, hrapEq, hab, hL,
    graphJoin_uniform_energy_cap_of_signed_bounds hRle
      (fun J ↦ (sub_nonneg.mpr (hab J 0)).trans (hL J 0)) hLle,
    hh, hh₀, hh₁, hα, hHloc, hZm,
    fun J n t ht ↦ (hZR J n t ht).trans (le_max_left _ _),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTedge J n) (hZm J n),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTtop J n) (hZm J n),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTdef J n) (hZm J n),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTrapid J n) (hZm J n),
    hεEdge, hεDef, hBedge, hBdef, hBtop, hBrap, hBrad,
    hηV, hηD, hηR, hrV, hrD, hrR, hdecomp, hcmpV, hcmpD, hcmpR⟩

/-- Assemble a `GraphJoinRayTube` on the finite-scale face neighbourhood `D` (Section 8.9),
restating `graphJoinScaleFaceTube_of_sign_free_bounds` with operator-level `AEStronglyMeasurable`,
separate slab amplitude/length caps `R₀, L₀`, and a single total radian-pairing comparison. -/
theorem graphJoinScaleFaceTube_of_total_pairing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {outer : ℝ} {p m : Measure ↥(Carrier outer)}
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space} (p₀ : P)
    {Ω : ℝ × ℝ} {δ c c₀ C₀ : ℝ}
    {x₀ : ↥(Carrier outer)} (hx₀ : 0 < x₀.val.2.2.2.2)
    (hphase : ∀ x : ↥(Carrier outer), graphJoinChartPhase x.val.1 ∈ torusPhaseSet)
    (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B)
    (hΩ : Ω.1 ≠ 0) (hδ : 0 ≤ 1 + δ) (hc : 0 < 2 * c + 1) (hcoeff : 0 < 2 * c - δ)
    (hpos_b : ∀ q ∈ torusPhaseSet ×ˢ
        (closedBall (0 : Space) (outer + 1) ×ˢ
          (Icc ((x₀.val.2.2.2.2 / 2) / (1 + x₀.val.2.2.2.2 / 2)) 1 ×ˢ
            Metric.sphere (0 : Space) 1)),
      0 < ⟪b (p₀, q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ)
    {S : Set (TorusRayPhase Space)}
    (hS : ∀ q ∈ torusPhaseSet ×ˢ
        (closedBall (0 : Space) (outer + 1) ×ˢ
          (Icc ((x₀.val.2.2.2.2 / 2) / (1 + x₀.val.2.2.2.2 / 2)) 1 ×ˢ
            Metric.sphere (0 : Space) 1)),
      ∀ l > 0, resolvedRayBlowDown
        (highRayWithMagnitude (graphJoinLimitMagnitude b p₀) q l) ∈ S)
    (geo : torusBandPathGeometry S (graphJoinLimitMagnitude b p₀)
      (torusRayVelocity (graphJoinLimitMagnitude b p₀) (graphJoinLimitMomentum B p₀) Ω δ)
      (10 / (x₀.val.2.2.2.2 / 2)))
    (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀)
    (hlight : ∀ (y : ℝ → TorusRayPhase Space) (s t σ : ℝ), s ≠ t →
      (σ = 1 ∨ σ = -1) → MapsTo y (uIcc s t) S →
      AbsolutelyContinuousOnInterval y s t →
      (∀ᵐ u ∂volume.restrict (uIcc s t),
        HasDerivAt y (torusRayVelocity (graphJoinLimitMagnitude b p₀)
          (graphJoinLimitMomentum B p₀) Ω δ (y u) σ) u) →
      Nonempty (HighPhysicalNullArc (fun u ↦ graphJoinLimitMagnitude b p₀ (y u))
        s t σ δ c₀ C₀))
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {zP zM : ℕ → FT → ℂ}
    (hpairP : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zP n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂p)))
    (hpairM : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zM n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂m)))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    let l₀ := x₀.val.2.2.2.2 / 2
    let D : Set ↥(Carrier outer) := {x | l₀ / (1 + l₀) < x.val.2.2.2.2}
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum B p₀
    let d : ResolvedRayPhase Space → ℝ := fun q ↦ highCompactRadius q - 10 / 11
    let K₀ : Set (ResolvedRayPhase Space) :=
      torusPhaseSet ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
        (Icc (l₀ / (1 + l₀)) 1 ×ˢ Metric.sphere (0 : Space) 1))
    let K : Set (Fin 12 → ℝ) := graphJoinScaleFaceEquiv '' signLiftStateSet d K₀
    let eP : ↥(Carrier outer) → Fin 12 → ℝ :=
      fun x ↦ graphJoinScaleFaceEquiv (signLiftGraph d true (graphJoinCarrierChart x.val))
    let eM : ↥(Carrier outer) → Fin 12 → ℝ :=
      fun x ↦ graphJoinScaleFaceEquiv (signLiftGraph d false (graphJoinCarrierChart x.val))
    (∀ᵐ x ∂(p.restrict D + m.restrict D), ‖x.val.2.2.1‖ = 1) →
    ∃ ψ : ResolvedRayPhase Space → ℝ, Continuous ψ ∧ (∀ q ∈ K₀, ψ q = 1) ∧
      ∀ (Craw : Set ((Fin 12 → ℝ) × ℝ)) (uP uM : (Fin 12 → ℝ) → ℝ),
        Craw ⊆ K ×ˢ Icc (-1 : ℝ) 1 →
        (∀ x v, (x, v) ∈ Craw → (10 : ℝ) / 11 < x 7 →
          (0 < x 11 → v = 1) ∧ (x 11 < 0 → v = -1)) →
        AEMeasurable uP ((p.restrict D).map eP) →
        AEMeasurable uM ((m.restrict D).map eM) →
        (∀ᵐ x ∂(p.restrict D).map eP,
          x ∈ K ∧ uP x ∈ controlInterval (closure Craw) x) →
        (∀ᵐ x ∂(m.restrict D).map eM,
          x ∈ K ∧ uM x ∈ controlInterval (closure Craw) x) →
        Continuous (fun z : (Fin 12 → ℝ) × ℝ ↦
          graphJoinScaleFaceField k mom Ω δ c ψ z.1 z.2) →
        (∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
          let A := graphJoinScaleFaceField k mom Ω δ c ψ
          let FP := fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x
          let FM := fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x
          ∃ (qP qM : ℕ → WeylTestAmbient → ℝ) (MP MM : ↥(Carrier outer) → ℝ)
            (Vrow driftRow rootRow : ℕ → ℕ → ℝ)
            (aJ bJ hJ : ℕ → ℕ → ℝ) (Hloc : ℕ → ℕ → ℝ → ℝ)
            (Z : ℕ → ℕ → ℝ → E)
            (Tedge Ttop Tdef Trapid : ℕ → ℕ → ℝ → E →L[ℂ] E)
            (α Atop Ctop Crap Drap Ramp Lslab : ℕ → ℝ) (R₀ L₀ : ℝ)
            (εEdge εDef Brad η : ℕ → ℝ) (r : ℕ → ℕ → ℝ),
            let edgeRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tedge J n t (Z J n t)⟫_ℂ).re
            let topRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Ttop J n t (Z J n t)⟫_ℂ).re
            let defectRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tdef J n t (Z J n t)⟫_ℂ).re
            let rapidRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Trapid J n t (Z J n t)⟫_ℂ).re
            (∀ J, ContDiff ℝ ∞ (qP J) ∧ ContDiff ℝ ∞ (qM J)) ∧
            Integrable MP p ∧ Integrable MM m ∧
            (∀ J, ∀ᵐ x : Carrier outer ∂p, ‖qP J x‖ ≤ MP x) ∧
            (∀ J, ∀ᵐ x : Carrier outer ∂m, ‖qM J x‖ ≤ MM x) ∧
            (∀ᵐ x : Carrier outer ∂p,
              Tendsto (fun J ↦ qP J x) atTop (𝓝 (D.indicator (FP ∘ eP) x))) ∧
            (∀ᵐ x : Carrier outer ∂m,
              Tendsto (fun J ↦ qM J x) atTop (𝓝 (D.indicator (FM ∘ eM) x))) ∧
            (∀ J, ∀ᶠ n in atTop,
              Vrow J n + driftRow J n + rootRow J n + rapidRow J n +
                (edgeRow J n + topRow J n + defectRow J n) = 0) ∧
            (∀ J n, aJ J n ≤ bJ J n) ∧
            (∀ J n, bJ J n - aJ J n ≤ Lslab J) ∧
            (∀ J, Ramp J ≤ R₀) ∧ (∀ J, Lslab J ≤ L₀) ∧
            (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
            (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
            (∀ J, 0 < α J) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → 0 < Hloc J n t ∧ Hloc J n t ≤ hJ J n) ∧
            (∀ J n, AEStronglyMeasurable (Z J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Z J n t‖ ≤ Ramp J) ∧
            (∀ J n, AEStronglyMeasurable (Tedge J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n, AEStronglyMeasurable (Ttop J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n, AEStronglyMeasurable (Tdef J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n, AEStronglyMeasurable (Trapid J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            Tendsto εEdge atTop (𝓝 0) ∧ Tendsto εDef atTop (𝓝 0) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tedge J n t‖ ≤ εEdge n) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tdef J n t‖ ≤ εDef n) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
              ‖Ttop J n t‖ ≤ Atop J * (Real.log (1 / Hloc J n t) / α J)⁻¹ +
                Ctop J * Hloc J n t ^ (1 - 1 / 100 : ℝ)) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
              ‖Trapid J n t‖ ≤ Brad J + Crap J * hJ J n ^ (1 - 1 / 100 : ℝ) +
                Drap J * hJ J n ^ (1 - 2 / 100 : ℝ)) ∧
            Tendsto Brad atTop (𝓝 0) ∧
            Tendsto η atTop (𝓝 0) ∧
            (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧
            (∀ J, ∀ᶠ n in atTop,
              |(graphJoinEvaluatedRadianPairing Bcomp χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
                graphJoinEvaluatedRadianPairing Bcomp χ ρ (qM J) (phase n) (H n) (N n) (zM n)) -
                (Vrow J n + driftRow J n + rootRow J n)| ≤ η J + r J n)) →
        D ∈ 𝓝[graphJoinFaceSet outer] x₀ ∧ Nonempty (GraphJoinRayTube outer p m D) := by
  intro l₀ D k mom d K₀ K eP eM hunit
  obtain ⟨ψ, hψ_cont, hψ_K₀, hbuild⟩ :=
    graphJoinScaleFaceTube_of_sign_free_bounds (E := E) p₀ hx₀ hphase hb hB hΩ hδ hc hcoeff
      hpos_b hS geo hc₀ hcC hlight hpairP hpairM hunit
  refine ⟨ψ, hψ_cont, hψ_K₀, fun Craw uP uM hsub hsign huP huM hP hM hA hrows ↦ ?_⟩
  refine hbuild Craw uP uM hsub hsign huP huM hP hM hA fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap, Ramp, Lslab, R₀, L₀,
    εEdge, εDef, Brad, η, r,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hL, hRle, hLle, hh, hh₀, hh₁,
    hα, hHloc, hZm, hZR, hTedge, hTtop, hTdef, hTrapid, hεEdge, hεDef,
    hBedge, hBdef, hBtop, hBrap, hBrad, hη, hr, hcmp⟩ := hrows f hf
  obtain ⟨pV, pD, pR, ηV, ηD, ηR, rV, rD, rR,
    hηV, hηD, hηR, hrV, hrD, hrR, hdecomp, hcmpV, hcmpD, hcmpR⟩ :=
    graphJoin_pairing_components_of_total hη hr hcmp
  refine ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap,
    fun J ↦ max (Ramp J) 0, Lslab, max R₀ 0 ^ 2 * max L₀ 0,
    εEdge, εDef, Brad, ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hL,
    graphJoin_uniform_energy_cap_of_signed_bounds hRle
      (fun J ↦ (sub_nonneg.mpr (hab J 0)).trans (hL J 0)) hLle,
    hh, hh₀, hh₁, hα, hHloc, hZm,
    fun J n t ht ↦ (hZR J n t ht).trans (le_max_left _ _),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTedge J n) (hZm J n),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTtop J n) (hZm J n),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTdef J n) (hZm J n),
    fun J n ↦ graphJoin_aestronglyMeasurable_clm_apply_of_aestronglyMeasurable
      (hTrapid J n) (hZm J n),
    hεEdge, hεDef, hBedge, hBdef, hBtop, hBrap, hBrad,
    hηV, hηD, hηR, hrV, hrD, hrR, hdecomp, hcmpV, hcmpD, hcmpR⟩

end DischargedStationarityFurtherNext

end NLW
