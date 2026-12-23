module

public import NLW.Acoustic.GraphJoinScaleRowLimitsNext

/-! # Sign-free and measurability helpers for finite-scale row limits

Sections 8.9 and 8.11. `GraphJoinScaleRowLimitsNext` discharged `MemLp`, the uniform `L²` slab
energy cap, the vanishing rapid leading product, and the combined radian-pairing comparison from
`GraphJoinScaleRowLimits`.

This module discharges the next directly removable inputs from
`GraphJoinScaleRowLimitsNext`:

* `graphJoin_tendsto_max_zero`: preserves convergence to `0` after truncating
  a sequence below at `0`.
* `graphJoin_nonneg_of_bound_on_nonempty_Ioc`: derives `0 ≤ ε n` from a norm
  bound on any nonempty slab `Ioc (a n) (b n)`.
* `graphJoin_aestronglyMeasurable_clm_apply`: derives `AEStronglyMeasurable`
  for `fun t ↦ T t (Z t)` from `ContinuousOn T (Ioc a b)` and
  `AEStronglyMeasurable Z (volume.restrict (Ioc a b))`.
* `graphJoin_slab_operator_bound_top_max` and
  `graphJoin_slab_operator_bound_rapid_max`: replace the moving-top and rapid
  operator-bound coefficients by their nonnegative parts `max · 0`.
* `graphJoin_uniform_energy_cap_of_bounds`: deduces the uniform energy cap
  `Ramp J ^ 2 * Lslab J ≤ R₀ ^ 2 * L₀` from separate uniform bounds on the
  slab amplitude and slab length.
* `graphJoin_integrable_dom_of_uniform_bound`: builds an integrable dominating
  function from a uniform `a.e.` norm cap on a finite measure.
* `graphJoinScaleFace_weak_stationarity_of_sign_free_bounds`,
  `GraphJoinFailureSequence.scaleFace_weak_stationarity_of_sign_free_bounds`, and
  `graphJoinScaleFaceTube_of_sign_free_bounds`: restatements of the three main
  theorems of `GraphJoinScaleRowLimitsNext` with the redundant nonnegativity
  hypotheses on `Lslab`, `εEdge`, `εDef`, `Atop`, `Ctop`, `Brad`, `Crap`, and
  `Drap` removed.

The remaining hypotheses are the approximating test family `qP, qM`, the exact
finite-scale row balance, the pointwise slab amplitude and length bounds with
uniform energy cap, the measurability and operator-norm bounds on the slab
terms, and the separate principal, drift, and root pairing comparisons.
-/

public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology NNReal InnerProductSpace ComplexConjugate

namespace NLW

local notation "FT" => ℝ × Space
local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)

section RowLimitSignFreeHelpers

/-- Truncating a sequence converging to `0` below at `0` preserves convergence
to `0`. -/
theorem graphJoin_tendsto_max_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n ↦ max (f n) 0) atTop (𝓝 0) := by
  simpa only [max_self] using hf.max (tendsto_const_nhds (x := (0 : ℝ)))

/-- Any upper bound on a norm over a nonempty interval `Ioc (a n) (b n)` is
nonnegative. -/
theorem graphJoin_nonneg_of_bound_on_nonempty_Ioc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b ε : ℕ → ℝ} {T : ℕ → ℝ → E →L[ℂ] E}
    (hab : ∀ n, a n < b n)
    (hbound : ∀ n t, t ∈ Ioc (a n) (b n) → ‖T n t‖ ≤ ε n) :
    ∀ n, 0 ≤ ε n := fun n ↦
  (norm_nonneg (T n (b n))).trans (hbound n (b n) ⟨hab n, le_rfl⟩)

/-- Applying a family of continuous linear maps that is continuous on
`Ioc a b` to an `AEStronglyMeasurable` vector function preserves
`AEStronglyMeasurable` on `Ioc a b`. -/
theorem graphJoin_aestronglyMeasurable_clm_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} {Z : ℝ → E} {T : ℝ → E →L[ℂ] E}
    (hT : ContinuousOn T (Ioc a b))
    (hZ : AEStronglyMeasurable Z (volume.restrict (Ioc a b))) :
    AEStronglyMeasurable (fun t ↦ T t (Z t)) (volume.restrict (Ioc a b)) :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((hT.aestronglyMeasurable measurableSet_Ioc).prodMk hZ)

/-- Replacing `Atop` and `Ctop` by their nonnegative parts preserves the
moving-top slab operator-norm bound whenever `0 < α J` and
`0 < Hloc J n t ≤ hJ J n < 1` on `Ioc (aJ J n) (bJ J n)`. -/
theorem graphJoin_slab_operator_bound_top_max
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {aJ bJ hJ : ℕ → ℕ → ℝ} {Hloc : ℕ → ℕ → ℝ → ℝ}
    {Ttop : ℕ → ℕ → ℝ → E →L[ℂ] E}
    {α Atop Ctop : ℕ → ℝ}
    (hα : ∀ J, 0 < α J)
    (hh₁ : ∀ J n, hJ J n < 1)
    (hHloc : ∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → 0 < Hloc J n t ∧ Hloc J n t ≤ hJ J n)
    (hBtop : ∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
      ‖Ttop J n t‖ ≤ Atop J * (Real.log (1 / Hloc J n t) / α J)⁻¹ +
        Ctop J * Hloc J n t ^ (1 - 1 / 100 : ℝ)) :
    ∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
      ‖Ttop J n t‖ ≤ max (Atop J) 0 * (Real.log (1 / Hloc J n t) / α J)⁻¹ +
        max (Ctop J) 0 * Hloc J n t ^ (1 - 1 / 100 : ℝ) := by
  intro J n t ht
  have hpos : 0 < Hloc J n t := (hHloc J n t ht).1
  have hle1 : Hloc J n t ≤ 1 := (hHloc J n t ht).2.trans (hh₁ J n).le
  have hlog_nonneg : 0 ≤ (Real.log (1 / Hloc J n t) / α J)⁻¹ :=
    inv_nonneg.mpr (div_nonneg (Real.log_nonneg (one_le_one_div hpos hle1)) (hα J).le)
  have hpow_nonneg : 0 ≤ Hloc J n t ^ (1 - 1 / 100 : ℝ) :=
    Real.rpow_nonneg hpos.le _
  exact (hBtop J n t ht).trans
    (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nonneg)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nonneg))

/-- Replacing `Brad`, `Crap`, and `Drap` by their nonnegative parts preserves
the rapid slab operator-norm bound whenever `0 < hJ J n`. -/
theorem graphJoin_slab_operator_bound_rapid_max
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {aJ bJ hJ : ℕ → ℕ → ℝ} {Trapid : ℕ → ℕ → ℝ → E →L[ℂ] E}
    {Brad Crap Drap : ℕ → ℝ}
    (hh₀ : ∀ J n, 0 < hJ J n)
    (hBrap : ∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
      ‖Trapid J n t‖ ≤ Brad J + Crap J * hJ J n ^ (1 - 1 / 100 : ℝ) +
        Drap J * hJ J n ^ (1 - 2 / 100 : ℝ)) :
    ∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
      ‖Trapid J n t‖ ≤ max (Brad J) 0 + max (Crap J) 0 * hJ J n ^ (1 - 1 / 100 : ℝ) +
        max (Drap J) 0 * hJ J n ^ (1 - 2 / 100 : ℝ) := by
  intro J n t ht
  have hp1 : 0 ≤ hJ J n ^ (1 - 1 / 100 : ℝ) := Real.rpow_nonneg (hh₀ J n).le _
  have hp2 : 0 ≤ hJ J n ^ (1 - 2 / 100 : ℝ) := Real.rpow_nonneg (hh₀ J n).le _
  exact (hBrap J n t ht).trans
    (add_le_add
      (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) hp1))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp2))

/-- Uniform slab-energy cap deduced from separate uniform bounds on the
amplitude cap `Ramp J` and the slab-length cap `Lslab J`. -/
theorem graphJoin_uniform_energy_cap_of_bounds
    {Ramp Lslab : ℕ → ℝ} {R₀ L₀ : ℝ}
    (hR₀ : ∀ J, 0 ≤ Ramp J) (hRle : ∀ J, Ramp J ≤ R₀)
    (hL₀ : ∀ J, 0 ≤ Lslab J) (hLle : ∀ J, Lslab J ≤ L₀) :
    ∀ J, Ramp J ^ 2 * Lslab J ≤ R₀ ^ 2 * L₀ := fun J ↦
  mul_le_mul (pow_le_pow_left₀ (hR₀ J) (hRle J) 2) (hLle J) (hL₀ J) (sq_nonneg R₀)

/-- On a finite measure, a uniform `a.e.` norm cap produces an integrable
dominating function. -/
theorem graphJoin_integrable_dom_of_uniform_bound
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ]
    {q : ℕ → α → E} {C : ℝ}
    (hC : ∀ J, ∀ᵐ x ∂μ, ‖q J x‖ ≤ C) :
    ∃ M : α → ℝ, Integrable M μ ∧ ∀ J, ∀ᵐ x ∂μ, ‖q J x‖ ≤ M x :=
  ⟨fun _ ↦ C, integrable_const C, hC⟩

end RowLimitSignFreeHelpers

section DischargedStationarityFurther

/-- Localized weak stationarity on the finite-scale face ((8.13) at `k = ∞`, for step 3 of the proof
of Proposition 8.1), restating `graphJoinScaleFace_weak_stationarity_of_component_bounds` with the
redundant nonnegativity hypotheses on `Lslab`, `εEdge`, `εDef`, `Atop`, `Ctop`, `Brad`, `Crap`, and
`Drap` removed. -/
theorem graphJoinScaleFace_weak_stationarity_of_sign_free_bounds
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
        (Vrow driftRow rootRow pV pD pR : ℕ → ℕ → ℝ)
        (aJ bJ hJ : ℕ → ℕ → ℝ) (Hloc : ℕ → ℕ → ℝ → ℝ)
        (Z : ℕ → ℕ → ℝ → E)
        (Tedge Ttop Tdef Trapid : ℕ → ℕ → ℝ → E →L[ℂ] E)
        (α Atop Ctop Crap Drap Ramp Lslab : ℕ → ℝ) (M₀ : ℝ)
        (εEdge εDef Brad ηV ηD ηR : ℕ → ℝ) (rV rD rR : ℕ → ℕ → ℝ),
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
        (∀ J, Ramp J ^ 2 * Lslab J ≤ M₀) ∧
        (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
        (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
        (∀ J, 0 < α J) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → 0 < Hloc J n t ∧ Hloc J n t ≤ hJ J n) ∧
        (∀ J n, AEStronglyMeasurable (Z J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Z J n t‖ ≤ Ramp J) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Tedge J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Ttop J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Tdef J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Trapid J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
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
        Tendsto ηV atTop (𝓝 0) ∧ Tendsto ηD atTop (𝓝 0) ∧ Tendsto ηR atTop (𝓝 0) ∧
        (∀ J, Tendsto (rV J) atTop (𝓝 0)) ∧
        (∀ J, Tendsto (rD J) atTop (𝓝 0)) ∧
        (∀ J, Tendsto (rR J) atTop (𝓝 0)) ∧
        (∀ J, ∀ᶠ n in atTop,
          graphJoinEvaluatedRadianPairing B χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
            graphJoinEvaluatedRadianPairing B χ ρ (qM J) (phase n) (H n) (N n) (zM n) =
            pV J n + pD J n + pR J n) ∧
        (∀ J, ∀ᶠ n in atTop, |pV J n - Vrow J n| ≤ ηV J + rV J n) ∧
        (∀ J, ∀ᶠ n in atTop, |pD J n - driftRow J n| ≤ ηD J + rD J n) ∧
        (∀ J, ∀ᶠ n in atTop, |pR J n - rootRow J n| ≤ ηR J + rR J n)) :
    ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).2 * f x ∂(p.restrict D).map eP) +
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).2 * f x ∂(m.restrict D).map eM) = 0 := by
  refine graphJoinScaleFace_weak_stationarity_of_component_bounds (E := E) hD heP heM hA huP huM
    hpairP hpairM fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap, Ramp, Lslab, M₀,
    εEdge, εDef, Brad, ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hL, hMcap, hh, hh₀, hh₁,
    hα, hHloc, hZm, hZR, hTedge, hTtop, hTdef, hTrapid, hεEdge, hεDef,
    hBedge, hBdef, hBtop, hBrap, hBrad, hηV, hηD, hηR, hrV, hrD, hrR,
    hdecomp, hcmpV, hcmpD, hcmpR⟩ := hrows f hf
  refine ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α,
    fun J ↦ max (Atop J) 0, fun J ↦ max (Ctop J) 0,
    fun J ↦ max (Crap J) 0, fun J ↦ max (Drap J) 0,
    Ramp, Lslab, M₀,
    fun n ↦ max (εEdge n) 0, fun n ↦ max (εDef n) 0, fun J ↦ max (Brad J) 0,
    ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hL,
    fun J ↦ (sub_nonneg.mpr (hab J 0)).trans (hL J 0),
    hMcap, hh, hh₀, hh₁, hα,
    fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _,
    fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _,
    hHloc, hZm, hZR, hTedge, hTtop, hTdef, hTrapid,
    graphJoin_tendsto_max_zero hεEdge, graphJoin_tendsto_max_zero hεDef,
    fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _,
    fun J n t ht ↦ (hBedge J n t ht).trans (le_max_left _ _),
    fun J n t ht ↦ (hBdef J n t ht).trans (le_max_left _ _),
    graphJoin_slab_operator_bound_top_max hα hh₁ hHloc hBtop,
    graphJoin_slab_operator_bound_rapid_max hh₀ hBrap,
    graphJoin_tendsto_max_zero hBrad,
    hηV, hηD, hηR, hrV, hrD, hrR, hdecomp, hcmpV, hcmpD, hcmpR⟩

/-- Specialization of `graphJoinScaleFace_weak_stationarity_of_sign_free_bounds` to the physical
rows of an actual `GraphJoinFailureSequence` ((8.13) at `k = ∞`, for step 3 of the proof of
Proposition 8.1), removing the redundant nonnegativity hypotheses on `Lslab`, `εEdge`, `εDef`,
`Atop`, `Ctop`, `Brad`, `Crap`, and `Drap`. -/
theorem GraphJoinFailureSequence.scaleFace_weak_stationarity_of_sign_free_bounds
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
        (pV pD pR : ℕ → ℕ → ℝ)
        (aJ bJ hJ : ℕ → ℕ → ℝ) (Hloc : ℕ → ℕ → ℝ → ℝ)
        (Z : ℕ → ℕ → ℝ → E)
        (Tedge Ttop Tdef Trapid : ℕ → ℕ → ℝ → E →L[ℂ] E)
        (α Atop Ctop Crap Drap Ramp Lslab : ℕ → ℝ) (M₀ : ℝ)
        (εEdge εDef Brad ηV ηD ηR : ℕ → ℝ) (rV rD rR : ℕ → ℕ → ℝ),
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
        (∀ J, Ramp J ^ 2 * Lslab J ≤ M₀) ∧
        (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
        (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
        (∀ J, 0 < α J) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → 0 < Hloc J n t ∧ Hloc J n t ≤ hJ J n) ∧
        (∀ J n, AEStronglyMeasurable (Z J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Z J n t‖ ≤ Ramp J) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Tedge J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Ttop J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Tdef J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Trapid J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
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
        Tendsto ηV atTop (𝓝 0) ∧ Tendsto ηD atTop (𝓝 0) ∧ Tendsto ηR atTop (𝓝 0) ∧
        (∀ J, Tendsto (rV J) atTop (𝓝 0)) ∧
        (∀ J, Tendsto (rD J) atTop (𝓝 0)) ∧
        (∀ J, Tendsto (rR J) atTop (𝓝 0)) ∧
        (∀ J, ∀ᶠ n in atTop,
          graphJoinEvaluatedRadianPairing Bcomp χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
            graphJoinEvaluatedRadianPairing Bcomp χ ρ (qM J) (phase n) (H n) (N n) (zM n) =
            pV J n + pD J n + pR J n) ∧
        (∀ J, ∀ᶠ n in atTop, |pV J n - Vrow J n| ≤ ηV J + rV J n) ∧
        (∀ J, ∀ᶠ n in atTop, |pD J n - driftRow J n| ≤ ηD J + rD J n) ∧
        (∀ J, ∀ᶠ n in atTop, |pR J n - rootRow J n| ≤ ηR J + rR J n)) :
    ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).2 * f x ∂(S.μPlus.restrict D).map eP) +
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).2 * f x ∂(S.μMinus.restrict D).map eM) = 0 := by
  refine S.scaleFace_weak_stationarity_of_component_bounds (E := E) hD heP heM hA huP huM
    hpairP hpairM fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, sym, symt, b₁, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap, Ramp, Lslab, M₀,
    εEdge, εDef, Brad, ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hsplit, hrapEq, hab, hL, hMcap,
    hh, hh₀, hh₁, hα, hHloc, hZm, hZR, hTedge, hTtop, hTdef, hTrapid,
    hεEdge, hεDef, hBedge, hBdef, hBtop, hBrap, hBrad, hηV, hηD, hηR, hrV, hrD, hrR,
    hdecomp, hcmpV, hcmpD, hcmpR⟩ := hrows f hf
  refine ⟨qP, qM, MP, MM, sym, symt, b₁, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α,
    fun J ↦ max (Atop J) 0, fun J ↦ max (Ctop J) 0,
    fun J ↦ max (Crap J) 0, fun J ↦ max (Drap J) 0,
    Ramp, Lslab, M₀,
    fun n ↦ max (εEdge n) 0, fun n ↦ max (εDef n) 0, fun J ↦ max (Brad J) 0,
    ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hsplit, hrapEq, hab, hL,
    fun J ↦ (sub_nonneg.mpr (hab J 0)).trans (hL J 0),
    hMcap, hh, hh₀, hh₁, hα,
    fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _,
    fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _,
    hHloc, hZm, hZR, hTedge, hTtop, hTdef, hTrapid,
    graphJoin_tendsto_max_zero hεEdge, graphJoin_tendsto_max_zero hεDef,
    fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _,
    fun J n t ht ↦ (hBedge J n t ht).trans (le_max_left _ _),
    fun J n t ht ↦ (hBdef J n t ht).trans (le_max_left _ _),
    graphJoin_slab_operator_bound_top_max hα hh₁ hHloc hBtop,
    graphJoin_slab_operator_bound_rapid_max hh₀ hBrap,
    graphJoin_tendsto_max_zero hBrad,
    hηV, hηD, hηR, hrV, hrD, hrR, hdecomp, hcmpV, hcmpD, hcmpR⟩

/-- Assemble a `GraphJoinRayTube` on the finite-scale face neighbourhood `D` (Section 8.9),
restating `graphJoinScaleFaceTube_of_component_bounds` with the redundant nonnegativity hypotheses
on `Lslab`, `εEdge`, `εDef`, `Atop`, `Ctop`, `Brad`, `Crap`, and `Drap` removed. -/
theorem graphJoinScaleFaceTube_of_sign_free_bounds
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
            (Vrow driftRow rootRow pV pD pR : ℕ → ℕ → ℝ)
            (aJ bJ hJ : ℕ → ℕ → ℝ) (Hloc : ℕ → ℕ → ℝ → ℝ)
            (Z : ℕ → ℕ → ℝ → E)
            (Tedge Ttop Tdef Trapid : ℕ → ℕ → ℝ → E →L[ℂ] E)
            (α Atop Ctop Crap Drap Ramp Lslab : ℕ → ℝ) (M₀ : ℝ)
            (εEdge εDef Brad ηV ηD ηR : ℕ → ℝ) (rV rD rR : ℕ → ℕ → ℝ),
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
            (∀ J, Ramp J ^ 2 * Lslab J ≤ M₀) ∧
            (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
            (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
            (∀ J, 0 < α J) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → 0 < Hloc J n t ∧ Hloc J n t ≤ hJ J n) ∧
            (∀ J n, AEStronglyMeasurable (Z J n) (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Z J n t‖ ≤ Ramp J) ∧
            (∀ J n, AEStronglyMeasurable (fun t ↦ Tedge J n t (Z J n t))
              (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n, AEStronglyMeasurable (fun t ↦ Ttop J n t (Z J n t))
              (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n, AEStronglyMeasurable (fun t ↦ Tdef J n t (Z J n t))
              (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n, AEStronglyMeasurable (fun t ↦ Trapid J n t (Z J n t))
              (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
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
            Tendsto ηV atTop (𝓝 0) ∧ Tendsto ηD atTop (𝓝 0) ∧ Tendsto ηR atTop (𝓝 0) ∧
            (∀ J, Tendsto (rV J) atTop (𝓝 0)) ∧
            (∀ J, Tendsto (rD J) atTop (𝓝 0)) ∧
            (∀ J, Tendsto (rR J) atTop (𝓝 0)) ∧
            (∀ J, ∀ᶠ n in atTop,
              graphJoinEvaluatedRadianPairing Bcomp χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
                graphJoinEvaluatedRadianPairing Bcomp χ ρ (qM J) (phase n) (H n) (N n) (zM n) =
                pV J n + pD J n + pR J n) ∧
            (∀ J, ∀ᶠ n in atTop, |pV J n - Vrow J n| ≤ ηV J + rV J n) ∧
            (∀ J, ∀ᶠ n in atTop, |pD J n - driftRow J n| ≤ ηD J + rD J n) ∧
            (∀ J, ∀ᶠ n in atTop, |pR J n - rootRow J n| ≤ ηR J + rR J n)) →
        D ∈ 𝓝[graphJoinFaceSet outer] x₀ ∧ Nonempty (GraphJoinRayTube outer p m D) := by
  intro l₀ D k mom d K₀ K eP eM hunit
  obtain ⟨ψ, hψ_cont, hψ_K₀, hbuild⟩ :=
    graphJoinScaleFaceTube_of_component_bounds (E := E) p₀ hx₀ hphase hb hB hΩ hδ hc hcoeff
      hpos_b hS geo hc₀ hcC hlight hpairP hpairM hunit
  refine ⟨ψ, hψ_cont, hψ_K₀, fun Craw uP uM hsub hsign huP huM hP hM hA hrows ↦ ?_⟩
  refine hbuild Craw uP uM hsub hsign huP huM hP hM hA fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap, Ramp, Lslab, M₀,
    εEdge, εDef, Brad, ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hL, hMcap, hh, hh₀, hh₁,
    hα, hHloc, hZm, hZR, hTedge, hTtop, hTdef, hTrapid, hεEdge, hεDef,
    hBedge, hBdef, hBtop, hBrap, hBrad, hηV, hηD, hηR, hrV, hrD, hrR,
    hdecomp, hcmpV, hcmpD, hcmpR⟩ := hrows f hf
  refine ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α,
    fun J ↦ max (Atop J) 0, fun J ↦ max (Ctop J) 0,
    fun J ↦ max (Crap J) 0, fun J ↦ max (Drap J) 0,
    Ramp, Lslab, M₀,
    fun n ↦ max (εEdge n) 0, fun n ↦ max (εDef n) 0, fun J ↦ max (Brad J) 0,
    ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hL,
    fun J ↦ (sub_nonneg.mpr (hab J 0)).trans (hL J 0),
    hMcap, hh, hh₀, hh₁, hα,
    fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _,
    fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _,
    hHloc, hZm, hZR, hTedge, hTtop, hTdef, hTrapid,
    graphJoin_tendsto_max_zero hεEdge, graphJoin_tendsto_max_zero hεDef,
    fun J ↦ le_max_right _ _, fun J ↦ le_max_right _ _,
    fun J n t ht ↦ (hBedge J n t ht).trans (le_max_left _ _),
    fun J n t ht ↦ (hBdef J n t ht).trans (le_max_left _ _),
    graphJoin_slab_operator_bound_top_max hα hh₁ hHloc hBtop,
    graphJoin_slab_operator_bound_rapid_max hh₀ hBrap,
    graphJoin_tendsto_max_zero hBrad,
    hηV, hηD, hηR, hrV, hrD, hrR, hdecomp, hcmpV, hcmpD, hcmpR⟩

end DischargedStationarityFurther

end NLW
