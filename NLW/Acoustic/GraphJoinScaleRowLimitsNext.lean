module

public import NLW.Acoustic.GraphJoinScaleRowLimits

/-! # Uniform slab-energy and component-comparison bounds on the finite-scale face

Sections 8.9 and 8.11. `GraphJoinScaleRowLimits` proves the moving-top, edge, defect, and rapid row
limits in `GraphJoinScaleStationarity` from slab-pairing operator bounds.

This module proves further hypotheses of the row-limit reduction, using only the
declarations of `GraphJoinScaleRowLimits`:

* `graphJoin_memLp_two_of_norm_le` and `graphJoin_slab_energy_le_of_norm_le`:
  discharge the `MemLp · 2` integrability and uniform `L²` slab-energy bound
  `∫ t in Ioc a b, ‖Z t‖ ^ 2 ≤ R ^ 2 * L` from `AEStronglyMeasurable Z`, a
  pointwise norm bound `‖Z t‖ ≤ R`, and a slab-length bound `b - a ≤ L`.
* `graphJoin_slab_pairing_re_of_uniform_bound`: discharges the real-part slab
  pairing limit directly from the pointwise norm and slab-length bounds.
* `graphJoin_operator_norm_sum_le`: combines vanishing operator-norm bounds on
  two additive slab terms into a single vanishing bound for their sum.
* `graphJoin_rapid_leading_vanishing_of_uniform_energy`: discharges
  `Tendsto (fun J ↦ Brad J * M J) atTop (𝓝 0)` from `Tendsto Brad atTop (𝓝 0)`
  and a uniform energy cap `M J ≤ M₀`.
* `graphJoin_radian_comparison_of_components`: discharges the combined
  comparison inequality between the evaluated radian pairings and
  `Vrow + driftRow + rootRow` from separate component bounds on the principal,
  drift, and root rows.
* `graphJoinScaleFace_weak_stationarity_of_component_bounds`,
  `GraphJoinFailureSequence.scaleFace_weak_stationarity_of_component_bounds`, and
  `graphJoinScaleFaceTube_of_component_bounds`: restatements of the three main
  theorems of `GraphJoinScaleRowLimits` with `MemLp`, the uniform `L²` energy
  cap, the vanishing rapid leading product, and the combined radian-row
  comparison discharged.

The remaining hypotheses are the approximating test family `qP, qM`, the exact
finite-scale row balance, the pointwise slab amplitude and length bounds, the
slab operator-norm bounds, and the separate principal, drift, and root
pairing comparisons.
-/

public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology NNReal InnerProductSpace ComplexConjugate

namespace NLW

local notation "FT" => ℝ × Space
local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)

section UniformSlabBounds

/-- A strongly measurable function bounded in norm by `R` on `Ioc a b` belongs
to `L²` on `Ioc a b`. -/
theorem graphJoin_memLp_two_of_norm_le
    {E : Type*} [NormedAddCommGroup E]
    {a b R : ℝ} {Z : ℝ → E}
    (hZ : AEStronglyMeasurable Z (volume.restrict (Ioc a b)))
    (hR : ∀ t ∈ Ioc a b, ‖Z t‖ ≤ R) :
    MemLp Z 2 (volume.restrict (Ioc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound hZ R ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hR t ht

/-- Uniform `L²` slab-energy bound from a pointwise norm cap `‖Z t‖ ≤ R` and a
slab-length bound `b - a ≤ L`. -/
theorem graphJoin_slab_energy_le_of_norm_le
    {E : Type*} [NormedAddCommGroup E]
    {a b R L : ℝ} {Z : ℝ → E}
    (hab : a ≤ b) (hL : b - a ≤ L)
    (hZ : AEStronglyMeasurable Z (volume.restrict (Ioc a b)))
    (hR : ∀ t ∈ Ioc a b, ‖Z t‖ ≤ R) :
    (∫ t in Ioc a b, ‖Z t‖ ^ 2) ≤ R ^ 2 * L := by
  have hmem : MemLp Z 2 (volume.restrict (Ioc a b)) :=
    graphJoin_memLp_two_of_norm_le hZ hR
  have hpw : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖Z t‖ ^ 2 ≤ R ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pow_le_pow_left₀ (norm_nonneg _) (hR t ht) 2
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  calc
    ∫ t in Ioc a b, ‖Z t‖ ^ 2
        ≤ ∫ _ in Ioc a b, R ^ 2 :=
      integral_mono_ae hmem.norm.integrable_sq (integrable_const (R ^ 2)) hpw
    _ = (b - a) * R ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    _ ≤ L * R ^ 2 := mul_le_mul_of_nonneg_right hL (sq_nonneg R)
    _ = R ^ 2 * L := mul_comm _ _

/-- Real-part slab pairing limit deduced directly from a pointwise norm cap on
`Z n`, a uniform slab-length bound, and a vanishing operator-norm bound. -/
theorem graphJoin_slab_pairing_re_of_uniform_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b ε : ℕ → ℝ} {R L : ℝ}
    {Z : ℕ → ℝ → E} {T : ℕ → ℝ → E →L[ℂ] E}
    (hab : ∀ n, a n ≤ b n) (hL : ∀ n, b n - a n ≤ L)
    (hZ : ∀ n, AEStronglyMeasurable (Z n) (volume.restrict (Ioc (a n) (b n))))
    (hR : ∀ n t, t ∈ Ioc (a n) (b n) → ‖Z n t‖ ≤ R)
    (hT : ∀ n, AEStronglyMeasurable (fun t ↦ T n t (Z n t)) (volume.restrict (Ioc (a n) (b n))))
    (hε : Tendsto ε atTop (𝓝 0))
    (hε₀ : ∀ n, 0 ≤ ε n)
    (hbound : ∀ n t, t ∈ Ioc (a n) (b n) → ‖T n t‖ ≤ ε n) :
    Tendsto (fun n ↦ (∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ).re) atTop (𝓝 0) :=
  graphJoin_tendsto_slab_pairing_re_of_operator_bound hab
    (fun n ↦ graphJoin_memLp_two_of_norm_le (hZ n) (hR n))
    hT
    (fun n ↦ graphJoin_slab_energy_le_of_norm_le (hab n) (hL n) (hZ n) (hR n))
    hε hε₀ hbound

/-- Combine two vanishing slab operator-norm bounds for an additive pair of
operators. -/
theorem graphJoin_operator_norm_sum_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T₁ T₂ : ℕ → ℝ → E →L[ℂ] E} {ε₁ ε₂ a b : ℕ → ℝ}
    (hε₁ : Tendsto ε₁ atTop (𝓝 0)) (hε₂ : Tendsto ε₂ atTop (𝓝 0))
    (hε₁₀ : ∀ n, 0 ≤ ε₁ n) (hε₂₀ : ∀ n, 0 ≤ ε₂ n)
    (h₁ : ∀ n t, t ∈ Ioc (a n) (b n) → ‖T₁ n t‖ ≤ ε₁ n)
    (h₂ : ∀ n t, t ∈ Ioc (a n) (b n) → ‖T₂ n t‖ ≤ ε₂ n) :
    Tendsto (fun n ↦ ε₁ n + ε₂ n) atTop (𝓝 0) ∧
    (∀ n, 0 ≤ ε₁ n + ε₂ n) ∧
    (∀ n t, t ∈ Ioc (a n) (b n) → ‖T₁ n t + T₂ n t‖ ≤ ε₁ n + ε₂ n) :=
  ⟨by simpa only [add_zero] using hε₁.add hε₂,
   fun n ↦ add_nonneg (hε₁₀ n) (hε₂₀ n),
   fun n t ht ↦ (norm_add_le _ _).trans (add_le_add (h₁ n t ht) (h₂ n t ht))⟩

/-- Vanishing of the rapid leading term `Brad J * M J` from `Brad J → 0` and a
uniform energy cap `0 ≤ M J ≤ M₀`. -/
theorem graphJoin_rapid_leading_vanishing_of_uniform_energy
    {Brad M : ℕ → ℝ} {M₀ : ℝ}
    (hBrad₀ : ∀ J, 0 ≤ Brad J)
    (hM₀ : ∀ J, 0 ≤ M J) (hMle : ∀ J, M J ≤ M₀)
    (hBrad : Tendsto Brad atTop (𝓝 0)) :
    Tendsto (fun J ↦ Brad J * M J) atTop (𝓝 0) :=
  squeeze_zero (fun J ↦ mul_nonneg (hBrad₀ J) (hM₀ J))
    (fun J ↦ mul_le_mul_of_nonneg_left (hMle J) (hBrad₀ J))
    (by simpa only [zero_mul] using hBrad.mul_const M₀)

/-- Combine separate principal, drift, and root pairing comparisons into the
single radian-pairing comparison bound required by the finite-scale
stationarity theorems. -/
theorem graphJoin_radian_comparison_of_components
    {pairP pairM pV pD pR Vrow driftRow rootRow : ℕ → ℕ → ℝ}
    {ηV ηD ηR : ℕ → ℝ} {rV rD rR : ℕ → ℕ → ℝ}
    (hdecomp : ∀ J, ∀ᶠ n in atTop,
      pairP J n + pairM J n = pV J n + pD J n + pR J n)
    (hηV : Tendsto ηV atTop (𝓝 0))
    (hηD : Tendsto ηD atTop (𝓝 0))
    (hηR : Tendsto ηR atTop (𝓝 0))
    (hrV : ∀ J, Tendsto (rV J) atTop (𝓝 0))
    (hrD : ∀ J, Tendsto (rD J) atTop (𝓝 0))
    (hrR : ∀ J, Tendsto (rR J) atTop (𝓝 0))
    (hV : ∀ J, ∀ᶠ n in atTop, |pV J n - Vrow J n| ≤ ηV J + rV J n)
    (hD : ∀ J, ∀ᶠ n in atTop, |pD J n - driftRow J n| ≤ ηD J + rD J n)
    (hR : ∀ J, ∀ᶠ n in atTop, |pR J n - rootRow J n| ≤ ηR J + rR J n) :
    Tendsto (fun J ↦ ηV J + ηD J + ηR J) atTop (𝓝 0) ∧
    (∀ J, Tendsto (fun n ↦ rV J n + rD J n + rR J n) atTop (𝓝 0)) ∧
    (∀ J, ∀ᶠ n in atTop,
      |pairP J n + pairM J n - (Vrow J n + driftRow J n + rootRow J n)| ≤
        (ηV J + ηD J + ηR J) + (rV J n + rD J n + rR J n)) := by
  refine ⟨by simpa only [add_zero] using (hηV.add hηD).add hηR,
    fun J ↦ by simpa only [add_zero] using ((hrV J).add (hrD J)).add (hrR J),
    fun J ↦ ?_⟩
  filter_upwards [hdecomp J, hV J, hD J, hR J] with n hdn hVn hDn hRn
  rw [hdn]
  have heq :
      pV J n + pD J n + pR J n - (Vrow J n + driftRow J n + rootRow J n) =
        (pV J n - Vrow J n) + (pD J n - driftRow J n) + (pR J n - rootRow J n) := by
    ring
  rw [heq]
  calc
    |(pV J n - Vrow J n) + (pD J n - driftRow J n) + (pR J n - rootRow J n)|
        ≤ |(pV J n - Vrow J n) + (pD J n - driftRow J n)| + |pR J n - rootRow J n| :=
      abs_add_le _ _
    _ ≤ (|pV J n - Vrow J n| + |pD J n - driftRow J n|) + |pR J n - rootRow J n| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((ηV J + rV J n) + (ηD J + rD J n)) + (ηR J + rR J n) :=
      add_le_add (add_le_add hVn hDn) hRn
    _ = (ηV J + ηD J + ηR J) + (rV J n + rD J n + rR J n) := by ring

end UniformSlabBounds

section DischargedStationarityNext

/-- Localized weak stationarity on the finite-scale face ((8.13) at `k = ∞`, for step 3 of the proof
of Proposition 8.1), restating `graphJoinScaleFace_weak_stationarity_of_operator_bounds` with
`MemLp`, the uniform `L²` slab energy cap, the vanishing rapid leading product, and the combined
radian-pairing comparison discharged. -/
theorem graphJoinScaleFace_weak_stationarity_of_component_bounds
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
        (∀ J, 0 ≤ Lslab J) ∧
        (∀ J, Ramp J ^ 2 * Lslab J ≤ M₀) ∧
        (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
        (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
        (∀ J, 0 < α J) ∧ (∀ J, 0 ≤ Atop J) ∧ (∀ J, 0 ≤ Ctop J) ∧
        (∀ J, 0 ≤ Brad J) ∧ (∀ J, 0 ≤ Crap J) ∧ (∀ J, 0 ≤ Drap J) ∧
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
        (∀ J, 0 ≤ εEdge J) ∧ (∀ J, 0 ≤ εDef J) ∧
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
  refine graphJoinScaleFace_weak_stationarity_of_operator_bounds (E := E) hD heP heM hA huP huM
    hpairP hpairM fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap, Ramp, Lslab, M₀,
    εEdge, εDef, Brad, ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hL, hL₀, hMcap, hh, hh₀, hh₁,
    hα, hAtop, hCtop, hBrad₀, hCrap, hDrap, hHloc, hZm, hZR,
    hTedge, hTtop, hTdef, hTrapid, hεEdge, hεDef, hεEdge₀, hεDef₀,
    hBedge, hBdef, hBtop, hBrap, hBrad, hηV, hηD, hηR, hrV, hrD, hrR,
    hdecomp, hcmpV, hcmpD, hcmpR⟩ := hrows f hf
  obtain ⟨hη, hr, hcompare⟩ :=
    graphJoin_radian_comparison_of_components hdecomp hηV hηD hηR hrV hrD hrR hcmpV hcmpD hcmpR
  refine ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap,
    fun J ↦ Ramp J ^ 2 * Lslab J, εEdge, εDef, Brad,
    fun J ↦ ηV J + ηD J + ηR J, fun J n ↦ rV J n + rD J n + rR J n,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hh, hh₀, hh₁,
    hα, hAtop, hCtop, hBrad₀, hCrap, hDrap, hHloc,
    fun J n ↦ graphJoin_memLp_two_of_norm_le (hZm J n) (hZR J n),
    hTedge, hTtop, hTdef, hTrapid,
    fun J n ↦ graphJoin_slab_energy_le_of_norm_le (hab J n) (hL J n) (hZm J n) (hZR J n),
    hεEdge, hεDef, hεEdge₀, hεDef₀, hBedge, hBdef, hBtop, hBrap,
    graphJoin_rapid_leading_vanishing_of_uniform_energy hBrad₀
      (fun J ↦ mul_nonneg (sq_nonneg (Ramp J)) (hL₀ J)) hMcap hBrad,
    hη, hr, hcompare⟩

/-- Specialization of `graphJoinScaleFace_weak_stationarity_of_component_bounds` to the physical
rows of an actual `GraphJoinFailureSequence` ((8.13) at `k = ∞`, for step 3 of the proof of
Proposition 8.1), discharging `MemLp`, the uniform `L²` slab energy cap, the vanishing rapid leading
product, and the combined radian-row comparison in
`GraphJoinFailureSequence.scaleFace_weak_stationarity_of_operator_bounds`. -/
theorem GraphJoinFailureSequence.scaleFace_weak_stationarity_of_component_bounds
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
        (∀ J, 0 ≤ Lslab J) ∧
        (∀ J, Ramp J ^ 2 * Lslab J ≤ M₀) ∧
        (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
        (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
        (∀ J, 0 < α J) ∧ (∀ J, 0 ≤ Atop J) ∧ (∀ J, 0 ≤ Ctop J) ∧
        (∀ J, 0 ≤ Brad J) ∧ (∀ J, 0 ≤ Crap J) ∧ (∀ J, 0 ≤ Drap J) ∧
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
        (∀ J, 0 ≤ εEdge J) ∧ (∀ J, 0 ≤ εDef J) ∧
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
  refine S.scaleFace_weak_stationarity_of_operator_bounds (E := E) hD heP heM hA huP huM hpairP hpairM
    fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, sym, symt, b₁, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap, Ramp, Lslab, M₀,
    εEdge, εDef, Brad, ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hsplit, hrapEq, hab, hL, hL₀, hMcap,
    hh, hh₀, hh₁, hα, hAtop, hCtop, hBrad₀, hCrap, hDrap, hHloc, hZm, hZR,
    hTedge, hTtop, hTdef, hTrapid, hεEdge, hεDef, hεEdge₀, hεDef₀,
    hBedge, hBdef, hBtop, hBrap, hBrad, hηV, hηD, hηR, hrV, hrD, hrR,
    hdecomp, hcmpV, hcmpD, hcmpR⟩ := hrows f hf
  obtain ⟨hη, hr, hcompare⟩ :=
    graphJoin_radian_comparison_of_components hdecomp hηV hηD hηR hrV hrD hrR hcmpV hcmpD hcmpR
  refine ⟨qP, qM, MP, MM, sym, symt, b₁, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap,
    fun J ↦ Ramp J ^ 2 * Lslab J, εEdge, εDef, Brad,
    fun J ↦ ηV J + ηD J + ηR J, fun J n ↦ rV J n + rD J n + rR J n,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hsplit, hrapEq, hab, hh, hh₀, hh₁,
    hα, hAtop, hCtop, hBrad₀, hCrap, hDrap, hHloc,
    fun J n ↦ graphJoin_memLp_two_of_norm_le (hZm J n) (hZR J n),
    hTedge, hTtop, hTdef, hTrapid,
    fun J n ↦ graphJoin_slab_energy_le_of_norm_le (hab J n) (hL J n) (hZm J n) (hZR J n),
    hεEdge, hεDef, hεEdge₀, hεDef₀, hBedge, hBdef, hBtop, hBrap,
    graphJoin_rapid_leading_vanishing_of_uniform_energy hBrad₀
      (fun J ↦ mul_nonneg (sq_nonneg (Ramp J)) (hL₀ J)) hMcap hBrad,
    hη, hr, hcompare⟩

/-- Assemble a `GraphJoinRayTube` on the finite-scale face neighbourhood `D` (Section 8.9),
restating `graphJoinScaleFaceTube_of_operator_bounds` with `MemLp`, the uniform `L²` slab energy
cap, the vanishing rapid leading product, and the combined radian-row comparison discharged. -/
theorem graphJoinScaleFaceTube_of_component_bounds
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
            (∀ J, 0 ≤ Lslab J) ∧
            (∀ J, Ramp J ^ 2 * Lslab J ≤ M₀) ∧
            (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
            (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
            (∀ J, 0 < α J) ∧ (∀ J, 0 ≤ Atop J) ∧ (∀ J, 0 ≤ Ctop J) ∧
            (∀ J, 0 ≤ Brad J) ∧ (∀ J, 0 ≤ Crap J) ∧ (∀ J, 0 ≤ Drap J) ∧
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
            (∀ J, 0 ≤ εEdge J) ∧ (∀ J, 0 ≤ εDef J) ∧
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
    graphJoinScaleFaceTube_of_operator_bounds (E := E) p₀ hx₀ hphase hb hB hΩ hδ hc hcoeff
      hpos_b hS geo hc₀ hcC hlight hpairP hpairM hunit
  refine ⟨ψ, hψ_cont, hψ_K₀, fun Craw uP uM hsub hsign huP huM hP hM hA hrows ↦ ?_⟩
  refine hbuild Craw uP uM hsub hsign huP huM hP hM hA fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, pV, pD, pR, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap, Ramp, Lslab, M₀,
    εEdge, εDef, Brad, ηV, ηD, ηR, rV, rD, rR,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hL, hL₀, hMcap, hh, hh₀, hh₁,
    hα, hAtop, hCtop, hBrad₀, hCrap, hDrap, hHloc, hZm, hZR,
    hTedge, hTtop, hTdef, hTrapid, hεEdge, hεDef, hεEdge₀, hεDef₀,
    hBedge, hBdef, hBtop, hBrap, hBrad, hηV, hηD, hηR, hrV, hrD, hrR,
    hdecomp, hcmpV, hcmpD, hcmpR⟩ := hrows f hf
  obtain ⟨hη, hr, hcompare⟩ :=
    graphJoin_radian_comparison_of_components hdecomp hηV hηD hηR hrV hrD hrR hcmpV hcmpD hcmpR
  refine ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap,
    fun J ↦ Ramp J ^ 2 * Lslab J, εEdge, εDef, Brad,
    fun J ↦ ηV J + ηD J + ηR J, fun J n ↦ rV J n + rD J n + rR J n,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hh, hh₀, hh₁,
    hα, hAtop, hCtop, hBrad₀, hCrap, hDrap, hHloc,
    fun J n ↦ graphJoin_memLp_two_of_norm_le (hZm J n) (hZR J n),
    hTedge, hTtop, hTdef, hTrapid,
    fun J n ↦ graphJoin_slab_energy_le_of_norm_le (hab J n) (hL J n) (hZm J n) (hZR J n),
    hεEdge, hεDef, hεEdge₀, hεDef₀, hBedge, hBdef, hBtop, hBrap,
    graphJoin_rapid_leading_vanishing_of_uniform_energy hBrad₀
      (fun J ↦ mul_nonneg (sq_nonneg (Ramp J)) (hL₀ J)) hMcap hBrad,
    hη, hr, hcompare⟩

end DischargedStationarityNext

end NLW
