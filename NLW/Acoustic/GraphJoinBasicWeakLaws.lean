module

public import NLW.Acoustic.GraphJoinBasicInputsFurtherNext

/-! # Signed weak laws for basic graph-join face measures

This module constructs the bounded signed-current controls on the unit band
slice and on each slice of the countable finite-magnitude exhaustion of
`NLW.Acoustic.GraphJoinBasicInputsFurtherNext`, identifies the signed weak-law
pairing with the controlled transport integral via affine linearity of
`logFaceRayField`, relates radially weighted finite-magnitude weak laws to
the unweighted law and radial cutoff flux via `logFaceRadialCutoff_transport`,
proves the signed weak law from a double-limit finite-scale balance with
comparison, transition, top, principal-replacement, rapid, and remainder
estimates, and restates
`graph_join_basic_unsigned_trace_eq_zero_of_signed_weak_laws_of_zero_indicator`
with `hweakBand` and `hweakFin` discharged through that balance.

The finite-scale balance and the hypotheses that the errors vanish are explicit
parameters of the theorems.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

private theorem weakLaws_affine_readout
    (a : ℝ →ᵃ[ℝ] (Ray × ℝ)) (d : Ray →L[ℝ] ℝ) (r w : ℝ) :
    d (a w).1 + (a w).2 * r =
      (d (a 0).1 + (a 0).2 * r) +
        w * ((d (a 1).1 + (a 1).2 * r) - (d (a 0).1 + (a 0).2 * r)) := by
  have hw : AffineMap.lineMap (0 : ℝ) 1 w = w := by
    rw [AffineMap.lineMap_apply_ring', sub_zero, mul_one, add_zero]
  have ha : a w = w • (a 1 - a 0) + a 0 := calc
    a w = a (AffineMap.lineMap (0 : ℝ) 1 w) := congrArg (fun t ↦ a t) hw.symm
    _ = w • (a 1 - a 0) + a 0 := by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module']
  rw [ha]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, map_add, map_sub, map_smul, smul_eq_mul]
  ring

private theorem weakLaws_ae_mem_rescaled
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s)
    {g : X → Ray} (hg : Measurable g)
    {ψ : X → ℝ≥0} (hψ : Measurable ψ)
    {K : Set Ray} (hK : IsCompact K)
    (h : ∀ᵐ x ∂μ, x ∈ s → ψ x ≠ 0 → g x ∈ K) :
    ∀ᵐ y ∂logFaceRescaledMeasure μ s g ψ, y ∈ K := by
  unfold logFaceRescaledMeasure
  refine (ae_map_iff hg.aemeasurable hK.isClosed.measurableSet).mpr ?_
  rw [ae_withDensity_iff hψ.coe_nnreal_ennreal, ae_restrict_iff' hs]
  exact h.mono fun x hx hxs hψx ↦ hx hxs (ENNReal.coe_ne_zero.mp hψx)

/-- (8.14): on a compactly supported rescaled logarithmic face measure, the signed weak-law pairing
equals the controlled transport integral against the measurable unit-bounded control `u` obtained
from `exists_logFaceRescaled_current_control`. -/
theorem signedWeakLaw_eq_controlled_integral
    {outer : ℝ} {μP μM : Measure (Carrier outer)}
    [IsFiniteMeasure μP] [IsFiniteMeasure μM]
    {s : Set (Carrier outer)} (hs : MeasurableSet s)
    {g : ↥(Carrier outer) → Ray} (hg : Measurable g)
    {ψ : ↥(Carrier outer) → ℝ≥0} (hψ : Measurable ψ) (hψ₁ : ∀ x, ψ x ≤ 1)
    {K : Set Ray} (hK : IsCompact K)
    (hsupp : ∀ᵐ x ∂(μP + μM), x ∈ s → ψ x ≠ 0 → g x ∈ K)
    {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)}
    (hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2))
    {u : Ray → ℝ} (hu : Measurable u) (hu₁ : ∀ x, |u x| ≤ 1)
    (hcurrent : ∀ h : Ray → ℝ, Integrable h (logFaceRescaledMeasure (μP + μM) s g ψ) →
      (∫ x, h x ∂logFaceRescaledMeasure μP s g ψ) -
        (∫ x, h x ∂logFaceRescaledMeasure μM s g ψ) =
        ∫ x, u x * h x ∂logFaceRescaledMeasure (μP + μM) s g ψ)
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) :
    let ν := logFaceRescaledMeasure (μP + μM) s g ψ
    let νP := logFaceRescaledMeasure μP s g ψ
    let νM := logFaceRescaledMeasure μM s g ψ
    let L (f : Ray → ℝ) (x : Ray) (w : ℝ) :=
      fderiv ℝ f x (A x w).1 + (A x w).2 * f x
    (∫ x, L f x 0 ∂ν) +
        ((∫ x, (L f x 1 - L f x 0) ∂νP) -
          (∫ x, (L f x 1 - L f x 0) ∂νM)) =
      ∫ x, L f x (u x) ∂ν := by
  intro ν νP νM L
  let instGraphJoinBasicWeakLawsFinite : IsFiniteMeasure ν :=
    isFiniteMeasure_logFaceRescaledMeasure s g hψ₁
  have hνsupp : ∀ᵐ x ∂ν, x ∈ K :=
    weakLaws_ae_mem_rescaled hs hg hψ hK hsupp
  have hcont (w : ℝ) : Continuous (fun x ↦ L f x w) := by
    have hi : Continuous (fun x : Ray ↦ (x, w)) :=
      continuous_id.prodMk continuous_const
    have hw : Continuous (fun x : Ray ↦ A x w) := hA.comp hi
    exact ((hf.continuous_fderiv (by simp)).clm_apply hw.fst).add (hw.snd.mul hf.continuous)
  let F (x : Ray) := L f x 0
  let G (x : Ray) := L f x 1 - L f x 0
  have hrestrict : ν.restrict K = ν := Measure.restrict_eq_self_of_ae_mem hνsupp
  have hF : Integrable F ν := by
    have h : Integrable F (ν.restrict K) :=
      (hcont 0).continuousOn.integrableOn_compact hK
    rwa [hrestrict] at h
  have hG : Integrable G ν := by
    have h : Integrable G (ν.restrict K) :=
      ((hcont 1).sub (hcont 0)).continuousOn.integrableOn_compact hK
    rwa [hrestrict] at h
  have hbound : ∀ᵐ x ∂ν, ‖u x‖ ≤ 1 :=
    .of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hu₁ x
  have huG : Integrable (fun x ↦ u x * G x) ν :=
    hG.bdd_mul hu.aestronglyMeasurable hbound
  calc
    (∫ x, L f x 0 ∂ν) + ((∫ x, (L f x 1 - L f x 0) ∂νP) - (∫ x, (L f x 1 - L f x 0) ∂νM))
        = (∫ x, F x ∂ν) + ∫ x, u x * G x ∂ν := by
      rw [hcurrent G hG]
    _ = ∫ x, F x + u x * G x ∂ν := (integral_add hF huG).symm
    _ = ∫ x, L f x (u x) ∂ν := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      exact (weakLaws_affine_readout (A x) (fderiv ℝ f x) (f x) (u x)).symm

private theorem weakLaws_eq_zero_of_double_balance
    {V W trans top phys repl rem r ρ τ : ℕ → ℕ → ℝ}
    {wlim c d e N : ℕ → ℝ} {D Lval : ℝ}
    (hW : ∀ J, Tendsto (W J) atTop (𝓝 (wlim J)))
    (hω : Tendsto wlim atTop (𝓝 Lval))
    (hbal : ∀ J, ∀ᶠ m in atTop,
      V J m + trans J m + top J m + (phys J m - V J m + repl J m) + rem J m = 0)
    (hcmp : ∀ J, ∀ᶠ m in atTop, |V J m - W J m| ≤ e J + ρ J m)
    (he : Tendsto e atTop (𝓝 0)) (hρ : ∀ J, Tendsto (ρ J) atTop (𝓝 0))
    (htrans : ∀ J, Tendsto (trans J) atTop (𝓝 0))
    (hN : Tendsto N atTop atTop)
    (htop : ∀ J, ∀ᶠ m in atTop, |top J m| ≤ D / N m)
    (hc : Tendsto c atTop (𝓝 0)) (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (hprincipal : ∀ J, ∀ᶠ m in atTop, |phys J m - V J m| ≤ c J + r J m)
    (hd : Tendsto d atTop (𝓝 0)) (hτ : ∀ J, Tendsto (τ J) atTop (𝓝 0))
    (hrapid : ∀ J, ∀ᶠ m in atTop, |repl J m| ≤ d J + τ J m)
    (hrem : ∀ J, Tendsto (rem J) atTop (𝓝 0)) : Lval = 0 := by
  have hDlim : Tendsto (fun m ↦ D / N m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have htop_lim : ∀ J, Tendsto (top J) atTop (𝓝 0) := fun J ↦ by
    refine squeeze_zero_norm' ?_ hDlim
    filter_upwards [htop J] with m hm
    simpa only [Real.norm_eq_abs] using hm
  have hbound_J (J : ℕ) : |wlim J| ≤ c J + d J + e J := by
    have hlow : ∀ᶠ m in atTop,
        |W J m| ≤ |trans J m| + |top J m| + |rem J m| +
          (c J + d J + e J) + (r J m + τ J m + ρ J m) := by
      filter_upwards [hbal J, hcmp J, hprincipal J, hrapid J] with m hb hcm hp hrp
      have heq : W J m = -(trans J m + top J m + rem J m) -
          (phys J m - V J m) - repl J m - (V J m - W J m) := by
        linarith only [hb]
      calc
        |W J m| = |-(trans J m + top J m + rem J m) -
            (phys J m - V J m) - repl J m - (V J m - W J m)| := congrArg abs heq
        _ ≤ |-(trans J m + top J m + rem J m)| + |phys J m - V J m| +
            |repl J m| + |V J m - W J m| := by
          have h1 := abs_sub (-(trans J m + top J m + rem J m) -
            (phys J m - V J m) - repl J m) (V J m - W J m)
          have h2 := abs_sub (-(trans J m + top J m + rem J m) -
            (phys J m - V J m)) (repl J m)
          have h3 := abs_sub (-(trans J m + top J m + rem J m)) (phys J m - V J m)
          linarith only [h1, h2, h3]
        _ ≤ |trans J m| + |top J m| + |rem J m| +
            (c J + d J + e J) + (r J m + τ J m + ρ J m) := by
          rw [abs_neg]
          have h4 := abs_add_le (trans J m + top J m) (rem J m)
          have h5 := abs_add_le (trans J m) (top J m)
          linarith only [h4, h5, hp, hrp, hcm]
    have hRHS : Tendsto (fun m ↦ |trans J m| + |top J m| + |rem J m| +
        (c J + d J + e J) + (r J m + τ J m + ρ J m)) atTop (𝓝 (c J + d J + e J)) := by
      have h1 : Tendsto (fun m ↦ |trans J m|) atTop (𝓝 0) :=
        by simpa only [abs_zero] using (htrans J).abs
      have h2 : Tendsto (fun m ↦ |top J m|) atTop (𝓝 0) :=
        by simpa only [abs_zero] using (htop_lim J).abs
      have h3 : Tendsto (fun m ↦ |rem J m|) atTop (𝓝 0) :=
        by simpa only [abs_zero] using (hrem J).abs
      have h4 := ((h1.add h2).add h3).add (tendsto_const_nhds (x := c J + d J + e J))
      have h5 := ((hr J).add (hτ J)).add (hρ J)
      simpa only [add_zero, zero_add] using h4.add h5
    exact le_of_tendsto_of_tendsto (hW J).abs hRHS hlow
  have hsum_zero : Tendsto (fun J ↦ c J + d J + e J) atTop (𝓝 0) := by
    simpa only [add_zero] using (hc.add hd).add he
  have hL : |Lval| ≤ 0 :=
    le_of_tendsto_of_tendsto hω.abs hsum_zero (.of_forall hbound_J)
  exact abs_nonpos_iff.mp hL

/-- (8.14): derive the signed weak-law identity on a compactly supported rescaled logarithmic face
measure from a double-limit finite-scale balance whose fixed comparison pairing converges to the
controlled transport integral `∫ x, L f x (u x) ∂ν`, with vanishing comparison, transition, top,
principal-replacement, rapid, and remainder errors. -/
theorem signedWeakLaw_eq_zero_of_actualBalance
    {outer : ℝ} {μP μM : Measure (Carrier outer)}
    [IsFiniteMeasure μP] [IsFiniteMeasure μM]
    {s : Set (Carrier outer)} (hs : MeasurableSet s)
    {g : ↥(Carrier outer) → Ray} (hg : Measurable g)
    {ψ : ↥(Carrier outer) → ℝ≥0} (hψ : Measurable ψ) (hψ₁ : ∀ x, ψ x ≤ 1)
    {K : Set Ray} (hK : IsCompact K)
    (hsupp : ∀ᵐ x ∂(μP + μM), x ∈ s → ψ x ≠ 0 → g x ∈ K)
    {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)}
    (hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2))
    {u : Ray → ℝ} (hu : Measurable u) (hu₁ : ∀ x, |u x| ≤ 1)
    (hcurrent : ∀ h : Ray → ℝ, Integrable h (logFaceRescaledMeasure (μP + μM) s g ψ) →
      (∫ x, h x ∂logFaceRescaledMeasure μP s g ψ) -
        (∫ x, h x ∂logFaceRescaledMeasure μM s g ψ) =
        ∫ x, u x * h x ∂logFaceRescaledMeasure (μP + μM) s g ψ)
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    {V W trans top phys rapid rem r ρ τ : ℕ → ℕ → ℝ}
    {wlim c d e N : ℕ → ℝ} {D : ℝ}
    (hW : ∀ J, Tendsto (W J) atTop (𝓝 (wlim J)))
    (hω : Tendsto wlim atTop (𝓝 (∫ x,
      fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x
        ∂logFaceRescaledMeasure (μP + μM) s g ψ)))
    (hbal : ∀ J, ∀ᶠ m in atTop,
      V J m + trans J m + top J m + (phys J m - V J m + rapid J m) + rem J m = 0)
    (hcmp : ∀ J, ∀ᶠ m in atTop, |V J m - W J m| ≤ e J + ρ J m)
    (he : Tendsto e atTop (𝓝 0)) (hρ : ∀ J, Tendsto (ρ J) atTop (𝓝 0))
    (htrans : ∀ J, Tendsto (trans J) atTop (𝓝 0))
    (hN : Tendsto N atTop atTop)
    (htop : ∀ J, ∀ᶠ m in atTop, |top J m| ≤ D / N m)
    (hc : Tendsto c atTop (𝓝 0)) (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (hprincipal : ∀ J, ∀ᶠ m in atTop, |phys J m - V J m| ≤ c J + r J m)
    (hd : Tendsto d atTop (𝓝 0)) (hτ : ∀ J, Tendsto (τ J) atTop (𝓝 0))
    (hrapid : ∀ J, ∀ᶠ m in atTop, |rapid J m| ≤ d J + τ J m)
    (hrem : ∀ J, Tendsto (rem J) atTop (𝓝 0)) :
    let ν := logFaceRescaledMeasure (μP + μM) s g ψ
    let νP := logFaceRescaledMeasure μP s g ψ
    let νM := logFaceRescaledMeasure μM s g ψ
    let L (f : Ray → ℝ) (x : Ray) (w : ℝ) :=
      fderiv ℝ f x (A x w).1 + (A x w).2 * f x
    (∫ x, L f x 0 ∂ν) +
        ((∫ x, (L f x 1 - L f x 0) ∂νP) -
          (∫ x, (L f x 1 - L f x 0) ∂νM)) = 0 := by
  intro ν νP νM L
  rw [signedWeakLaw_eq_controlled_integral hs hg hψ hψ₁ hK hsupp hA hu hu₁ hcurrent hf]
  exact weakLaws_eq_zero_of_double_balance hW hω hbal hcmp he hρ htrans hN htop hc hr
    hprincipal hd hτ hrapid hrem

/-- Step 1 of the proof of Proposition 8.1: pointwise localized cutoff exhaustion identity relating
the radially weighted transport operator on `f` to the unweighted transport operator on `(ψ ∘ proj
10) * f` minus the radial cutoff flux term. -/
theorem signedWeakLaw_localized_operator_eq_unweighted_sub_flux
    {k₁ m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ) (δ c : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (x : Ray) (w : ℝ) :
    let A := logFaceRayField k₁ m Ω δ c
    let L (g : Ray → ℝ) (y : Ray) (v : ℝ) :=
      fderiv ℝ g y (A y v).1 + (A y v).2 * g y
    let cutoff (y : Ray) := ψ (y 10)
    cutoff x * L f x w =
      L (cutoff * f) x w -
        f x * (deriv ψ (x 10) *
          (x 10 * ((δ + resolvedRayError k₁ m Ω (logFaceRayToResolved x)) * w))) := by
  intro A L cutoff
  have h := logFaceRadialCutoff_transport (k₁ := k₁) (m := m) Ω δ c hψ hf x w
  change cutoff x * L f x w +
      f x * (deriv ψ (x 10) *
        (x 10 * ((δ + resolvedRayError k₁ m Ω (logFaceRayToResolved x)) * w))) =
      L (cutoff * f) x w at h
  linarith only [h]

/-- Plain repackaging (not a proof of the hard estimates) of
`graph_join_basic_unsigned_trace_eq_zero_of_signed_weak_laws_of_zero_indicator`:
the hypotheses `hbalBand` and `hbalFin` (existential balance families) are
equivalent to the signed weak laws, so the comparison, transition, top,
principal and rapid estimates are assumed here, not proved. -/
theorem graph_join_basic_unsigned_trace_eq_zero_of_assumed_balance_repackaging
    {p : ℕ} (hpodd : Odd p) (hp : 7 ≤ p)
    {outer δ : ℝ} (hδ : 0 ≤ δ)
    {μ η : Fin 4 → Measure (Carrier outer)}
    [IsFiniteMeasure (η 0)] [IsFiniteMeasure (η 1)]
    {μP μM : Measure (Carrier outer)} [IsFiniteMeasure μP] [IsFiniteMeasure μM]
    (hsum : μP + μM = (1 / 2 : ℝ≥0) • (μ 0 + μ 1))
    (hdir : ∀ᵐ x ∂(μP + μM), ‖x.val.2.2.1‖ = 1)
    (hfaces : ∀ᵐ x ∂(μP + μM), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    {Kband : Set Ray} (hKband : IsCompact Kband) (hunit : ∀ x ∈ Kband, x 10 = 1)
    (hKbandFace : ∀ x ∈ graphJoinInfiniteFrequencyFace outer, ‖x.val.2.2.1‖ = 1 →
      x.val.2.2.2.2 = 0 → graphJoinRayCoordinates (fun _ ↦ 1) x.val ∈ Kband)
    {Kfin : ℕ → Set Ray} (hKfin : ∀ j, IsCompact (Kfin j))
    (hKfinFace : ∀ j x, x ∈ graphJoinFiniteLogFace outer → ‖x.val.2.2.1‖ = 1 →
      logFaceMagnitudeCutoff j x.val.2.2.2.1 ≠ 0 →
      graphJoinRayCoordinates graphJoinCompactMagnitude x.val ∈ Kfin j)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {Bmom : P × (TorusPhase × Space) → Space}
    (p₀ : P) (Ω : ℝ × ℝ) (hb : ContDiff ℝ 1 b) (hBmom : ContDiff ℝ 1 Bmom)
    {Mband : ℝ}
    (hposBand : ∀ x ∈ Kband, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    {κ Cp Mfin : ℕ → ℝ} (hκ : ∀ j, 0 < κ j)
    (hmag : ∀ j x, x ∈ Kfin j → x 10 / κ j ∈ Icc 1 (Cp j))
    (hposFin : ∀ j x, x ∈ Kfin j →
      0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
        (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    {Sband : Set (TorusRayPhase Space)} {Sfin : ℕ → Set (TorusRayPhase Space)}
    (hscale : ∀ x ∈ graphJoinEndFaceSet outer (Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ≥0))),
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer] x, Nonempty (GraphJoinRayTube outer μP μM D))
    (hends : ∀ x ∈ graphJoinEndFaceSet outer (Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ≥0))),
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 ≠ 1 → x.val.2.2.2.1 ∉ Ioo (0 : ℝ) 1 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer (Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ≥0)))] x,
        Nonempty (GraphJoinRayTube outer μP μM D))
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {Bpair : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {Z Y : ℕ → ST → ℂ} :
    let c := graphTrialDensityRate p δ + 100 * δ
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum Bmom p₀
    let A := logFaceRayField k mom Ω δ c
    let Φ := logFaceRayToTorus k
    let sBand := graphJoinInfiniteFrequencyFace outer
    let gBand (x : ↥(Carrier outer)) := graphJoinRayCoordinates (fun _ ↦ 1) x.val
    let ψBand (x : ↥(Carrier outer)) :=
      Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ≥0)) x.val.2.2.2.2
    let νBand := logFaceRescaledMeasure (μP + μM) sBand gBand ψBand
    let sFin := graphJoinFiniteLogFace outer
    let gFin (x : ↥(Carrier outer)) := graphJoinRayCoordinates graphJoinCompactMagnitude x.val
    let ψFin (j : ℕ) (x : ↥(Carrier outer)) := logFaceMagnitudeCutoff j x.val.2.2.2.1
    let νFin (j : ℕ) := logFaceRescaledMeasure (μP + μM) sFin gFin (ψFin j)
    let L (f : Ray → ℝ) (x : Ray) (w : ℝ) :=
      fderiv ℝ f x (A x w).1 + (A x w).2 * f x
    let Pair (n : ℕ) (u : ST → ℂ) :=
      evaluatedWeylPairing (volume : Measure ℝ) Bpair χ ρ (fun _ ↦ 1) (phase n) (H n) (N n) u
    Continuous (fun z : Ray × ℝ ↦ A z.1 z.2) →
    MapsTo Φ Kband Sband →
    torusBandPathGeometry Sband k (torusRayVelocity k mom Ω δ) Mband →
    (∀ (C : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith C x → MapsTo x univ Kband → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove (k ∘ (Φ ∘ x)) w Mband) →
    (∀ (uBand : Ray → ℝ), Measurable uBand → (∀ x, |uBand x| ≤ 1) →
      (∀ h : Ray → ℝ, Integrable h νBand →
        (∫ x, h x ∂logFaceRescaledMeasure μP sBand gBand ψBand) -
          (∫ x, h x ∂logFaceRescaledMeasure μM sBand gBand ψBand) =
          ∫ x, uBand x * h x ∂νBand) →
      ∀ f, ContDiff ℝ ∞ f →
        ∃ (V W trans top phys rapid rem r ρe τ : ℕ → ℕ → ℝ)
          (wlim cb db eb Nb : ℕ → ℝ) (D : ℝ),
          (∀ J, Tendsto (W J) atTop (𝓝 (wlim J))) ∧
          Tendsto wlim atTop (𝓝 (∫ x, L f x (uBand x) ∂νBand)) ∧
          (∀ J, ∀ᶠ m in atTop,
            V J m + trans J m + top J m + (phys J m - V J m + rapid J m) + rem J m = 0) ∧
          (∀ J, ∀ᶠ m in atTop, |V J m - W J m| ≤ eb J + ρe J m) ∧
          Tendsto eb atTop (𝓝 0) ∧ (∀ J, Tendsto (ρe J) atTop (𝓝 0)) ∧
          (∀ J, Tendsto (trans J) atTop (𝓝 0)) ∧
          Tendsto Nb atTop atTop ∧
          (∀ J, ∀ᶠ m in atTop, |top J m| ≤ D / Nb m) ∧
          Tendsto cb atTop (𝓝 0) ∧ (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧
          (∀ J, ∀ᶠ m in atTop, |phys J m - V J m| ≤ cb J + r J m) ∧
          Tendsto db atTop (𝓝 0) ∧ (∀ J, Tendsto (τ J) atTop (𝓝 0)) ∧
          (∀ J, ∀ᶠ m in atTop, |rapid J m| ≤ db J + τ J m) ∧
          (∀ J, Tendsto (rem J) atTop (𝓝 0))) →
    (∀ j, MapsTo Φ (Kfin j) (Sfin j)) →
    (∀ j, torusBandPathGeometry (Sfin j) (fun q ↦ k q / κ j) (torusRayVelocity k mom Ω δ) (Mfin j)) →
    (∀ j (C : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith C x → MapsTo x univ (Kfin j) → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove ((fun q ↦ k q / κ j) ∘ (Φ ∘ x)) w (Mfin j)) →
    (∀ j (uFin : Ray → ℝ), Measurable uFin → (∀ x, |uFin x| ≤ 1) →
      (∀ h : Ray → ℝ, Integrable h (νFin j) →
        (∫ x, h x ∂logFaceRescaledMeasure μP sFin gFin (ψFin j)) -
          (∫ x, h x ∂logFaceRescaledMeasure μM sFin gFin (ψFin j)) =
          ∫ x, uFin x * h x ∂νFin j) →
      ∀ f, ContDiff ℝ ∞ f →
        ∃ (V W trans top phys rapid rem r ρe τ : ℕ → ℕ → ℝ)
          (wlim cf df ef Nf : ℕ → ℝ) (D : ℝ),
          (∀ J, Tendsto (W J) atTop (𝓝 (wlim J))) ∧
          Tendsto wlim atTop (𝓝 (∫ x, L f x (uFin x) ∂νFin j)) ∧
          (∀ J, ∀ᶠ m in atTop,
            V J m + trans J m + top J m + (phys J m - V J m + rapid J m) + rem J m = 0) ∧
          (∀ J, ∀ᶠ m in atTop, |V J m - W J m| ≤ ef J + ρe J m) ∧
          Tendsto ef atTop (𝓝 0) ∧ (∀ J, Tendsto (ρe J) atTop (𝓝 0)) ∧
          (∀ J, Tendsto (trans J) atTop (𝓝 0)) ∧
          Tendsto Nf atTop atTop ∧
          (∀ J, ∀ᶠ m in atTop, |top J m| ≤ D / Nf m) ∧
          Tendsto cf atTop (𝓝 0) ∧ (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧
          (∀ J, ∀ᶠ m in atTop, |phys J m - V J m| ≤ cf J + r J m) ∧
          Tendsto df atTop (𝓝 0) ∧ (∀ J, Tendsto (τ J) atTop (𝓝 0)) ∧
          (∀ J, ∀ᶠ m in atTop, |rapid J m| ≤ df J + τ J m) ∧
          (∀ J, Tendsto (rem J) atTop (𝓝 0))) →
    (∀ j, Tendsto (fun n ↦ Pair n (weylLpPolarization (Z n) 0 j)) atTop
      (𝓝 ((η j).real univ))) →
    (∀ j {Q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ Q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bpair χ ρ Q
        (phase (σ n)) (H (σ n)) (N (σ n)) (weylLpPolarization (Z (σ n)) (Y (σ n)) j))
        atTop (𝓝 (∫ x : Carrier outer, Q x ∂μ j))) →
    η 0 + η 1 = 0 := by
  intro c k mom A Φ sBand gBand ψBand νBand sFin gFin ψFin νFin L Pair
    hA hSband geoBand hsignBand hbalBand hSfin geoFin hsignFin hbalFin hη hpair
  have hφ : Measurable (Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ≥0))) :=
    measurable_const.indicator (measurableSet_singleton (0 : ℝ))
  have hφ₁ : ∀ t : ℝ, Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ≥0)) t ≤ 1 := fun t ↦ by
    by_cases ht : t = 0 <;> simp [ht]
  have hψBand : Measurable ψBand := hφ.comp measurable_carrier_l
  have hψBand₁ : ∀ x, ψBand x ≤ 1 := fun x ↦ hφ₁ x.val.2.2.2.2
  have hgBand : Measurable gBand :=
    (measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal
  have hsuppBand : ∀ᵐ x ∂(μP + μM), x ∈ sBand → ψBand x ≠ 0 → gBand x ∈ Kband :=
    hdir.mono fun x hx hxS hxψ ↦ hKbandFace x hxS hx (by
      by_contra h0
      exact hxψ (by simp [ψBand, h0]))
  obtain ⟨uBand, huBand, huBand₁, hcurBand⟩ :=
    exists_logFaceRescaled_current_control μP μM sBand hgBand hψBand₁
  have hweakBand : ∀ f, ContDiff ℝ ∞ f →
      (∫ x, L f x 0 ∂νBand) +
        ((∫ x, (L f x 1 - L f x 0) ∂logFaceRescaledMeasure μP sBand gBand ψBand) -
          (∫ x, (L f x 1 - L f x 0) ∂logFaceRescaledMeasure μM sBand gBand ψBand)) = 0 := by
    intro f hf
    obtain ⟨V, W, trans, top, phys, rapid, rem, r, ρe, τ, wlim, cb, db, eb, Nb, D,
      hW, hω, hbal, hcmp, he, hρe, htrans, hNb, htop, hc, hr, hpr, hd, hτ, hrap, hrem⟩ :=
      hbalBand uBand huBand huBand₁ hcurBand f hf
    exact signedWeakLaw_eq_zero_of_actualBalance
      measurableSet_graphJoinInfiniteFrequencyFace hgBand hψBand hψBand₁
      hKband hsuppBand hA huBand huBand₁ hcurBand hf
      hW hω hbal hcmp he hρe htrans hNb htop hc hr hpr hd hτ hrap hrem
  have hgFin : Measurable gFin :=
    (measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal
  have hweakFin : ∀ j f, ContDiff ℝ ∞ f →
      (∫ x, L f x 0 ∂νFin j) +
        ((∫ x, (L f x 1 - L f x 0) ∂logFaceRescaledMeasure μP sFin gFin (ψFin j)) -
          (∫ x, (L f x 1 - L f x 0) ∂logFaceRescaledMeasure μM sFin gFin (ψFin j))) = 0 := by
    intro j f hf
    have hψFin : Measurable (ψFin j) :=
      (isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j).measurable.comp measurable_carrier_u
    have hψFin₁ : ∀ x, ψFin j x ≤ 1 :=
      fun x ↦ (isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j).le_one x.val.2.2.2.1
    have hsuppFin : ∀ᵐ x ∂(μP + μM), x ∈ sFin → ψFin j x ≠ 0 → gFin x ∈ Kfin j :=
      hdir.mono fun x hx hxS hxψ ↦ hKfinFace j x hxS hx hxψ
    obtain ⟨uFin, huFin, huFin₁, hcurFin⟩ :=
      exists_logFaceRescaled_current_control μP μM sFin hgFin hψFin₁
    obtain ⟨V, W, trans, top, phys, rapid, rem, r, ρe, τ, wlim, cf, df, ef, Nf, D,
      hW, hω, hbal, hcmp, he, hρe, htrans, hNf, htop, hc, hr, hpr, hd, hτ, hrap, hrem⟩ :=
      hbalFin j uFin huFin huFin₁ hcurFin f hf
    exact signedWeakLaw_eq_zero_of_actualBalance
      measurableSet_graphJoinFiniteLogFace hgFin hψFin hψFin₁
      (hKfin j) hsuppFin hA huFin huFin₁ hcurFin hf
      hW hω hbal hcmp he hρe htrans hNf htop hc hr hpr hd hτ hrap hrem
  exact graph_join_basic_unsigned_trace_eq_zero_of_signed_weak_laws_of_zero_indicator
    hpodd hp hδ hsum hdir hfaces hKband hunit hKbandFace hKfin hKfinFace
    p₀ Ω hb hBmom hposBand hκ hmag hposFin hscale hends hσ
    hA hSband geoBand hsignBand hweakBand hSfin geoFin hsignFin hweakFin hη hpair

end NLW
