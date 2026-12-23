module

public import NLW.Radial.BasicBCloseFieldJets
public import NLW.Radial.JoinedPhysicalComparisons

/-! # The local Green bound of (5.40) for smooth fields

Section 5.4, (5.40), the multiplier `𝔪`. The native local pairing bound `hbase` of the basic
estimate is the Hilbert space form of the physical Green estimate for the outer multiplier
(`eventually_integral_radial_joined_pairing_le` in `OuterPairingConversion`). For a smooth field,
given by `C²` compactly supported profiles `g, q : ℝ → C(Y, ℝ)` that agree on the closed shell with
physical fields `F, U, V` (`F_x = U`, `D₀F = V` there), the shell slots `F = R f₁`, `U = R f₁'`, `V
= R f₂` of the smooth fields with the weight `ρ_c^{1/2}` are the physical slots, and the rotation
gradient enters through its weighted `L²` length `A₀`. Hence the physical Green estimate gives
`hbase`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "Y" => OuterTorus × UnitSphere

private local instance basicBCloseFieldBase_compactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The square root of the outer interface weight `ρ_c`, as a continuous
transverse function. -/
@[expose] noncomputable def joinedOuterRhoWeight (ε ℓ α : ℝ) (N : ℕ) (ystar : UnitSphere) :
    C(Y, ℝ) :=
  ⟨fun z => Real.sqrt (radialOuterRho ε ℓ α N ystar z.2),
    Real.continuous_sqrt.comp ((contDiff_radialOuterRho ε ℓ α N ystar).continuous.comp
      (continuous_subtypeVal.comp continuous_snd))⟩

private theorem basicBCloseFieldBase_shift_zero (Ω : ℝ × ℝ) (θ : OuterTorus) :
    θ + outerPhaseShift Ω 0 = θ := by
  simp [outerPhaseShift]

/-- Section 5.4, (5.40), the multiplier `𝔪`: for a smooth field whose profiles agree on the closed
shell `[a, x_c]` with physical fields `F, U, V`, the physical Green estimate for the outer
multiplier gives the native local pairing bound `hbase`, with `A₀` the weighted `L²` length of the
rotation gradient of `F`. -/
theorem joinedSmoothField_hbase_of_physical_pairing {ε ℓ α : ℝ} {v₀ : ℝ → ℝ} (N : ℕ)
    (ystar : UnitSphere) (Ω : ℝ × ℝ) (Fφ Uφ Vφ : ℝ → OuterTorus → Space → ℝ)
    {g q : ℝ → C(Y, ℝ)} (hg : ContDiff ℝ 2 g) (hq : ContDiff ℝ 2 q)
    (hgc : HasCompactSupport g) (hqc : HasCompactSupport q) :
    let c := radialOuterCoefficients ε ℓ α v₀
    let a := -3 * radialCut ε / ε
    let R := radialOuterRadius ε ℓ α
    let ρ := fun y : UnitSphere => radialOuterRho ε ℓ α N ystar y
    let j := fun z : Y => outerOrbitFields R Ω Fφ Uφ Vφ z.1 z.2
    let wρ := joinedOuterRhoWeight ε ℓ α N ystar
    let Rres : Lp (Lp ℝ 2 (joinedAngularArea R • outerTransverseMeasure)) 2
        (volume : Measure ℝ) →L[ℝ] JoinedPhysicalShellScalarL2 a c.xc R :=
      LpToLpRestrictCLM ℝ (Lp ℝ 2 (joinedAngularArea R • outerTransverseMeasure)) ℝ
        (volume : Measure ℝ) 2 (Ioc a c.xc)
    let F := Rres (joinedSmoothField R wρ g hg.continuous hgc)
    let U := Rres (joinedSmoothField R wρ (deriv g) (hg.continuous_deriv (by norm_num))
      hgc.deriv)
    let V := Rres (joinedSmoothField R wρ q hq.continuous hqc)
    let Gm := fun z : ℝ × Y => (j z.2).G z.1 0
    let A₀ := Real.sqrt (∫ z, ρ z.2.2 * ‖Gm z‖ ^ 2 ∂(shellIntervalMeasure a c.xc).prod
      (joinedAngularArea R • outerTransverseMeasure))
    a ≤ c.xc →
    (∀ r ∈ Icc a c.xc, ∀ z : Y, g r z = Fφ r z.1 z.2 ∧ deriv g r z = Uφ r z.1 z.2 ∧
      q r z = Vφ r z.1 z.2) →
    ContinuousOn (fun z : ℝ × Y => c.operator (j z.2) z.1 0) (Icc a c.xc ×ˢ univ) →
    ContinuousOn Gm (Icc a c.xc ×ˢ univ) →
    ∀ {X : JoinedPhysicalShellScalarL2 a c.xc R} {Ib pb₀ : ℝ},
      (∀ᵐ r ∂shellIntervalMeasure a c.xc, X r =ᵐ[joinedAngularArea R • outerTransverseMeasure]
        fun z => Real.sqrt (ρ z.2) * c.operator (j z) r 0) →
      ((∫ z, (∫ r in a..c.xc, ρ z.2 * c.multiplier (j z) r 0 * c.operator (j z) r 0)
          ∂(joinedAngularArea R • outerTransverseMeasure)) - pb₀ ≤
        -Ib - c.eps * (∫ z, (∫ r in a..c.xc, ρ z.2 *
          (7 / 30 * ((j z).U r 0) ^ 2 + (c.lam / c.K / 5) * ((j z).V r 0) ^ 2 +
            (c.lam / 8) * ‖(j z).G r 0‖ ^ 2))
          ∂(joinedAngularArea R • outerTransverseMeasure))) →
      ⟪X, U + (joinedShellEta a c.xc R c V + (ε * c.lam) • F)⟫_ℝ - pb₀ ≤
        -Ib - ε * (7 / 30 * ‖U‖ ^ 2 + (c.lam / c.K / 5) * ‖V‖ ^ 2 + (c.lam / 8) * A₀ ^ 2) := by
  intro c a R ρ j wρ Rres F U V Gm A₀ hab hlink hx hG X Ib pb₀ hX hgreen
  have hs0 := basicBCloseFieldBase_shift_zero Ω
  -- the physical slots are the profiles on the closed shell
  have hjF (r : ℝ) (hr : r ∈ Icc a c.xc) (z : Y) : (j z).F r 0 = g r z := by
    change Fφ r (z.1 + outerPhaseShift Ω 0) z.2 = g r z
    rw [hs0, (hlink r hr z).1]
  have hjU (r : ℝ) (hr : r ∈ Icc a c.xc) (z : Y) : (j z).U r 0 = deriv g r z := by
    change Uφ r (z.1 + outerPhaseShift Ω 0) z.2 = deriv g r z
    rw [hs0, (hlink r hr z).2.1]
  have hjV (r : ℝ) (hr : r ∈ Icc a c.xc) (z : Y) : (j z).V r 0 = q r z := by
    change Vφ r (z.1 + outerPhaseShift Ω 0) z.2 = q r z
    rw [hs0, (hlink r hr z).2.2]
  have hcont {k : ℝ → C(Y, ℝ)} (hk : Continuous k) : Continuous fun z : ℝ × Y => k z.1 z.2 :=
    continuous_eval.comp ((hk.comp continuous_fst).prodMk continuous_snd)
  have hu : ContinuousOn (Function.uncurry fun r z => (j z).U r 0) (Icc a c.xc ×ˢ univ) :=
    (hcont (hg.continuous_deriv (by norm_num))).continuousOn.congr fun z hz =>
      hjU z.1 hz.1 z.2
  have hv : ContinuousOn (Function.uncurry fun r z => (j z).V r 0) (Icc a c.xc ×ˢ univ) :=
    (hcont hq.continuous).continuousOn.congr fun z hz => hjV z.1 hz.1 z.2
  have hf : ContinuousOn (Function.uncurry fun r z => (j z).F r 0) (Icc a c.xc ×ˢ univ) :=
    (hcont hg.continuous).continuousOn.congr fun z hz => hjF z.1 hz.1 z.2
  -- the shell slots of the smooth field
  have hrep {k : ℝ → C(Y, ℝ)} (hk : Continuous k) (hkc : HasCompactSupport k)
      (s : ℝ → Y → ℝ) (hs : ∀ r ∈ Icc a c.xc, ∀ z, s r z = k r z) :
      ∀ᵐ r ∂shellIntervalMeasure a c.xc,
        Rres (joinedSmoothField R wρ k hk hkc) r =ᵐ[joinedAngularArea R • outerTransverseMeasure]
          fun z => Real.sqrt (ρ z.2) * s r z := by
    have hmem : ∀ᵐ r ∂shellIntervalMeasure a c.xc, r ∈ Ioc a c.xc :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [joinedSmoothField_restrict_ae (S := R) (a := a) (b := c.xc) wρ hk hkc, hmem]
      with r hr hm
    refine hr.trans (Eventually.of_forall fun z => ?_)
    change Real.sqrt (radialOuterRho ε ℓ α N ystar z.2) * k r z =
      Real.sqrt (radialOuterRho ε ℓ α N ystar z.2) * s r z
    rw [hs r (Ioc_subset_Icc_self hm) z]
  have hUr := hrep (hg.continuous_deriv (by norm_num)) hgc.deriv (fun r z => (j z).U r 0) hjU
  have hVr := hrep hq.continuous hqc (fun r z => (j z).V r 0) hjV
  have hFr := hrep hg.continuous hgc (fun r z => (j z).F r 0) hjF
  -- the rotation gradient slot
  let e : Space := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  have hk : ContinuousOn (fun z : ℝ × Y => ‖Gm z‖ • e) (Icc a c.xc ×ˢ univ) :=
    hG.norm.smul continuousOn_const
  obtain ⟨G₁, hG₁, hG₁n⟩ := exists_joinedActual_shell_weighted_slot (ε := ε) (ℓ := ℓ) (α := α)
    (v₀ := v₀) N ystar hab hk
  have hA : A₀ ^ 2 = ‖G₁‖ ^ 2 := by
    have hn (z : ℝ × Y) : ‖‖Gm z‖ • e‖ = ‖Gm z‖ := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
    simp only [hn] at hG₁n
    rw [hG₁n]
    exact Real.sq_sqrt (integral_nonneg fun z =>
      mul_nonneg (radialOuterRho_pos ε ℓ α N ystar z.2.2).le (sq_nonneg _))
  have h := joinedActual_shell_hbase_of_physical_pairing (ε := ε) (ℓ := ℓ) (α := α) (v₀ := v₀)
    N ystar Ω Fφ Uφ Vφ hab hx hu hv hf hG hX hUr hVr hFr hG₁ hgreen
  rw [hA]
  exact h

end NLW
