module

public import NLW.Angular.HigherSourceRegularity

/-! # Intrinsic forcing for the higher inward heat inverse

Both the scaled angular decay and the heat inverse on the closed time slab
depend only on the restriction of the source to the unit sphere.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

open SlowProfile

/-- Smooth ambient angular words agree on the sphere when their inputs agree
there. The intrinsic word differentiates only along rotations of the sphere. -/
theorem scaledAngularWord_eq_of_eqOn_unitSphere (J : ℝ) (w : List (Fin 3 × Fin 3))
    {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ y : UnitSphere, f y = g y) (y : UnitSphere) :
    scaledAngularWord J w f y = scaledAngularWord J w g y := by
  have hword := congrArg (scaledSphereWord J w) (funext h)
  rw [scaledSphereWord_restrict J w hf, scaledSphereWord_restrict J w hg] at hword
  exact congrFun hword y

/-- Intrinsic angular decay transfers across equal spherical traces on the
closed time slab, with the same constants at every word and decay order. -/
theorem HasScaledSphereSourceDecay.congr {J a c : ℝ} {f g : ℝ → Space → ℝ}
    (hf : HasScaledSphereSourceDecay J a c f)
    (h : ∀ t ≥ a, ∀ y : UnitSphere, f t y = g t y) :
    HasScaledSphereSourceDecay J a c g := by
  intro w j
  obtain ⟨M, hM, hbound⟩ := hf w j
  refine ⟨M, hM, fun t ht y ↦ ?_⟩
  rw [← funext (h t ht)]
  exact hbound t ht y

/-- Any two ambient sources with the same spherical trace on the slab
satisfy exactly the same intrinsic angular decay condition. -/
theorem hasScaledSphereSourceDecay_congr_iff {J a c : ℝ} {f g : ℝ → Space → ℝ}
    (h : ∀ t ≥ a, ∀ y : UnitSphere, f t y = g t y) :
    HasScaledSphereSourceDecay J a c f ↔ HasScaledSphereSourceDecay J a c g :=
  ⟨fun hf ↦ hf.congr h, fun hg ↦ hg.congr (fun t ht y ↦ (h t ht y).symm)⟩

/-- The real heat inverse on the slab depends only on the source values on
the sphere for times at or after its base. -/
theorem angularHeatInverse_congr_on_timeSlab {r b a : ℝ} {f g : ℝ → Space → ℝ}
    (h : ∀ t ≥ a, ∀ y : UnitSphere, f t y = g t y) {t : ℝ} (ht : a ≤ t) (y : UnitSphere) :
    angularHeatInverse r b a f t y = angularHeatInverse r b a g t y := by
  unfold angularHeatInverse
  refine tsum_congr fun l ↦ ?_
  have hm : EqOn (heatSourceMode f y l) (heatSourceMode g y l) (Ici a) := by
    intro u hu
    unfold heatSourceMode zonalIntegral
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w ↦ congrArg (_ * ·) (h u hu w)
  unfold heatModeInverse
  have hinterval :
      (∫ u in a..t, Real.exp (zonalEigen r l * u) * heatSourceMode f y l u) =
        ∫ u in a..t, Real.exp (zonalEigen r l * u) * heatSourceMode g y l u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun u hu ↦ congrArg (_ * ·) (hm hu.1)
  rw [hinterval]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioi
    (fun u hu ↦ congrArg (_ * ·) (hm (mem_Ioi.mp hu).le))

/-- The complex heat inverse inherits dependence only on the source trace on
the closed time slab. -/
theorem complexAngularHeatInverse_congr_on_timeSlab {J b a : ℝ} {f g : ℝ → Space → ℂ}
    (h : ∀ t ≥ a, ∀ y : UnitSphere, f t y = g t y) {t : ℝ} (ht : a ≤ t) (y : UnitSphere) :
    complexAngularHeatInverse J b a f t y = complexAngularHeatInverse J b a g t y := by
  unfold complexAngularHeatInverse
  rw [angularHeatInverse_congr_on_timeSlab
    (f := fun u x ↦ (f u x).re) (g := fun u x ↦ (g u x).re)
    (fun t ht y ↦ congrArg Complex.re (h t ht y)) ht y,
    angularHeatInverse_congr_on_timeSlab
      (f := fun u x ↦ (f u x).im) (g := fun u x ↦ (g u x).im)
      (fun t ht y ↦ congrArg Complex.im (h t ht y)) ht y]

/-- The explicit ambient source specialized to the projections and tapers of
the inward packets. -/
@[expose] noncomputable def inwardPacketHeatSourceAmbient {ι : Type*} [Fintype ι]
    {a J r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (i : ℕ) :
    ℝ → Space → ℂ :=
  curry (globalInwardHeatSourceAmbient P d Λ c ℓ H F
    (fun k j ↦ inwardChartSlowPotential (p k) J hB hBC (H j))
    (fun k j ↦ contDiffOn_inwardChartSlowPotential (p k) hB hBC hCJ (hH j))
    (fun k x ↦ frameProjection (p k) (J • x))
    (fun k x ↦ radialCutoff hr hrR (x - (p k : Space))) i)

/-- The explicit packet source is jointly smooth on the closed time slab. -/
theorem contDiffOn_inwardPacketHeatSourceAmbient {ι : Type*} [Fintype ι]
    {a J r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (i : ℕ) :
    ContDiffOn ℝ ∞ (uncurry (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p
      hr hrR hB hBC hCJ i)) (Ici a ×ˢ (univ : Set Space)) := by
  rw [inwardPacketHeatSourceAmbient, uncurry_curry]
  exact contDiffOn_globalInwardHeatSourceAmbient P d Λ c ℓ hH F _ _
    (fun k ↦ (contDiff_frameProjection (p k)).comp (contDiff_id.const_smul J))
    (fun k ↦ (contDiff_radialCutoff hr hrR).comp (contDiff_id.sub contDiff_const)) i

/-- The explicit ambient formula restricts to the patched packet source,
including at the initial time. -/
theorem inwardPacketHeatSourceAmbient_restrict {ι : Type*} [Fintype ι]
    {a J r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (i : ℕ) (t : Ici a) (y : UnitSphere) :
    inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y =
      inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y := by
  unfold inwardPacketHeatSourceAmbient
  rw [curry_apply, globalInwardHeatSourceAmbient_apply, inwardPacketHeatSource,
    globalInwardHeatSource, globalInwardHeatSource,
    inward_slow_heat_source_comp_chart a c ℓ H (fun y : UnitSphere ↦ (y : Space))]
  rfl

/-- The explicit inward packet forcing yields the global heat equation and
the packet-core chart identity from the decay of its intrinsic angular words.
The globally smooth extension used in the proof is supplied by closed-slab
source regularity. -/
theorem inward_packet_heat_solution_intrinsic {ι : Type*} [Fintype ι] {a J b s r R B C : ℝ}
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hs : 0 < s) (hsb : s ≤ b)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (hrB : J * r ≤ B) (hsep : Pairwise fun k l ↦ r + R ≤ dist (p k) (p l))
    (i : ℕ)
    (hre : HasScaledSphereSourceDecay J a s (fun t x ↦
      (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t x).re))
    (him : HasScaledSphereSourceDecay J a s (fun t x ↦
      (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t x).im)) :
    let U := complexAngularHeatInverse J b a
      (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i)
    (∀ (t : Ici a) (y : UnitSphere), HasDerivWithinAt (fun u ↦ U u y)
      (inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y +
        ((1 / (2 * J)) ^ 2 : ℝ) • complexSphereLaplacian (U t) y) (Ici a) t) ∧
    ∃ G : ℝ × Space → ℂ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
      (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = U t y) ∧
      ∀ (t : Ici a) (k : ι) (y : UnitSphere), dist y (p k) ≤ r →
        let w := frameProjection (p k) (J • (y : Space))
        let z : profileDomain a := ⟨(t, w), t.property, mem_univ _⟩
        let D := inwardProfileOperators a P d Λ
        let Gb := radialPotentialCoeff a c ℓ
        let H₀ := fun j ↦ SlowProfile.zeroMode
          (inwardChartSlowPotential (p k) J hB hBC (H j))
          (contDiffOn_inwardChartSlowPotential (p k) hB hBC hCJ (hH j))
        let source := inwardJointHeatSource i (profileVelocity D (F k) H₀ Gb)
          (profileVelocity D 0 0 Gb) z
        let V := fun u q ↦ G (u, J⁻¹ • frameChart (p k) J q)
        HasDerivWithinAt (fun u ↦ U u y)
          (source + ((1 / (2 * J)) ^ 2 : ℝ) • complexSphereLaplacian (U t) y) (Ici a) t ∧
        inwardChartHeatOperator (fun x ↦ V x.1 x.2) z =
          source - (1 / 4 : ℝ) • ((J ^ 2)⁻¹ •
            (iteratedFDeriv ℝ 2 (V t) w ![w, w] + (2 : ℝ) • fderiv ℝ (V t) w w)) := by
  let A := inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i
  obtain ⟨f, hf, hsource⟩ :=
    exists_contDiff_inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i
  have htrace (t : ℝ) (ht : a ≤ t) (y : UnitSphere) : f t y = A t y :=
    (hsource ⟨t, ht⟩ y).trans
      (inwardPacketHeatSourceAmbient_restrict P d Λ c ℓ H hH F p hr hrR hB hBC hCJ
        i ⟨t, ht⟩ y).symm
  have hfre := hre.congr (g := fun t x ↦ (f t x).re)
    (fun t ht y ↦ congrArg Complex.re (htrace t ht y).symm)
  have hfim := him.congr (g := fun t x ↦ (f t x).im)
    (fun t ht y ↦ congrArg Complex.im (htrace t ht y).symm)
  obtain ⟨hEq, G, hG, hAgree, hCore⟩ :=
    inward_packet_heat_solution P d Λ c ℓ H hH F p hJ ha hb hs hsb
      hr hrR hB hBC hCJ hrB hsep i hf hfre hfim hsource
  have hInv (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      complexAngularHeatInverse J b a f t y = complexAngularHeatInverse J b a A t y :=
    complexAngularHeatInverse_congr_on_timeSlab htrace ht y
  have hLap (t : Ici a) :
      complexSphereLaplacian (complexAngularHeatInverse J b a f t) =
        complexSphereLaplacian (complexAngularHeatInverse J b a A t) :=
    congrArg complexSphereLaplacian (funext (hInv t t.property))
  refine ⟨fun t y ↦ ?_, G, hG, fun t ht y ↦ (hAgree t ht y).trans (hInv t ht y), ?_⟩
  · have hd := (hEq t y).congr (fun u hu ↦ (hInv u hu y).symm) (hInv t t.property y).symm
    rwa [hLap t] at hd
  · intro t k y hy
    obtain ⟨hd, hchart⟩ := hCore t k y hy
    refine ⟨?_, hchart⟩
    have hd' := hd.congr (fun u hu ↦ (hInv u hu y).symm) (hInv t t.property y).symm
    rwa [hLap t] at hd'

end NLW
