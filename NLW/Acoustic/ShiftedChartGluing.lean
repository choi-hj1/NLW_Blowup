module

public import NLW.Acoustic.ShiftedCartesianAssembly
public import NLW.Acoustic.GraphTrialShiftedSourceJets
public import NLW.Acoustic.InteriorCartesianLinearization

/-! # Gluing the Cartesian fields of the shifted acoustic solve

The Cartesian interior profile is used near the axis. Away from the axis the
outer profile is read in regular null coordinates, undoing the radial scalar
conjugation and the translation of the slow clock. An open overlap permits
patching by germs rather than by matching derivatives at a single radius.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => Angles × ℝ × Space
local notation "ST" => ℝ × Space

/-- The interior unknown in physical similarity variables. Unlike the polar
representation, this pullback makes sense smoothly at the axis. -/
@[expose] noncomputable def shiftedInteriorCartesian (f : Slow → ℝ) (z : Slow) : ℝ :=
  f (z.1, similarityToHyperboloid z.2)

/-- The regular null chart on a nonaxis similarity point. -/
@[expose] noncomputable def shiftedCartesianNullChart (α L : ℝ) (z : Slow) : Outer :=
  (z.1, (nullPlaneCoords (α * L) 1 ‖z.2‖).2, (sphereNormalize z.2 : Space))

/-- Read the outer unknown in similarity variables. `H` and `d` are read in
regular null coordinates, as in the seed's overlap conjugation. -/
@[expose] noncomputable def shiftedOuterCartesian (α L ε : ℝ) (Ω : Angles)
    (H d : ℝ → ℝ) (F : Outer → ℝ) (z : Slow) : ℝ :=
  acousticOuterFieldToBall Ω ε id H d F (shiftedCartesianNullChart α L z)

/-- Smoothness of the interior pullback, including the axis. -/
theorem contDiffAt_shiftedInteriorCartesian {m : ℕ∞ω} {f : Slow → ℝ} {z : Slow}
    (hz : ‖z.2‖ < 1) (hf : ContDiffAt ℝ m f (z.1, similarityToHyperboloid z.2)) :
    ContDiffAt ℝ m (shiftedInteriorCartesian f) z := by
  have hx : ContDiffAt ℝ m (fun p : Slow ↦ similarityToHyperboloid p.2) z :=
    (contDiffAt_similarityToHyperboloid_of_norm_lt_one hz).fun_comp z contDiffAt_snd
  change ContDiffAt ℝ m (fun p : Slow ↦ f (p.1, similarityToHyperboloid p.2)) z
  exact hf.fun_comp z (contDiffAt_fst.prodMk hx)

/-- The null pullback is smooth off the axis, without excluding the light cone. -/
theorem contDiffAt_shiftedCartesianNullChart {m : ℕ∞ω} {α L : ℝ} {z : Slow}
    (hm : m ≤ ∞) (hαL : α * L ≠ 0) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ m (shiftedCartesianNullChart α L) z := by
  have hn : ContDiffAt ℝ m (fun p : Slow ↦ ‖p.2‖) z :=
    (contDiffAt_norm ℝ hz).fun_comp z contDiffAt_snd
  have hk : ContDiffAt ℝ m (fun p : Slow ↦ (nullPlaneCoords (α * L) 1 ‖p.2‖).2) z := by
    change ContDiffAt ℝ m (fun p : Slow ↦ (1 - ‖p.2‖) / (α * L * (1 + ‖p.2‖))) z
    exact (contDiffAt_const.sub hn).div (contDiffAt_const.mul (contDiffAt_const.add hn))
      (mul_ne_zero hαL (by positivity))
  exact contDiffAt_fst.prodMk (hk.prodMk
    (((contDiffAt_sphereNormalize hz).of_le hm).fun_comp z contDiffAt_snd))

/-- Undoing the conjugation and changing coordinates preserves the order of
regularity of the outer field. Only regularity at the chart image is needed. -/
theorem contDiffAt_shiftedOuterCartesian {m : ℕ∞ω} {α L ε : ℝ} {Ω : Angles}
    {H d : ℝ → ℝ} {F : Outer → ℝ} {z : Slow}
    (hm : m ≤ ∞) (hαL : α * L ≠ 0) (hz : z.2 ≠ 0) :
    let q := shiftedCartesianNullChart α L z
    ContDiffAt ℝ m H q.2.1 → ContDiffAt ℝ m d q.2.1 → d q.2.1 ≠ 0 →
    ContDiffAt ℝ m F (q.1 + (H q.2.1 / ε) • Ω, q.2) →
    ContDiffAt ℝ m (shiftedOuterCartesian α L ε Ω H d F) z := by
  intro q hH hd hd₀ hF
  have hr : ContDiffAt ℝ m (fun p : Outer ↦ p.2.1) q := contDiffAt_snd.fst
  have ht : ContDiffAt ℝ m (fun p : Outer ↦ (p.1 + (H p.2.1 / ε) • Ω, p.2)) q :=
    (contDiffAt_fst.add (((hH.fun_comp q hr).div_const ε).smul contDiffAt_const)).prodMk
      contDiffAt_snd
  have h : ContDiffAt ℝ m (acousticOuterFieldToBall Ω ε id H d F) q :=
    ((hd.fun_comp q hr).inv hd₀).mul (hF.fun_comp q ht)
  change ContDiffAt ℝ m (acousticOuterFieldToBall Ω ε id H d F ∘
    shiftedCartesianNullChart α L) z
  exact h.comp z (contDiffAt_shiftedCartesianNullChart hm hαL hz)

/-- Glue at radius `r`, always using the regular interior representation
near zero when `r > 0`. -/
@[expose] noncomputable def shiftedCartesianGlue (r : ℝ) (inside outside : Slow → ℝ)
    (z : Slow) : ℝ :=
  if ‖z.2‖ ≤ r then inside z else outside z

private theorem shiftedCartesianGlue_eventuallyEq_interior {r₁ r r₂ : ℝ}
    {inside outside : Slow → ℝ} {z : Slow} (h₁ : r₁ < r) (h₂ : r < r₂)
    (hz : ‖z.2‖ ≤ r) (hmatch : ∀ p : Slow, ‖p.2‖ ∈ Ioo r₁ r₂ → inside p = outside p) :
    shiftedCartesianGlue r inside outside =ᶠ[𝓝 z] inside := by
  have hn : ContinuousAt (fun p : Slow ↦ ‖p.2‖) z := continuous_snd.norm.continuousAt
  rcases lt_or_eq_of_le hz with h | h
  · filter_upwards [hn.eventually_lt_const h] with p hp
    exact ite_eq_left hp.le
  · have hm : ‖z.2‖ ∈ Ioo r₁ r₂ := h.symm ▸ ⟨h₁, h₂⟩
    filter_upwards [hn (isOpen_Ioo.mem_nhds hm)] with p hp
    simp only [shiftedCartesianGlue, ← hmatch p hp, ite_self]

private theorem shiftedCartesianGlue_eventuallyEq_outer {r : ℝ}
    {inside outside : Slow → ℝ} {z : Slow} (hz : r < ‖z.2‖) :
    shiftedCartesianGlue r inside outside =ᶠ[𝓝 z] outside := by
  have hn : ContinuousAt (fun p : Slow ↦ ‖p.2‖) z := continuous_snd.norm.continuousAt
  filter_upwards [hn.eventually_const_lt hz] with p hp
  exact ite_eq_right (not_le.mpr hp)

private theorem periodic_shiftedCartesianGlue {r : ℝ} {a : Angles}
    {inside outside : Slow → ℝ} (hi : Periodic inside (a, 0))
    (ho : Periodic outside (a, 0)) : Periodic (shiftedCartesianGlue r inside outside) (a, 0) := by
  intro z
  have he : (z + (a, 0)).2 = z.2 := add_zero _
  simp only [shiftedCartesianGlue, he, hi z, ho z]

/-- **Chart gluing for the shifted inverse** (Theorem 3(i)). The chart profiles only need regularity
at the points that are read. Matching on the open annulus yields the interior germ at the seam and,
in particular, no polar regularity condition at the axis. -/
theorem contDiffOn_shiftedCartesianGlue {m : ℕ∞ω} {r₁ r r₂ R' α L ε : ℝ}
    {Ω : Angles} {H d : ℝ → ℝ} {f : Slow → ℝ} {F : Outer → ℝ}
    (hm : m ≤ ∞) (hr : 0 < r) (hrUnit : r < 1) (h₁ : r₁ < r) (h₂ : r < r₂) (hαL : α * L ≠ 0)
    (hf : ∀ z : Slow, ‖z.2‖ ≤ r →
      ContDiffAt ℝ m f (z.1, similarityToHyperboloid z.2))
    (hF : ∀ z : Slow, r < ‖z.2‖ → ‖z.2‖ < R' →
      let q := shiftedCartesianNullChart α L z
      ContDiffAt ℝ m H q.2.1 ∧ ContDiffAt ℝ m d q.2.1 ∧ d q.2.1 ≠ 0 ∧
        ContDiffAt ℝ m F (q.1 + (H q.2.1 / ε) • Ω, q.2))
    (hmatch : ∀ z : Slow, ‖z.2‖ ∈ Ioo r₁ r₂ →
      shiftedInteriorCartesian f z = shiftedOuterCartesian α L ε Ω H d F z) :
    ContDiffOn ℝ m (shiftedCartesianGlue r (shiftedInteriorCartesian f)
      (shiftedOuterCartesian α L ε Ω H d F)) (univ ×ˢ ball (0 : Space) R') := by
  intro z hz
  by_cases h : ‖z.2‖ ≤ r
  · exact ((contDiffAt_shiftedInteriorCartesian (h.trans_lt hrUnit) (hf z h)).congr_of_eventuallyEq
      (shiftedCartesianGlue_eventuallyEq_interior h₁ h₂ h hmatch)).contDiffWithinAt
  · have hz₀ : z.2 ≠ 0 := norm_pos_iff.mp (hr.trans (lt_of_not_ge h))
    obtain ⟨hH, hd, hd₀, hFz⟩ := hF z (lt_of_not_ge h) (mem_ball_zero_iff.mp hz.2)
    exact ((contDiffAt_shiftedOuterCartesian hm hαL hz₀ hH hd hd₀ hFz).congr_of_eventuallyEq
      (shiftedCartesianGlue_eventuallyEq_outer (lt_of_not_ge h))).contDiffWithinAt

/-- The outer source's physical sampling map inverts the pullback of the
unknown, including the radial clock translation. This is valid on either
side of the light cone. -/
theorem acousticTrialOuterPhysicalPoint_shiftedCartesianNullChart
    {α L : ℝ} (hαL : α * L ≠ 0) (ε : ℝ) (Ω : Angles) (H : ℝ → ℝ)
    {z : Slow} (hz : z.2 ≠ 0) :
    let q := shiftedCartesianNullChart α L z
    acousticTrialOuterPhysicalPoint α L ε Ω H id id
      (q.1 + (H q.2.1 / ε) • Ω, q.2) = z := by
  let t := ‖z.2‖
  let κ := (nullPlaneCoords (α * L) 1 t).2
  have hp : 0 < 1 + t := by dsimp [t]; positivity
  have hk : α * L * κ = (1 - t) / (1 + t) := by
    change α * L * ((1 - t) / (α * L * (1 + t))) = _
    rw [← div_div, mul_div_assoc' (α * L) ((1 - t) / (α * L)) (1 + t),
      show α * L * ((1 - t) / (α * L)) = 1 - t from
      (mul_div_assoc' (α * L) (1 - t) (α * L)).trans (mul_div_cancel_left₀ _ hαL)]

  have hd : 1 + (1 - t) / (1 + t) = 2 / (1 + t) := by
    field_simp [hp.ne']
    ring
  have ht : (1 - α * L * κ) / (1 + α * L * κ) = t := by
    rw [hk, hd]
    apply (div_eq_iff (div_ne_zero two_ne_zero hp.ne')).2
    field_simp [hp.ne']
    ring
  change ((z.1 + (H κ / ε) • Ω) - (H κ / ε) • Ω,
    ((1 - α * L * κ) / (1 + α * L * κ)) • (sphereNormalize z.2 : Space)) = z
  rw [add_sub_cancel_right, ht, coe_sphereNormalize_of_ne_zero hz, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

/-- Matching the continued potential to the translated and conjugated
interior potential gives the Cartesian overlap identity. The match is
imposed only on the supplied open collar, not at the center. -/
theorem shiftedCartesian_match_of_outer_chart {α L ε : ℝ} (hαL : α * L ≠ 0)
    {Ω : Angles} {H d : ℝ → ℝ} {f : Slow → ℝ} {F : Outer → ℝ}
    {z : Slow} (hz : z.2 ≠ 0) :
    let q := shiftedCartesianNullChart α L z
    let p : Outer := (q.1 + (H q.2.1 / ε) • Ω, q.2)
    d q.2.1 ≠ 0 →
    F p = d p.2.1 * shiftedInteriorCartesian f
      (acousticTrialOuterPhysicalPoint α L ε Ω H id id p) →
    shiftedInteriorCartesian f z = shiftedOuterCartesian α L ε Ω H d F z := by
  intro q p hd hF
  have h := acousticTrialOuterPhysicalPoint_shiftedCartesianNullChart hαL ε Ω H hz
  change acousticTrialOuterPhysicalPoint α L ε Ω H id id p = z at h
  change shiftedInteriorCartesian f z = (d q.2.1)⁻¹ * F p
  rw [hF, h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- Each common chart period survives the gluing. The radial clock
translation commutes with the addition of a constant angle. -/
theorem periodic_shiftedCartesianGlue_of_charts (r α L ε : ℝ) (Ω a : Angles)
    (H d : ℝ → ℝ) {f : Slow → ℝ} {F : Outer → ℝ}
    (hf : Periodic f (a, 0)) (hF : Periodic F (a, 0)) :
    Periodic (shiftedCartesianGlue r (shiftedInteriorCartesian f)
      (shiftedOuterCartesian α L ε Ω H d F)) (a, 0) := by
  apply periodic_shiftedCartesianGlue
  · rintro ⟨θ, y⟩
    simpa only [Prod.mk_add_mk, add_zero, shiftedInteriorCartesian] using hf (θ, similarityToHyperboloid y)
  · rintro ⟨θ, y⟩
    rw [Prod.mk_add_mk, add_zero]
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    let s := (H κ / ε) • Ω
    change (d κ)⁻¹ * F (θ + a + s, κ, (sphereNormalize y : Space)) =
      (d κ)⁻¹ * F (θ + s, κ, (sphereNormalize y : Space))
    rw [add_right_comm θ a s]
    apply congrArg ((d κ)⁻¹ * ·)
    simpa only [Prod.mk_add_mk, add_zero] using hF (θ + s, κ, (sphereNormalize y : Space))

/-- Local equality in the full slow variables implies local equality of the
physical time slice with the corresponding initial angle. -/
theorem graphTrialBallSlowSlice_eventuallyEq_of_eventuallyEq {rate η : Angles}
    {f g : Slow → ℝ} {y : Space} (h : f =ᶠ[𝓝 (η, y)] g) :
    graphTrialBallSlowSlice rate η f =ᶠ[𝓝 ((0 : ℝ), y)] graphTrialBallSlowSlice rate η g := by
  let T : ST → Slow := fun q ↦ (q.1 • rate + η, q.2)
  have hc : Continuous T := ((continuous_fst.smul continuous_const).add continuous_const).prodMk
    continuous_snd
  have ht : T (0, y) = (η, y) := by simp [T]
  have hT : Tendsto T (𝓝 (0, y)) (𝓝 (η, y)) := ht ▸ hc.continuousAt
  exact hT.eventually h

/-- Locality transfers the piecewise shifted equations to the glued field,
including the seam. The two equations can be verified separately in their
respective coordinates. -/
theorem shiftedCartesianGlue_solves {r₁ r r₂ R α δ γ : ℝ} (rate : Angles)
    {base b inside outside : Slow → ℝ}
    (h₁ : r₁ < r) (h₂ : r < r₂)
    (hmatch : ∀ z : Slow, ‖z.2‖ ∈ Ioo r₁ r₂ → inside z = outside z)
    (hi : ∀ η y, y ∈ closedBall (0 : Space) R → ‖y‖ ≤ r →
      graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
        (graphTrialBallSlowSlice rate η inside) (0, y) = b (η, y))
    (ho : ∀ η y, y ∈ closedBall (0 : Space) R → r < ‖y‖ →
      graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
        (graphTrialBallSlowSlice rate η outside) (0, y) = b (η, y)) :
    ∀ η y, y ∈ closedBall (0 : Space) R →
      graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
        (graphTrialBallSlowSlice rate η (shiftedCartesianGlue r inside outside)) (0, y) = b (η, y) := by
  intro η y hy
  by_cases h : ‖y‖ ≤ r
  · rw [← hi η y hy h]
    exact graphTrialShiftedPhaseLinearization_congr_of_eventuallyEq _ _ _ _
      (graphTrialBallSlowSlice_eventuallyEq_of_eventuallyEq
        (shiftedCartesianGlue_eventuallyEq_interior h₁ h₂ h hmatch))
  · rw [← ho η y hy (lt_of_not_ge h)]
    exact graphTrialShiftedPhaseLinearization_congr_of_eventuallyEq _ _ _ _
      (graphTrialBallSlowSlice_eventuallyEq_of_eventuallyEq
        (shiftedCartesianGlue_eventuallyEq_outer (lt_of_not_ge h)))

/-- The background in the shifted linearization may also be replaced by
any representative of its physical spacetime germ. -/
theorem graphTrialShiftedPhaseLinearization_congr_base {α δ γ : ℝ}
    {ψ φ : ST → ℝ} {z : ST} (u : ST → ℝ) (h : ψ =ᶠ[𝓝 z] φ) :
    graphTrialShiftedPhaseLinearization α δ γ ψ u z =
      graphTrialShiftedPhaseLinearization α δ γ φ u z := by
  unfold graphTrialShiftedPhaseLinearization
  rw [trialDegreeJet_congr_of_eventuallyEq _ _ _ _ h]

/-- Transfer the inhomogeneous interior equation in the smooth hyperboloid
frame to the physical operator, with the same argument at the axis. -/
theorem shiftedInteriorCartesian_solves_at
    {α L δ γ ε : ℝ} (hα : 0 < α) (hL : 0 < L) (hLam : α * L < 1) (hε : ε ≠ 0)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (rate η : Angles)
    {base b f : Slow → ℝ} {g : ST → ℝ} {y : Space} (hy : ‖y‖ < 1)
    (hbase : graphTrialBallSlowSlice rate η base =ᶠ[𝓝 (0, y)] interiorSimilarityGraph g) :
    let x : ST := (0, similarityToHyperboloid y)
    let u := graphTrialBallSlowSlice rate η f
    let U := acousticInteriorCenteredVariation γ 0 u
    let c := α * ε / 2
    let p := acousticInteriorCartesianFirst e g x
    let K := acousticInteriorCartesianSecond e g x
    ContDiffAt ℝ 2 g x → ContDiffAt ℝ 2 u x →
    0 < seedSlope p → 0 < seedSpacelike p →
    graphTrialAcoustic α δ (fun q : ST × ℝ ↦ interiorSimilarityGraph g q.1) ((0, y), 0) = 0 →
    acousticInteriorVariation α δ p (c • acousticInteriorCartesianFirst e U x)
      K (c • acousticInteriorCartesianSecond e U x) / c =
        (seedSpacelike p / seedSlope p) * b (η, y) →
    graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
      (graphTrialBallSlowSlice rate η (shiftedInteriorCartesian f)) (0, y) = b (η, y) := by
  intro x u U c p K hg hu hw hW hzero hsource
  rw [graphTrialShiftedPhaseLinearization_congr_base _ hbase]
  apply mul_left_cancel₀ (div_ne_zero hW.ne' hw.ne')
  exact (graphTrialShiftedPhaseLinearization_interiorCartesian_source
    (γ := γ) hα hL hLam hε e hy hg hu hw hW hzero).symm.trans hsource

/-- Time slicing commutes with reading the translated and conjugated
potential in the null chart. -/
theorem graphTrialBallSlowSlice_shiftedOuterCartesian (α L ε : ℝ)
    (rate Ω η : Angles) (H d : ℝ → ℝ) (F : Outer → ℝ) :
    graphTrialBallSlowSlice rate η (shiftedOuterCartesian α L ε Ω H d F) =
      fun y : ST ↦ acousticOuterFieldToBall Ω ε id H d F
        (y.1 • rate + η, (nullPlaneCoords (α * L) 1 ‖y.2‖).2, (sphereNormalize y.2 : Space)) := rfl

/-- A solution of the normalized scalar continuation equation solves the
physical shifted equation at the same nonaxis point. The variation `V` is
in the regular null representation after undoing the conjugation; the
factor in the equation is the continuation source multiplier. -/
theorem shiftedOuterCartesian_solves_at {α L δ γ ε d : ℝ}
    {G V : ℝ × ℝ × Space → ℝ} {z : ST} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hLam : α * L < 1) (hy : z.2 ≠ 0)
    (hε : ε ≠ 0) (hd₀ : d ≠ 0) {base : ST → ℝ} {b : ℝ}
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet} :
    let ψ := outerSimilarityGraph α L G
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let u : ST → ℝ := fun y ↦ V (y.1, (nullPlaneCoords (α * L) 1 ‖y.2‖).2,
      (sphereNormalize y.2 : Space))
    let q := (z.1, κ, (ang : Space))
    let P := fun s (x : ℝ × ℝ × Space) ↦ G x +
      s * (ε / 2) * Real.exp (-γ * (x.1 - z.1)) * V x
    let j := fun s ↦ scaledAcousticGraphJet (nullSphereRadius (α * L)) (P s) z.1 κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    base =ᶠ[𝓝 z] ψ → ContDiffAt ℝ 2 ψ z → ContDiffAt ℝ 2 u z →
    1 + (trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1)
      trialChartDirection 0 ψ z).2.1 0 ≠ 0 →
    (let J := trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection 0 ψ z
     trialAcousticMassSq (z, J.1, J.2.1) ≠ 0) →
    ScaledAcousticJet.chartDenom α L κ ≠ 0 →
    (∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (P s) q ∧
      0 < phaseGraphSlope α (P s) q ∧ 0 < phaseGraphMetricNumerator α L (P s) z.1 κ ang) →
    HasDerivAt p v 0 → HasDerivAt H K 0 →
    graphTrialAcoustic α δ (fun w : ST × ℝ ↦ ψ w.1) (z, 0) = 0 →
    d * ε * (acousticOuterPrincipal α L κ (p 0) K +
      fderiv ℝ (fun a ↦ acousticOuterResidual α L κ δ a (H 0)) (p 0) v) =
      (d * ε ^ 2 / 4) * (α * acousticOuterNumerator α L κ (p 0) / acousticOuterSlope α (p 0)) * b →
    graphTrialShiftedPhaseLinearization α δ γ base u z = b := by
  intro ψ κ ang u q P j p H hbase hψ hu hs hm hd hnear hp hH hz heq
  have h0 := hnear.self_of_nhds
  have hw : acousticOuterSlope α (p 0) ≠ 0 := h0.2.1.ne'
  have hN : acousticOuterNumerator α L κ (p 0) ≠ 0 :=
    (scaledAcousticGraphJet_numerator_eq (α := α) (L := L) (a := z.1) (κ := κ)
      (G := P 0) he (h0.1.differentiableAt (by simp))).trans_ne h0.2.2.ne'
  have hc : (d * ε ^ 2 / 4) * (α * acousticOuterNumerator α L κ (p 0) /
      acousticOuterSlope α (p 0)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hd₀ (pow_ne_zero _ hε)) (by norm_num))
      (div_ne_zero (mul_ne_zero hα.ne' hN) hw)
  rw [graphTrialShiftedPhaseLinearization_congr_base _ hbase]
  have htransport := graphTrialShiftedPhaseLinearization_outer_source
    (δ := δ) (γ := γ) (ε := ε) (d := d) (G := G) (V := V) (z := z) (v := v) (K := K)
    he hα hL hLam hy hψ hu hs hm hd hnear hp hH hz
  apply mul_left_cancel₀ hc
  exact htransport.symm.trans heq

/-- **Periodic Cartesian assembly from chart solutions** (Theorem 3(i)). Given the interior and
continued fields, this supplies the open-ball witness used by
`graph_join_shifted_solves_of_open_ball`, without imposing any boundary condition or uniqueness on
the physical ball. -/
theorem exists_shifted_cartesian_solution_of_matched_charts
    {m : ℕ} {L₁ L₂ r₁ r r₂ R R' α L δ γ ε : ℝ} (rate Ω : Angles)
    {H d : ℝ → ℝ} {base b f : Slow → ℝ} {F : Outer → ℝ}
    (hRR' : R < R') (hr : 0 < r) (hrUnit : r < 1)
    (h₁ : r₁ < r) (h₂ : r < r₂) (hαL : α * L ≠ 0)
    (hf : ∀ z : Slow, ‖z.2‖ ≤ r →
      ContDiffAt ℝ m f (z.1, similarityToHyperboloid z.2))
    (hF : ∀ z : Slow, r < ‖z.2‖ → ‖z.2‖ < R' →
      let q := shiftedCartesianNullChart α L z
      ContDiffAt ℝ m H q.2.1 ∧ ContDiffAt ℝ m d q.2.1 ∧ d q.2.1 ≠ 0 ∧
        ContDiffAt ℝ m F (q.1 + (H q.2.1 / ε) • Ω, q.2))
    (hf₁ : Periodic f ((L₁, 0), 0)) (hf₂ : Periodic f ((0, L₂), 0))
    (hF₁ : Periodic F ((L₁, 0), 0)) (hF₂ : Periodic F ((0, L₂), 0))
    (hmatch : ∀ z : Slow, ‖z.2‖ ∈ Ioo r₁ r₂ →
      shiftedInteriorCartesian f z = shiftedOuterCartesian α L ε Ω H d F z)
    (hi : ∀ η y, y ∈ closedBall (0 : Space) R → ‖y‖ ≤ r →
      graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
        (graphTrialBallSlowSlice rate η (shiftedInteriorCartesian f)) (0, y) = b (η, y))
    (ho : ∀ η y, y ∈ closedBall (0 : Space) R → r < ‖y‖ →
      graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
        (graphTrialBallSlowSlice rate η (shiftedOuterCartesian α L ε Ω H d F)) (0, y) = b (η, y)) :
    ∃ (u : Slow → ℝ) (S : ℝ), R < S ∧ ContDiffOn ℝ m u (univ ×ˢ ball (0 : Space) S) ∧
      Periodic u ((L₁, 0), 0) ∧ Periodic u ((0, L₂), 0) ∧
      ∀ η y, y ∈ closedBall (0 : Space) R →
        graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
          (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y) :=
  ⟨_, R', hRR', contDiffOn_shiftedCartesianGlue (by simp) hr hrUnit h₁ h₂ hαL hf hF hmatch,
    periodic_shiftedCartesianGlue_of_charts r α L ε Ω _ H d hf₁ hF₁,
    periodic_shiftedCartesianGlue_of_charts r α L ε Ω _ H d hf₂ hF₂,
    shiftedCartesianGlue_solves rate h₁ h₂ hmatch hi ho⟩

/-- Radius and null coordinate order are reversed, also past the light cone. -/
theorem lt_interiorSimilarityRadius_iff {α L κ t : ℝ} (hαL : 0 < α * L)
    (hd : 0 < 1 + α * L * κ) (ht : 0 ≤ t) :
    t < interiorSimilarityRadius α L κ ↔ κ < (nullPlaneCoords (α * L) 1 t).2 := by
  rw [interiorSimilarityRadius, lt_div_iff₀ hd]
  change t * (1 + α * L * κ) < 1 - α * L * κ ↔ κ < (1 - t) / (α * L * (1 + t))
  rw [lt_div_iff₀ (mul_pos hαL (by positivity))]
  constructor <;> intro h <;> linarith only [h]

/-- Every short continuation past `κ = -1/4` with positive chart
 denominator yields an open Cartesian ball strictly beyond the endpoint. -/
theorem fullConeSimilarityRadius_lt_of_null_extension {α L κ : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hlam : α * L < 1)
    (hd : 0 < 1 + α * L * κ) (hκ : κ < -(1 / 4 : ℝ)) :
    fullConeSimilarityRadius α L < interiorSimilarityRadius α L κ := by
  have hαL := mul_pos hα hL
  have hR := one_lt_fullConeSimilarityRadius hα hL hlam
  apply (lt_interiorSimilarityRadius_iff hαL hd (zero_le_one.trans hR.le)).2
  have he : (nullPlaneCoords (α * L) 1 (fullConeSimilarityRadius α L)).2 = -(1 / 4 : ℝ) := by
    have hp : 0 < 4 - α * L := by linarith only [hlam]
    have hden : 0 < α * L * (1 + fullConeSimilarityRadius α L) := by positivity
    change (1 - fullConeSimilarityRadius α L) / (α * L * (1 + fullConeSimilarityRadius α L)) = _
    apply (div_eq_iff hden.ne').2
    rw [fullConeSimilarityRadius]
    field_simp [hp.ne']
    ring
  rwa [he]

end NLW
