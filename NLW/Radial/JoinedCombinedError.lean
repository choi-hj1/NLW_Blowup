module

public import NLW.Radial.JoinedErrorReadback
public import NLW.Radial.JoinedLocalMultiplierSeam
public import NLW.Radial.JoinedNativeBasic

import all NLW.Radial.JoinedNativeBasic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The signed regularized error in the joined test

The local part of the test can be estimated in common coordinates, not by
bounding its two restrictions independently. We give the radial principal
calculation and separate the native readback by the chart of the source.
-/

public section

open Set MeasureTheory Filter
open scoped Interval InnerProductSpace Topology

namespace NLW

private theorem abs_intervalIntegral_mul_sq_le {a b M : ℝ} (hab : a ≤ b)
    {d u : ℝ → ℝ} (hd : IntervalIntegrable d volume a b)
    (hu : Continuous u) (hM : ∀ x ∈ Icc a b, |d x| ≤ M) :
    |∫ x in a..b, d x * u x ^ 2| ≤ M * ∫ x in a..b, u x ^ 2 := by
  have hi : IntervalIntegrable (fun x => d x * u x ^ 2) volume a b :=
    hd.mul_continuousOn (hu.pow 2).continuousOn
  calc
    _ ≤ ∫ x in a..b, |d x * u x ^ 2| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ x in a..b, M * u x ^ 2 := by
      apply intervalIntegral.integral_mono_on hab hi.abs (((hu.pow 2).const_mul M).intervalIntegrable a b)
      intro x hx
      rw [abs_mul, abs_of_nonneg (sq_nonneg (u x))]
      exact mul_le_mul_of_nonneg_right (hM x hx) (sq_nonneg _)
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- Section 5.4, Lemma 5.6: the scalar radial principal term in a common coordinate only costs the
squared first jet. The weights include the sign and Jacobian of transport, so the matching trace
cancels, rather than being estimated by a separate trace inequality. -/
theorem abs_integral_joined_radial_principal_le {a s b M : ℝ}
    (has : a ≤ s) (hsb : s ≤ b) {l r l' r' u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hl : ContinuousOn l (Icc a s)) (hr : ContinuousOn r (Icc s b))
    (hlD : ∀ x ∈ Ioo a s, HasDerivAt l (l' x) x)
    (hrD : ∀ x ∈ Ioo s b, HasDerivAt r (r' x) x)
    (hlI : IntervalIntegrable l' volume a s) (hrI : IntervalIntegrable r' volume s b)
    (hseam : l s = r s) (ha : l a * u a ^ 2 = 0) (hb : r b * u b ^ 2 = 0)
    (hlM : ∀ x ∈ Icc a s, |l' x| ≤ M) (hrM : ∀ x ∈ Icc s b, |r' x| ≤ M) :
    |(∫ x in a..s, l x * (u x * deriv u x)) + (∫ x in s..b, r x * (u x * deriv u x))| ≤
      (M / 2) * ∫ x in a..b, u x ^ 2 := by
  have hd (x : ℝ) : HasDerivAt (fun y => u y ^ 2 / 2) (u x * deriv u x) x := by
    convert ((hu.differentiable_one x).hasDerivAt.pow 2).div_const 2 using 1
    ring
  have he := integral_mul_deriv_across_seam has hsb ((hu.continuous.pow 2).div_const 2).continuousOn
    (fun x _ => hd x) ((hu.continuous.mul (hu.continuous_deriv le_rfl)).intervalIntegrable a b)
    hl hr hlD hrD hlI hrI hseam
  simp only [Pi.pow_apply, ← mul_div_assoc, ha, hb, zero_div, sub_zero, zero_sub,
    intervalIntegral.integral_div, ← add_div] at he
  rw [he, abs_neg, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ ((M * ∫ x in a..s, u x ^ 2) + (M * ∫ x in s..b, u x ^ 2)) / 2 :=
      div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
        (abs_intervalIntegral_mul_sq_le has hlI hu.continuous hlM)
        (abs_intervalIntegral_mul_sq_le hsb hrI hu.continuous hrM))) (by norm_num)
    _ = _ := by
      rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals (f := fun x => u x ^ 2)
        ((hu.continuous.pow 2).intervalIntegrable a s) ((hu.continuous.pow 2).intervalIntegrable s b)]
      ring

section PhysicalRadial

variable {ε ℓ α : ℝ} {v : ℝ → ℝ}
local notation "c" => radialOuterCoefficients ε ℓ α v

/-- Section 5.4, Lemma 5.6: the radial-radial tensor term after transport to the shell coordinate
and division by the interface weight. Here `u` is the common radial first jet. The actual normalized
radial test has coefficient `1` on the shell, and its continued ball coefficient has trace `1` by
the physical seam calculation. -/
theorem PhysicalJoinedCollarData.abs_integral_joined_radial_tensor_le
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    {a b δ P : ℝ} (ha : a ≤ (c).xc) (hb : (c).xc ≤ b) (hP : 1 ≤ P)
    (z γ₀ : ℝ → ℝ) {e u A' : ℝ → ℝ}
    (he : ContDiff ℝ 1 e) (hu : ContDiff ℝ 1 u)
    (hleft : e a * u a ^ 2 = 0) (hright : e b * u b ^ 2 = 0)
    (heδ : ∀ x ∈ Icc a b, |e x| ≤ δ ∧ |deriv e x| ≤ δ) :
    let rc := ∫ y in (0 : ℝ)..radialXi α (ε ^ 2 * ℓ) (radialCut ε), (radialA α (v y))⁻¹
    let ρc := radialWeightRho z rc
    let t := radialWeight ((c).lam * ε ^ 2 / 2) rc z γ₀
    let r := physicalJoinedClockOfShell ε ℓ α v
    let A := fun x => joinedBallLocalTest ε ((c).P x) ((c).P (c).xc) ρc rc (r x) (t (r x)) 1 0 0
    0 ≤ z rc → ContinuousOn A (Icc (c).xc b) → ContinuousOn A' (Icc (c).xc b) →
    (∀ x ∈ Ioo (c).xc b, HasDerivAt A (A' x) x) →
    (∀ x ∈ Icc (c).xc b, |A x| ≤ P ∧ |A' x| ≤ P) →
    |(∫ x in a..(c).xc, e x * (u x * deriv u x)) +
      (∫ x in (c).xc..b, (e x * A x) * (u x * deriv u x))| ≤
      (δ * P) * ∫ x in a..b, u x ^ 2 := by
  intro rc ρc t r A hz hAc hA' hAD hAP
  have hδ := (abs_nonneg _).trans (heδ _ ⟨ha, hb⟩).1
  have hPl := zero_le_one.trans hP
  have htrace : A (c).xc = 1 := by
    simpa only [mul_zero, add_zero] using data.joined_local_test_shell_trace hε hℓ hα hα₁ z γ₀ hz 1 0 0
  have hd := he.continuous_deriv le_rfl
  have hrI : IntervalIntegrable (fun x => deriv e x * A x + e x * A' x) volume (c).xc b :=
    ((hd.continuousOn.mul hAc).add (he.continuous.continuousOn.mul hA')).intervalIntegrable_of_Icc hb
  have h := abs_integral_joined_radial_principal_le (M := 2 * δ * P) ha hb hu
    he.continuous.continuousOn (he.continuous.continuousOn.mul hAc)
    (fun x _ => (he.differentiable_one x).hasDerivAt)
    (fun x hx => ((he.differentiable_one x).hasDerivAt.mul (hAD x hx)))
    (hd.intervalIntegrable _ _) hrI (by rw [Pi.mul_apply, htrace, mul_one]) hleft
    (show (e b * A b) * u b ^ 2 = 0 by
      rw [mul_right_comm, hright, zero_mul])
  refine (h (fun x hx => (heδ x (Icc_subset_Icc_right hb hx)).2.trans ?_) (fun x hx => ?_)).trans_eq ?_
  · calc
      δ = δ * 1 := (mul_one _).symm
      _ ≤ δ * P := mul_le_mul_of_nonneg_left hP hδ
      _ ≤ 2 * δ * P := by rw [mul_assoc]; linarith only [mul_nonneg hδ hPl]
  · have hx' := heδ x (Icc_subset_Icc_left ha hx)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul hx'.2 (hAP x hx).1 (abs_nonneg _) hδ)
      (mul_le_mul hx'.1 (hAP x hx).2 (abs_nonneg _) hδ)).trans_eq (by ring)
  · ring

/-- Section 5.4, Lemma 5.6: the acoustic commutator with a coefficient of the actual local
multiplier has no inverse-width loss. Use the coordinate vectors for `U`, `D₀`, `F` to select its
three coefficients. The polynomial budget is for the one-sided coefficient derivatives.
-/
theorem exists_abs_integral_physical_joined_local_test_commutator_le
    (k : AcousticAverageProfile) : ∃ C > (0 : ℝ),
    ∀ {ε ℓ α : ℝ} {v : ℝ → ℝ},
    ∀ {p : ℝ} [Fact (0 < p)] (v₁ v₂ : ℝ × ℝ) {τ η : ℝ}, 0 < τ → 0 < η →
    ∀ (_data : PhysicalJoinedCollarData ε ℓ α v)
    (_hε : ε ∈ Ioo (0 : ℝ) 1) (_hℓ : 0 < ℓ) (_hα : 0 < α) (_hα₁ : α < 1)
    {a b : ℝ}, a ≤ (radialOuterCoefficients ε ℓ α v).xc →
    (radialOuterCoefficients ε ℓ α v).xc ≤ b →
    ∀ (z γ₀ : ℝ → ℝ) (U D₀ F : ℝ) {L : NNReal},
    let rc := ∫ y in (0 : ℝ)..radialXi α (ε ^ 2 * ℓ) (radialCut ε), (radialA α (v y))⁻¹
    let ρc := radialWeightRho z rc
    let t := radialWeight ((radialOuterCoefficients ε ℓ α v).lam * ε ^ 2 / 2) rc z γ₀
    let r := physicalJoinedClockOfShell ε ℓ α v
    let left := fun x => U + (radialOuterCoefficients ε ℓ α v).eta x * D₀ +
      ε * (radialOuterCoefficients ε ℓ α v).lam * F
    let right := fun x => joinedBallLocalTest ε ((radialOuterCoefficients ε ℓ α v).P x)
      ((radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc) ρc rc
      (r x) (t (r x)) U D₀ F
    0 ≤ z rc →
    ‖((radialOuterCoefficients ε ℓ α v).eps * (radialOuterCoefficients ε ℓ α v).lam /
      (radialOuterCoefficients ε ℓ α v).K) * D₀‖₊ ≤ L →
    (∀ x ∈ Icc (radialOuterCoefficients ε ℓ α v).xc b,
      DifferentiableAt ℝ right x ∧ ‖deriv right x‖₊ ≤ L) →
    ∀ {f fx g e : AcousticCylinder p → ℝ}, Continuous f → Continuous fx →
    MemLp f 2 (acousticCylinderMeasure p) → MemLp g 2 (acousticCylinderMeasure p) →
    AEStronglyMeasurable e (acousticCylinderMeasure p) → IsAcousticRadialDerivative f fx →
    ∀ {B loss P N : ℝ}, 0 ≤ P → (L : ℝ) ≤ P * ε ^ (-loss) →
    (∀ y, |e y| ≤ ε ^ B) →
    lpNorm f 2 (acousticCylinderMeasure p) ≤ N → lpNorm g 2 (acousticCylinderMeasure p) ≤ N →
    let m : AcousticCylinder p → ℝ := fun y =>
      if max a (min y.1 b) ≤ (radialOuterCoefficients ε ℓ α v).xc then left (max a (min y.1 b)) else right (max a (min y.1 b))
    |∫ y, (e y * g y) * acousticAverageCommutator k v₁ v₂ τ η m fx y
        ∂acousticCylinderMeasure p| ≤ (C * P) * ε ^ (B - loss) * N ^ 2 := by
  obtain ⟨C, hC, hcomm⟩ := exists_abs_integral_joined_seam_radial_commutator_le k
  refine ⟨C, hC, ?_⟩
  intro ε ℓ α v p hp v₁ v₂ τ η hτ hη data hε hℓ hα hα₁ a b ha hb z γ₀ U D₀ F L
    rc ρc t r left right hz hleft hright f fx g e hf hfx hmf hmg he hfD B loss P N hP hbgt heB hfN hgN
  have hL : LipschitzOnWith L left (Icc a (radialOuterCoefficients ε ℓ α v).xc) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le
    · intro x _
      exact (((((radialOuterCoefficients ε ℓ α v).hasDerivAt_eta x).mul_const D₀).const_add U).add_const
        (ε * (radialOuterCoefficients ε ℓ α v).lam * F)).differentiableAt
    · intro x _
      change ‖deriv (fun y => U + (radialOuterCoefficients ε ℓ α v).eta y * D₀ +
        ε * (radialOuterCoefficients ε ℓ α v).lam * F) x‖₊ ≤ L
      rw [deriv_joined_shell_local_test]
      exact hleft
  have hR : LipschitzOnWith L right (Icc (radialOuterCoefficients ε ℓ α v).xc b) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx => (hright x hx).1) (fun x hx => (hright x hx).2)
  have hseam : left (radialOuterCoefficients ε ℓ α v).xc =
      right (radialOuterCoefficients ε ℓ α v).xc :=
    (data.joined_local_test_shell_trace hε hℓ hα hα₁ z γ₀ hz U D₀ F).symm
  exact hcomm v₁ v₂ hτ hη ha hb hL hR hseam hf hfx hmf hmg he hfD hε.1 hP hbgt heB hfN hgN

end PhysicalRadial

section ShellCoordinates

local notation "Tr" => OuterTorus × UnitSphere
local notation "Strip[" a "," b "," S "]" =>
  Measure.prod (shellIntervalMeasure a b) (joinedAngularArea S • outerTransverseMeasure)

private theorem joined_shell_strip_embedding (a b : ℝ) :
    MeasurableEmbedding (fun z : ShellForcingDomain a b => ((z.1.1 : ℝ), z.1.2, z.2)) :=
  ((MeasurableEmbedding.subtypeVal measurableSet_Icc).prodMap MeasurableEmbedding.id).comp
    MeasurableEquiv.prodAssoc.measurableEmbedding

/-- The unweighted forcing measure transports to the same strip measure
that is used in the physical shell energy slots. -/
theorem measurePreserving_joined_shell_forcing_strip (a b S : ℝ) :
    MeasurePreserving (fun z : ShellForcingDomain a b => ((z.1.1 : ℝ), z.1.2, z.2))
      (shellForcingMeasure a b S 1) Strip[a, b, S] := by
  have hm : MeasurePreserving (fun z : ShellForcingDomain a b => ((z.1.1 : ℝ), z.1.2, z.2))
      ((((volume : Measure ℝ).comap (Subtype.val : Icc a b → ℝ)).prod
        outerTorusMeasure).prod sphereProb)
      ((shellIntervalMeasure a b).prod outerTransverseMeasure) := by
    rw [shellIntervalMeasure, restrict_Ioc_eq_restrict_Icc]
    exact ((measurePreserving_subtypeVal measurableSet_Icc).prod
      (MeasurePreserving.id outerTransverseMeasure)).comp (measurePreserving_prodAssoc _ _ _)
  refine ⟨hm.measurable, ?_⟩
  rw [shellForcingMeasure_eq_withDensity]
  simp only [one_apply, one_mul, withDensity_const]
  rw [Measure.map_smul _ hm.measurable.aemeasurable, hm.map_eq, Measure.prod_smul_right]
  congr 1
  rw [joinedAngularArea, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top _ _),
    ENNReal.ofReal_eq_coe_nnreal (sq_nonneg S)]
  congr 1
  exact congrArg (fun x : NNReal => (x : ENNReal))
    (NNReal.eq (Real.coe_toNNReal _ (sq_nonneg S)).symm)

/-- The shell component of a source in unweighted forcing coordinates is
isometrically equivalent to the iterated physical shell space. -/
noncomputable def joinedShellForcingStripIsometry (a b S : ℝ) :
    Lp ℝ 2 (shellForcingMeasure a b S 1) ≃ₗᵢ[ℝ] JoinedPhysicalShellScalarL2 a b S := by
  let f : ShellForcingDomain a b → ℝ × Tr := fun z => ((z.1.1 : ℝ), z.1.2, z.2)
  let hm := measurePreserving_joined_shell_forcing_strip a b S
  let A : Lp ℝ 2 Strip[a, b, S] →ₗᵢ[ℝ] Lp ℝ 2 (shellForcingMeasure a b S 1) :=
    Lp.compMeasurePreservingₗᵢ ℝ f hm
  have hsurj : Function.Surjective A := by
    intro g
    obtain ⟨G, _, hG⟩ := (joined_shell_strip_embedding a b).exists_stronglyMeasurable_extend
      (Lp.stronglyMeasurable g) (fun _ => ⟨0⟩)
    have hg : MemLp G 2 Strip[a, b, S] := by
      rw [← hm.map_eq, (joined_shell_strip_embedding a b).memLp_map_measure_iff, hG]
      exact Lp.memLp g
    refine ⟨hg.toLp G, Lp.ext ?_⟩
    exact (Lp.coeFn_compMeasurePreserving _ hm).trans
      ((hm.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp).trans (Eventually.of_forall (congrFun hG)))
  let instFiniteShellIntervalJoinedCombinedError : IsFiniteMeasure (shellIntervalMeasure a b) := by
    unfold shellIntervalMeasure
    infer_instance
  let instCompactUnitSphereJoinedCombinedError : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let instSecondCountableTransverseJoinedCombinedError :
      SecondCountableTopology (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) :=
    secondCountableLp_compact _
  exact (LinearIsometryEquiv.ofSurjective A hsurj).symm.trans
    (joinedLpCurryEquiv (E := ℝ) (shellIntervalMeasure a b) (joinedAngularArea S • outerTransverseMeasure))

end ShellCoordinates

section NativeReadback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ε α L δ R a b S : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

/-- The signed local pairings grouped by the chart where the error is
regularized. Each slot includes both restrictions of that chart's source.
The first slot uses the physical normalization and the second the outer one. -/
noncomputable def joinedNativeSignedChartPairings
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) (B O : C(Annulus, E →L[ℝ] ℝ)) (u : E)
    (t : JoinedL2Source R a b S ρb ρx) : ℝ × ℝ :=
  ((∫ z, joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd z *
      B (joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ (joinedNativeAnnularCoordinates z)) u * t.snd z
        ∂shellForcingMeasure a b S ρx) -
    (∫ z, B (joinedNativeAnnularCoordinates z) u * t.fst z ∂ballForcingMeasure R ρb),
   (∫ z, O (joinedNativeAnnularCoordinates z) u * t.snd z ∂shellForcingMeasure a b S ρx) -
    (∫ z, joinedBallInverseSourceScale ε α L hε hα hL hd hd₀ z *
      O (joinedAnnularChart ε α L Ω H (joinedNativeAnnularCoordinates z)) u * t.fst z
        ∂ballForcingMeasure R ρb))

private theorem integral_add_mul_lp_two {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (t : Lp ℝ 2 μ) :
    (∫ z, (f z + g z) * t z ∂μ) = (∫ z, f z * t z ∂μ) + ∫ z, g z * t z ∂μ := by
  have hi : Integrable (fun z => f z * t z) μ :=
    (ContinuousMap.memLp (p := 2) μ ℝ ⟨f, hf⟩).integrable_mul (Lp.memLp t)
  have hj : Integrable (fun z => g z * t z) μ :=
    (ContinuousMap.memLp (p := 2) μ ℝ ⟨g, hg⟩).integrable_mul (Lp.memLp t)
  simp_rw [add_mul]
  exact integral_add hi hj

/-- Section 5.4, (5.40): in the native readback, the signed local pairing is the sum of the two
chart pairings. In particular the two restrictions of the outer error enter the *same* chart
estimate. -/
theorem inner_joinedNativeFixedWidthPerturbation_sub_eq_chart_pairings
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) (B O : C(Annulus, E →L[ℝ] ℝ)) (u : E)
    (t : JoinedL2Source R a b S ρb ρx) :
    let p := joinedNativeFixedWidthPerturbation (Ω := Ω) ρb ρx hH hε hα hL hδ hd hd₀ B O u
    let J := joinedNativeSignedChartPairings (Ω := Ω) ρb ρx hH hε hα hL hδ hd hd₀ B O u t
    ⟪p.snd, t.snd⟫_ℝ - ⟪p.fst, t.fst⟫_ℝ = J.1 + J.2 := by
  obtain ⟨hb, hx⟩ := inner_joinedNativeFixedWidthPerturbation_eq_integrals (Ω := Ω)
    ρb ρx hH hε hα hL hδ hd hd₀ B O u t
  dsimp only at hb hx ⊢
  have hcb : Continuous (joinedNativeAnnularCoordinates : C(BallForcingDomain R, Annulus)) :=
    ContinuousMap.continuous _
  have hcx : Continuous (joinedNativeAnnularCoordinates : C(ShellForcingDomain a b, Annulus)) :=
    ContinuousMap.continuous _
  have hB := B.continuous.clm_apply (continuous_const (y := u))
  have hO := O.continuous.clm_apply (continuous_const (y := u))
  have cb := integral_add_mul_lp_two (hB.comp hcb)
    ((joinedBallInverseSourceScale ε α L hε hα hL hd hd₀).continuous.mul
      (hO.comp ((continuous_joinedAnnularChart ε α L Ω hH).comp hcb))) t.fst
  have cx := integral_add_mul_lp_two
    ((joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd).continuous.mul
      (hB.comp ((joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ).continuous.comp hcx)))
    (hO.comp hcx) t.snd
  simp only [Function.comp_apply, Pi.mul_apply] at cb cx
  rw [hx, hb, cb, cx]
  unfold joinedNativeSignedChartPairings
  dsimp only
  ring

/-- Section 5.4, (5.40): absorb width-uniform chart budgets in the native signed test. The input
bounds are on the chart pairings, not on the two native sides of the seam. The shell correction
remains a separate budget. -/
theorem eventually_joinedNativeFixedWidthPerturbation_signed_le
    {B₀ p Cx Cb Ct : ℝ} {mx mb mt : ℕ}
    (hCx : 0 ≤ Cx) (hCb : 0 ≤ Cb) (hCt : 0 ≤ Ct)
    (hp : p < B₀ - (max mx (max mb mt) : ℕ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε)
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (hH : Continuous H) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) (B O : C(Annulus, E →L[ℝ] ℝ)) (u : E)
    (t : JoinedL2Source R a b S ρb ρx) (T : Lp ℝ 2 (shellForcingMeasure a b S ρx))
    {Z E₀ : ℝ},
    let q := joinedNativeFixedWidthPerturbation (Ω := Ω) ρb ρx hH hε hα hL hδ hd hd₀ B O u
    let J := joinedNativeSignedChartPairings (Ω := Ω) ρb ρx hH hε hα hL hδ hd hd₀ B O u t
    0 ≤ E₀ → Z ^ 2 ≤ ε ^ (-p) * E₀ →
    |J.2| ≤ ε ^ B₀ * Cx * (1 + ε⁻¹) ^ mx * Z ^ 2 →
    |J.1| ≤ ε ^ B₀ * Cb * (1 + ε⁻¹) ^ mb * Z ^ 2 →
    |⟪q.snd, T⟫_ℝ| ≤ ε ^ B₀ * Ct * (1 + ε⁻¹) ^ mt * Z ^ 2 →
    ⟪q.snd, t.snd + ε • T⟫_ℝ - ⟪q.fst, t.fst⟫_ℝ ≤ E₀ / 32 := by
  filter_upwards [eventually_joined_combined_error_absorb hCx hCb hCt hp] with ε habs
  intro he ρb ρx hH hα hL hδ hd hd₀ B O u t T Z E₀ q J hE hZE hx hb ht
  have hh := habs (shell := J.2) (ball := -J.1) (correction := ⟪q.snd, T⟫_ℝ)
    hE hZE hx (by rwa [abs_neg]) ht
  have hj : ⟪q.snd, t.snd⟫_ℝ - ⟪q.fst, t.fst⟫_ℝ = J.1 + J.2 :=
    inner_joinedNativeFixedWidthPerturbation_sub_eq_chart_pairings (Ω := Ω)
      ρb ρx hH he hα hL hδ hd hd₀ B O u t
  rw [inner_add_right, real_inner_smul_right, add_sub_right_comm, hj]
  exact (le_abs_self _).trans (by rwa [sub_neg_eq_add, add_comm J.2 J.1] at hh)

local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Section 5.4, (5.40): after identifying the conjugated shell error and ball pairing with their
native reads, the chart budgets imply precisely the signed error premise of the integrated wave
test. -/
theorem eventually_joined_integrated_wave_signed_error_of_native_chart_bounds
    {B₀ p Cx Cb Ct : ℝ} {mx mb mt : ℕ}
    (hCx : 0 ≤ Cx) (hCb : 0 ≤ Cb) (hCt : 0 ≤ Ct)
    (hp : p < B₀ - (max mx (max mb mt) : ℕ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε)
    (ρb : C(BallForcingDomain R, ℝ))
    (hH : Continuous H) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) (B O : C(Annulus, E →L[ℝ] ℝ)) (u : E)
    (tb : Lp ℝ 2 (ballForcingMeasure R ρb)) (S₀ : Hx →L[ℝ] Hx)
    {U V F MV Ex : Hx} {τ lam K Ib A pb pb₀ Z : ℝ},
    let I := joinedShellForcingStripIsometry a b S
    let q := joinedNativeFixedWidthPerturbation (Ω := Ω) ρb 1 hH hε hα hL hδ hd hd₀ B O u
    let M := U + (MV + (ε * lam) • F)
    let T := joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U
    let t : JoinedL2Source R a b S ρb 1 := WithLp.toLp 1 (tb, I.symm M)
    let J := joinedNativeSignedChartPairings (Ω := Ω) ρb 1 hH hε hα hL hδ hd hd₀ B O u t
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2)
    Ex = I q.snd → pb - pb₀ = ⟪q.fst, tb⟫_ℝ →
    0 ≤ E₀ → Z ^ 2 ≤ ε ^ (-p) * E₀ →
    |J.2| ≤ ε ^ B₀ * Cx * (1 + ε⁻¹) ^ mx * Z ^ 2 →
    |J.1| ≤ ε ^ B₀ * Cb * (1 + ε⁻¹) ^ mb * Z ^ 2 →
    |⟪q.snd, I.symm T⟫_ℝ| ≤ ε ^ B₀ * Ct * (1 + ε⁻¹) ^ mt * Z ^ 2 →
    ⟪Ex, M + ε • T⟫_ℝ - (pb - pb₀) ≤ E₀ / 32 := by
  filter_upwards [eventually_joinedNativeFixedWidthPerturbation_signed_le
    (E := E) (Ω := Ω) (H := H) (d := d) (R := R) (a := a) (b := b) (S := S)
    (α := α) (L := L) (δ := δ) hCx hCb hCt hp] with ε h
  intro he ρb hH hα hL hδ hd hd₀ B O u tb S₀ U V F MV Ex τ lam K Ib A pb pb₀ Z
    I q M T t J E₀ hEx hpb hE hZE hx hb ht
  have hbound := h he ρb 1 hH hα hL hδ hd hd₀ B O u t (I.symm T) hE hZE hx hb ht
  change ⟪q.snd, I.symm M + ε • I.symm T⟫_ℝ - ⟪q.fst, tb⟫_ℝ ≤ E₀ / 32 at hbound
  rw [← map_smul, ← map_add] at hbound
  rw [hEx, hpb, ← I.symm.inner_map_map, I.symm_apply_apply]
  exact hbound

end NativeReadback

end NLW
