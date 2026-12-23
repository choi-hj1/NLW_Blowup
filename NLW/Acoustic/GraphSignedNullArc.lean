module

public import NLW.Acoustic.GraphHighTransportParameters
public import NLW.Scalar.HighRayContradiction
public import NLW.Scalar.LightSymbol
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed-sign null arcs of the Cartesian phase graph -/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "D" => StrongDual ℝ ST
local notation "Ray" => TorusRayPhase Space

/-- Rotate a sine-cosine pair through an elapsed angle. -/
@[expose] noncomputable def signedGraphCircleRotate (p : ℝ × ℝ) (a : ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos a + p.2 * Real.sin a, p.2 * Real.cos a - p.1 * Real.sin a)

private theorem signedGraphCircleRotate_zero (p : ℝ × ℝ) : signedGraphCircleRotate p 0 = p := by
  simp [signedGraphCircleRotate]

private theorem signedGraphCircleRotate_sq (p : ℝ × ℝ) (a : ℝ) :
    (signedGraphCircleRotate p a).1 ^ 2 + (signedGraphCircleRotate p a).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  change (p.1 * Real.cos a + p.2 * Real.sin a) ^ 2 +
    (p.2 * Real.cos a - p.1 * Real.sin a) ^ 2 = _
  calc
    _ = (p.1 ^ 2 + p.2 ^ 2) * (Real.sin a ^ 2 + Real.cos a ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private theorem hasDerivAt_signedGraphCircleRotate (p : ℝ × ℝ) (freq a : ℝ) :
    HasDerivAt (fun b ↦ signedGraphCircleRotate p (freq * b))
      (freq * (signedGraphCircleRotate p (freq * a)).2, -freq * (signedGraphCircleRotate p (freq * a)).1) a := by
  have ht := (hasDerivAt_id' a).const_mul freq |>.congr_deriv (mul_one freq)
  have hcos := ht.cos
  have hsin := ht.sin
  have h : HasDerivAt (fun b ↦ signedGraphCircleRotate p (freq * b))
      (p.1 * (-Real.sin (freq * a) * freq) + p.2 * (Real.cos (freq * a) * freq),
       p.2 * (-Real.sin (freq * a) * freq) - p.1 * (Real.cos (freq * a) * freq)) a :=
    ((hcos.const_mul p.1).add (hsin.const_mul p.2)).prodMk
    ((hcos.const_mul p.2).sub (hsin.const_mul p.1))
  apply h.congr_deriv
  apply Prod.ext <;> dsimp [signedGraphCircleRotate] <;> ring

/-- Lift both phase circles from their initial sine and cosine values along real phase time. -/
@[expose] noncomputable def graphSignedTorusOrbit (Ω : ℝ × ℝ) (p : TorusPhase) (a : ℝ) :
    TorusPhase :=
  (signedGraphCircleRotate p.1 (Ω.1 * a), signedGraphCircleRotate p.2 (Ω.2 * a))

/-- The lifted angles take the prescribed values at zero elapsed phase time. -/
theorem graph_signed_torus_orbit_zero (Ω : ℝ × ℝ) (p : TorusPhase) :
    graphSignedTorusOrbit Ω p 0 = p := by
  simp only [graphSignedTorusOrbit, mul_zero, signedGraphCircleRotate_zero, Prod.eta]

/-- The angle lift preserves the embedded product of unit circles. -/
theorem graph_signed_torus_orbit_mem (Ω : ℝ × ℝ) {p : TorusPhase}
    (hp : p ∈ torusPhaseSet) (a : ℝ) : graphSignedTorusOrbit Ω p a ∈ torusPhaseSet :=
  ⟨(signedGraphCircleRotate_sq p.1 (Ω.1 * a)).trans hp.1, (signedGraphCircleRotate_sq p.2 (Ω.2 * a)).trans hp.2⟩

/-- The derivative of the angle lift is the torus angular velocity. -/
theorem hasDerivAt_graph_signed_torus_orbit (Ω : ℝ × ℝ) (p : TorusPhase) (a : ℝ) :
    HasDerivAt (graphSignedTorusOrbit Ω p)
      (torusAngularVelocity Ω (graphSignedTorusOrbit Ω p a)) a :=
  (hasDerivAt_signedGraphCircleRotate p.1 Ω.1 a).prodMk (hasDerivAt_signedGraphCircleRotate p.2 Ω.2 a)

private theorem contDiff_graph_signed_torus_orbit (Ω : ℝ × ℝ) (p : TorusPhase) :
    ContDiff ℝ ∞ (graphSignedTorusOrbit Ω p) := by
  have h (freq : ℝ) (q : ℝ × ℝ) : ContDiff ℝ ∞ (fun a ↦ signedGraphCircleRotate q (freq * a)) := by
    have ht : ContDiff ℝ ∞ (fun a : ℝ ↦ freq * a) := contDiff_const.mul contDiff_id
    exact (((contDiff_const (c := q.1)).mul ht.cos).add ((contDiff_const (c := q.2)).mul ht.sin)).prodMk
      (((contDiff_const (c := q.2)).mul ht.cos).sub ((contDiff_const (c := q.1)).mul ht.sin))
  exact (h Ω.1 p.1).prodMk (h Ω.2 p.2)

private theorem circle_arc_eq_rotate {z : ℝ → ℝ × ℝ} {s t freq : ℝ}
    (hz : AbsolutelyContinuousOnInterval z s t)
    (hd : ∀ᵐ u ∂volume, u ∈ uIcc s t → HasDerivAt z (freq * (z u).2, -freq * (z u).1) u) :
    ∀ u ∈ uIcc s t, z u = signedGraphCircleRotate (z s) (freq * (u - s)) := by
  let r := fun u ↦ signedGraphCircleRotate (z s) (freq * (u - s))
  let f := fun u ↦ (z u).1 - (r u).1
  let g := fun u ↦ (z u).2 - (r u).2
  have hr : ContDiff ℝ ∞ r := by
    have ht : ContDiff ℝ ∞ (fun u ↦ freq * (u - s)) :=
      contDiff_const.mul (contDiff_id.sub contDiff_const)
    exact (((contDiff_const (c := (z s).1)).mul ht.cos).add ((contDiff_const (c := (z s).2)).mul ht.sin)).prodMk
      (((contDiff_const (c := (z s).2)).mul ht.cos).sub ((contDiff_const (c := (z s).1)).mul ht.sin))
  have hr₁ : AbsolutelyContinuousOnInterval (fun u ↦ (r u).1) s t :=
    (hr.fst.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffOn.absolutelyContinuousOnInterval
  have hr₂ : AbsolutelyContinuousOnInterval (fun u ↦ (r u).2) s t :=
    (hr.snd.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffOn.absolutelyContinuousOnInterval
  have hf : AbsolutelyContinuousOnInterval f s t :=
    (LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval hz).sub hr₁
  have hg : AbsolutelyContinuousOnInterval g s t :=
    (LipschitzWith.prod_snd.comp_absolutelyContinuousOnInterval hz).sub hr₂
  have hzero : ∀ᵐ u ∂volume, u ∈ uIcc s t →
      HasDerivAt (fun v ↦ f v * f v + g v * g v) 0 u := by
    filter_upwards [hd] with u hu hmem
    have hrd : HasDerivAt r (freq * (r u).2, -freq * (r u).1) u := by
      have ht := ((hasDerivAt_id' u).sub_const s).const_mul freq |>.congr_deriv (mul_one freq)
      have hcos := ht.cos
      have hsin := ht.sin
      have he₁ := (hcos.const_mul (z s).1).add (hsin.const_mul (z s).2)
      have he₂ := (hcos.const_mul (z s).2).sub (hsin.const_mul (z s).1)
      refine HasDerivAt.prodMk (he₁.congr_deriv ?_) (he₂.congr_deriv ?_) <;>
        dsimp only [r, signedGraphCircleRotate] <;> ring
    have hf' : HasDerivAt f (freq * g u) u := by
      apply (((fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hu hmem)).sub
        ((fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hrd)).congr_deriv
      change freq * (z u).2 - freq * (r u).2 = freq * g u
      exact (mul_sub ..).symm
    have hg' : HasDerivAt g (-freq * f u) u := by
      apply (((snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hu hmem)).sub
        ((snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hrd)).congr_deriv
      change -freq * (z u).1 - -freq * (r u).1 = -freq * f u
      exact (mul_sub ..).symm
    exact ((hf'.mul hf').add (hg'.mul hg')).congr_deriv (by ring)
  obtain ⟨C, hC⟩ := ((hf.mul hf).add (hg.mul hg)).const_of_ae_hasDerivAt_zero hzero
  have hs := hC s left_mem_uIcc
  change f s * f s + g s * g s = C at hs
  simp only [f, g, r, sub_self, mul_zero, signedGraphCircleRotate_zero, zero_add] at hs
  intro u hu
  have h := hC u hu
  change f u * f u + g u * g u = C at h
  rw [← hs] at h
  have hf₀ : f u = 0 := by nlinarith only [h, sq_nonneg (g u)]
  have hg₀ : g u = 0 := by nlinarith only [h, sq_nonneg (f u)]
  exact Prod.ext (sub_eq_zero.mp hf₀) (sub_eq_zero.mp hg₀)

/-- A fixed-sign torus ray has both angles given by the real phase clock, with the
initial conditions taken at the first endpoint in the chosen orientation. -/
theorem torus_ray_phase_eq_graph_signed_torus_orbit
    {k m : Ray → ℝ} {Ω : ℝ × ℝ} {δ σ s t : ℝ} {y : ℝ → Ray}
    (hAC : AbsolutelyContinuousOnInterval y s t)
    (hd : ∀ᵐ u ∂volume, u ∈ uIcc s t →
      HasDerivAt y (torusRayVelocity k m Ω δ (y u) σ) u) :
    ∀ u ∈ uIcc s t, (y u).1 = graphSignedTorusOrbit Ω (y s).1 (-σ * (u - s)) := by
  let z₁ := fun u ↦ (y u).1.1
  let z₂ := fun u ↦ (y u).1.2
  have hz := LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval hAC
  have hd₁ : ∀ᵐ u ∂volume, u ∈ uIcc s t →
      HasDerivAt z₁ ((-σ * Ω.1) * (z₁ u).2, -(-σ * Ω.1) * (z₁ u).1) u := by
    filter_upwards [hd] with u hu hmem
    have h := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u
      ((ContinuousLinearMap.fst ℝ TorusPhase (Space × Space)).hasFDerivAt.comp_hasDerivAt u (hu hmem))
    rw [torusRayVelocity_apply] at h
    apply h.congr_deriv
    apply Prod.ext <;> dsimp [torusAngularVelocity, z₁] <;> ring
  have hd₂ : ∀ᵐ u ∂volume, u ∈ uIcc s t →
      HasDerivAt z₂ ((-σ * Ω.2) * (z₂ u).2, -(-σ * Ω.2) * (z₂ u).1) u := by
    filter_upwards [hd] with u hu hmem
    have h := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u
      ((ContinuousLinearMap.fst ℝ TorusPhase (Space × Space)).hasFDerivAt.comp_hasDerivAt u (hu hmem))
    rw [torusRayVelocity_apply] at h
    apply h.congr_deriv
    apply Prod.ext <;> dsimp [torusAngularVelocity, z₂] <;> ring
  intro u hu
  have h₁ := circle_arc_eq_rotate (LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval hz) hd₁ u hu
  have h₂ := circle_arc_eq_rotate (LipschitzWith.prod_snd.comp_absolutelyContinuousOnInterval hz) hd₂ u hu
  have harg (freq : ℝ) : -σ * freq * (u - s) = freq * (-σ * (u - s)) := by ring
  rw [harg] at h₁ h₂
  exact Prod.ext h₁ h₂

private theorem graph_signed_chart_exists {ψ : ST → ℝ} {a₀ B R : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ Metric.ball 0 R))
    (hB : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, |ψ z| ≤ B)
    (hw : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, 0 < phaseGraphSlope 1 ψ z) :
    ∃ (Φ : OpenPartialHomeomorph ST ST) (phase : ST → ℝ),
      (Φ : ST → ST) = physicalGraphMap ψ ∧
      (Φ.symm : ST → ST) = physicalGraphCoordinates phase ∧
      Φ.source = (Ioi a₀ ×ˢ Metric.ball 0 R) ∩
        physicalGraphMap ψ ⁻¹' physicalGraphTail (a₀ + B) R ∧
      Φ.target = physicalGraphTail (a₀ + B) R ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target := by
  obtain ⟨phase, ha, hcoord, hright, hleft, _⟩ :=
    exists_physical_graph_tail_inverse hψ hB (fun z hz => by
      simpa only [phaseGraphSlope, one_mul] using hw z hz)
  let T : Set ST := physicalGraphTail (a₀ + B) R
  let U : Set ST := Ioi a₀ ×ˢ Metric.ball 0 R
  let V := U ∩ physicalGraphMap ψ ⁻¹' T
  have hT : IsOpen T := isOpen_physicalGraphTail _ _
  have hU : IsOpen U := isOpen_Ioi.prod Metric.isOpen_ball
  have hΦ := contDiffOn_physicalGraphMap hψ
  have hV : IsOpen V := hΦ.continuousOn.isOpen_inter_preimage hU hT
  let Φ : OpenPartialHomeomorph ST ST := {
    toFun := physicalGraphMap ψ
    invFun := physicalGraphCoordinates phase
    source := V
    target := T
    map_source' := fun _ hz ↦ hz.2
    map_target' := fun _ hz ↦ ⟨(hright _ hz).1, by
      change physicalGraphMap ψ (phase _, (physicalToSimilarity _).2) ∈ T
      rwa [(hright _ hz).2.2]⟩
    left_inv' := fun _ hz ↦ hleft _ hz.1 hz.2
    right_inv' := fun _ hz ↦ (hright _ hz).2.2
    continuousOn_toFun := hΦ.continuousOn.mono inter_subset_left
    continuousOn_invFun := hcoord.continuousOn
    open_source := hV
    open_target := hT }
  exact ⟨Φ, phase, rfl, rfl, rfl, rfl, hΦ.mono inter_subset_left, hcoord⟩

private theorem graph_signed_inverse_derivative
    (Φ : OpenPartialHomeomorph ST ST) {x : ST} (hx : x ∈ Φ.source)
    (hΦ : DifferentiableAt ℝ Φ x) (hInv : DifferentiableAt ℝ Φ.symm (Φ x)) :
    IsUnit (fderiv ℝ Φ x) ∧ Ring.inverse (fderiv ℝ Φ x) = fderiv ℝ Φ.symm (Φ x) := by
  have hleft : (fun z ↦ Φ.symm (Φ z)) =ᶠ[𝓝 x] id :=
    (show ∀ᶠ z in 𝓝 x, z ∈ Φ.source from Φ.open_source.mem_nhds hx).mono fun _ hz ↦ Φ.left_inv hz
  have hright : (fun z ↦ Φ (Φ.symm z)) =ᶠ[𝓝 (Φ x)] id :=
    (show ∀ᶠ z in 𝓝 (Φ x), z ∈ Φ.target from
      Φ.open_target.mem_nhds (Φ.map_source hx)).mono fun _ hz ↦ Φ.right_inv hz
  have hl : fderiv ℝ Φ.symm (Φ x) * fderiv ℝ Φ x = 1 :=
    ((hInv.hasFDerivAt.comp x hΦ.hasFDerivAt).congr_of_eventuallyEq hleft.symm).unique
      (hasFDerivAt_id x)
  have hf : HasFDerivAt Φ (fderiv ℝ Φ x) (Φ.symm (Φ x)) := by
    rw [Φ.left_inv hx]
    exact hΦ.hasFDerivAt
  have hr : fderiv ℝ Φ x * fderiv ℝ Φ.symm (Φ x) = 1 :=
    ((hf.comp (Φ x) hInv.hasFDerivAt).congr_of_eventuallyEq hright.symm).unique
      (hasFDerivAt_id (Φ x))
  let U : (ST →L[ℝ] ST)ˣ := ⟨fderiv ℝ Φ x, fderiv ℝ Φ.symm (Φ x), hr, hl⟩
  exact ⟨⟨U, rfl⟩, Ring.inverse_unit U⟩

private theorem graph_signed_normal_components {phase : ST → ℝ} {p : ST} {n : D}
    (h : HasFDerivAt phase n p) :
    (lightCovectorComponents n).1 = deriv (fun u ↦ phase (u, p.2)) p.1 ∧
      (lightCovectorComponents n).2 = gradient (fun x ↦ phase (p.1, x)) p.2 := by
  have hline : HasDerivAt (fun u : ℝ ↦ (u, p.2)) ((1, 0) : ST) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  constructor
  · change _ = deriv (phase ∘ fun u ↦ (u, p.2)) p.1
    rw [(h.comp_hasDerivAt p.1 hline).deriv, light_covector_apply_eq]
    simp only [mul_one, inner_zero_right, add_zero]
  · apply ext_inner_left ℝ
    intro v
    rw [real_inner_comm (lightCovectorComponents n).2 v, real_inner_comm (gradient _ _) v,
      inner_gradient_left]
    change ⟪(lightCovectorComponents n).2, v⟫_ℝ = fderiv ℝ (phase ∘ Prod.mk p.1) p.2 v
    rw [(h.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv]
    change _ = n (0, v)
    rw [light_covector_apply_eq, mul_zero, zero_add]

private theorem graph_signed_clock_comp_ac {V : Type*} [PseudoMetricSpace V]
    {q : ℝ → V} {a : ℝ → ℝ} {s t : ℝ}
    (hq : AbsolutelyContinuousOnInterval q (a s) (a t))
    (hiso : Isometry a) (horder : Monotone a ∨ Antitone a) :
    AbsolutelyContinuousOnInterval (q ∘ a) s t := by
  rw [absolutelyContinuousOnInterval_iff] at hq ⊢
  intro ε hε
  obtain ⟨d, hd, hq⟩ := hq ε hε
  refine ⟨d, hd, ?_⟩
  rintro ⟨n, I⟩ hI hlen
  let J : ℕ × (ℕ → ℝ × ℝ) := (n, fun i ↦ (a (I i).1, a (I i).2))
  have hmaps : MapsTo a (uIcc s t) (uIcc (a s) (a t)) :=
    horder.elim (fun hm ↦ hm.mapsTo_uIcc) (fun hm ↦ hm.mapsTo_uIcc)
  have hJ : J ∈ AbsolutelyContinuousOnInterval.disjWithin (a s) (a t) := by
    refine ⟨fun i hi ↦ ⟨hmaps (hI.1 i hi).1, hmaps (hI.1 i hi).2⟩, ?_⟩
    intro i hi j hj hij
    have hdisj := hI.2 hi hj hij
    change Disjoint (uIoc (a (I i).1) (a (I i).2)) (uIoc (a (I j).1) (a (I j).2))
    simp only [uIoc, Ioc_disjoint_Ioc] at hdisj ⊢
    rcases horder with hm | hm
    · simpa only [hm.map_min, hm.map_max] using hm hdisj
    · simpa only [hm.map_min, hm.map_max] using hm hdisj
  apply hq J hJ
  simpa only [J, hiso.dist_eq] using hlen

/-- Reparameterize a physical arc in affine phase time back to the original signed
ray time. The geometric constants and the covector are preserved. -/
theorem HighPhysicalNullArc.comp_signed_clock {l : ℝ → ℝ} {s t σ δ c₀ C₀ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (p : HighPhysicalNullArc l (-σ * (s - s)) (-σ * (t - s)) (-1) δ c₀ C₀) :
    Nonempty (HighPhysicalNullArc (fun u ↦ l (-σ * (u - s))) s t σ δ c₀ C₀) := by
  let a := fun u ↦ -σ * (u - s)
  have ha (u : ℝ) : HasDerivAt a (-σ) u := by
    simpa only [mul_one] using ((hasDerivAt_id' u).sub_const s).const_mul (-σ)
  have horder : Monotone a ∨ Antitone a := by
    rcases hσ with rfl | rfl
    · right; intro x y hxy; dsimp only [a]; linarith only [hxy]
    · left; intro x y hxy; dsimp only [a]; linarith only [hxy]
  have hiso : Isometry a := Isometry.of_dist_eq fun x y ↦ by
    simp only [Real.dist_eq, a, show ∀ x y : ℝ, -σ * (x - s) - -σ * (y - s) =
      -σ * (x - y) by intros; ring, abs_mul, abs_neg]
    rcases hσ with rfl | rfl <;> simp
  have hmp : MeasurePreserving a volume volume := by
    rcases hσ with rfl | rfl
    · have he : a = fun u ↦ s - u := by funext u; dsimp only [a]; ring
      rw [he]
      exact Measure.measurePreserving_sub_left volume _
    · have he : a = fun u ↦ -s + u := by funext u; dsimp only [a]; ring
      rw [he]
      exact measurePreserving_add_left volume _
  have hmaps : MapsTo a (uIcc s t) (uIcc (a s) (a t)) :=
    horder.elim (fun hm ↦ hm.mapsTo_uIcc) (fun hm ↦ hm.mapsTo_uIcc)
  refine ⟨{
    position := p.position ∘ a
    covector := p.covector ∘ a
    phase := p.phase ∘ a
    timeDerivative := p.timeDerivative ∘ a
    gradient := p.gradient ∘ a
    factor := fun u ↦ -σ * p.factor (a u)
    position_ac := graph_signed_clock_comp_ac p.position_ac hiso horder
    covector_ac := graph_signed_clock_comp_ac p.covector_ac hiso horder
    timeCovector_ne := p.timeCovector_ne
    covector_deriv := ?_
    covector_null := ?_
    position_deriv := ?_
    phase_ac := graph_signed_clock_comp_ac p.phase_ac hiso horder
    phase_deriv := ?_
    timeDerivative_continuousOn := p.timeDerivative_continuousOn.comp
      hiso.continuous.continuousOn hmaps
    gradient_continuousOn := p.gradient_continuousOn.comp hiso.continuous.continuousOn hmaps
    magnitude_pairing := ?_
    timelike_lower := fun u hu ↦ p.timelike_lower (a u) (hmaps hu)
    timelike_upper := fun u hu ↦ p.timelike_upper (a u) (hmaps hu)
    phase_bound := fun u hu ↦ p.phase_bound (a u) (hmaps hu) }⟩
  · filter_upwards [hmp.quasiMeasurePreserving.ae p.covector_deriv] with u hu hmem
    simpa only [smul_zero] using (hu (hmaps hmem)).scomp u (ha u)
  · filter_upwards [hmp.quasiMeasurePreserving.ae p.covector_null] with u hu hmem
    exact hu (hmaps hmem)
  · filter_upwards [hmp.quasiMeasurePreserving.ae p.position_deriv] with u hu hmem
    simpa only [Function.comp_apply, smul_smul] using (hu (hmaps hmem)).scomp u (ha u)
  · filter_upwards [hmp.quasiMeasurePreserving.ae p.phase_deriv] with u hu hmem
    simpa only [neg_neg, smul_eq_mul, mul_one] using (hu (hmaps hmem)).scomp u (ha u)
  · exact (hmp.quasiMeasurePreserving.ae p.magnitude_pairing).mono fun u hu hmem ↦ hu (hmaps hmem)

/-- Uniform remaining-time estimates for the inverse Cartesian phase. The lower
bound uses the cone gap and upper slope, and the upper bound uses the gradient
bound and lower slope. The exponential estimate follows from the graph equation. -/
theorem physical_graph_signed_time_bounds
    {ψ phase : ST → ℝ} {p : ST} {η w₀ w₁ B G R : ℝ}
    (ht : p.1 < 0) (ha : DifferentiableAt ℝ phase p)
    (hψ : DifferentiableAt ℝ ψ (phase p, (physicalToSimilarity p).2))
    (hgraph : ∀ᶠ q in 𝓝 p, phase q + ψ (phase q, (physicalToSimilarity q).2) =
      (physicalToSimilarity q).1)
    (hη : 0 < η) (hw₀ : 0 < w₀)
    (hlo : w₀ ≤ phaseGraphSlope 1 ψ (phase p, (physicalToSimilarity p).2))
    (hhi : phaseGraphSlope 1 ψ (phase p, (physicalToSimilarity p).2) ≤ w₁)
    (hB : |ψ (phase p, (physicalToSimilarity p).2)| ≤ B)
    (hy : ‖(physicalToSimilarity p).2‖ ≤ R)
    (hG : ‖gradient (fun y ↦ ψ (phase p, y)) (physicalToSimilarity p).2‖ ≤ G)
    (hgap : let y := (physicalToSimilarity p).2
      let g := gradient (fun x ↦ ψ (phase p, x)) y
      ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) :
    let b := deriv (fun u ↦ phase (u, p.2)) p.1
    let g := gradient (fun x ↦ phase (p.1, x)) p.2
    η / w₁ ≤ -p.1 * (b - ‖g‖) ∧
      -p.1 * (b + ‖g‖) ≤ (1 + G * (R + 1)) / w₀ ∧
      Real.exp (-B) ≤ -p.1 * Real.exp (phase p) ∧
      -p.1 * Real.exp (phase p) ≤ Real.exp B := by
  let y := (physicalToSimilarity p).2
  let Gψ := gradient (fun x ↦ ψ (phase p, x)) y
  let w := phaseGraphSlope 1 ψ (phase p, y)
  have hw : 0 < w := hw₀.trans_le hlo
  have hw₁ : 0 < w₁ := hw.trans_le hhi
  have hT : 0 < -p.1 := neg_pos.mpr ht
  obtain ⟨hb, hg⟩ := physical_graph_phase_partials (t := p.1) (x := p.2)
    ht ha hψ hw.ne' hgraph
  change deriv (fun u ↦ phase (u, p.2)) p.1 = (1 - ⟪Gψ, y⟫_ℝ) / (-p.1 * w) at hb
  change gradient (fun x ↦ phase (p.1, x)) p.2 = (-((-p.1 * w)⁻¹)) • Gψ at hg
  have hnorm : ‖gradient (fun x ↦ phase (p.1, x)) p.2‖ = ‖Gψ‖ / (-p.1 * w) := by
    rw [hg, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hT hw)),
      div_eq_inv_mul]
  have hinner := neg_le_of_abs_le (abs_real_inner_le_norm Gψ y)
  have hmul := mul_le_mul hG hy (norm_nonneg _) ((norm_nonneg Gψ).trans hG)
  have hN : 1 - ⟪Gψ, y⟫_ℝ + ‖Gψ‖ ≤ 1 + G * (R + 1) := by
    linarith only [hinner, hmul, hG, mul_add G R 1, mul_one G]
  have hNpos : 0 ≤ 1 + G * (R + 1) :=
    (show 0 ≤ 1 - ⟪Gψ, y⟫_ℝ + ‖Gψ‖ by linarith only [hgap, hη, norm_nonneg Gψ]).trans hN
  have hscale (x : ℝ) : -p.1 * (x / (-p.1 * w)) = x / w := by
    field_simp [ne_of_lt ht, hw.ne']
  have htime : -p.1 * Real.exp (phase p) = Real.exp (-ψ (phase p, y)) := by
    have h := hgraph.self_of_nhds
    change phase p + ψ (phase p, y) = -Real.log (-p.1) at h
    rw [show -p.1 = Real.exp (-(phase p + ψ (phase p, y))) by rw [h, neg_neg, Real.exp_log hT],
      ← Real.exp_add]
    congr 1
    ring
  dsimp only
  rw [hb, hnorm, ← sub_div, ← add_div, hscale, hscale, htime]
  exact ⟨(div_le_div_of_nonneg_left hη.le hw hhi).trans
      (div_le_div_of_nonneg_right (by linarith only [hgap]) hw.le),
    (div_le_div_of_nonneg_right hN hw.le).trans (div_le_div_of_nonneg_left hNpos hw₀ hlo),
    Real.exp_le_exp.mpr (neg_le_neg (abs_le.mp hB).2),
    Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp hB).1)⟩

private theorem graph_signed_chart_normal
    (Φ : OpenPartialHomeomorph ST ST) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hInv : ContDiffOn ℝ ∞ Φ.symm Φ.target) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlower : ∀ z ∈ Φ.source, let n := lightCovectorComponents (lightChartNormal Φ z)
      (Φ z).1 < 0 ∧ c₀ ≤ -(Φ z).1 * (n.1 - ‖n.2‖)) :
    let A := fderiv ℝ Φ.symm
    let N := fun z ↦ lightCovectorComponents (lightChartNormal Φ z)
    ContDiffOn ℝ 1 A Φ.target ∧
      (∀ z ∈ Φ.target, HasFDerivAt Φ.symm (A z) z) ∧
      (∀ z ∈ Φ.source, IsUnit (fderiv ℝ Φ z)) ∧
      ContDiffOn ℝ 1 N Φ.source ∧
      (∀ z ∈ Φ.source, 0 < lightChartC Φ z) ∧
      (∀ z ∈ Φ.source, DifferentiableAt ℝ (lightChartC Φ) z) := by
  dsimp only
  let A := fderiv ℝ Φ.symm
  have hΦat (z : ST) (hz : z ∈ Φ.source) : ContDiffAt ℝ ∞ Φ z :=
    hΦ.contDiffAt (Φ.open_source.mem_nhds hz)
  have hInvAt (z : ST) (hz : z ∈ Φ.target) : ContDiffAt ℝ ∞ Φ.symm z :=
    hInv.contDiffAt (Φ.open_target.mem_nhds hz)
  have hA : ContDiffOn ℝ 1 A Φ.target := fun z hz ↦
    ((hInvAt z hz).fderiv_right (by simp)).contDiffWithinAt
  have hAd (z : ST) (hz : z ∈ Φ.target) : HasFDerivAt Φ.symm (A z) z :=
    ((hInvAt z hz).differentiableAt (by simp)).hasFDerivAt
  have hunit (z : ST) (hz : z ∈ Φ.source) :=
    graph_signed_inverse_derivative Φ hz ((hΦat z hz).differentiableAt (by simp))
      (hAd _ (Φ.map_source hz)).differentiableAt
  let N := fun z : ST ↦ lightCovectorComponents (lightChartNormal Φ z)
  have hN : ContDiffOn ℝ 1 N Φ.source := by
    have heq (z : ST) (hz : z ∈ Φ.source) :
        lightChartNormal Φ z = (ContinuousLinearMap.fst ℝ ℝ Space).comp (A (Φ z)) := by
      rw [lightChartNormal, lightPhysicalCovector, (hunit z hz).2]
      apply ContinuousLinearMap.ext
      intro w
      change lightChartCovector (1, 0) (A (Φ z) w) = (A (Φ z) w).1
      rw [light_chart_covector_apply, one_mul, inner_zero_left, add_zero]
    have hN' : ContDiffOn ℝ 1 (fun z ↦ lightCovectorComponents
        ((ContinuousLinearMap.fst ℝ ℝ Space).comp (A (Φ z)))) Φ.source :=
      lightCovectorComponents.contDiff.comp_contDiffOn
        ((contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ Space)).clm_comp
          (hA.comp (hΦ.of_le (by simp)) Φ.mapsTo))
    exact hN'.congr fun z hz ↦ congrArg lightCovectorComponents (heq z hz)
  have hc (z : ST) (hz : z ∈ Φ.source) : 0 < lightChartC Φ z := by
    rw [light_chart_c_eq]
    have hl := hc₀.trans_le (hlower z hz).2
    have hdiff := (mul_pos_iff_of_pos_left (neg_pos.mpr (hlower z hz).1)).mp hl
    have hsum : 0 < (N z).1 + ‖(N z).2‖ := by dsimp only [N] at *; linarith [norm_nonneg (N z).2]
    nlinarith only [mul_pos hdiff hsum]
  have hcd (z : ST) (hz : z ∈ Φ.source) : DifferentiableAt ℝ (lightChartC Φ) z := by
    have hn := hN.contDiffAt (Φ.open_source.mem_nhds hz)
    have hdiff := (hn.fst.pow 2).sub
      ((hn.snd.inner ℝ hn.snd))
    have he : (fun z ↦ (N z).1 ^ 2 - ⟪(N z).2, (N z).2⟫_ℝ) = lightChartC Φ := by
      funext w
      rw [light_chart_c_eq, real_inner_self_eq_norm_sq]
    rw [he] at hdiff
    exact hdiff.differentiableAt (by simp)
  exact ⟨hA, hAd, fun z hz ↦ (hunit z hz).1, hN, hc, hcd⟩

private theorem graph_signed_lift_pairing
    (Φ : OpenPartialHomeomorph ST ST)
    {k m : RayPhase Space → ℝ} {q : ℝ → RayPhase Space} {s δ σ a : ℝ}
    (hk : ray_pos_homogeneous k)
    (hkChart : ∀ r : RayPhase Space, (r.1, r.2.1) ∈ Φ.source → k r = lightChartK Φ r) :
    let r := q (lightScalarParameter s (q s).1 σ a)
    let p := lightUnscaledRay q s δ σ a
    let Q := lightSheetLift m k σ p
    let x := lightChartBase Q
    let ξ := lightChartFiber Q
    let π := lightCovectorComponents (lightPhysicalCovector Φ x ξ)
    let n := lightCovectorComponents (lightChartNormal Φ x)
    x ∈ Φ.source → x.1 = a → IsUnit (fderiv ℝ Φ x) → 0 < lightChartC Φ x →
    lightPullbackSymbol Φ lightMinkowskiForm x ξ = 0 →
    k r = Real.exp (-δ * a) * (|π.1 * n.1 - ⟪π.2, n.2⟫_ℝ| / (n.1 ^ 2 - ‖n.2‖ ^ 2)) := by
  intro r p Q x ξ π n hx htime hu hc hnull
  have hsp : (lightCovectorComponents ξ).2 = p.2.2 := by
    change (lightCovectorComponents (lightChartCovector (Q.1, p.2.2))).2 = _
    rw [light_covector_components_chart_covector]
  have hbase : (x.1, x.2, (lightCovectorComponents ξ).2) = p := by
    rw [hsp]
    rfl
  have he := light_chart_k_eq_null_pairing hu hc hnull
  rw [hbase, light_minkowski_form_apply, light_chart_c_eq] at he
  rw [← hkChart p hx] at he
  change k r = Real.exp (-δ * a) * (|π.1 * n.1 - ⟪π.2, n.2⟫_ℝ| / (n.1 ^ 2 - ‖n.2‖ ^ 2))
  rw [← he]
  have hra : r.1 = a := htime
  change k r = Real.exp (-δ * a) * k (rayFiberScale (Real.exp (δ * r.1)) r)
  rw [hk _ (Real.exp_pos _), hra, ← mul_assoc, ← Real.exp_add]
  rw [show -δ * a + δ * a = 0 by ring, Real.exp_zero, one_mul]

private theorem graph_signed_endpoints_ne {q : ℝ → RayPhase Space} {k m : RayPhase Space → ℝ}
    {s t σ δ : ℝ} (hst : s ≠ t) (hσ : σ ^ 2 = 1)
    (hAC : AbsolutelyContinuousOnInterval q s t)
    (hd : ∀ᵐ u ∂volume, u ∈ uIcc s t → HasDerivAt q (rayVelocity k m δ σ (q u)) u) :
    (q s).1 ≠ (q t).1 := by
  have hclock : ∀ u ∈ uIcc s t, (q u).1 = (q s).1 - σ * (u - s) :=
    light_time_eq_affine (LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval hAC)
      (hd.mono fun u hu hmem ↦
        (ContinuousLinearMap.fst ℝ ℝ (Space × Space)).hasFDerivAt.comp_hasDerivAt u (hu hmem))
  intro he
  have hz : σ * (t - s) = 0 := by linarith only [he, hclock t right_mem_uIcc]
  have hn : σ ≠ 0 := by rintro rfl; norm_num at hσ
  exact hst (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)).symm

private theorem graph_signed_chart_transfer
    (Φ : OpenPartialHomeomorph ST ST) (A : ST → ST →L[ℝ] ST)
    {x v : ℝ → ST} {ξ p : ℝ → D} {factor l : ℝ → ℝ} {s t δ c₀ C₀ : ℝ}
    (hΦ : ContDiffOn ℝ 2 Φ Φ.source) (hA : ContDiffOn ℝ 1 A Φ.target)
    (hAd : ∀ z ∈ Φ.target, HasFDerivAt Φ.symm (A z) z)
    (hst : s ≠ t)
    (hx : MapsTo x (uIcc s t) Φ.source)
    (hcot : AbsolutelyContinuousOnInterval (fun a ↦ (x a, ξ a)) s t)
    (hHam : ∀ᵐ a ∂volume, a ∈ uIcc s t →
      HasDerivAt x (v a) a ∧ HasDerivAt ξ (p a) a ∧
      (∀ ζ : D, ζ (v a) = factor a *
        fderiv ℝ (lightPullbackSymbol Φ lightMinkowskiForm (x a)) (ξ a) ζ) ∧
      (∀ w : ST, p a w = -(factor a *
        fderiv ℝ (fun z ↦ lightPullbackSymbol Φ lightMinkowskiForm z (ξ a)) (x a) w)))
    (hξ : ξ s ≠ 0)
    (hnull : lightPullbackSymbol Φ lightMinkowskiForm (x s) (ξ s) = 0)
    (htime : ∀ a ∈ uIcc s t, (x a).1 = a)
    (hN : ContinuousOn (fun z ↦ lightCovectorComponents (lightChartNormal Φ z)) Φ.source)
    (hgeom : ∀ z ∈ Φ.source, let n := lightCovectorComponents (lightChartNormal Φ z)
      (Φ z).1 < 0 ∧ c₀ ≤ -(Φ z).1 * (n.1 - ‖n.2‖) ∧
        -(Φ z).1 * (n.1 + ‖n.2‖) ≤ C₀ ∧
        (c₀ ≤ -(Φ z).1 * Real.exp z.1 ∧ -(Φ z).1 * Real.exp z.1 ≤ C₀))
    (hpair : ∀ᵐ a ∂volume, a ∈ uIcc s t →
      let π := lightCovectorComponents (lightPhysicalCovector Φ (x a) (ξ a))
      let n := lightCovectorComponents (lightChartNormal Φ (x a))
      l a = Real.exp (-δ * a) * (|π.1 * n.1 - ⟪π.2, n.2⟫_ℝ| / (n.1 ^ 2 - ‖n.2‖ ^ 2))) :
    Nonempty (HighPhysicalNullArc l s t (-1) δ c₀ C₀) := by
  let N := fun a ↦ lightCovectorComponents (lightChartNormal Φ (x a))
  have hxc : ContinuousOn x (uIcc s t) := hcot.continuousOn.fst
  have hNx : ContinuousOn N (uIcc s t) := hN.comp hxc hx
  exact high_physical_null_arc_of_chart Φ A hΦ hA hAd hst hx hcot hHam hξ hnull
    (phase := id) (b := fun a ↦ (N a).1) (g := fun a ↦ (N a).2)
    contDiff_id.contDiffOn.absolutelyContinuousOnInterval
    (.of_forall fun a _ ↦ by simpa only [neg_neg] using hasDerivAt_id a)
    hNx.fst hNx.snd hpair
    (fun a ha ↦ (hgeom _ (hx ha)).2.1)
    (fun a ha ↦ (hgeom _ (hx ha)).2.2.1)
    (fun a ha ↦ by simpa only [htime a ha, id_eq] using (hgeom _ (hx ha)).2.2.2)

private theorem graph_signed_scalar_arc
    (Φ : OpenPartialHomeomorph ST ST) {q : ℝ → RayPhase Space}
    {k m : RayPhase Space → ℝ} {s t σ δ c₀ C₀ : ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hInv : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hst : s ≠ t) (hσ : σ ^ 2 = 1) (hm : ray_pos_homogeneous m) (hk : ray_pos_homogeneous k)
    (hchart : ∀ u ∈ uIcc s t, ((q u).1, (q u).2.1) ∈ Φ.source)
    (hmd : ∀ u ∈ uIcc s t, ContDiffAt ℝ 1 m (q u))
    (hkd : ∀ u ∈ uIcc s t, ContDiffAt ℝ 1 k (q u))
    (hpos : ∀ u ∈ uIcc s t, 0 < k (q u))
    (hAC : AbsolutelyContinuousOnInterval q s t)
    (hd : ∀ᵐ u ∂volume, u ∈ uIcc s t → HasDerivAt q (rayVelocity k m δ σ (q u)) u)
    (hkChart : ∀ r : RayPhase Space, (r.1, r.2.1) ∈ Φ.source → k r = lightChartK Φ r)
    (hmChart : ∀ r : RayPhase Space, (r.1, r.2.1) ∈ Φ.source → m r = lightChartM Φ r)
    (hc₀ : 0 < c₀)
    (hgeom : ∀ z ∈ Φ.source, let n := lightCovectorComponents (lightChartNormal Φ z)
      (Φ z).1 < 0 ∧ c₀ ≤ -(Φ z).1 * (n.1 - ‖n.2‖) ∧
        -(Φ z).1 * (n.1 + ‖n.2‖) ≤ C₀ ∧
        (c₀ ≤ -(Φ z).1 * Real.exp z.1 ∧ -(Φ z).1 * Real.exp z.1 ≤ C₀)) :
    Nonempty (HighPhysicalNullArc (fun a ↦ k (q (lightScalarParameter s (q s).1 σ a)))
        (q s).1 (q t).1 (-1) δ c₀ C₀) := by
  let A := fderiv ℝ Φ.symm
  let N := fun z ↦ lightCovectorComponents (lightChartNormal Φ z)
  obtain ⟨hA, hAd, hunit, hN, hc, hcd⟩ := graph_signed_chart_normal Φ hΦ hInv hc₀
    (fun z hz ↦ ⟨(hgeom z hz).1, (hgeom z hz).2.1⟩)
  have hspec := light_chart_hsymbol hunit hc
  have hsymbol (z : ST) (hz : z ∈ Φ.source) (ξ : D) :
      lightPullbackSymbol Φ lightMinkowskiForm z ξ =
      lightWaveSymbol (lightChartC Φ) m k (lightChartPhase z ξ) := by
    rw [hspec z hz ξ, light_chart_phase_apply, lightWaveSymbol, lightWaveSymbol,
      hkChart _ (by simpa only [Prod.eta] using hz), hmChart _ (by simpa only [Prod.eta] using hz)]
  let p := lightUnscaledRay q s δ σ
  let Q := fun a ↦ lightSheetLift m k σ (p a)
  let x := fun a ↦ lightChartBase (Q a)
  let ξ := fun a ↦ lightChartFiber (Q a)
  obtain ⟨hclock, hx, hcot, hnull, hHam⟩ :=
    light_lift_ae Φ hsymbol hσ hm hk hchart hcd (fun z hz ↦ (hc z hz).ne')
      hmd hkd hpos hAC hd
  let H := lightReducedHamiltonian m k σ
  let V := fun a ↦ (-rayTimeDeriv H (p a), (1 : ℝ), rayFiberGrad H (p a), -rayBaseGrad H (p a))
  let factor := fun a ↦ (2 * lightChartC Φ (x a) * σ * k (p a))⁻¹
  change ∀ a ∈ uIcc (q s).1 (q t).1, (x a).1 = a at hclock
  change MapsTo x (uIcc (q s).1 (q t).1) Φ.source at hx
  change AbsolutelyContinuousOnInterval (fun a ↦ (x a, ξ a)) (q s).1 (q t).1 at hcot
  change ∀ a ∈ uIcc (q s).1 (q t).1,
    ξ a ≠ 0 ∧ lightPullbackSymbol Φ lightMinkowskiForm (x a) (ξ a) = 0 at hnull
  change ∀ᵐ a ∂volume, a ∈ uIcc (q s).1 (q t).1 →
    HasDerivAt x (lightChartBase (V a)) a ∧ HasDerivAt ξ (lightChartFiber (V a)) a ∧
    (∀ ζ : D, ζ (lightChartBase (V a)) = factor a *
      fderiv ℝ (lightPullbackSymbol Φ lightMinkowskiForm (x a)) (ξ a) ζ) ∧
    (∀ v : ST, lightChartFiber (V a) v = -(factor a *
      fderiv ℝ (fun w ↦ lightPullbackSymbol Φ lightMinkowskiForm w (ξ a)) (x a) v)) at hHam
  have hab := graph_signed_endpoints_ne hst hσ hAC hd
  have hpair : ∀ᵐ a ∂volume, a ∈ uIcc (q s).1 (q t).1 →
      let π := lightCovectorComponents (lightPhysicalCovector Φ (x a) (ξ a))
      let n := N (x a)
      k (q (lightScalarParameter s (q s).1 σ a)) =
        Real.exp (-δ * a) * (|π.1 * n.1 - ⟪π.2, n.2⟫_ℝ| / (n.1 ^ 2 - ‖n.2‖ ^ 2)) := by
    filter_upwards with a ha
    exact graph_signed_lift_pairing Φ (m := m) (q := q) (s := s) (δ := δ) (σ := σ) (a := a)
      hk hkChart (hx ha) (hclock a ha) (hunit _ (hx ha)) (hc _ (hx ha)) (hnull a ha).2
  exact graph_signed_chart_transfer Φ A (hΦ.of_le (by simp)) hA hAd hab hx hcot hHam
    (hnull _ left_mem_uIcc).1 (hnull _ left_mem_uIcc).2 hclock hN.continuousOn hgeom hpair

private theorem light_minkowski_form_eq_basis (ξ ζ : D) :
    lightMinkowskiForm ξ ζ = ξ (1, 0) * ζ (1, 0) -
      ∑ i : Fin 3, ξ (0, EuclideanSpace.basisFun (Fin 3) ℝ i) *
        ζ (0, EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  rw [light_minkowski_form_apply,
    ← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner]
  simp only [light_covector_apply_eq, mul_one, mul_zero, inner_zero_right, add_zero, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_comm (EuclideanSpace.basisFun (Fin 3) ℝ i) (lightCovectorComponents ζ).2]

/-- On the region where the reciprocal and spatial cutoffs equal their physical
values, the limiting Cartesian Hamiltonians are the Minkowski square completion. -/
theorem graph_high_jet_hamiltonians_eq_light_chart
    (Φ : OpenPartialHomeomorph ST ST) {ψ phase : ST → ℝ} {s₀ R margin : ℝ}
    {χ : Space → ℝ} {z : ST} (hz : z ∈ Φ.source)
    (hΦ : DifferentiableAt ℝ Φ z)
    (hInv : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (hinv : (Φ.symm : ST → ST) = physicalGraphCoordinates phase)
    (htarget : Φ.target = physicalGraphTail s₀ R)
    (hforward : (Φ : ST → ST) = physicalGraphMap ψ)
    (hψ : DifferentiableAt ℝ ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0)
    (hm : 0 < margin)
    (hmargin : margin ≤ graphHighJetPrincipal (fderiv ℝ ψ z) z.2 0 0)
    (hχ : χ z.2 = 1) (u : Space) :
    let d := fderiv ℝ ψ z
    ⟪graphHighJetDrift margin χ d z.2, u⟫_ℝ = lightChartM Φ (z.1, z.2, u) ∧
      Real.sqrt ⟪graphHighJetMetric margin χ d z.2 u, u⟫_ℝ =
        lightChartK Φ (z.1, z.2, u) := by
  intro d
  let P := graphHighJetPrincipal d z.2
  let T := Real.exp (-(z.1 + ψ z))
  let w := phaseGraphSlope 1 ψ z
  let scale := (T * w)⁻¹ ^ 2
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let L : ST →L[ℝ] D :=
    ((compL ℝ ST ST ℝ).flip (Ring.inverse (fderiv ℝ Φ z))).comp lightChartCovector
  let g := fun i : Fin 4 ↦ L (graphCoordinateDirection i)
  have htargetz : Φ z ∈ physicalGraphTail s₀ R := htarget ▸ Φ.map_source hz
  have hi : DifferentiableAt ℝ Φ.symm (Φ z) := by
    rw [hinv]
    have hc := hInv.prodMk (contDiffOn_physicalToSimilarity (E := Space) s₀ R).snd
    exact (hc.contDiffAt ((isOpen_physicalGraphTail s₀ R).mem_nhds htargetz)).differentiableAt (by simp)
  have hright (p : ST) (hp : p ∈ physicalGraphTail s₀ R) :
      physicalGraphMap ψ (physicalGraphCoordinates phase p) = p := by
    rw [← hinv, ← hforward]
    exact Φ.right_inv (htarget.symm ▸ hp)
  have hi_z : physicalGraphCoordinates phase (Φ z) = z := by
    rw [← hinv, Φ.left_inv hz]
  have hL (v : ST) : Ring.inverse (fderiv ℝ Φ z) v = graphPhysicalVector ψ v z := by
    rw [(graph_signed_inverse_derivative Φ hz hΦ hi).2, hinv,
      fderiv_physicalGraphCoordinates_apply htargetz hInv hright (hi_z.symm ▸ hψ)
        (hi_z.symm ▸ hw), hi_z]
  have hg (i : Fin 4) (v : ST) :
      g i v = graphCoordinateComponent i (graphPhysicalVector ψ v z) := by
    change lightChartCovector (graphCoordinateDirection i) (Ring.inverse (fderiv ℝ Φ z) v) = _
    rw [hL, light_chart_covector_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [graphCoordinateDirection, graphCoordinateComponent, Fin.cases_zero, one_mul,
        inner_zero_left, add_zero, coe_fst']
    · simp only [graphCoordinateDirection, graphCoordinateComponent, Fin.cases_succ, zero_mul,
        zero_add, EuclideanSpace.basisFun_inner, ContinuousLinearMap.comp_apply, coe_snd']
      rfl
  have hP (i j : Fin 4) : lightMinkowskiForm (g i) (g j) = scale * P i j := by
    rw [light_minkowski_form_eq_basis]
    simp only [hg]
    exact graph_high_jet_principal_eq hw i j
  have hη : lightChartSpatialCovector Φ z u = ∑ i : Fin 3, u i • g i.succ := by
    change L (0, u) = _
    have hsum : ∑ i : Fin 3, u i • e i = u := by
      simpa only [e, EuclideanSpace.basisFun_repr] using e.sum_repr u
    have hvec : ∑ i : Fin 3, u i • ((0, e i) : ST) = (0, u) := by
      simp only [Prod.smul_mk, smul_zero]
      exact Prod.ext (by simp only [Prod.fst_sum, Finset.sum_const_zero])
        (by simpa only [Prod.snd_sum] using hsum)
    rw [← hvec, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ L.map_smul (u i) (0, e i)
  have hn : lightChartNormal Φ z = g 0 := rfl
  have hC : lightChartC Φ z = scale * P 0 0 := hP 0 0
  have hscale : scale ≠ 0 := pow_ne_zero _ (inv_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hw))
  have hinvP : graphHighPrincipalInv margin (P 0 0) = (P 0 0)⁻¹ :=
    graph_high_principal_inv_eq hm hmargin
  let b := fun i : Fin 3 ↦ P i.succ 0 / P 0 0
  have hmix : lightChartM Φ (z.1, z.2, u) = ∑ i : Fin 3, u i * b i := by
    change lightMinkowskiForm (lightChartSpatialCovector Φ z u) (lightChartNormal Φ z) /
      lightChartC Φ z = _
    rw [hη, hn, hC]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hP]
    simp_rw [mul_left_comm _ scale]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hscale, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ mul_div_assoc _ _ _
  have hsp : lightMinkowskiForm (lightChartSpatialCovector Φ z u) (lightChartSpatialCovector Φ z u) /
      lightChartC Φ z = ∑ i : Fin 3, ∑ j : Fin 3, u i * (u j * (P i.succ j.succ / P 0 0)) := by
    rw [hη, hC]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hP]
    have hcomm (i j : Fin 4) : P i j = P j i := by
      simp only [P, graphHighJetPrincipal, mul_comm]
    simp_rw [mul_left_comm _ scale, ← Finset.mul_sum]
    simp_rw [show ∀ x y : ℝ, x * (scale * y) = scale * (x * y) by intros; ring,
      ← Finset.mul_sum]
    rw [mul_div_mul_left _ _ hscale, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_div_assoc, Finset.sum_div]
    exact congrArg (u i * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc, hcomm j.succ i.succ])
  constructor
  · rw [hmix, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, RCLike.inner_apply]
    change χ z.2 * (P i.succ 0 * graphHighPrincipalInv margin (P 0 0)) * u i = _
    rw [hχ, one_mul, hinvP]
    exact mul_comm _ _
  · unfold lightChartK
    congr 1
    rw [lightChartKSq]
    change _ = lightChartM Φ (z.1, z.2, u) ^ 2 -
      lightMinkowskiForm (lightChartSpatialCovector Φ z u) (lightChartSpatialCovector Φ z u) /
        lightChartC Φ z
    rw [hmix, hsp, real_inner_comm, graphHighJetMetric, Matrix.inner_toEuclideanCLM]
    change (∑ i : Fin 3, u i * ∑ j : Fin 3,
      ((if i = j then 1 else 0) + χ z.2 *
        ((P i.succ 0 * graphHighPrincipalInv margin (P 0 0)) *
          (P j.succ 0 * graphHighPrincipalInv margin (P 0 0)) -
            P i.succ j.succ * graphHighPrincipalInv margin (P 0 0) -
              (if i = j then 1 else 0))) * u j) = _
    simp only [hχ, one_mul, hinvP, add_sub_cancel, ← div_eq_mul_inv]
    change (∑ i : Fin 3, u i * ∑ j : Fin 3,
      (b i * b j - P i.succ j.succ / P 0 0) * u j) = _
    simp only [Fin.sum_univ_three]
    ring

private theorem graph_signed_ray_partials {f : Ray → ℝ} {θ : ℝ → TorusPhase}
    {p : RayPhase Space} (hθ : DifferentiableAt ℝ θ p.1)
    (hf : DifferentiableAt ℝ f (θ p.1, p.2)) :
    let F := fun r : RayPhase Space ↦ f (θ r.1, r.2)
    rayBaseGrad F p = torusRayBaseGrad f (θ p.1, p.2) ∧
      rayFiberGrad F p = torusRayFiberGrad f (θ p.1, p.2) := by
  intro F
  have hL := (hθ.hasFDerivAt.comp p (fst ℝ ℝ (Space × Space)).hasFDerivAt).prodMk
    (snd ℝ ℝ (Space × Space)).hasFDerivAt
  have hF := hf.hasFDerivAt.comp p hL
  change HasFDerivAt F _ p at hF
  constructor
  · apply ext_inner_left ℝ
    intro v
    rw [real_inner_comm (rayBaseGrad F p) v, real_inner_comm (torusRayBaseGrad f _) v,
      ray_inner_baseGrad, torus_ray_inner_baseGrad, hF.fderiv]
    simp only [comp_apply, ContinuousLinearMap.prod_apply, coe_fst', coe_snd', map_zero]
  · apply ext_inner_left ℝ
    intro v
    rw [real_inner_comm (rayFiberGrad F p) v, real_inner_comm (torusRayFiberGrad f _) v,
      ray_inner_fiberGrad, torus_ray_inner_fiberGrad, hF.fderiv]
    simp only [comp_apply, ContinuousLinearMap.prod_apply, coe_fst', coe_snd', map_zero]

private theorem graph_signed_ray_ac {y : ℝ → Ray} {s t σ : ℝ}
    (hAC : AbsolutelyContinuousOnInterval y s t) :
    AbsolutelyContinuousOnInterval (fun u ↦ (-σ * (u - s), (y u).2)) s t := by
  let left := inl ℝ ℝ (Space × Space)
  let right := inr ℝ ℝ (Space × Space)
  have hleft : AbsolutelyContinuousOnInterval (fun u : ℝ ↦ -σ * (u - s)) s t :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
  have hright := LipschitzWith.prod_snd.comp_absolutelyContinuousOnInterval hAC
  have h := (left.lipschitzWith.comp_absolutelyContinuousOnInterval hleft).add
    (right.lipschitzWith.comp_absolutelyContinuousOnInterval hright)
  exact h.congr fun _ _ ↦ by simp [left, right, Function.comp_def]

private def graph_signed_magnitude_congr {l l' : ℝ → ℝ} {s t σ δ c₀ C₀ : ℝ}
    (p : HighPhysicalNullArc l s t σ δ c₀ C₀) (he : EqOn l' l (uIcc s t)) :
    HighPhysicalNullArc l' s t σ δ c₀ C₀ :=
  { p with magnitude_pairing := p.magnitude_pairing.mono fun _ hu hm ↦ (he hm).trans (hu hm) }

private theorem graph_signed_chart_geometry
    (Φ : OpenPartialHomeomorph ST ST) {ψ phase : ST → ℝ} {a₀ M R η w₀ w₁ G : ℝ}
    (hη : 0 < η) (hw₀ : 0 < w₀)
    (hforward : (Φ : ST → ST) = physicalGraphMap ψ)
    (hinv : (Φ.symm : ST → ST) = physicalGraphCoordinates phase)
    (hsource : Φ.source = (Ioi a₀ ×ˢ Metric.ball 0 R) ∩
      physicalGraphMap ψ ⁻¹' physicalGraphTail (a₀ + M) R)
    (htarget : Φ.target = physicalGraphTail (a₀ + M) R)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hInv : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hb : ∀ z : ST, z.2 ∈ Metric.ball (0 : Space) R → |ψ z| ≤ M)
    (hw : ∀ z : ST, z.2 ∈ Metric.ball (0 : Space) R →
      w₀ ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ w₁)
    (hg : ∀ z : ST, z.2 ∈ Metric.ball (0 : Space) R →
      let g := gradient (fun x ↦ ψ (z.1, x)) z.2
      ‖g‖ ≤ G ∧ ‖g‖ + η ≤ 1 - ⟪g, z.2⟫_ℝ) :
    ∀ z ∈ Φ.source, let n := lightCovectorComponents (lightChartNormal Φ z)
      (Φ z).1 < 0 ∧
        min (η / w₁) (Real.exp (-M)) ≤ -(Φ z).1 * (n.1 - ‖n.2‖) ∧
        -(Φ z).1 * (n.1 + ‖n.2‖) ≤ max (Real.exp M) ((1 + G * (R + 1)) / w₀) ∧
        (min (η / w₁) (Real.exp (-M)) ≤ -(Φ z).1 * Real.exp z.1 ∧
          -(Φ z).1 * Real.exp z.1 ≤ max (Real.exp M) ((1 + G * (R + 1)) / w₀)) := by
  intro z hz n
  let p := Φ z
  have hp : p ∈ physicalGraphTail (a₀ + M) R := htarget ▸ Φ.map_source hz
  have hleft : (phase p, (physicalToSimilarity p).2) = z := by
    have he := Φ.left_inv hz
    rwa [hinv] at he
  have hyz : z.2 ∈ Metric.ball (0 : Space) R := (hsource ▸ hz).1.2
  have hgraph : ∀ᶠ p' in 𝓝 p, phase p' + ψ (phase p', (physicalToSimilarity p').2) =
      (physicalToSimilarity p').1 := by
    filter_upwards [(isOpen_physicalGraphTail (E := Space) _ _).mem_nhds hp] with p' hp'
    have he := Φ.right_inv (htarget.symm ▸ hp')
    rw [hforward, hinv] at he
    have he' := congrArg physicalToSimilarity he
    change physicalToSimilarity (similarityToPhysical _) = _ at he'
    rw [physicalToSimilarity_similarityToPhysical] at he'
    exact congrArg Prod.fst he'
  have hi := (hInv.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).differentiableAt (by simp)
  have hd := (hΦ.contDiffAt (Φ.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hu := (graph_signed_inverse_derivative Φ hz hd hi).1
  have hn := hasFDerivAt_light_chart_time Φ hz hd hu hi
  rw [hinv] at hn
  have hn' : HasFDerivAt phase (lightChartNormal Φ z) p := hn
  have hnorm := graph_signed_normal_components hn'
  have hey := congrArg (fun q : ST ↦ q.2) hleft
  have hea := congrArg (fun q : ST ↦ q.1) hleft
  change (physicalToSimilarity p).2 = z.2 at hey
  change phase p = z.1 at hea
  have hgrad : ‖gradient (fun x ↦ ψ (phase p, x)) (physicalToSimilarity p).2‖ ≤ G ∧
      ‖gradient (fun x ↦ ψ (phase p, x)) (physicalToSimilarity p).2‖ + η ≤
        1 - ⟪gradient (fun x ↦ ψ (phase p, x)) (physicalToSimilarity p).2,
          (physicalToSimilarity p).2⟫_ℝ := by
    rw [hea, hey]
    exact hg z hyz
  obtain ⟨hlo, hhi, hpl, hpu⟩ := physical_graph_signed_time_bounds hp.2.1 hn'.differentiableAt
    (hleft.symm ▸ hψ.differentiable (by simp) z) hgraph hη hw₀
    (hleft.symm ▸ (hw z hyz).1) (hleft.symm ▸ (hw z hyz).2) (hleft.symm ▸ hb z hyz)
    (show ‖(physicalToSimilarity p).2‖ ≤ R from by
      rw [hey]
      exact (mem_ball_zero_iff.mp hyz).le)
    hgrad.1 hgrad.2
  refine ⟨hp.2.1, ?_⟩
  change _ ≤ -p.1 * ((lightCovectorComponents (lightChartNormal Φ z)).1 -
    ‖(lightCovectorComponents (lightChartNormal Φ z)).2‖) ∧ _
  dsimp only [n]
  rw [hnorm.1, hnorm.2, ← hea]
  exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_right _ _),
    (min_le_right _ _).trans hpl, hpu.trans (le_max_left _ _)⟩

private theorem graph_signed_phase_compact_bounds {F : ℝ × (TorusPhase × Space) → ℝ}
    (hF₀ : ContDiff ℝ ∞ (fun p : TorusPhase × Space ↦ F (0, p))) (R : ℝ) :
    ∃ M G : ℝ, 0 ≤ M ∧ ∀ p ∈ torusPhaseSet, ∀ x ∈ Metric.ball (0 : Space) R,
      |F (0, p, x)| ≤ M ∧ ‖gradient (fun y ↦ F (0, p, y)) x‖ ≤ G := by
  let U := torusPhaseSet ×ˢ Metric.closedBall (0 : Space) R
  have hU : IsCompact U := isCompact_torusPhaseSet.prod (isCompact_closedBall 0 R)
  obtain ⟨M, hM⟩ := hU.exists_bound_of_continuousOn hF₀.continuous.continuousOn
  have hgrad : Continuous (fun p : TorusPhase × Space ↦ gradient (fun x ↦ F (0, p.1, x)) p.2) := by
    have hf (p : TorusPhase × Space) :
        fderiv ℝ (fun x ↦ F (0, p.1, x)) p.2 =
          (fderiv ℝ (fun z : TorusPhase × Space ↦ F (0, z)) p).comp (inr ℝ TorusPhase Space) :=
      ((hF₀.differentiable (by simp) p).hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
    simp_rw [gradient, hf]
    exact (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
      ((hF₀.fderiv_right (m := 0) (by simp)).continuous.clm_comp continuous_const)
  obtain ⟨G, hG⟩ := hU.exists_bound_of_continuousOn hgrad.continuousOn
  refine ⟨max 0 M, G, le_max_left _ _, fun p hp x hx ↦ ⟨?_, ?_⟩⟩
  · have hh := hM (p, x) ⟨hp, Metric.ball_subset_closedBall hx⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (le_max_right _ _)
  · exact hG (p, x) ⟨hp, Metric.ball_subset_closedBall hx⟩

private theorem graph_signed_torus_ray_lift
    {y : ℝ → Ray} {s t σ δ : ℝ} {Ω : ℝ × ℝ} {k m : Ray → ℝ}
    (hAC : AbsolutelyContinuousOnInterval y s t)
    (hd : ∀ᵐ u ∂volume, u ∈ uIcc s t →
      HasDerivAt y (torusRayVelocity k m Ω δ (y u) σ) u)
    (hk : ∀ u ∈ uIcc s t, DifferentiableAt ℝ k (y u))
    (hm : ∀ u ∈ uIcc s t, DifferentiableAt ℝ m (y u)) :
    let θ := graphSignedTorusOrbit Ω (y s).1
    let q := fun u ↦ (-σ * (u - s), (y u).2)
    let L := fun r : RayPhase Space ↦ (θ r.1, r.2)
    ∀ᵐ u ∂volume, u ∈ uIcc s t →
      HasDerivAt q (rayVelocity (k ∘ L) (m ∘ L) δ σ (q u)) u := by
  intro θ q L
  have hEq (u : ℝ) (hu : u ∈ uIcc s t) : L (q u) = y u :=
    Prod.ext (torus_ray_phase_eq_graph_signed_torus_orbit hAC hd u hu).symm rfl
  filter_upwards [hd] with u hu hmem
  have hdθ := (hasDerivAt_graph_signed_torus_orbit Ω (y s).1 (q u).1).differentiableAt
  have hk' : DifferentiableAt ℝ k (L (q u)) := by rw [hEq u hmem]; exact hk u hmem
  have hm' : DifferentiableAt ℝ m (L (q u)) := by rw [hEq u hmem]; exact hm u hmem
  have hkg := graph_signed_ray_partials hdθ hk'
  have hmg := graph_signed_ray_partials hdθ hm'
  change rayBaseGrad (k ∘ L) (q u) = _ ∧ rayFiberGrad (k ∘ L) (q u) = _ at hkg
  change rayBaseGrad (m ∘ L) (q u) = _ ∧ rayFiberGrad (m ∘ L) (q u) = _ at hmg
  have ha : HasDerivAt (fun u ↦ -σ * (u - s)) (-σ) u := by
    simpa only [mul_one] using ((hasDerivAt_id' u).sub_const s).const_mul (-σ)
  have hd' := ha.prodMk
    ((snd ℝ TorusPhase (Space × Space)).hasFDerivAt.comp_hasDerivAt u (hu hmem))
  rw [torusRayVelocity_apply] at hd'
  change rayBaseGrad (k ∘ L) (q u) = torusRayBaseGrad k (L (q u)) ∧
    rayFiberGrad (k ∘ L) (q u) = torusRayFiberGrad k (L (q u)) at hkg
  change rayBaseGrad (m ∘ L) (q u) = torusRayBaseGrad m (L (q u)) ∧
    rayFiberGrad (m ∘ L) (q u) = torusRayFiberGrad m (L (q u)) at hmg
  rw [rayVelocity, hkg.1, hkg.2, hmg.1, hmg.2, hEq u hmem]
  exact hd'

/-- The limiting Cartesian graph gives uniform physical null arcs for the signed
Hamiltonian equation in the high-measure vanishing theorem. The two constants
are chosen before the arc, its duration, its initial angles and its magnitude. -/
theorem graph_high_signed_null_arc
    {F : ℝ × (TorusPhase × Space) → ℝ} {Ω : ℝ × ℝ} {δ R η w₀ w₁ margin : ℝ}
    {χ : Space → ℝ} {S : Set Ray}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F)
    (hF₀ : ContDiff ℝ ∞ (fun p : TorusPhase × Space ↦ F (0, p)))
    (hχ : ContDiff ℝ ∞ χ)
    (hη : 0 < η) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hm : 0 < margin)
    (hcutoff : ∀ x ∈ Metric.ball (0 : Space) R, χ x = 1)
    (hS : ∀ z ∈ S, z.1 ∈ torusPhaseSet ∧ z.2.1 ∈ Metric.ball (0 : Space) R ∧ z.2.2 ≠ 0)
    (hgeom : ∀ p ∈ torusPhaseSet, ∀ x ∈ Metric.ball (0 : Space) R,
      let d := graphHighPhaseJet F δ Ω (0, p, x)
      let g := gradient (fun x ↦ F (0, p, x)) x
      ‖g‖ + η ≤ 1 - ⟪g, x⟫_ℝ ∧
        w₀ ≤ 1 + d (1, 0) ∧ 1 + d (1, 0) ≤ w₁ ∧
        margin ≤ graphHighJetPrincipal d x 0 0) :
    let b := fun p : TorusPhase × Space ↦
      graphHighJetMetric margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let B := fun p : TorusPhase × Space ↦
      graphHighJetDrift margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let k := graphHamiltonianK b
    let m := graphHamiltonianM B
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ (y : ℝ → Ray) (s t σ : ℝ), s ≠ t →
        (σ = 1 ∨ σ = -1) → MapsTo y (uIcc s t) S →
        AbsolutelyContinuousOnInterval y s t →
        (∀ᵐ u ∂volume.restrict (uIcc s t),
          HasDerivAt y (torusRayVelocity k m Ω δ (y u) σ) u) →
        Nonempty (HighPhysicalNullArc (fun u ↦ k (y u)) s t σ δ c₀ C₀) := by
  intro b B k m
  obtain ⟨M, G, hM, hbounds⟩ := graph_signed_phase_compact_bounds hF₀ R
  let c₀ := min (η / w₁) (Real.exp (-M))
  let C₀ := max (Real.exp M) ((1 + G * (R + 1)) / w₀)
  have hc₀ : 0 < c₀ := lt_min (div_pos hη hw₁) (Real.exp_pos _)
  have hcC : c₀ ≤ C₀ := (min_le_right _ _).trans
    ((Real.exp_le_exp.mpr (by linarith only [hM])).trans (le_max_left _ _))
  have hj : ContDiff ℝ 2 (fun p : TorusPhase × Space ↦ graphHighPhaseJet F δ Ω (0, p)) :=
    (contDiff_graphHighPhaseJet (n := 2) hF δ Ω).comp
      (contDiff_const.prodMk contDiff_id)
  obtain ⟨hB, hb⟩ := contDiff_graph_high_jet_coefficients hm (by simp) hj contDiff_snd
    (hχ.of_le (by simp))
  refine ⟨c₀, C₀, hc₀, hcC, ?_⟩
  intro y s t σ hst hσ hy hAC hd
  have hd₀ := (ae_restrict_iff' measurableSet_uIcc).mp hd
  let a := fun u ↦ -σ * (u - s)
  let θ := graphSignedTorusOrbit Ω (y s).1
  let ψ := fun z : ST ↦ F (0, θ z.1, z.2)
  let q := fun u ↦ (a u, (y u).2)
  let L := fun r : RayPhase Space ↦ (θ r.1, r.2)
  let k' := k ∘ L
  let m' := m ∘ L
  have hθ : ContDiff ℝ ∞ θ := contDiff_graph_signed_torus_orbit _ _
  have hθmem (u : ℝ) : θ u ∈ torusPhaseSet :=
    graph_signed_torus_orbit_mem Ω (hS _ (hy left_mem_uIcc)).1 u
  have hEq (u : ℝ) (hu : u ∈ uIcc s t) : L (q u) = y u :=
    Prod.ext (torus_ray_phase_eq_graph_signed_torus_orbit hAC hd₀ u hu).symm rfl
  have hψ : ContDiff ℝ ∞ ψ :=
    hF₀.comp ((hθ.comp contDiff_fst).prodMk contDiff_snd)
  have hjet (z : ST) : fderiv ℝ ψ z = graphHighPhaseJet F δ Ω (0, θ z.1, z.2) :=
    (hasFDerivAt_graph_high_phase_orbit (δ := δ) (ρ := fun _ ↦ 0)
      (by simpa only [mul_zero, zero_div] using hasDerivAt_const z.1 (0 : ℝ))
      (hasDerivAt_graph_signed_torus_orbit Ω (y s).1 z.1)
      (hF.differentiable (by simp) (0, θ z.1, z.2))).fderiv
  have hw (z : ST) (hz : z.2 ∈ Metric.ball (0 : Space) R) :
      w₀ ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ w₁ := by
    simp only [phaseGraphSlope, one_mul, hjet]
    exact ⟨(hgeom _ (hθmem z.1) _ hz).2.1, (hgeom _ (hθmem z.1) _ hz).2.2.1⟩
  have hbound (z : ST) (hz : z.2 ∈ Metric.ball (0 : Space) R) : |ψ z| ≤ M :=
    (hbounds _ (hθmem z.1) _ hz).1
  let a₀ := min (a s) (a t) - 2 * M - 1
  obtain ⟨Φ, phase, hforward, hinv, hsource, htarget, hΦ, hInv⟩ :=
    graph_signed_chart_exists (a₀ := a₀) (B := M) (R := R) hψ.contDiffOn
      (fun z hz ↦ hbound z hz.2) (fun z hz ↦ hw₀.trans_le (hw z hz.2).1)
  have hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail (a₀ + M) R) := by
    rw [htarget, hinv] at hInv
    exact hInv.fst
  have hΦd (z : ST) (hz : z ∈ Φ.source) : DifferentiableAt ℝ Φ z :=
    (hΦ.contDiffAt (Φ.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hP := graph_signed_chart_geometry Φ hη hw₀ hforward hinv hsource htarget hΦ hInv hψ
    hbound hw (fun z hz ↦ ⟨(hbounds _ (hθmem z.1) _ hz).2, (hgeom _ (hθmem z.1) _ hz).1⟩)
  have hchart (u : ℝ) (hu : u ∈ uIcc s t) : ((q u).1, (q u).2.1) ∈ Φ.source := by
    have horder : Monotone a ∨ Antitone a := by
      rcases hσ with rfl | rfl
      · right; intro x y hxy; dsimp only [a]; linarith only [hxy]
      · left; intro x y hxy; dsimp only [a]; linarith only [hxy]
    have hau : a u ∈ uIcc (a s) (a t) :=
      horder.elim (fun h ↦ h.mapsTo_uIcc hu) (fun h ↦ h.mapsTo_uIcc hu)
    have hmin : min (a s) (a t) ≤ a u := hau.1
    have hball := (hS _ (hy hu)).2.1
    rw [hsource]
    refine ⟨⟨?_, hball⟩, physicalGraphMap_mem_physicalGraphTail_iff.mpr ⟨?_, hball⟩⟩
    · change a₀ < a u
      dsimp only [a₀]
      linarith only [hmin, hM]
    · change a₀ + M < a u + ψ (a u, (y u).2.1)
      have hlow := (abs_le.mp (hbound (a u, (y u).2.1) hball)).1
      dsimp only [a₀]
      linarith only [hmin, hlow]
  have hkm (r : RayPhase Space) (hr : (r.1, r.2.1) ∈ Φ.source) :
      m' r = lightChartM Φ r ∧ k' r = lightChartK Φ r := by
    let z : ST := (r.1, r.2.1)
    have hz : z.2 ∈ Metric.ball (0 : Space) R := (hsource ▸ hr).1.2
    have hh := graph_high_jet_hamiltonians_eq_light_chart Φ hr (hΦd z hr) hphase
      hinv htarget hforward (hψ.differentiable (by simp) z)
      (hw₀.trans_le (hw z hz).1).ne' hm
      (by rw [hjet]; exact (hgeom _ (hθmem z.1) _ hz).2.2.2) (hcutoff _ hz) r.2.2
    change ⟪graphHighJetDrift margin χ (graphHighPhaseJet F δ Ω (0, θ r.1, r.2.1))
        r.2.1, r.2.2⟫_ℝ = lightChartM Φ r ∧
      Real.sqrt ⟪graphHighJetMetric margin χ (graphHighPhaseJet F δ Ω (0, θ r.1, r.2.1))
        r.2.1 r.2.2, r.2.2⟫_ℝ = lightChartK Φ r
    simpa only [hjet, z, Prod.mk.eta] using hh
  have hpos (u : ℝ) (hu : u ∈ uIcc s t) : 0 < k' (q u) := by
    have hz := hchart u hu
    let z : ST := ((q u).1, (q u).2.1)
    have hi := (hInv.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).differentiableAt (by simp)
    have hunit := (graph_signed_inverse_derivative Φ hz (hΦd z hz) hi).1
    have htimelike := hc₀.trans_le (hP z hz).2.1
    have hdiff := (mul_pos_iff_of_pos_left (neg_pos.mpr (hP z hz).1)).mp htimelike
    have hC : 0 < lightChartC Φ z := by
      rw [light_chart_c_eq]
      have hsum : 0 < (lightCovectorComponents (lightChartNormal Φ z)).1 +
          ‖(lightCovectorComponents (lightChartNormal Φ z)).2‖ := by
        linarith only [hdiff, norm_nonneg (lightCovectorComponents (lightChartNormal Φ z)).2]
      nlinarith only [mul_pos hdiff hsum]
    rw [(hkm _ hz).2]
    exact light_chart_k_pos _ hunit hC (hS _ (hy hu)).2.2
  have hkDiff (u : ℝ) (hu : u ∈ uIcc s t) : ContDiffAt ℝ 2 k (y u) := by
    apply contDiffAt_graph_hamiltonianK hb.contDiffAt
    apply Real.sqrt_pos.mp
    have hp := hpos u hu
    rwa [show k' (q u) = k (y u) from congrArg k (hEq u hu)] at hp
  have hmDiff : ContDiff ℝ 2 m := contDiff_graph_hamiltonianM hB
  have hL : ContDiff ℝ 1 L := ((hθ.of_le (by simp)).comp contDiff_fst).prodMk contDiff_snd
  have hkh : ray_pos_homogeneous k' := fun v hv r ↦ graph_hamiltonianK_pos_homogeneous b v hv (L r)
  have hmh : ray_pos_homogeneous m' := fun v hv r ↦ graph_hamiltonianM_pos_homogeneous B v hv (L r)
  have hdq := graph_signed_torus_ray_lift hAC hd₀
    (fun u hu ↦ (hkDiff u hu).differentiableAt (by simp)) (fun u _ ↦ hmDiff.differentiable (by simp) (y u))
  have hv : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨arc⟩ := graph_signed_scalar_arc Φ hΦ hInv hst hv hmh hkh hchart
    (fun u _ ↦ (hmDiff.of_le (by simp)).contDiffAt.comp (q u) hL.contDiffAt)
    (fun u hu ↦ by
      have h := hkDiff u hu
      rw [← hEq u hu] at h
      exact (h.of_le (by simp)).comp (q u) hL.contDiffAt)
    hpos (graph_signed_ray_ac hAC) hdq (fun r hr ↦ (hkm r hr).2)
    (fun r hr ↦ (hkm r hr).1) hc₀ hP
  obtain ⟨arc'⟩ := arc.comp_signed_clock hσ
  refine ⟨graph_signed_magnitude_congr arc' ?_⟩
  intro u hu
  have hu' : lightScalarParameter s (a s) σ (a u) = u := by
    simp only [lightScalarParameter, a, sub_self, mul_zero, sub_zero]
    have hh : σ * σ = 1 := by rwa [← pow_two]
    calc
      _ = s + (σ * σ) * (u - s) := by ring
      _ = u := by rw [hh]; ring
  change k (y u) = k' (q (lightScalarParameter s (a s) σ (a u)))
  rw [hu']
  exact (congrArg k (hEq u hu)).symm

end NLW
