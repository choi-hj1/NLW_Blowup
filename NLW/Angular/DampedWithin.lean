module

public import NLW.Angular.ProfileJets
public import NLW.Angular.SpatialTransport
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Damped transport on the closed profile half-space

Rescaling to a fixed interval gives joint smoothness in the profile variables.
The characteristic equation and spatial differentiation formulas use only values
and derivatives within the half-space.
-/

public section

open Set MeasureTheory
open scoped ContDiff

namespace NLW

private theorem mem_profileDomain_iff {a : ℝ} {p : ProfilePoint} :
    p ∈ profileDomain a ↔ a ≤ p.1 :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _⟩⟩

private theorem convex_profileDomain (a : ℝ) : Convex ℝ (profileDomain a) :=
  (convex_Ici a).prod convex_univ

private def transportParam (κ₀ : ℝ) (v : ℝ × ℝ) (p : ProfilePoint) (s : ℝ) : ProfilePoint :=
  (κ₀ + (p.1 - κ₀) * s, p.2 - (p.1 - (κ₀ + (p.1 - κ₀) * s)) • v)

private noncomputable def transportIntegrand (b κ₀ : ℝ) (v : ℝ × ℝ)
    (f : ProfilePoint → ℝ) (p : ProfilePoint) (s : ℝ) : ℝ :=
  Real.exp (-b * (p.1 - (transportParam κ₀ v p s).1)) * f (transportParam κ₀ v p s)

private theorem transportParam_mem {a κ₀ : ℝ} (h₀ : a ≤ κ₀) (v : ℝ × ℝ)
    {p : ProfilePoint} (hp : p ∈ profileDomain a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    transportParam κ₀ v p s ∈ profileDomain a := by
  apply mem_profileDomain_iff.mpr
  have hp' := mem_profileDomain_iff.mp hp
  change a ≤ κ₀ + (p.1 - κ₀) * s
  calc
    a ≤ a + (κ₀ - a) * (1 - s) :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr hs.2))
    _ ≤ a + (κ₀ - a) * (1 - s) + (p.1 - a) * s :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp') hs.1)
    _ = _ := by ring

private theorem dampedTransport_eq_unit_intervalIntegral (b κ₀ : ℝ) (v : ℝ × ℝ)
    (f : ProfilePoint → ℝ) (p : ProfilePoint) :
    dampedTransport b κ₀ v f p =
      (p.1 - κ₀) * ∫ s in (0 : ℝ)..1, transportIntegrand b κ₀ v f p s := by
  unfold dampedTransport dampedIntegral
  simpa only [transportIntegrand, transportParam, mul_zero, add_zero, mul_one, add_sub_cancel,
    smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun t ↦ Real.exp (-b * (p.1 - t)) * f (t, p.2 - (p.1 - t) • v))
      (p.1 - κ₀) κ₀).symm

/-- A source smooth within the closed profile half-space gives a jointly smooth damped
transport solution there, including at the lower time boundary. -/
theorem contDiffOn_dampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀) (b : ℝ) (v : ℝ × ℝ)
    {f : ProfilePoint → ℝ} (hf : ContDiffOn ℝ ∞ f (profileDomain a)) :
    ContDiffOn ℝ ∞ (dampedTransport b κ₀ v f) (profileDomain a) := by
  have hparam : ContDiff ℝ ∞ (Function.uncurry (transportParam κ₀ v)) := by
    change ContDiff ℝ ∞ (fun z : ProfilePoint × ℝ ↦
      (κ₀ + (z.1.1 - κ₀) * z.2, z.1.2 - (z.1.1 - (κ₀ + (z.1.1 - κ₀) * z.2)) • v))
    fun_prop
  have hweight : ContDiff ℝ ∞
      (fun z : ProfilePoint × ℝ ↦ Real.exp (-b * (z.1.1 - (transportParam κ₀ v z.1 z.2).1))) := by
    change ContDiff ℝ ∞ (fun z : ProfilePoint × ℝ ↦
      Real.exp (-b * (z.1.1 - (κ₀ + (z.1.1 - κ₀) * z.2))))
    fun_prop
  have hF : ContDiffOn ℝ ∞ (Function.uncurry (transportIntegrand b κ₀ v f))
      (profileDomain a ×ˢ Icc (0 : ℝ) 1) :=
    hweight.contDiffOn.mul (hf.comp hparam.contDiffOn
      (fun z hz ↦ transportParam_mem h₀ v hz.1 hz.2))
  rw [show dampedTransport b κ₀ v f =
      (fun p ↦ (p.1 - κ₀) * ∫ s in (0 : ℝ)..1, transportIntegrand b κ₀ v f p s) from
    funext (dampedTransport_eq_unit_intervalIntegral b κ₀ v f)]
  exact (contDiff_fst.sub contDiff_const).contDiffOn.mul
    (contDiffOn_unit_intervalIntegral (convex_profileDomain a) (uniqueDiffOn_profile_domain a) hF)

private theorem hasDerivWithinAt_dampedIntegral_right {a κ₀ κ : ℝ} (h₀ : a ≤ κ₀)
    (hκ : a ≤ κ) (b : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici a)) :
    HasDerivWithinAt (dampedIntegral b κ₀ g) (g κ - b * dampedIntegral b κ₀ g κ) (Ici κ) κ := by
  let G (t : ℝ) := Real.exp (b * t) * g t
  have hG : ContinuousOn G (Ici a) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hg
  have hright : ContinuousOn G (Ioi κ) :=
    hG.mono (fun _ ht ↦ hκ.trans ht.le)
  have hInt : IntervalIntegrable G volume κ₀ κ :=
    (hG.mono (show uIcc κ₀ κ ⊆ Ici a from fun _ ht ↦ (le_min h₀ hκ).trans ht.1)).intervalIntegrable
  have hprim := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici κ) (t := Ioi κ)
    hInt (hright.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi κ)
    ((hG κ hκ).mono (fun _ ht ↦ hκ.trans ht.le))
  have hweight := (((hasDerivAt_id' κ).const_mul (-b)).exp).hasDerivWithinAt (s := Ici κ)
  have heq (r : ℝ) : dampedIntegral b κ₀ g r =
      Real.exp (-b * r) * ∫ t in κ₀..r, G t := by
    rw [dampedIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [G]
    rw [show -b * (r - t) = -b * r + b * t by ring, Real.exp_add, mul_assoc]
  refine ((hweight.fun_mul hprim).congr_of_mem (fun r _ ↦ heq r) self_mem_Ici).congr_deriv ?_
  have hcancel : Real.exp (-b * κ) * Real.exp (b * κ) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  simp only [heq, G, mul_one]
  rw [← mul_assoc (Real.exp (-b * κ)) (Real.exp (b * κ)), hcancel, one_mul]
  ring

/-- The within Fréchet derivative in the characteristic direction equals the source
minus damping at every point of the closed profile half-space. -/
theorem fderivWithin_dampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀) (b : ℝ) (v : ℝ × ℝ)
    {f : ProfilePoint → ℝ} (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    {p : ProfilePoint} (hp : p ∈ profileDomain a) :
    fderivWithin ℝ (dampedTransport b κ₀ v f) (profileDomain a) p (1, v) =
      f p - b * dampedTransport b κ₀ v f p := by
  let c (s : ℝ) : ProfilePoint := (s, p.2 + (s - p.1) • v)
  let g (t : ℝ) := f (t, p.2 - (p.1 - t) • v)
  have hκ := mem_profileDomain_iff.mp hp
  have hg : ContinuousOn g (Ici a) := by
    have hpath : Continuous (fun t : ℝ ↦ (t, p.2 - (p.1 - t) • v)) := by fun_prop
    exact hf.continuousOn.comp hpath.continuousOn
      (fun _ ht ↦ mem_profileDomain_iff.mpr ht)
  have hc : HasDerivAt c (1, v) p.1 := by
    simpa only [c, one_smul] using
      (hasDerivAt_id' p.1).prodMk
        ((((hasDerivAt_id' p.1).sub_const p.1).smul_const v).const_add p.2)
  have hcp : p = c p.1 := by
    simp only [c, sub_self, zero_smul, add_zero, Prod.mk.eta]
  have hU := contDiffOn_dampedTransport h₀ b v hf
  have hd := (hU.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have hcomp := hd.comp_hasDerivWithinAt_of_eq p.1 hc.hasDerivWithinAt
    (show MapsTo c (Ici p.1) (profileDomain a) from
      fun _ hs ↦ mem_profileDomain_iff.mpr (hκ.trans hs)) hcp
  have hscalar := hasDerivWithinAt_dampedIntegral_right h₀ hκ b hg
  have hchar := hscalar.congr_of_mem
    (fun s _ ↦ dampedTransport_characteristic b κ₀ v f p s) self_mem_Ici
  have hu := uniqueDiffOn_Ici p.1 p.1 self_mem_Ici
  calc
    _ = derivWithin (dampedTransport b κ₀ v f ∘ c) (Ici p.1) p.1 :=
      (hcomp.derivWithin hu).symm
    _ = g p.1 - b * dampedIntegral b κ₀ g p.1 := hchar.derivWithin hu
    _ = _ := by
      simp only [g, sub_self, zero_smul, sub_zero, Prod.mk.eta, dampedTransport]

/-- A spatial directional derivative with the time coordinate held fixed, evaluated using
the derivative within the profile half-space. -/
@[expose] noncomputable def spatialDirectionalDerivWithin (a : ℝ) (w : ℝ × ℝ)
    (f : ProfilePoint → ℝ) (p : ProfilePoint) : ℝ :=
  fderivWithin ℝ f (profileDomain a) p (0, w)

/-- A constant spatial derivative preserves smoothness within the profile half-space. -/
theorem contDiffOn_spatialDirectionalDerivWithin {a : ℝ} (w : ℝ × ℝ)
    {f : ProfilePoint → ℝ} (hf : ContDiffOn ℝ ∞ f (profileDomain a)) :
    ContDiffOn ℝ ∞ (spatialDirectionalDerivWithin a w f) (profileDomain a) :=
  (hf.fderivWithin (uniqueDiffOn_profile_domain a) (by simp)).clm_apply contDiffOn_const

private theorem hasFDerivAt_profileSlice {a t : ℝ} (ht : a ≤ t)
    {f : ProfilePoint → ℝ} (hf : DifferentiableOn ℝ f (profileDomain a)) (y : ℝ × ℝ) :
    HasFDerivAt (fun z ↦ f (t, z))
      ((fderivWithin ℝ f (profileDomain a) (t, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) y :=
  (hf (t, y) (mem_profileDomain_iff.mpr ht)).hasFDerivWithinAt.comp_hasFDerivAt y
    (hasFDerivAt_prodMk_right t y) (Filter.Eventually.of_forall
      fun _ ↦ mem_profileDomain_iff.mpr ht)

/-- Spatial directional differentiation commutes with damped transport on the closed
half-space. The right side is the original integral with the differentiated source. -/
theorem spatialDirectionalDerivWithin_dampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀) (b : ℝ)
    (v w : ℝ × ℝ) {f : ProfilePoint → ℝ} (hf : ContDiffOn ℝ ∞ f (profileDomain a)) :
    EqOn (spatialDirectionalDerivWithin a w (dampedTransport b κ₀ v f))
      (dampedTransport b κ₀ v (spatialDirectionalDerivWithin a w f)) (profileDomain a) := by
  intro p hp
  let P (y : ℝ × ℝ) (s : ℝ) := transportParam κ₀ v (p.1, y) s
  let W (s : ℝ) := Real.exp (-b * (p.1 - (P p.2 s).1))
  let F (y : ℝ × ℝ) (s : ℝ) := W s * f (P y s)
  let D (y : ℝ × ℝ) (s : ℝ) := W s •
    (fderivWithin ℝ f (profileDomain a) (P y s)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  have hP : Continuous (Function.uncurry P) := by
    dsimp only [P, Function.uncurry, transportParam]
    fun_prop
  have hW : Continuous W := by
    dsimp only [P, W, transportParam]
    fun_prop
  have hmem (y : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      P y s ∈ profileDomain a :=
    transportParam_mem h₀ v (p := (p.1, y)) (mem_profileDomain_iff.mpr
      (mem_profileDomain_iff.mp hp)) hs
  have hmap : MapsTo (Function.uncurry P) (univ ×ˢ Icc (0 : ℝ) 1) (profileDomain a) :=
    fun z hz ↦ hmem z.1 hz.2
  have hW' : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ W z.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
    (hW.comp continuous_snd).continuousOn
  have hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc (0 : ℝ) 1) :=
    hW'.mul (hf.continuousOn.comp hP.continuousOn hmap)
  have hfd := (hf.fderivWithin (m := 0) (uniqueDiffOn_profile_domain a) (by simp)).continuousOn
  have hD : ContinuousOn (Function.uncurry D) (univ ×ˢ Icc (0 : ℝ) 1) :=
    hW'.smul ((hfd.comp hP.continuousOn hmap).clm_comp continuousOn_const)
  have hs (y : ℝ × ℝ) (s : ℝ) (ht : s ∈ Icc (0 : ℝ) 1) :
      HasFDerivWithinAt (F · s) (D y s) univ y := by
    have hslice := hasFDerivAt_profileSlice (mem_profileDomain_iff.mp (hmem y ht))
      (hf.differentiableOn (by simp)) (P y s).2
    have hshift := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const ((p.1 - (P y s).1) • v)
    simpa only [F, D, P, transportParam, Function.comp_def, id_eq, ContinuousLinearMap.comp_id]
      using
      ((hslice.comp y hshift).const_mul (W s)).hasFDerivWithinAt (s := univ)
  have hi := hasFDerivWithinAt_unit_intervalIntegral convex_univ hF hD
    (fun y _ s ht ↦ hs y s ht) (mem_univ p.2)
  have hsol : HasFDerivAt (fun y ↦ dampedTransport b κ₀ v f (p.1, y))
      ((p.1 - κ₀) • ∫ s in (0 : ℝ)..1, D p.2 s) p.2 := by
    have h := (hasFDerivWithinAt_univ.mp hi).const_mul (p.1 - κ₀)
    rw [show (fun y ↦ dampedTransport b κ₀ v f (p.1, y)) =
        (fun y ↦ (p.1 - κ₀) * ∫ s in (0 : ℝ)..1, F y s) from
      funext fun y ↦ dampedTransport_eq_unit_intervalIntegral b κ₀ v f (p.1, y)]
    exact h
  have hslice := hasFDerivAt_profileSlice (mem_profileDomain_iff.mp hp)
    ((contDiffOn_dampedTransport h₀ b v hf).differentiableOn (by simp)) p.2
  have hDi : IntervalIntegrable (D p.2) volume (0 : ℝ) 1 :=
    (hD.uncurry_left p.2 (mem_univ _)).intervalIntegrable_of_Icc zero_le_one
  have heval := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L w) (hslice.fderiv.symm.trans hsol.fderiv)
  change spatialDirectionalDerivWithin a w (dampedTransport b κ₀ v f) p =
    (p.1 - κ₀) * (∫ s in (0 : ℝ)..1, D p.2 s) w at heval
  rw [heval, ContinuousLinearMap.intervalIntegral_apply hDi,
    dampedTransport_eq_unit_intervalIntegral b κ₀ v (spatialDirectionalDerivWithin a w f) p]
  rfl

/-- A finite list of spatial directions, differentiated with its head outermost. -/
@[expose] noncomputable def iteratedSpatialDirectionalDerivWithin (a : ℝ)
    (directions : List (ℝ × ℝ)) (f : ProfilePoint → ℝ) : ProfilePoint → ℝ :=
  directions.foldr (spatialDirectionalDerivWithin a) f

/-- Any finite sequence of constant spatial derivatives preserves within smoothness. -/
theorem contDiffOn_iteratedSpatialDirectionalDerivWithin {a : ℝ} (directions : List (ℝ × ℝ))
    {f : ProfilePoint → ℝ} (hf : ContDiffOn ℝ ∞ f (profileDomain a)) :
    ContDiffOn ℝ ∞ (iteratedSpatialDirectionalDerivWithin a directions f) (profileDomain a) := by
  induction directions with
  | nil => exact hf
  | cons w directions ih => exact contDiffOn_spatialDirectionalDerivWithin w ih

/-- Any finite sequence of constant spatial derivatives commutes with the damped
transport integral within the closed profile half-space. -/
theorem iteratedSpatialDirectionalDerivWithin_dampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    (b : ℝ) (v : ℝ × ℝ) (directions : List (ℝ × ℝ))
    {f : ProfilePoint → ℝ} (hf : ContDiffOn ℝ ∞ f (profileDomain a)) :
    EqOn (iteratedSpatialDirectionalDerivWithin a directions (dampedTransport b κ₀ v f))
      (dampedTransport b κ₀ v (iteratedSpatialDirectionalDerivWithin a directions f))
      (profileDomain a) := by
  induction directions with
  | nil => exact fun _ _ ↦ rfl
  | cons w directions ih =>
    intro p hp
    have hEq := congrArg (fun L : ProfilePoint →L[ℝ] ℝ ↦ L (0, w)) (fderivWithin_congr' ih hp)
    exact hEq.trans (spatialDirectionalDerivWithin_dampedTransport h₀ b v w
      (contDiffOn_iteratedSpatialDirectionalDerivWithin directions hf) hp)

end NLW
