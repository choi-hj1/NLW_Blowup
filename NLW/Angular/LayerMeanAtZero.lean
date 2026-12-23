module

public import NLW.Angular.LayerProfileRoot
public import NLW.Angular.LayerProfileLinear
public import NLW.Angular.LayerProfileRadial

import NLW.Angular.LayerProfileNormalize
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic.Ring

/-! # The departure-layer mean equation normalized at zero

The positive radial slope of the logarithmic root conjugates the linear layer
equation to radial differentiation. The normalization for the mean correction
is at radius zero.
-/

public section

open Set
open scoped ContDiff

namespace NLW.SlowProfile

noncomputable section

variable {a : ℝ} {Γ : ℝ × ℝ → ℝ}
variable (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)

private theorem contDiff_layer_slope
    (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) :
    ContDiff ℝ ∞ (fun z : ProfilePoint ↦
      layerRoot (Γ z.2) z.1 / (Γ z.2 + layerRoot (Γ z.2) z.1)) :=
  (contDiff_layerProfileRoot hΓ hpos).div
    ((hΓ.comp contDiff_snd).add (contDiff_layerProfileRoot hΓ hpos))
    (fun z ↦ (add_pos (hpos z.2) (layer_root_pos (r := z.1) (hpos z.2))).ne')

private theorem layer_slope_eq_zeroMode :
    kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) =
      zeroMode (Complex.ofRealCLM ∘ fun z : ProfilePoint ↦
        layerRoot (Γ z.2) z.1 / (Γ z.2 + layerRoot (Γ z.2) z.1))
        ((Complex.ofRealCLM.contDiff.comp (contDiff_layer_slope hΓ hpos)).contDiffOn) := by
  apply ext
  intro z q
  rw [kappaDerivation_layerProfileU₀_apply, zeroMode_apply]
  rfl

private theorem layer_slope_mul_apply (g : SlowProfile a) (z : profileDomain a)
    (q : WaveLattice) :
    (kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) * g) z q =
      Complex.ofReal (deriv (layerRoot (Γ z.val.2)) z.val.1) * g z q := by
  rw [layer_slope_eq_zeroMode, zeroMode_mul_apply, deriv_layer_root (hpos z.val.2)]
  rfl

private theorem layer_lead_mul_apply (g : SlowProfile a) (z : profileDomain a)
    (q : WaveLattice) :
    ((layerProfileGamma a Γ hΓ + layerProfileU₀ a Γ hΓ hpos) * g) z q =
      ((Γ z.val.2 + layerRoot (Γ z.val.2) z.val.1 : ℝ) : ℂ) * g z q := by
  rw [add_mul, add_apply, layerProfileGamma, layerProfileU₀, zeroMode_mul_apply,
    zeroMode_mul_apply, Complex.ofReal_add, add_mul]
  rfl

/-- The root profile of the linear operator is the leading velocity of the layer. -/
theorem layerRootProfile_eq_layerProfileU₀ :
    layerRootProfile (a := a) hΓ hpos = layerProfileU₀ a Γ hΓ hpos := by
  apply ext
  intro z q
  rw [layerRootProfile_apply, layerProfileU₀_apply]

/-- The linear operator is expressed using the same leading profiles as the layer equation. -/
theorem layerProfileLinearOperator_eq_layer_profiles (b : SlowProfile a) :
    layerProfileLinearOperator hΓ hpos b =
      (layerProfileGamma a Γ hΓ + layerProfileU₀ a Γ hΓ hpos) * kappaDerivation a b +
        (kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) - 1) * b := by
  apply ext
  intro z q
  rw [layerProfileLinearOperator_apply, sub_mul, one_mul, add_apply,
    layer_lead_mul_apply, sub_mul, one_mul]
  have he (g : SlowProfile a) : (g - b) z q = g z q - b z q := by
    change eval z (g - b) q = eval z g q - eval z b q
    rw [map_sub, RapidSeries.sub_apply]
  rw [he, layer_slope_mul_apply]

private def layerRootInv : SlowProfile a :=
  zeroMode (Complex.ofRealCLM ∘ fun z : ProfilePoint ↦ (layerRoot (Γ z.2) z.1)⁻¹)
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_layerProfileRoot hΓ hpos).inv
      (fun z ↦ (layer_root_pos (r := z.1) (hpos z.2)).ne'))).contDiffOn)

private theorem layerRootInv_mul_apply (f : SlowProfile a) (z : profileDomain a)
    (q : WaveLattice) :
    (layerRootInv (a := a) hΓ hpos * f) z q = f z q / (layerRoot (Γ z.val.2) z.val.1 : ℂ) := by
  rw [layerRootInv, zeroMode_mul_apply]
  change (↑((layerRoot (Γ z.val.2) z.val.1)⁻¹) : ℂ) * f z q = _
  rw [Complex.ofReal_inv, div_eq_inv_mul]

private theorem layerProfileU₀_mul_layerRootInv :
    layerProfileU₀ a Γ hΓ hpos * layerRootInv hΓ hpos = (1 : SlowProfile a) := by
  apply ext
  intro z q
  rw [mul_comm, layerRootInv_mul_apply, layerProfileU₀_apply, one_apply,
    mul_div_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (layer_root_pos (hpos z.val.2)).ne'

private theorem layer_profile_factorization (g : SlowProfile a) :
    layerProfileLinearOperator hΓ hpos (kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) * g) =
      layerProfileU₀ a Γ hΓ hpos * kappaDerivation a g := by
  rw [layerProfileLinearOperator_eq_layer_profiles]
  let u := layerProfileU₀ a Γ hΓ hpos
  let A := layerProfileGamma a Γ hΓ + u
  let D := kappaDerivation a
  let s := D u
  have hAs : A * s = u := layerProfile_leading hΓ hpos
  have hDA : D A = s := by
    change D (layerProfileGamma a Γ hΓ + u) = D u
    rw [map_add, kappaDerivation_layerProfileGamma, zero_add]
  have h := D.leibniz A s
  rw [hAs, hDA] at h
  change s = A * D s + s * s at h
  change A * D (s * g) + (s - 1) * (s * g) = u * D g
  rw [D.leibniz, ← hAs]
  calc
    _ = (A * s) * D g + (A * D s + s * s - s) * g := by ring
    _ = _ := by rw [← h, sub_self, zero_mul, add_zero]

/-- The radius-zero slice belongs to the slow domain when its left endpoint is nonpositive. -/
@[expose] def layerZeroPoint (ha : a ≤ 0) (y : ℝ × ℝ) : profileDomain a :=
  ⟨(0, y), ha, mem_univ _⟩

/-- Solve the linear layer equation with vanishing trace at radius zero. The primitive
is taken after division by the logarithmic root and then multiplied by its radial slope. -/
def layerProfileLinearInverseAtZero (ha : a ≤ 0) (f : SlowProfile a) : SlowProfile a :=
  kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) *
    (layerRootInv hΓ hpos * f).layerRadialPrimitive.normalizeRadial ha

/-- Each coefficient is the radial slope times the oriented integral of the forcing
divided by the logarithmic root, with lower limit zero. -/
theorem layerProfileLinearInverseAtZero_apply (ha : a ≤ 0) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    layerProfileLinearInverseAtZero hΓ hpos ha f z q =
      Complex.ofReal (deriv (layerRoot (Γ z.val.2)) z.val.1) *
        ∫ t in 0..z.val.1, f.representative (t, z.val.2) q / (layerRoot (Γ z.val.2) t : ℂ) := by
  rw [layerProfileLinearInverseAtZero, layer_slope_mul_apply,
    normalizeRadial_apply_eq_integral, kappaDerivation_layerRadialPrimitive]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  let w : profileDomain a := ⟨(t, z.val.2), (le_min ha z.property.1).trans ht.1, mem_univ _⟩
  change (layerRootInv hΓ hpos * f).representative w.val q =
    f.representative w.val q / (layerRoot (Γ w.val.2) w.val.1 : ℂ)
  rw [representative_apply, representative_apply, layerRootInv_mul_apply]

/-- The correction has zero trace along the whole radius-zero slice. -/
@[simp] theorem layerProfileLinearInverseAtZero_zero (ha : a ≤ 0) (f : SlowProfile a)
    (y : ℝ × ℝ) :
    layerProfileLinearInverseAtZero hΓ hpos ha f (layerZeroPoint ha y) = 0 := by
  apply RapidSeries.ext
  intro q
  rw [layerProfileLinearInverseAtZero_apply, RapidSeries.zero_apply]
  change _ * (∫ t in (0 : ℝ)..0, _) = 0
  rw [intervalIntegral.integral_same, mul_zero]

/-- Solving the zero-trace equation commutes with the angular mean projection. -/
theorem angularMean_layerProfileLinearInverseAtZero (ha : a ≤ 0) (f : SlowProfile a) :
    angularMean (layerProfileLinearInverseAtZero hΓ hpos ha f) =
      layerProfileLinearInverseAtZero hΓ hpos ha (angularMean f) := by
  apply ext
  intro z q
  rw [angularMean_apply]
  by_cases hq : q.1 = 0
  · rw [ite_eq_left hq, layerProfileLinearInverseAtZero_apply,
      layerProfileLinearInverseAtZero_apply]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    let w : profileDomain a := ⟨(t, z.val.2), (le_min ha z.property.1).trans ht.1, mem_univ _⟩
    change f.representative w.val q / _ = (angularMean f).representative w.val q / _
    rw [representative_apply, representative_apply, angularMean_apply, ite_eq_left hq]
  · rw [ite_eq_right hq, layerProfileLinearInverseAtZero_apply]
    suffices h : (∫ t in 0..z.val.1,
        (angularMean f).representative (t, z.val.2) q / (layerRoot (Γ z.val.2) t : ℂ)) = 0 by
      rw [h, mul_zero]
    calc
      _ = ∫ t in (0 : ℝ)..z.val.1, (0 : ℂ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        let w : profileDomain a := ⟨(t, z.val.2), (le_min ha z.property.1).trans ht.1, mem_univ _⟩
        change (angularMean f).representative w.val q / _ = 0
        rw [representative_apply, angularMean_apply, ite_eq_right hq, zero_div]
      _ = 0 := intervalIntegral.integral_zero

/-- An angular mean forcing gives an angular mean correction with zero trace. -/
theorem angularMean_layerProfileLinearInverseAtZero_of_angularMean_eq (ha : a ≤ 0)
    {f : SlowProfile a} (hf : angularMean f = f) :
    angularMean (layerProfileLinearInverseAtZero hΓ hpos ha f) =
      layerProfileLinearInverseAtZero hΓ hpos ha f := by
  rw [angularMean_layerProfileLinearInverseAtZero, hf]

/-- The zero-normalized inverse solves the full linearized radial equation. -/
theorem layerProfileLinearOperator_layerProfileLinearInverseAtZero (ha : a ≤ 0)
    (f : SlowProfile a) :
    layerProfileLinearOperator hΓ hpos (layerProfileLinearInverseAtZero hΓ hpos ha f) = f := by
  rw [layerProfileLinearInverseAtZero, layer_profile_factorization,
    kappaDerivation_normalizeRadial, kappaDerivation_layerRadialPrimitive, ← mul_assoc,
    layerProfileU₀_mul_layerRootInv, one_mul]

private theorem normalizeRadial_eq_self_of_zero (ha : a ≤ 0) (g : SlowProfile a)
    (hg : ∀ y q, g (layerZeroPoint ha y) q = 0) :
    g.normalizeRadial ha = g := by
  apply ext
  intro z q
  have hcont (w : SlowProfile a) :
      ContinuousOn (fun t : ℝ ↦ w.representative (t, z.val.2) q) (uIcc 0 z.val.1) :=
    (w.locallyRapid_representative.contDiffOn q).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht ↦ ⟨(le_min ha z.property.1).trans ht.1, mem_univ _⟩)
  rw [normalizeRadial_apply_eq_integral]
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (hcont g) _
    (hcont (kappaDerivation a g)).intervalIntegrable]
  · change g.representative z.val q - g.representative (layerZeroPoint ha z.val.2).val q = _
    rw [representative_apply, representative_apply, hg, sub_zero]
  · intro t ht
    have htₐ : a < t := lt_of_le_of_lt (le_min ha z.property.1) ht.1
    let w : profileDomain a := ⟨(t, z.val.2), htₐ.le, mem_univ _⟩
    change HasDerivWithinAt _ ((kappaDerivation a g).representative w.val q) _ _
    rw [representative_apply]
    exact ((g.hasDerivWithinAt_radialLine w q).hasDerivAt
      (Ici_mem_nhds htₐ)).hasDerivWithinAt

/-- On profiles with vanishing radius-zero trace the normalized solution operator
also inverts the linear operator from the left. -/
theorem layerProfileLinearInverseAtZero_layerProfileLinearOperator (ha : a ≤ 0)
    (b : SlowProfile a) (hb : ∀ y, b (layerZeroPoint ha y) = 0) :
    layerProfileLinearInverseAtZero hΓ hpos ha (layerProfileLinearOperator hΓ hpos b) = b := by
  let u := layerProfileU₀ a Γ hΓ hpos
  let A := layerProfileGamma a Γ hΓ + u
  let s := kappaDerivation a u
  let v := layerRootInv (a := a) hΓ hpos
  let g := A * (v * b)
  have hAs : A * s = u := layerProfile_leading hΓ hpos
  have huv : u * v = 1 := layerProfileU₀_mul_layerRootInv hΓ hpos
  have hsg : s * g = b := by
    calc
      _ = ((A * s) * v) * b := by
        dsimp only [g]
        ring
      _ = b := by rw [hAs, huv, one_mul]
  have hD : v * layerProfileLinearOperator hΓ hpos b = kappaDerivation a g := by
    conv_lhs => rw [← hsg]
    change v * layerProfileLinearOperator hΓ hpos
      (kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) * g) = _
    rw [layer_profile_factorization, ← mul_assoc, mul_comm v, huv, one_mul]
  have hg (y : ℝ × ℝ) (q : WaveLattice) : g (layerZeroPoint ha y) q = 0 := by
    change (A * (v * b)) (layerZeroPoint ha y) q = 0
    dsimp only [A, u, v]
    rw [layer_lead_mul_apply, layerRootInv_mul_apply, hb, RapidSeries.zero_apply,
      zero_div, mul_zero]
  have hp : (v * layerProfileLinearOperator hΓ hpos b).layerRadialPrimitive.normalizeRadial ha =
      g := by
    calc
      _ = g.normalizeRadial ha :=
        normalizeRadial_eq_of_kappaDerivation_eq
          ((kappaDerivation_layerRadialPrimitive _).trans hD) ha
      _ = _ := normalizeRadial_eq_self_of_zero ha g hg
  change s * (v * layerProfileLinearOperator hΓ hpos b).layerRadialPrimitive.normalizeRadial ha = b
  rw [hp, hsg]

/-- When the domain starts at zero, the zero-normalized and boundary-normalized
linear inverses agree. -/
theorem layerProfileLinearInverseAtZero_eq_boundary (f : SlowProfile 0) :
    layerProfileLinearInverseAtZero hΓ hpos le_rfl f =
      layerProfileLinearInverse hΓ hpos (kappaDerivation_surjective 0) f := by
  apply ext
  intro z q
  rw [layerProfileLinearInverseAtZero_apply, layerProfileLinearInverse_apply]

end

end NLW.SlowProfile
