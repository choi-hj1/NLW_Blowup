module

public import NLW.Angular.LayerIteration
public import NLW.Angular.LayerProfileFast
public import NLW.Angular.LayerProfileLinear
public import NLW.Angular.LayerProfileMean
public import NLW.Angular.LayerProfileRadial
public import NLW.Angular.LayerProfileRoot

/-! # The formal departure layer on slow Fourier profiles

The frozen coefficients determine the transport and Laplacian on the profile
algebra. The positive logarithmic root and the profile integration operators
then give a finite solution of the velocity and potential coefficient equations.
-/

public section

open scoped ContDiff

namespace NLW

open SlowProfile

noncomputable section

variable {a : ℝ} {Γ : ℝ × ℝ → ℝ}

/-- The frozen layer data on `SlowProfile a`. The spatial transport coefficients
multiply both the fast and slow spatial derivatives. The mixed square includes
both orders of composition in each spatial coordinate. For the transport
obtained by expanding the moving graph speed, take `cTime = speedCorrection`. -/
@[expose] def layerProfileFormalData (hΓ : ContDiff ℝ ∞ Γ) (P Λ : ℕ)
    (cTime c₁ c₂ zFull speedCorrection : SlowProfile a)
    (radialTaylor zerothTaylor : ℕ → SlowProfile a) : LayerFormalData (SlowProfile a) :=
  let D := (fastTemporalDerivation (a := a) P).toLinearMap
  let K₁ := (fastSpatialDerivation₁ (a := a) P Λ).toLinearMap
  let K₂ := (fastSpatialDerivation₂ (a := a) P Λ).toLinearMap
  let S₁ := (spatialDerivation₁ a).toLinearMap
  let S₂ := (spatialDerivation₂ a).toLinearMap
  { gamma := layerProfileGamma a Γ hΓ
    z := zFull - angularMean zFull
    radial := kappaDerivation a
    fast := fastTemporalDerivation P
    angularTransport := (LinearMap.mulLeft ℚ cTime).comp D +
      (LinearMap.mulLeft ℚ c₁).comp K₁ + (LinearMap.mulLeft ℚ c₂).comp K₂
    slowTransport := (LinearMap.mulLeft ℚ c₁).comp S₁ + (LinearMap.mulLeft ℚ c₂).comp S₂
    angularSquare := K₁.comp K₁ + K₂.comp K₂
    mixedSquare := K₁.comp S₁ + S₁.comp K₁ + (K₂.comp S₂ + S₂.comp K₂)
    slowSquare := S₁.comp S₁ + S₂.comp S₂
    speedCorrection := speedCorrection
    radialTaylor := radialTaylor
    zerothTaylor := zerothTaylor }

/-- The constructed layer operators obey the averaging rules with angular
mean given by projection onto the zero angular modes. -/
@[expose] def layerProfileFormalMeanRules (hΓ : ContDiff ℝ ∞ Γ) (P Λ : ℕ)
    (cTime c₁ c₂ zFull speedCorrection : SlowProfile a)
    (radialTaylor zerothTaylor : ℕ → SlowProfile a) :
    LayerMeanRules (layerProfileFormalData hΓ P Λ cTime c₁ c₂ zFull speedCorrection
      radialTaylor zerothTaylor) (layerConstantAlgebra a) :=
  LayerFormalData.layerProfileMeanRules _ P Λ cTime c₁ c₂ zFull
    rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- The profile linear operator is the radial linearization at the lifted
logarithmic root. -/
theorem layerProfileLinearOperator_eq (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)
    (b : SlowProfile a) :
    layerProfileLinearOperator hΓ hpos b =
      (layerProfileGamma a Γ hΓ + layerProfileU₀ a Γ hΓ hpos) * kappaDerivation a b +
        (kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) - 1) * b := by
  have hroot := contDiff_layerProfileRoot hΓ hpos
  have hlead := (hΓ.comp contDiff_snd).add hroot
  have hslope := Complex.ofRealCLM.contDiff.comp
    (hroot.div hlead fun z ↦ (add_pos (hpos z.2) (layer_root_pos (r := z.1) (hpos z.2))).ne')
  have hd :
      kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) =
        zeroMode _ hslope.contDiffOn := by
    apply SlowProfile.ext
    intro z q
    rw [kappaDerivation_layerProfileU₀_apply, zeroMode_apply]
    rfl
  apply SlowProfile.ext
  intro z q
  rw [layerProfileLinearOperator_apply, deriv_layer_root (hpos z.val.2),
    sub_mul (kappaDerivation a (layerProfileU₀ a Γ hΓ hpos)) 1 b, one_mul,
    add_mul, add_apply, add_apply, hd,
    layerProfileGamma, zeroMode_mul_apply, layerProfileU₀, zeroMode_mul_apply,
    Complex.ofReal_add, add_mul, sub_mul]
  change _ = _ + eval z (_ - b) q
  rw [map_sub, RapidSeries.sub_apply]
  simp only [eval_apply, zeroMode_mul_apply, one_mul]
  rfl

/-- Every angular mean forcing has an angular mean solution of the radial
linearization. The inverse uses a radial primitive from the boundary `a`. -/
theorem exists_layerProfileLinear_eq_of_mem_layerConstantAlgebra
    (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) {f : SlowProfile a}
    (hf : f ∈ layerConstantAlgebra a) :
    ∃ b ∈ layerConstantAlgebra a,
      (layerProfileGamma a Γ hΓ + layerProfileU₀ a Γ hΓ hpos) * kappaDerivation a b +
        (kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) - 1) * b = f := by
  let b := layerProfileLinearInverse hΓ hpos (kappaDerivation_surjective a) f
  have hb : angularMean b = b :=
    angularMean_layerProfileLinearInverse_of_angularMean_eq hΓ hpos
      (kappaDerivation_surjective a) (angularMean_eq_self_of_mem_layerConstantAlgebra hf)
  refine ⟨b, hb ▸ angularMean_mem_layerConstantAlgebra b, ?_⟩
  rw [← layerProfileLinearOperator_eq]
  exact layerProfileLinearOperator_layerProfileLinearInverse hΓ hpos
    (kappaDerivation_surjective a) f

/-- Construct velocity and potential coefficients through any residual degree.
The leading velocity is the logarithmic root and the leading potential is its
inward-normalized primitive. The first fast correction solves the degree-zero
oscillatory equation. The last velocity coefficient has zero angular mean. -/
theorem exists_finite_layer_profile_expansion (hΓ : ContDiff ℝ ∞ Γ)
    (hpos : ∀ y, 0 < Γ y) {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    (cTime c₁ c₂ zFull speedCorrection : SlowProfile a)
    (radialTaylor zerothTaylor : ℕ → SlowProfile a) (N : ℕ) :
    let L := layerProfileFormalData hΓ P Λ cTime c₁ c₂ zFull speedCorrection
      radialTaylor zerothTaylor
    let half := algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ)
    ∃ u h : ℕ → SlowProfile a,
      u 0 = layerProfileU₀ a Γ hΓ hpos ∧ h 0 = layerProfileH₀ a Γ hΓ hpos ∧
      fastTemporalDerivation P (u 0) = 0 ∧
      fastTemporalDerivation P (u 1) = -(2 * L.z * u 0) ∧
      angularMean (u (N + 1)) = 0 ∧
      (∀ j ≤ N,
        fastTemporalDerivation P (u (j + 1)) + L.gamma * kappaDerivation a (u j) +
          layerCauchyCoeff u (fun i ↦ kappaDerivation a (u i)) j +
          (-1 + 2 * L.z) * u j + L.angularTransport (u j) -
          half * L.angularSquare (h j) + layerShift (L.remainderCoeff u h) j = 0 ∧
        kappaDerivation a (h j) = half * (u j + speedCorrection * layerShift u j)) ∧
      (∀ j > N + 1, u j = 0) ∧ (∀ j > N, h j = 0) := by
  intro L half
  let M := layerProfileFormalMeanRules hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor
  have hconstant {u : SlowProfile a} (hu : angularMean u = u) :
      u ∈ layerConstantAlgebra a := hu ▸ angularMean_mem_layerConstantAlgebra u
  have hgamma : L.gamma ∈ layerConstantAlgebra a :=
    hconstant (angularMean_layerProfileGamma hΓ)
  have hu₀ : layerProfileU₀ a Γ hΓ hpos ∈ layerConstantAlgebra a :=
    hconstant (angularMean_layerProfileU₀ hΓ hpos)
  obtain ⟨u, h, hu, hh, hfast, hmean, hcoeff, hutail, hhtail⟩ :=
    M.exists_finite_layer_expansion hgamma hu₀ (layerProfile_leading hΓ hpos)
      (layerProfile_angularSquare_H₀ hΓ hpos P Λ) (kappaDerivation_layerProfileH₀ hΓ hpos)
      (fun f hf ↦ exists_layerProfileLinear_eq_of_mem_layerConstantAlgebra hΓ hpos hf)
      (exists_fastTemporalDerivation_eq_of_angularMean_eq_zero hP)
      (kappaDerivation_surjective a) N
  refine ⟨u, h, hu, hh, hfast, ?_, ?_, ?_, hutail, hhtail⟩
  · have hzero := (hcoeff 0 (Nat.zero_le N)).1
    have hlead : (L.gamma + u 0) * L.radial (u 0) = u 0 := by
      rw [hu]
      exact layerProfile_leading hΓ hpos
    have hangle : L.angularSquare (h 0) = 0 := by
      rw [hh]
      exact layerProfile_angularSquare_H₀ hΓ hpos P Λ
    rw [L.residualCoeff_zero_eq u h hlead (M.angular_const (hu.symm ▸ hu₀)) hangle]
      at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  · exact hmean
  · exact hcoeff

end

end NLW
