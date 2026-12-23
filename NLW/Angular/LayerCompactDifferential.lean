module

public import NLW.Angular.LayerCompactAlgebra

import NLW.Angular.JetMultipliers
import Mathlib.Tactic.Ring

/-! # Differential estimates on the nonnegative departure layer

The pointwise estimates track the exact jet orders needed by the concrete
layer operators. Their compact consequences apply throughout the radial
interval, including its endpoints. The coefficient estimates cover the full
velocity residual and potential defect of arbitrary finite expansions.
-/

public section

open scoped ContDiff

namespace NLW.SlowProfile

section Pointwise

variable {a : ℝ} {Γ : ℝ × ℝ → ℝ}
variable (hΓ : ContDiff ℝ ∞ Γ) (P Λ : ℕ)
variable (cTime c₁ c₂ zFull speedCorrection : SlowProfile a)
variable (radialTaylor zerothTaylor : ℕ → SlowProfile a)

local notation "L" => layerProfileFormalData hΓ P Λ cTime c₁ c₂ zFull speedCorrection
  radialTaylor zerothTaylor

/-- Each of the four mixed spatial compositions raises the slow order and the
lattice weight by one. -/
theorem jetSeminorm_layerProfile_mixedSquare_le (f : SlowProfile a) (n k : ℕ)
    (x : profileDomain a) :
    ((L).mixedSquare f).jetSeminorm n k x ≤
      (4 * |(Λ : ℝ) / (P : ℝ)|) * f.jetSeminorm (n + 1) (k + 1) x := by
  have h₁ := (jetSeminorm_fastSpatialDerivation₁_le P Λ
    (spatialDerivation₁ a f) n k x).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_spatialDerivation₁_le f n (k + 1) x)
      (abs_nonneg _))
  have h₂ := (jetSeminorm_spatialDerivation₁_le (fastSpatialDerivation₁ P Λ f) n k x).trans
    (jetSeminorm_fastSpatialDerivation₁_le P Λ f (n + 1) k x)
  have h₃ := (jetSeminorm_fastSpatialDerivation₂_le P Λ
    (spatialDerivation₂ a f) n k x).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_spatialDerivation₂_le f n (k + 1) x)
      (abs_nonneg _))
  have h₄ := (jetSeminorm_spatialDerivation₂_le (fastSpatialDerivation₂ P Λ f) n k x).trans
    (jetSeminorm_fastSpatialDerivation₂_le P Λ f (n + 1) k x)
  change ((fastSpatialDerivation₁ P Λ (spatialDerivation₁ a f) +
      spatialDerivation₁ a (fastSpatialDerivation₁ P Λ f)) +
    (fastSpatialDerivation₂ P Λ (spatialDerivation₂ a f) +
      spatialDerivation₂ a (fastSpatialDerivation₂ P Λ f))).jetSeminorm n k x ≤ _
  have hleft := (jetSeminorm_add_le _ _ n k x).trans (add_le_add h₁ h₂)
  have hright := (jetSeminorm_add_le _ _ n k x).trans (add_le_add h₃ h₄)
  exact (jetSeminorm_add_le _ _ n k x).trans ((add_le_add hleft hright).trans_eq (by ring))

/-- The sum of the two slow spatial squares costs two slow jet orders. -/
theorem jetSeminorm_layerProfile_slowSquare_le (f : SlowProfile a) (n k : ℕ)
    (x : profileDomain a) :
    ((L).slowSquare f).jetSeminorm n k x ≤ 2 * f.jetSeminorm (n + 2) k x := by
  have h₁ := (jetSeminorm_spatialDerivation₁_le (spatialDerivation₁ a f) n k x).trans
    (jetSeminorm_spatialDerivation₁_le f (n + 1) k x)
  have h₂ := (jetSeminorm_spatialDerivation₂_le (spatialDerivation₂ a f) n k x).trans
    (jetSeminorm_spatialDerivation₂_le f (n + 1) k x)
  change (spatialDerivation₁ a (spatialDerivation₁ a f) +
    spatialDerivation₂ a (spatialDerivation₂ a f)).jetSeminorm n k x ≤ _
  rw [two_mul]
  exact (jetSeminorm_add_le _ _ n k x).trans (add_le_add h₁ h₂)

/-- Slow transport differentiates only the transported profile and requires
one extra slow order of its jets. -/
theorem jetSeminorm_layerProfile_slowTransport_le (f : SlowProfile a) (n k : ℕ)
    (x : profileDomain a) {A B F : ℝ}
    (hA : ∀ l ≤ n, c₁.jetSeminorm l k x ≤ A)
    (hB : ∀ l ≤ n, c₂.jetSeminorm l k x ≤ B)
    (hF : ∀ l ≤ n + 1, f.jetSeminorm l k x ≤ F) :
    ((L).slowTransport f).jetSeminorm n k x ≤ (2 : ℝ) ^ n * (A + B) * F := by
  have h₁ := jetSeminorm_mul_le_of_le c₁ (spatialDerivation₁ a f) n k x hA fun l hl ↦
    (jetSeminorm_spatialDerivation₁_le f l k x).trans (hF (l + 1) (Nat.succ_le_succ hl))
  have h₂ := jetSeminorm_mul_le_of_le c₂ (spatialDerivation₂ a f) n k x hB fun l hl ↦
    (jetSeminorm_spatialDerivation₂_le f l k x).trans (hF (l + 1) (Nat.succ_le_succ hl))
  change (c₁ * spatialDerivation₁ a f + c₂ * spatialDerivation₂ a f).jetSeminorm n k x ≤ _
  exact (jetSeminorm_add_le _ _ n k x).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Pointwise

namespace LayerCompactBound

variable {ι : Type} {a : ι → ℝ} {R : ℝ} {f : ∀ i, SlowProfile (a i)}

/-- The radial derivative preserves compact bounds with one extra slow jet. -/
theorem kappaDerivation (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ SlowProfile.kappaDerivation (a i) (f i)) := by
  intro n k
  obtain ⟨C, hC, hb⟩ := hf (n + 1) k
  exact ⟨C, hC, fun i x hx ↦ (jetSeminorm_kappaDerivation_le (f i) n k x).trans (hb i x hx)⟩

/-- The first slow spatial derivative preserves compact bounds. -/
theorem spatialDerivation₁ (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ SlowProfile.spatialDerivation₁ (a i) (f i)) :=
  hf.directionalDerivation (0, 1, 0)

/-- The second slow spatial derivative preserves compact bounds. -/
theorem spatialDerivation₂ (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ SlowProfile.spatialDerivation₂ (a i) (f i)) :=
  hf.directionalDerivation (0, 0, 1)

/-- The first fast spatial derivative preserves compact bounds. -/
theorem fastSpatialDerivation₁ (hf : LayerCompactBound a R f) (P Λ : ℕ) :
    LayerCompactBound a R (fun i ↦ SlowProfile.fastSpatialDerivation₁ P Λ (f i)) :=
  hf.fastAngularDerivation ((Λ : ℝ) / (P : ℝ), 0)

/-- The second fast spatial derivative preserves compact bounds. -/
theorem fastSpatialDerivation₂ (hf : LayerCompactBound a R f) (P Λ : ℕ) :
    LayerCompactBound a R (fun i ↦ SlowProfile.fastSpatialDerivation₂ P Λ (f i)) :=
  hf.fastAngularDerivation (0, (Λ : ℝ) / (P : ℝ))

section FormalData

variable {Γ : ι → ℝ × ℝ → ℝ} (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (P Λ : ℕ)
variable (cTime c₁ c₂ zFull speedCorrection : ∀ i, SlowProfile (a i))
variable (radialTaylor zerothTaylor : ∀ i, ℕ → SlowProfile (a i))

local notation "L" => fun i ↦ layerProfileFormalData (hΓ i) P Λ (cTime i) (c₁ i) (c₂ i)
  (zFull i) (speedCorrection i) (radialTaylor i) (zerothTaylor i)

variable {u h : ℕ → ∀ i, SlowProfile (a i)}

/-- The singular transport in the formal model preserves the compact bound. -/
theorem layerProfile_fast (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ (L i).fast (f i)) :=
  hf.fastTemporalDerivation P

/-- The initial centered correction is bounded by the leading velocity and
the full zeroth-order coefficient. -/
theorem layerProfile_firstCentered (hf : LayerCompactBound a R f)
    (hzFull : LayerCompactBound a R zFull) :
    LayerCompactBound a R (fun i ↦ SlowProfile.fastTemporalInverse P (-(2 * (L i).z * f i))) := by
  have hz := layerProfile_z hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor hzFull
  have hz₂ : LayerCompactBound a R (fun i ↦ 2 * (L i).z) := by
    simpa only [two_mul] using hz.add hz
  exact ((hz₂.mul hf).neg).fastTemporalInverse P

/-- The full degree-`j` residual requires velocity jets through `j + 1`,
potential jets through `j`, and Taylor factors strictly below `j`. -/
theorem layerProfile_residualCoeff
    (hΓjets : ∀ n : ℕ, ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B)
    (j : ℕ)
    (hcTime : LayerCompactBound a R cTime) (hc₁ : LayerCompactBound a R c₁)
    (hc₂ : LayerCompactBound a R c₂) (hzFull : LayerCompactBound a R zFull)
    (hspeed : LayerCompactBound a R speedCorrection)
    (hR : ∀ l < j, LayerCompactBound a R (fun i ↦ radialTaylor i l))
    (hZ : ∀ l < j, LayerCompactBound a R (fun i ↦ zerothTaylor i l))
    (hu : ∀ l ≤ j + 1, LayerCompactBound a R (u l))
    (hh : ∀ l ≤ j, LayerCompactBound a R (h l)) :
    LayerCompactBound a R (fun i ↦ (L i).residualCoeff (fun l ↦ u l i) (fun l ↦ h l i) j) := by
  have hu' (l : ℕ) (hl : l ≤ j) := hu l (hl.trans (Nat.le_succ j))
  have hrad (l : ℕ) (hl : l ≤ j) :
      LayerCompactBound a R (fun i ↦ (L i).radial (u l i)) := (hu' l hl).kappaDerivation
  have hgamma := layerProfile_gamma (R := R) hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor hΓjets
  have hz := layerProfile_z hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor hzFull
  have hz₂ : LayerCompactBound a R (fun i ↦ 2 * (L i).z) := by
    simpa only [two_mul] using hz.add hz
  have htransport := layerProfile_angularTransport hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor (hu' j le_rfl) hcTime hc₁ hc₂
  have hangular := layerProfile_angularSquare hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor (hh j le_rfl)
  have hhalf : LayerCompactBound a R (fun i ↦
      algebraMap ℚ (SlowProfile (a i)) (1 / 2 : ℚ) * (L i).angularSquare (h j i)) := by
    simpa only [Algebra.smul_def] using hangular.rat_smul (1 / 2)
  have hshift : LayerCompactBound a R (fun i ↦
      NLW.layerShift ((L i).remainderCoeff (fun l ↦ u l i) (fun l ↦ h l i)) j) := by
    cases j with
    | zero => simpa only [NLW.layerShift] using (zero (a := a) (R := R))
    | succ j =>
      exact layerProfile_remainderCoeff hΓ P Λ cTime c₁ c₂ zFull speedCorrection
        radialTaylor zerothTaylor j hc₁ hc₂ hspeed (fun l hl ↦ hR l (Nat.lt_succ_of_le hl))
        (fun l hl ↦ hZ l (Nat.lt_succ_of_le hl)) (fun l hl ↦ hu' l (hl.trans (Nat.le_succ j)))
        (fun l hl ↦ hh l (hl.trans (Nat.le_succ j)))
  have hfast := layerProfile_fast hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor
    zerothTaylor (hu (j + 1) le_rfl)
  have hproduct := layerCauchyCoeff (V := fun l i ↦ (L i).radial (u l i)) j hu' hrad
  have hzero := ((one (a := a) (R := R)).neg.add hz₂).mul (hu' j le_rfl)
  exact (((((hfast.add (hgamma.mul (hrad j le_rfl))).add hproduct).add hzero).add
    htransport).sub hhalf).add hshift

/-- The potential defect in degree `j` uses the radial derivative of the
degree-`j` potential and the velocity coefficients through `j`. -/
theorem layerProfile_potentialDefectCoeff (j : ℕ)
    (hspeed : LayerCompactBound a R speedCorrection)
    (hu : ∀ l ≤ j, LayerCompactBound a R (u l)) (hh : LayerCompactBound a R (h j)) :
    LayerCompactBound a R (fun i ↦ (L i).radial (h j i) -
      (L i).potentialRhsCoeff (fun l ↦ u l i) j) :=
  hh.kappaDerivation.sub (layerProfile_potentialRhsCoeff hΓ P Λ cTime c₁ c₂ zFull
    speedCorrection radialTaylor zerothTaylor j hspeed hu)

end FormalData

end LayerCompactBound

end NLW.SlowProfile
