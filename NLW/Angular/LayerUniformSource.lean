module

public import NLW.Angular.LayerUniformTaylor
public import NLW.Angular.LayerUniformDifferential
public import NLW.Angular.LayerUniformInverse

/-! # Uniform source estimates for the departure layer

On the nonpositive radial region, the formal sources preserve the inward
exponential weight. The estimates use only the input coefficients on which
each source depends.
-/

public section

open scoped ContDiff BigOperators

namespace NLW.SlowProfile.LayerUniformBound

variable {ι : Type} {a : ι → ℝ} {Γ : ι → ℝ × ℝ → ℝ}
variable (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (P Λ : ℕ)
variable (cTime c₁ c₂ zFull speedCorrection : ∀ i, SlowProfile (a i))
variable (radialTaylor zerothTaylor : ∀ i, ℕ → SlowProfile (a i))

local notation "L" => fun i ↦ layerProfileFormalData (hΓ i) P Λ (cTime i) (c₁ i) (c₂ i)
  (zFull i) (speedCorrection i) (radialTaylor i) (zerothTaylor i)
local notation "W" => fun i (x : ProfilePoint) ↦ Real.exp (Prod.fst x / Γ i (Prod.snd x))
local notation "poly" => fun (_ : ι) (_ : ProfilePoint) ↦ (1 : ℝ)

variable {u h : ℕ → ∀ i, SlowProfile (a i)} {v : ∀ i, SlowProfile (a i)}

private theorem inward_nonneg (i : ι) (x : profileDomain (a i)) (_ : x.val.1 ≤ 0) :
    0 ≤ W i x.val := (Real.exp_pos _).le

private theorem inward_le_one (hpos : ∀ i y, 0 ≤ Γ i y)
    (i : ι) (x : profileDomain (a i)) (hx : x.val.1 ≤ 0) : W i x.val ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hx (hpos i x.val.2))

private theorem half_mul {f : ∀ i, SlowProfile (a i)} (hf : LayerUniformBound a W f) :
    LayerUniformBound a W (fun i ↦ algebraMap ℚ (SlowProfile (a i)) (1 / 2 : ℚ) * f i) := by
  simpa only [Algebra.smul_def] using hf.rat_smul (1 / 2)

/-- The unshifted remainder in degree `j` has the inward exponential bound
from velocity and potential bounds and polynomial Taylor bounds through `j`. -/
theorem layerProfile_remainderCoeff {lo : ℝ} (hlo : 0 < lo)
    (hΓlo : ∀ i y, lo ≤ Γ i y) (j : ℕ)
    (hc₁ : LayerUniformBound a poly c₁) (hc₂ : LayerUniformBound a poly c₂)
    (hspeed : LayerUniformBound a poly speedCorrection)
    (hR : ∀ k ≤ j, LayerUniformBound a poly (fun i ↦ radialTaylor i k))
    (hZ : ∀ k ≤ j, LayerUniformBound a poly (fun i ↦ zerothTaylor i k))
    (hu : ∀ k ≤ j, LayerUniformBound a W (u k))
    (hh : ∀ k ≤ j, LayerUniformBound a W (h k)) :
    LayerUniformBound a W (fun i ↦ (L i).remainderCoeff (fun k ↦ u k i) (fun k ↦ h k i) j) := by
  have hw := inward_nonneg (a := a) (Γ := Γ)
  have huPoly : ∀ k ≤ j, LayerUniformBound a poly (u k) := fun k hk ↦
    (hu k hk).mono_weight (inward_le_one fun i y ↦ hlo.le.trans (hΓlo i y))
  have hRadial : ∀ k ≤ j, LayerUniformBound a W (fun i ↦ (L i).radial (u k i)) :=
    fun k hk ↦ layerProfile_radial hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor
      (hu k hk)
  have hr := layerCauchyCoeff_inwardWeight
    (U := fun k i ↦ NLW.layerTaylorCoeff (radialTaylor i) (fun l ↦ u l i) k)
    (V := fun k i ↦ (L i).radial (u k i)) j
    (fun k hk ↦ layerTaylorCoeff k (fun l hl ↦ hR l (hl.trans hk))
      (fun l hl ↦ huPoly l (hl.trans hk))) hRadial
  have hz := layerCauchyCoeff_inwardWeight
    (U := fun k i ↦ NLW.layerTaylorCoeff (zerothTaylor i) (fun l ↦ u l i) k) (V := u) j
    (fun k hk ↦ layerTaylorCoeff k (fun l hl ↦ hZ l (hl.trans hk))
      (fun l hl ↦ huPoly l (hl.trans hk))) hu
  have ht := layerProfile_slowTransport hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor
    zerothTaylor (hu j le_rfl) hw hc₁ hc₂
  have hm : ∀ k ≤ j, LayerUniformBound a W (fun i ↦ (L i).mixedSquare (h k i)) :=
    fun k hk ↦ layerProfile_mixedSquare hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor
      zerothTaylor (hh k hk) hw
  have hs : ∀ k ≤ j, LayerUniformBound a W (fun i ↦ (L i).slowSquare (h k i)) :=
    fun k hk ↦ layerProfile_slowSquare hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor
      zerothTaylor (hh k hk) hw
  have hsShift : ∀ k ≤ j, LayerUniformBound a W
      (fun i ↦ NLW.layerShift (fun l ↦ (L i).slowSquare (h l i)) k) :=
    fun k hk ↦ layerShift k (fun l hl ↦ hs l (hl.trans hk))
  have ha := layerProfile_angularSquare hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor
    zerothTaylor (hh j le_rfl)
  have hp := hspeed.mul_of_polynomial
    ((ha.add (layerShift j hm) hw).add (layerShift j hsShift) hw) hw
  exact ((hr.add hz hw).add ht hw).sub
    (half_mul (((hm j le_rfl).add (hsShift j le_rfl) hw).add hp hw)) hw

/-- The known forcing in positive degree `j` has the inward exponential
bound from earlier velocities and potentials and the current centered part
`v`. Only Taylor coefficients strictly below `j` enter this source. -/
theorem layerProfile_knownCoeff {lo hi : ℝ} (hlo : 0 < lo)
    (hbox : ∀ i y, lo ≤ Γ i y ∧ Γ i y ≤ hi)
    (hΓjets : ∀ n : ℕ, 1 ≤ n → ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B)
    {j : ℕ} (hj : 0 < j)
    (hcTime : LayerUniformBound a poly cTime) (hc₁ : LayerUniformBound a poly c₁)
    (hc₂ : LayerUniformBound a poly c₂) (hzFull : LayerUniformBound a poly zFull)
    (hspeed : LayerUniformBound a poly speedCorrection)
    (hR : ∀ k < j, LayerUniformBound a poly (fun i ↦ radialTaylor i k))
    (hZ : ∀ k < j, LayerUniformBound a poly (fun i ↦ zerothTaylor i k))
    (hu : ∀ k < j, LayerUniformBound a W (u k))
    (hh : ∀ k < j, LayerUniformBound a W (h k)) (hv : LayerUniformBound a W v) :
    LayerUniformBound a W (fun i ↦ (L i).knownCoeff (fun k ↦ u k i) (fun k ↦ h k i) j (v i)) := by
  have hw := inward_nonneg (a := a) (Γ := Γ)
  have hΓlo : ∀ i y, lo ≤ Γ i y := fun i y ↦ (hbox i y).1
  have hle := inward_le_one (a := a) (fun i y ↦ hlo.le.trans (hΓlo i y))
  have huPoly : ∀ k < j, LayerUniformBound a poly (u k) :=
    fun k hk ↦ (hu k hk).mono_weight hle
  have hrad {f : ∀ i, SlowProfile (a i)} (hf : LayerUniformBound a W f) :
      LayerUniformBound a W (fun i ↦ (L i).radial (f i)) :=
    layerProfile_radial hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor hf
  have hgamma := layerProfile_gamma hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor
    zerothTaylor (fun n ↦ by
      cases n with
      | zero =>
        refine ⟨hi, fun i y ↦ ?_⟩
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
          abs_of_nonneg (hlo.le.trans (hΓlo i y))]
        exact (hbox i y).2
      | succ n => exact hΓjets (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
  have hz := layerProfile_z hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor hzFull
  have hz₂ : LayerUniformBound a poly (fun i ↦ 2 * (L i).z) := by
    simpa only [two_mul] using hz.add hz (fun _ _ _ ↦ zero_le_one)
  have hc := (((hrad (hu 0 hj)).mono_weight hle).sub (one (a := a)) (fun _ _ _ ↦ zero_le_one)).add
    hz₂ (fun _ _ _ ↦ zero_le_one)
  have ht := layerProfile_angularTransport hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor
    zerothTaylor hv hw hcTime hc₁ hc₂
  have hsum : LayerUniformBound a W
      (fun i ↦ ∑ k ∈ Finset.Ico 1 j, u k i * (L i).radial (u (j - k) i)) := by
    refine sum (Finset.Ico 1 j) (F := fun k i ↦ u k i * (L i).radial (u (j - k) i)) ?_ hw
    intro k hk
    obtain ⟨hk₁, hkj⟩ := Finset.mem_Ico.mp hk
    exact (huPoly k hkj).mul_of_polynomial (hrad (hu (j - k) (by omega))) hw
  have hr : LayerUniformBound a W
      (fun i ↦ NLW.layerShift ((L i).remainderCoeff (fun k ↦ u k i) (fun k ↦ h k i)) j) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    change LayerUniformBound a W (fun i ↦ (L i).remainderCoeff (fun l ↦ u l i) (fun l ↦ h l i) k)
    exact layerProfile_remainderCoeff hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor
      zerothTaylor hlo hΓlo k hc₁ hc₂ hspeed (fun l hl ↦ hR l (Nat.lt_succ_of_le hl))
      (fun l hl ↦ hZ l (Nat.lt_succ_of_le hl)) (fun l hl ↦ hu l (Nat.lt_succ_of_le hl))
      (fun l hl ↦ hh l (Nat.lt_succ_of_le hl))
  have hlead := (hgamma.add (huPoly 0 hj) (fun _ _ _ ↦ zero_le_one)).mul_of_polynomial
    (hrad hv) hw
  exact (((hlead.add (hc.mul_of_polynomial hv hw) hw).add ht hw).add hsum hw).add hr hw

/-- The potential source in degree `j` has the inward exponential bound
from the current and earlier velocities and the polynomial graph speed bound. -/
theorem layerProfile_potentialRhsCoeff (j : ℕ) (hspeed : LayerUniformBound a poly speedCorrection)
    (hu : ∀ k ≤ j, LayerUniformBound a W (u k)) :
    LayerUniformBound a W (fun i ↦ (L i).potentialRhsCoeff (fun k ↦ u k i) j) := by
  have hw := inward_nonneg (a := a) (Γ := Γ)
  exact half_mul ((hu j le_rfl).add (hspeed.mul_of_polynomial (layerShift j hu) hw) hw)

/-- In the normalized recursion at positive degree `j`, the known forcing
controls the current mean, the resulting velocity controls the current
potential, and these profiles control the next centered velocity. The two
identities identify the existing profiles with the normalized inverse outputs. -/
theorem layerProfile_normalizedStep {lo hi : ℝ} (hlo : 0 < lo)
    (hbox : ∀ i y, lo ≤ Γ i y ∧ Γ i y ≤ hi) (ha : ∀ i, a i ≤ 0)
    (hΓjets : ∀ n : ℕ, 1 ≤ n → ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B)
    {j : ℕ} (hj : 0 < j)
    (hcTime : LayerUniformBound a poly cTime) (hc₁ : LayerUniformBound a poly c₁)
    (hc₂ : LayerUniformBound a poly c₂) (hzFull : LayerUniformBound a poly zFull)
    (hspeed : LayerUniformBound a poly speedCorrection)
    (hR : ∀ k < j, LayerUniformBound a poly (fun i ↦ radialTaylor i k))
    (hZ : ∀ k < j, LayerUniformBound a poly (fun i ↦ zerothTaylor i k))
    (hu : ∀ k < j, LayerUniformBound a W (u k))
    (hh : ∀ k < j, LayerUniformBound a W (h k))
    (hv : LayerUniformBound a W (fun i ↦ u j i - SlowProfile.angularMean (u j i))) :
    let b := fun i ↦ SlowProfile.angularMean (u j i)
    let F := fun i ↦ (L i).knownCoeff (fun k ↦ u k i) (fun k ↦ h k i) j (u j i - b i)
    (∀ i, b i = SlowProfile.layerProfileLinearInverseAtZero (hΓ i)
      (fun y ↦ hlo.trans_le (hbox i y).1) (ha i) (-SlowProfile.angularMean (F i))) →
    (∀ i, h j i = SlowProfile.layerRadialPrimitive ((L i).potentialRhsCoeff (fun k ↦ u k i) j)) →
    LayerUniformBound a W b ∧ LayerUniformBound a W (u j) ∧ LayerUniformBound a W (h j) ∧
      LayerUniformBound a W (fun i ↦ SlowProfile.fastTemporalInverse P
        (-(F i - SlowProfile.angularMean (F i)) - 2 * (L i).z * b i +
          algebraMap ℚ (SlowProfile (a i)) (1 / 2 : ℚ) * (L i).angularSquare (h j i))) := by
  intro b F hb hp
  have hw := inward_nonneg (a := a) (Γ := Γ)
  have hF : LayerUniformBound a W F :=
    layerProfile_knownCoeff hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor
      hlo hbox hΓjets hj hcTime hc₁ hc₂ hzFull hspeed hR hZ hu hh hv
  have hbBound : LayerUniformBound a W b := by
    rw [funext hb]
    exact hF.angularMean.neg.layerProfileLinearInverseAtZero hlo hbox hΓ ha hΓjets
  have huBound : LayerUniformBound a W (u j) := by
    change LayerUniformBound a W (fun i ↦ SlowProfile.angularMean (u j i)) at hbBound
    simpa only [sub_add_cancel] using hv.add hbBound hw
  have hpSource := layerProfile_potentialRhsCoeff hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor
    zerothTaylor j hspeed (fun k hk ↦ (lt_or_eq_of_le hk).elim (hu k) (fun he ↦ he ▸ huBound))
  have hpBound : LayerUniformBound a W (h j) := by
    rw [funext hp]
    exact hpSource.layerRadialPrimitive hlo hbox
  have hz := layerProfile_z hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor hzFull
  have hz₂ : LayerUniformBound a poly (fun i ↦ 2 * (L i).z) := by
    simpa only [two_mul] using hz.add hz (fun _ _ _ ↦ zero_le_one)
  have hangle := layerProfile_angularSquare hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor
    zerothTaylor hpBound
  exact ⟨hbBound, huBound, hpBound,
    ((hF.sub_angularMean.neg.sub (hz₂.mul_of_polynomial hbBound hw) hw).add
      (half_mul hangle) hw).fastTemporalInverse P⟩

end NLW.SlowProfile.LayerUniformBound
