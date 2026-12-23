module

public import NLW.Acoustic.OuterExactModel
public import NLW.Acoustic.OuterExactFootWords
import all NLW.Acoustic.OuterExactModel
import all NLW.Acoustic.OuterExactFootWords
import all NLW.Acoustic.OuterExactGerm
import all NLW.Acoustic.OuterExactJetFrame
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The energy current for the difference of two solutions of the leading equation

Section 4.4, the energy for (4.19) at order zero, and Section 6.3, the comparison on overlaps. The
difference `d` of two solutions `G₁`, `G₂` satisfies a linear equation. Multiplication by `D = 2
d_κ` gives a divergence identity, which is read on the graphs `κ = h (t, θ, y)`. The density is `A
D² / 2 + |∇d|² / 2 + D ∇h · ∇d / 2` with `A = 1 / R₁ - h + h_a`, and only `D²` appears on the right.

The results summarized here hold under the hypotheses of `outerExactModel_balance`.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter
local notation "Letter" => ShiftedAcousticTangentialLetter

/-- The point of the graph of the height over a point of the slab. -/
def outerExactLift (h : Phys → ℝ) (z : Phys) : Phys := (h z, z.2)

/-- Twice the height derivative of `d` on the graphs. -/
def outerExactModelRate (Q : ℝ) (h d : Phys → ℝ) (z : Phys) : ℝ :=
  2 * dampingAmbientWord Q d [none] (outerExactLift h z)

/-- A rotation of `d` at fixed height on the graphs. -/
def outerExactModelSlope (Q : ℝ) (h d : Phys → ℝ) (i : Fin 3) (z : Phys) : ℝ :=
  dampingAmbientWord Q d [some (.inr i)] (outerExactLift h z)

/-- The coefficient `1 / R₁ - h + h_a` of the time derivative. -/
def outerExactModelMass (Q : ℝ) (ν : Angles) (h G₁ : Phys → ℝ) (z : Phys) : ℝ :=
  1 / outerExactModelRate Q h G₁ z - h z +
    (ν.1 * dampingAmbientWord Q h [some (.inl 0)] z + ν.2 * dampingAmbientWord Q h [some (.inl 1)] z)

/-- The energy density of the difference on the graphs. -/
def outerExactModelDensity (Q : ℝ) (ν : Angles) (h G₁ d : Phys → ℝ) (z : Phys) : ℝ :=
  outerExactModelMass Q ν h G₁ z * outerExactModelRate Q h d z ^ 2 / 2 +
    (∑ i, outerExactModelSlope Q h d i z ^ 2) / 2 +
    outerExactModelRate Q h d z *
      (∑ i, dampingAmbientWord Q h [some (.inr i)] z * outerExactModelSlope Q h d i z) / 2

/-- The fluxes of the energy of the difference on the graphs. -/
def outerExactModelFlux (Q : ℝ) (ν : Angles) (h d : Phys → ℝ) (j : Letter) (z : Phys) : ℝ :=
  match j with
  | .inl k => -(dampingAmbientWord Q h [none] z * (if k = 0 then ν.1 else ν.2) *
      outerExactModelRate Q h d z ^ 2 / 2)
  | .inr i => -(dampingAmbientWord Q h [none] z * outerExactModelRate Q h d z *
      outerExactModelSlope Q h d i z / 2)

variable {Q L : ℝ} {ν : Angles} {h G₁ G₂ d : Phys → ℝ}

private theorem contDiff_word_one {f : Phys → ℝ} {k : ℕ} (hf : ContDiff ℝ (k + 1 : ℕ) f) (j : MixedLetter) :
    ContDiff ℝ k (dampingAmbientWord Q f [j]) :=
  contDiff_dampingAmbientWord Q hf [j] (by simp [Nat.add_comm])

theorem contDiff_outerExactLift {k : ℕ} (hh : ContDiff ℝ k h) : ContDiff ℝ k (outerExactLift h) :=
  hh.prodMk contDiff_snd

theorem contDiff_outerExactModelRate {k : ℕ} (hh : ContDiff ℝ k h) (hd : ContDiff ℝ (k + 1 : ℕ) d) :
    ContDiff ℝ k (outerExactModelRate Q h d) :=
  contDiff_const.mul ((contDiff_word_one hd none).comp (contDiff_outerExactLift hh))

theorem contDiff_outerExactModelSlope {k : ℕ} (hh : ContDiff ℝ k h) (hd : ContDiff ℝ (k + 1 : ℕ) d)
    (i : Fin 3) : ContDiff ℝ k (outerExactModelSlope Q h d i) :=
  (contDiff_word_one hd _).comp (contDiff_outerExactLift hh)

/-- The derivative of a function along the line in the direction of a letter. -/
private theorem hasDerivAt_line {f : Phys → ℝ} {z : Phys} (hf : DifferentiableAt ℝ f z)
    (j : MixedLetter) : HasDerivAt (fun r : ℝ ↦ f (z + r • dampingVelocity Q j z))
      (dampingAmbientWord Q f [j] z) 0 := by
  have hl : HasDerivAt (fun r : ℝ ↦ z + r • dampingVelocity Q j z) (dampingVelocity Q j z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dampingVelocity Q j z)).const_add z
  have hf' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • dampingVelocity Q j z) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (0 : ℝ) hl

private theorem hasDerivAt_line_eq {f : Phys → ℝ} {z : Phys} (hf : DifferentiableAt ℝ f z)
    (j : MixedLetter) {c : ℝ} (h : HasDerivAt (fun r : ℝ ↦ f (z + r • dampingVelocity Q j z)) c 0) :
    dampingAmbientWord Q f [j] z = c := (hasDerivAt_line hf j).unique h

/-- The derivatives of a function read on the graphs. -/
private theorem lift_time {f : Phys → ℝ} (hh : ContDiff ℝ 1 h) (hf : ContDiff ℝ 1 f) (z : Phys) :
    dampingAmbientWord Q (fun z ↦ f (outerExactLift h z)) [none] z =
      dampingAmbientWord Q h [none] z * dampingAmbientWord Q f [none] (outerExactLift h z) := by
  have h₁ := (hf.differentiable (by simp) (outerExactLift h z)).hasFDerivAt.comp z
    (((hh.differentiable (by simp) z).hasFDerivAt).prodMk hasFDerivAt_snd)
  have h₂ : fderiv ℝ (fun z ↦ f (outerExactLift h z)) z = _ := h₁.fderiv
  simp only [dampingAmbientWord]
  rw [h₂]
  simp only [dampingVelocity, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd']
  have he (r : ℝ) : ((r, 0) : Phys) = r • (1, 0) := by ext <;> simp
  exact (congrArg (fderiv ℝ f (outerExactLift h z)) (he _)).trans (map_smul _ _ _)

private theorem lift_letter {f : Phys → ℝ} (hh : ContDiff ℝ 1 h) (hf : ContDiff ℝ 1 f) (l : Letter)
    (z : Phys) : dampingAmbientWord Q (fun z ↦ f (outerExactLift h z)) [some l] z =
      dampingAmbientWord Q f [some l] (outerExactLift h z) +
        dampingAmbientWord Q h [some l] z * dampingAmbientWord Q f [none] (outerExactLift h z) := by
  have h₁ := (hf.differentiable (by simp) (outerExactLift h z)).hasFDerivAt.comp z
    (((hh.differentiable (by simp) z).hasFDerivAt).prodMk hasFDerivAt_snd)
  have h₂ : fderiv ℝ (fun z ↦ f (outerExactLift h z)) z = _ := h₁.fderiv
  simp only [dampingAmbientWord]
  rw [h₂]
  simp only [dampingVelocity, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd']
  have he (r : ℝ) (v : Angles × Space) : ((r, v) : Phys) = (0, v) + r • (1, 0) := by ext <;> simp
  refine (congrArg (fderiv ℝ f (outerExactLift h z)) (he _ _)).trans ?_
  rw [map_add, map_smul]
  rfl

/-- The time letter commutes with all letters, for functions with two derivatives. -/
private theorem word_none_comm {f : Phys → ℝ} (hf : ContDiff ℝ 2 f) (l : Letter) (z : Phys) :
    dampingAmbientWord Q f [none, some l] z = dampingAmbientWord Q f [some l, none] z := by
  rw [word_two_eq hf.contDiffAt, word_two_eq hf.contDiffAt]
  have h₀ : velocityMap Q none (dampingVelocity Q (some l) z) = 0 := rfl
  have h₁ : velocityMap Q (some l) (dampingVelocity Q none z) = 0 := by
    rcases l with j | i
    · rfl
    · change ((0, (0, Q⁻¹ • acousticOuterRotationVector (0 : Space) i)) : Phys) = 0
      have : acousticOuterRotationVector (0 : Space) i = 0 := by simp [acousticOuterRotationVector]
      rw [this, smul_zero]
      rfl
  rw [h₀, h₁, map_zero, add_zero, add_zero]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem half {f : Phys → ℝ} {z : Phys} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun z ↦ f z / 2) z := by
  simpa only [div_eq_mul_inv] using hf.mul_const 2⁻¹

/-- The balance of the energy of the difference `d` of two functions at a point of the slab, for `h`, `G₁`, `G₂` of
class `C²` and nonzero velocities at the point. Its right side contains the square of the rate `2 d_κ` and
the product of this rate with the difference of the residuals of the leading equation. -/
theorem outerExactModel_balance (hh : ContDiff ℝ 2 h) (h₁ : ContDiff ℝ 2 G₁) (h₂ : ContDiff ℝ 2 G₂)
    (hd : d = fun q ↦ G₁ q - G₂ q) {z : Phys} (hR₁ : outerExactModelRate Q h G₁ z ≠ 0)
    (hR₂ : outerExactModelRate Q h G₂ z ≠ 0) (L : ℝ) :
    let R₁ := outerExactModelRate Q h G₁ z
    let R₂ := outerExactModelRate Q h G₂ z
    let K₁ := 2 * dampingAmbientWord Q G₁ [none, none] (outerExactLift h z)
    let K₂ := 2 * dampingAmbientWord Q G₂ [none, none] (outerExactLift h z)
    dampingAmbientWord Q (outerExactModelDensity Q ν h G₁ d) [none] z +
      ∑ j : Letter, dampingAmbientWord Q (outerExactModelFlux Q ν h d j) [some j] z =
        -dampingAmbientWord Q h [none] z * ((1 + K₁ / R₁ ^ 2) / 2 - K₂ / (R₁ * R₂)) *
          outerExactModelRate Q h d z ^ 2 - dampingAmbientWord Q h [none] z *
            outerExactModelRate Q h d z * (outerExactModel Q L ν G₁ (outerExactLift h z) -
              outerExactModel Q L ν G₂ (outerExactLift h z)) := by
  intro R₁ R₂ K₁ K₂
  have hds : ContDiff ℝ 2 d := by rw [hd]; exact h₁.sub h₂
  have hh₁ : ContDiff ℝ 1 h := hh.of_le one_le_two
  have w₁ {f : Phys → ℝ} (hf : ContDiff ℝ 2 f) (j : MixedLetter) :
      ContDiff ℝ 1 (dampingAmbientWord Q f [j]) := contDiff_word_one (k := 1) hf j
  have hg : R₁ ≠ 0 := hR₁
  have heq := outerExactModel_sub (L := L) (ν := ν) h₁ h₂
    (fun h ↦ hR₁ (by rw [outerExactModelRate, h, mul_zero]))
      (fun h ↦ hR₂ (by rw [outerExactModelRate, h, mul_zero]))
  rw [← hd] at heq
  generalize outerExactModel Q L ν G₁ (outerExactLift h z) = E₁ at heq ⊢
  generalize outerExactModel Q L ν G₂ (outerExactLift h z) = E₂ at heq ⊢
  let q := outerExactLift h z
  let W (f : Phys → ℝ) (j : MixedLetter) (r : ℝ) : ℝ := f (z + r • dampingVelocity Q j z)
  have h0 (j : MixedLetter) : z + (0 : ℝ) • dampingVelocity Q j z = z := by rw [zero_smul, add_zero]
  -- The derivatives of the factors.
  have dD (j : MixedLetter) : HasDerivAt (W (outerExactModelRate Q h d) j)
      (2 * dampingAmbientWord Q (fun z ↦ dampingAmbientWord Q d [none] (outerExactLift h z)) [j] z) 0 :=
    (hasDerivAt_line (f := fun z ↦ dampingAmbientWord Q d [none] (outerExactLift h z))
      (((w₁ hds none).comp (contDiff_outerExactLift (k := 1) hh₁)).differentiable (by simp) z) j).const_mul 2
  have dR (j : MixedLetter) : HasDerivAt (W (outerExactModelRate Q h G₁) j)
      (2 * dampingAmbientWord Q (fun z ↦ dampingAmbientWord Q G₁ [none] (outerExactLift h z)) [j] z) 0 :=
    (hasDerivAt_line (f := fun z ↦ dampingAmbientWord Q G₁ [none] (outerExactLift h z))
      (((w₁ h₁ none).comp (contDiff_outerExactLift (k := 1) hh₁)).differentiable (by simp) z) j).const_mul 2
  have dT (i : Fin 3) (j : MixedLetter) : HasDerivAt (W (outerExactModelSlope Q h d i) j)
      (dampingAmbientWord Q (fun z ↦ dampingAmbientWord Q d [some (.inr i)] (outerExactLift h z)) [j] z) 0 :=
    hasDerivAt_line (((w₁ hds _).comp (contDiff_outerExactLift (k := 1) hh₁)).differentiable (by simp) z) j
  have dh (j : MixedLetter) : HasDerivAt (W h j) (dampingAmbientWord Q h [j] z) 0 :=
    hasDerivAt_line (hh₁.differentiable (by simp) z) j
  have dN (l j : MixedLetter) : HasDerivAt (W (dampingAmbientWord Q h [l]) j)
      (dampingAmbientWord Q h [j, l] z) 0 := hasDerivAt_line ((w₁ hh l).differentiable (by simp) z) j
  have dA := (((dR none).fun_inv (by simp only [W, h0]; exact hR₁)).fun_sub (dh none)).fun_add
    (((dN (some (.inl 0)) none).const_mul ν.1).fun_add ((dN (some (.inl 1)) none).const_mul ν.2))
  have hRs : ContDiff ℝ 1 (outerExactModelRate Q h d) := contDiff_outerExactModelRate (k := 1) hh₁ hds
  have hR₁s : ContDiff ℝ 1 (outerExactModelRate Q h G₁) := contDiff_outerExactModelRate (k := 1) hh₁ h₁
  have hTs (i : Fin 3) : ContDiff ℝ 1 (outerExactModelSlope Q h d i) :=
    contDiff_outerExactModelSlope (k := 1) hh₁ hds i
  have dif {f : Phys → ℝ} (hf : ContDiff ℝ 1 f) : DifferentiableAt ℝ f z := hf.differentiable (by simp) z
  -- The density.
  have hdens : DifferentiableAt ℝ (outerExactModelDensity Q ν h G₁ d) z := by
    have hA : DifferentiableAt ℝ (outerExactModelMass Q ν h G₁) z := by
      have hi : DifferentiableAt ℝ (fun z ↦ 1 / outerExactModelRate Q h G₁ z) z := by
        simp only [one_div]
        exact (dif hR₁s).fun_inv hR₁
      exact (hi.fun_sub (dif hh₁)).fun_add
        (((dif (w₁ hh _)).const_mul ν.1).fun_add ((dif (w₁ hh _)).const_mul ν.2))
    exact ((half (hA.fun_mul ((dif hRs).fun_pow 2))).fun_add
      (half (DifferentiableAt.fun_sum fun i _ ↦ (dif (hTs i)).fun_pow 2))).fun_add
        (half ((dif hRs).fun_mul (DifferentiableAt.fun_sum fun i _ ↦
          (dif (w₁ hh _)).fun_mul (dif (hTs i)))))
  have hE := hasDerivAt_line_eq (Q := Q) hdens none
    (((((dA.fun_mul ((dD none).fun_pow 2)).div_const 2).fun_add
      ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (dT i none).fun_pow 2).div_const 2)).fun_add
        (((dD none).fun_mul (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
          (dN (some (.inr i)) none).fun_mul (dT i none))).div_const 2)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun r ↦ by
              simp only [W, outerExactModelDensity, outerExactModelMass, one_div]))
  -- The fluxes.
  have hFl (k : Fin 2) := hasDerivAt_line_eq (Q := Q) (f := outerExactModelFlux Q ν h d (.inl k)) (z := z)
    (half (((dif (w₁ hh none)).mul_const _).fun_mul ((dif hRs).fun_pow 2))).fun_neg (some (.inl k))
      ((((dN none (some (.inl k))).mul_const (if k = 0 then ν.1 else ν.2)).fun_mul
        ((dD (some (.inl k))).fun_pow 2)).div_const 2).fun_neg
  have hFr (i : Fin 3) := hasDerivAt_line_eq (Q := Q) (f := outerExactModelFlux Q ν h d (.inr i)) (z := z)
    (half (((dif (w₁ hh none)).fun_mul (dif hRs)).fun_mul (dif (hTs i)))).fun_neg (some (.inr i))
      ((((dN none (some (.inr i))).fun_mul (dD (some (.inr i)))).fun_mul
        (dT i (some (.inr i)))).div_const 2).fun_neg
  have kk : (1 : Fin 2) ≠ 0 := by decide
  rw [Fintype.sum_sum_type, hE, Fin.sum_univ_two, hFl, hFl]
  simp only [hFr, W, h0, ite_true, ite_eq_right kk]
  simp only [lift_time hh₁ (w₁ hds _), lift_time hh₁ (w₁ h₁ _), lift_letter hh₁ (w₁ hds _),
    Fin.sum_univ_three, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  -- The second derivatives in the order of the equation.
  have hcat {f : Phys → ℝ} (l j : MixedLetter) (q : Phys) :
      dampingAmbientWord Q (dampingAmbientWord Q f [l]) [j] q = dampingAmbientWord Q f [j, l] q := rfl
  simp only [hcat, word_none_comm hds, word_none_comm hh]
  simp only [Fin.sum_univ_three, one_div] at heq
  have hq1 : (outerExactLift h z).1 = h z := rfl
  rw [hq1] at heq
  have r₁ : 2 * dampingAmbientWord Q G₁ [none] (outerExactLift h z) = R₁ := rfl
  have r₂ : 2 * dampingAmbientWord Q G₂ [none] (outerExactLift h z) = R₂ := rfl
  have r₃ : 2 * dampingAmbientWord Q d [none] (outerExactLift h z) = outerExactModelRate Q h d z := rfl
  rw [r₁, r₂, r₃] at heq
  have hRe : outerExactModelRate Q h G₁ z = R₁ := rfl
  have hTe (i : Fin 3) : outerExactModelSlope Q h d i z =
      dampingAmbientWord Q d [some (.inr i)] (outerExactLift h z) := rfl
  have hK₁ : 2 * dampingAmbientWord Q G₁ [none, none] (outerExactLift h z) = K₁ := rfl
  have hK₂ : 2 * dampingAmbientWord Q G₂ [none, none] (outerExactLift h z) = K₂ := rfl
  rw [hK₂] at heq
  simp only [hRe, div_eq_mul_inv, mul_inv, ← inv_pow] at heq ⊢
  have hK₁' : dampingAmbientWord Q G₁ [none, none] (outerExactLift h z) = K₁ / 2 := by
    rw [← hK₁]; ring
  rw [hK₁']
  linear_combination (-(dampingAmbientWord Q h [none] z) * outerExactModelRate Q h d z) * heq

end NLW
