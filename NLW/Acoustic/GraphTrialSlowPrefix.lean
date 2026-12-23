module

public import NLW.Acoustic.GraphTrialCoefficientMatch

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! # Prefix dependence of the slow graph operators

An auxiliary coordinate carries the omitted powers. Its clock weight
preserves those powers under Cartesian graph differentiation.
-/

public section

open Finset Filter
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Ext" => ℝ × Point

private def weightedLift (δ : ℝ) (r : ℕ) (q : Ext) (v : ST) : Ext :=
  (-δ * v.1 * (r : ℝ) * q.1, (v, -δ * v.1 * q.2.2))

private noncomputable def extSlope (δ : ℝ) (r : ℕ) (G : Ext → ℝ) (q : Ext) : ℝ :=
  1 + fderiv ℝ G q (weightedLift δ r q (1, 0))

private noncomputable def extVector (δ : ℝ) (r : ℕ) (G : Ext → ℝ) (v : ST) (q : Ext) : Ext :=
  let w := v.2 + v.1 • q.2.1.2
  let T := Real.exp (-(q.2.1.1 + G q))
  let τ := (v.1 - fderiv ℝ G q (weightedLift δ r q (0, w))) / (T * extSlope δ r G q)
  weightedLift δ r q (τ, T⁻¹ • w)

private noncomputable def extMass (δ : ℝ) (r : ℕ) (G : Ext → ℝ) (q : Ext) : ℝ :=
  graphWaveTrace (fun v ↦ (extVector δ r G v q).2.1.1 ^ 2)

private noncomputable def extAmplitude (α δ : ℝ) (r : ℕ) (G : Ext → ℝ) (q : Ext) : ℝ :=
  Real.exp (α * (Real.log (extMass δ r G q) / 2 + δ * q.2.1.1))

private noncomputable def extCoeffs (α δ : ℝ) (r : ℕ) (G : Ext → ℝ) :
    AcousticVariationCoefficients (Fin 4) Ext :=
  let A := extAmplitude α δ r G
  let den := fun q ↦ extMass δ r G q * A q
  let X := extVector δ r G
  let b := fun v i q ↦ boxCoordinates (X v q).2.1 i
  { principal := fun q i j ↦ graphWaveTrace (fun v ↦ A q * b v j q * b v i q) / den q
    first := fun q i ↦ graphWaveTrace (fun v ↦
      A q * acousticFieldDeriv (X v) (b v i) q +
        2 * acousticFieldDeriv (X v) A q * b v i q) / den q
    zeroth := fun q ↦ graphWaveTrace (fun v ↦
      acousticFieldDeriv (X v) (acousticFieldDeriv (X v) A) q) / den q }

private theorem smooth_lift {v : Ext → ST} {q : Ext} {n : ℕ∞ω}
    (hv : ContDiffAt ℝ n v q) (δ : ℝ) (r : ℕ) :
    ContDiffAt ℝ n (fun w ↦ weightedLift δ r w (v w)) q :=
  (((contDiffAt_const.mul hv.fst).mul contDiffAt_const).mul contDiffAt_fst).prodMk
    (hv.prodMk ((contDiffAt_const.mul hv.fst).mul contDiffAt_snd.snd))

private theorem smooth_vector {G : Ext → ℝ} {q : Ext} {n : ℕ∞ω}
    {δ : ℝ} {r : ℕ} (hG : ContDiffAt ℝ (n + 1) G q)
    (hs : extSlope δ r G q ≠ 0) (v : ST) :
    ContDiffAt ℝ n (extVector δ r G v) q := by
  let w : Ext → Space := fun s ↦ v.2 + v.1 • s.2.1.2
  let T : Ext → ℝ := fun s ↦ Real.exp (-(s.2.1.1 + G s))
  have hw : ContDiffAt ℝ n w q :=
    contDiffAt_const.add (contDiffAt_snd.fst.snd.const_smul v.1)
  have hT : ContDiffAt ℝ n T q :=
    ((contDiffAt_snd.fst.fst.add (hG.of_le le_self_add)).neg).exp
  have hS : ContDiffAt ℝ n (extSlope δ r G) q :=
    contDiffAt_const.add (hG.fderiv_right_succ.clm_apply (smooth_lift contDiffAt_const δ r))
  have hτ : ContDiffAt ℝ n (fun s ↦ (v.1 - fderiv ℝ G s (weightedLift δ r s (0, w s))) /
      (T s * extSlope δ r G s)) q :=
    (contDiffAt_const.sub
      (hG.fderiv_right_succ.clm_apply (smooth_lift (contDiffAt_const.prodMk hw) δ r))).div
      (hT.mul hS) (mul_ne_zero (Real.exp_ne_zero _) hs)
  exact smooth_lift (hτ.prodMk ((hT.inv (Real.exp_ne_zero _)).smul hw)) δ r

private theorem smooth_trace {F : ST → Ext → ℝ} {q : Ext} {n : ℕ∞ω}
    (h : ∀ v, ContDiffAt ℝ n (F v) q) :
    ContDiffAt ℝ n (fun w ↦ graphWaveTrace (fun v ↦ F v w)) q :=
  (h (1, 0)).sub (ContDiffAt.sum fun i _ ↦ h (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

private theorem smooth_field {X : Ext → Ext} {F : Ext → ℝ}
    {q : Ext} {n : ℕ∞ω} (hX : ContDiffAt ℝ n X q)
    (hF : ContDiffAt ℝ (n + 1) F q) : ContDiffAt ℝ n (acousticFieldDeriv X F) q :=
  hF.fderiv_right_succ.clm_apply hX

private theorem smooth_amplitude {α δ : ℝ} {r : ℕ} {G : Ext → ℝ}
    {q : Ext} {n : ℕ∞ω} (hX : ∀ v, ContDiffAt ℝ n (extVector δ r G v) q)
    (hm : extMass δ r G q ≠ 0) : ContDiffAt ℝ n (extAmplitude α δ r G) q :=
  (contDiffAt_const.mul (((smooth_trace fun v ↦ ((hX v).snd.fst.fst).pow 2).log hm).div_const 2
    |>.add (contDiffAt_const.mul contDiffAt_snd.fst.fst))).exp

private theorem smooth_coeffs {α δ : ℝ} {r : ℕ} {G : Ext → ℝ}
    {q : Ext} {n : ℕ∞ω} (hG : ContDiffAt ℝ (n + 1 + 1 + 1) G q)
    (hs : extSlope δ r G q ≠ 0) (hm : extMass δ r G q ≠ 0) :
    (∀ i j, ContDiffAt ℝ n (fun w ↦ (extCoeffs α δ r G).principal w i j) q) ∧
    (∀ i, ContDiffAt ℝ n (fun w ↦ (extCoeffs α δ r G).first w i) q) ∧
    ContDiffAt ℝ n (extCoeffs α δ r G).zeroth q := by
  have hX := smooth_vector hG hs
  have hX₁ (v : ST) : ContDiffAt ℝ (n + 1) (extVector δ r G v) q :=
    (hX v).of_le le_self_add
  have hX₀ (v : ST) : ContDiffAt ℝ n (extVector δ r G v) q :=
    (hX₁ v).of_le le_self_add
  have hA : ContDiffAt ℝ (n + 1 + 1) (extAmplitude α δ r G) q := smooth_amplitude hX hm
  have hA₀ : ContDiffAt ℝ n (extAmplitude α δ r G) q :=
    hA.of_le (le_self_add.trans le_self_add)
  have hB (v : ST) (i : Fin 4) : ContDiffAt ℝ (n + 1)
      (fun w ↦ boxCoordinates (extVector δ r G v w).2.1 i) q :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).contDiff.contDiffAt.comp q (hX₁ v).snd.fst)
  have hB₀ (v : ST) (i : Fin 4) := (hB v i).of_le (show n ≤ n + 1 from le_self_add)
  have hM : ContDiffAt ℝ n (extMass δ r G) q :=
    smooth_trace fun v ↦ ((hX₀ v).snd.fst.fst).pow 2
  have hden := hM.mul hA₀
  have hne : extMass δ r G q * extAmplitude α δ r G q ≠ 0 :=
    mul_ne_zero hm (Real.exp_ne_zero _)
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact (smooth_trace fun v ↦ (hA₀.mul (hB₀ v j)).mul (hB₀ v i)).div hden hne
  · exact (smooth_trace fun v ↦
      (hA₀.mul (smooth_field (hX₀ v) (hB v i))).add
        ((contDiffAt_const.mul (smooth_field (hX₀ v) (hA.of_le le_self_add))).mul
          (hB₀ v i))).div hden hne
  · exact (smooth_trace fun v ↦ smooth_field (hX₀ v) (smooth_field (hX₁ v) hA)).div hden hne

private def insertScale (f : ℝ → ℝ) (q : Point) : Ext := (f q.2, q)

private theorem insertScale_fderiv_lift {f : ℝ → ℝ} {q : Point} {d δ : ℝ} {r : ℕ}
    (hf : HasDerivAt f d q.2) (he : d * q.2 = (r : ℝ) * f q.2) (v : ST) :
    fderiv ℝ (insertScale f) q (trialClockField δ v.1 (fun _ ↦ v) q) =
      weightedLift δ r (insertScale f q) v := by
  have h := (hf.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) q)
  rw [show fderiv ℝ (insertScale f) q = _ from h.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

  change ((-δ * v.1 * q.2) * d, (v, -δ * v.1 * q.2)) =
    (-δ * v.1 * (r : ℝ) * f q.2, (v, -δ * v.1 * q.2))
  congr 1
  calc
    (-δ * v.1 * q.2) * d = -δ * v.1 * (d * q.2) := by ring
    _ = _ := by rw [he]; ring

private theorem pull_fderiv {f : ℝ → ℝ} {G : Ext → ℝ} {q : Point} {d δ : ℝ} {r : ℕ}
    (hf : HasDerivAt f d q.2) (he : d * q.2 = (r : ℝ) * f q.2)
    (hG : DifferentiableAt ℝ G (insertScale f q)) (v : ST) :
    fderiv ℝ (G ∘ insertScale f) q (trialClockField δ v.1 (fun _ ↦ v) q) =
      fderiv ℝ G (insertScale f q) (weightedLift δ r (insertScale f q) v) := by
  have hi : DifferentiableAt ℝ (insertScale f) q :=
    (hf.differentiableAt.comp q differentiableAt_snd).prodMk differentiableAt_id
  rw [fderiv_comp q hG hi, ContinuousLinearMap.comp_apply, insertScale_fderiv_lift hf he]

private theorem pull_slope {f : ℝ → ℝ} {G : Ext → ℝ} {q : Point} {d δ : ℝ} {r : ℕ}
    (hf : HasDerivAt f d q.2) (he : d * q.2 = (r : ℝ) * f q.2)
    (hG : DifferentiableAt ℝ G (insertScale f q)) :
    extSlope δ r G (insertScale f q) =
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) (G ∘ insertScale f) q :=
  congrArg (1 + ·) ((pull_fderiv hf he hG (1, 0)).symm)

private theorem pull_vector {f : ℝ → ℝ} {G : Ext → ℝ} {q : Point} {d δ : ℝ} {r : ℕ}
    (hf : HasDerivAt f d q.2) (he : d * q.2 = (r : ℝ) * f q.2)
    (hG : DifferentiableAt ℝ G (insertScale f q)) (v : ST) :
    extVector δ r G v (insertScale f q) =
      weightedLift δ r (insertScale f q) (graphTrialVector δ (G ∘ insertScale f) v q).1 := by
  have hnum := (pull_fderiv (δ := δ) hf he hG (0, v.2 + v.1 • q.1.2)).symm
  simp only [trialClockField, mul_zero, zero_mul] at hnum
  unfold extVector graphTrialVector
  simp only [insertScale, Function.comp_apply]
  rw [show extSlope δ r G (f q.2, q) = _ from pull_slope hf he hG, ← hnum]
  rfl


private theorem pull_mass {f : ℝ → ℝ} {G : Ext → ℝ} {q : Point} {d δ : ℝ} {r : ℕ}
    (hf : HasDerivAt f d q.2) (he : d * q.2 = (r : ℝ) * f q.2)
    (hG : DifferentiableAt ℝ G (insertScale f q)) :
    extMass δ r G (insertScale f q) = graphTrialMassSq δ (G ∘ insertScale f) q := by
  unfold extMass graphTrialMassSq
  congr 1
  funext v
  rw [pull_vector hf he hG]
  rfl

private theorem pull_amplitude {f : ℝ → ℝ} {G : Ext → ℝ} {q : Point} {d α δ : ℝ}
    {r : ℕ} (hf : HasDerivAt f d q.2) (he : d * q.2 = (r : ℝ) * f q.2)
    (hG : DifferentiableAt ℝ G (insertScale f q)) :
    extAmplitude α δ r G (insertScale f q) =
      graphTrialRegularAmplitude α δ (G ∘ insertScale f) q := by
  unfold extAmplitude graphTrialRegularAmplitude
  rw [pull_mass hf he hG]
  rfl

private theorem pull_direction {f : ℝ → ℝ} {G U : Ext → ℝ} {q : Point} {d δ : ℝ}
    {r : ℕ} (hf : HasDerivAt f d q.2) (he : d * q.2 = (r : ℝ) * f q.2)
    (hG : DifferentiableAt ℝ G (insertScale f q))
    (hU : DifferentiableAt ℝ U (insertScale f q)) (v : ST) :
    acousticFieldDeriv (extVector δ r G v) U (insertScale f q) =
      acousticFieldDeriv (graphTrialVector δ (G ∘ insertScale f) v) (U ∘ insertScale f) q := by
  unfold acousticFieldDeriv
  rw [pull_vector hf he hG]
  exact (pull_fderiv hf he hU (graphTrialVector δ (G ∘ insertScale f) v q).1).symm

private theorem pull_coeffs {f d : ℝ → ℝ} {G : Ext → ℝ} {q : Point} {α δ : ℝ} {r : ℕ}
    (hf : ∀ s, HasDerivAt f (d s) s) (he : ∀ s, d s * s = (r : ℝ) * f s)
    (h : ∀ᶠ w in 𝓝 q, ContDiffAt ℝ 3 G (insertScale f w) ∧
      extSlope δ r G (insertScale f w) ≠ 0 ∧ extMass δ r G (insertScale f w) ≠ 0) :
    let C := graphTrialSlowWaveCoeffs α δ (G ∘ insertScale f)
    let B := extCoeffs α δ r G
    (∀ i j, B.principal (insertScale f q) i j = C.principal q i j) ∧
    (∀ i, B.first (insertScale f q) i = C.first q i) ∧
    B.zeroth (insertScale f q) = C.zeroth q := by
  dsimp only
  let A := extAmplitude α δ r G
  let A' := graphTrialRegularAmplitude α δ (G ∘ insertScale f)
  let X := extVector δ r G
  let X' := graphTrialVector δ (G ∘ insertScale f)
  let b := fun v i w ↦ boxCoordinates (X v w).2.1 i
  let b' := fun v i w ↦ boxCoordinates (X' v w).1 i
  have eqA {w : Point} (hw : DifferentiableAt ℝ G (insertScale f w)) :
      A (insertScale f w) = A' w := pull_amplitude (hf _) (he _) hw
  have eqb {w : Point} (hw : DifferentiableAt ℝ G (insertScale f w)) (v : ST) (i : Fin 4) :
      b v i (insertScale f w) = b' v i w := by
    change boxCoordinates (extVector δ r G v (insertScale f w)).2.1 i = _
    rw [pull_vector (hf _) (he _) hw]
    rfl
  have diffG {w : Point} (hw : ContDiffAt ℝ 3 G (insertScale f w)) :
      DifferentiableAt ℝ G (insertScale f w) := hw.differentiableAt (by simp)
  have hq := mem_of_mem_nhds h
  have hX {w : Point} (hw : ContDiffAt ℝ 3 G (insertScale f w))
      (hs : extSlope δ r G (insertScale f w) ≠ 0) (v : ST) :
      ContDiffAt ℝ 2 (X v) (insertScale f w) := smooth_vector hw hs v
  have hA {w : Point} (hw : ContDiffAt ℝ 3 G (insertScale f w))
      (hs : extSlope δ r G (insertScale f w) ≠ 0)
      (hm : extMass δ r G (insertScale f w) ≠ 0) :
      ContDiffAt ℝ 2 A (insertScale f w) := smooth_amplitude (hX hw hs) hm
  have transfer {w : Point} {U : Ext → ℝ} {U' : Point → ℝ} (v : ST)
      (hw : DifferentiableAt ℝ G (insertScale f w))
      (hU : DifferentiableAt ℝ U (insertScale f w))
      (hEq : U ∘ insertScale f =ᶠ[𝓝 w] U') :
      acousticFieldDeriv (X v) U (insertScale f w) = acousticFieldDeriv (X' v) U' w :=
    (pull_direction (hf _) (he _) hw hU v).trans
      (DFunLike.congr_fun (hEq.fderiv_eq (𝕜 := ℝ)) _)
  have eqDA (v : ST) : (fun w ↦ acousticFieldDeriv (X v) A (insertScale f w)) =ᶠ[𝓝 q]
      acousticFieldDeriv (X' v) A' :=
    (h.and h.eventually_nhds).mono fun w hw ↦ transfer v (diffG hw.1.1)
      ((hA hw.1.1 hw.1.2.1 hw.1.2.2).differentiableAt (by simp))
      (hw.2.mono fun _ hy ↦ eqA (diffG hy.1))
  have eqDAq (v : ST) : acousticFieldDeriv (X v) A (insertScale f q) =
      acousticFieldDeriv (X' v) A' q := mem_of_mem_nhds (eqDA v)
  have eqDDA (v : ST) :
      acousticFieldDeriv (X v) (acousticFieldDeriv (X v) A) (insertScale f q) =
        acousticFieldDeriv (X' v) (acousticFieldDeriv (X' v) A') q :=
    transfer v (diffG hq.1) ((smooth_field ((hX hq.1 hq.2.1 v).of_le (by simp) :
      ContDiffAt ℝ 1 (X v) (insertScale f q)) (hA hq.1 hq.2.1 hq.2.2)).differentiableAt_one) (eqDA v)
  have eqDb (v : ST) (i : Fin 4) : acousticFieldDeriv (X v) (b v i) (insertScale f q) =
      acousticFieldDeriv (X' v) (b' v i) q := by
    refine transfer v (diffG hq.1) ?_ (h.mono fun _ hw ↦ eqb (diffG hw.1) v i)
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).differentiableAt.comp (insertScale f q)
      ((hX hq.1 hq.2.1 v).differentiableAt (by simp)).snd.fst)
  have eqM := pull_mass (δ := δ) (hf _) (he _) (diffG hq.1)
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · change graphWaveTrace (fun v ↦ A (insertScale f q) * b v j (insertScale f q) *
        b v i (insertScale f q)) / (extMass δ r G (insertScale f q) * A (insertScale f q)) =
      graphWaveTrace (fun v ↦ A' q * b' v j q * b' v i q) / (graphTrialMassSq δ _ q * A' q)
    simp only [eqM, eqA (diffG hq.1), eqb (diffG hq.1)]
  · change graphWaveTrace (fun v ↦ A (insertScale f q) *
        acousticFieldDeriv (X v) (b v i) (insertScale f q) +
        2 * acousticFieldDeriv (X v) A (insertScale f q) * b v i (insertScale f q)) /
        (extMass δ r G (insertScale f q) * A (insertScale f q)) =
      graphWaveTrace (fun v ↦ A' q * acousticFieldDeriv (X' v) (b' v i) q +
        2 * acousticFieldDeriv (X' v) A' q * b' v i q) / (graphTrialMassSq δ _ q * A' q)
    simp only [eqM, eqA (diffG hq.1), eqb (diffG hq.1), eqDb, eqDAq]
  · change graphWaveTrace (fun v ↦
        acousticFieldDeriv (X v) (acousticFieldDeriv (X v) A) (insertScale f q)) /
        (extMass δ r G (insertScale f q) * A (insertScale f q)) =
      graphWaveTrace (fun v ↦ acousticFieldDeriv (X' v) (acousticFieldDeriv (X' v) A') q) /
        (graphTrialMassSq δ _ q * A' q)
    simp only [eqM, eqA (diffG hq.1), eqDDA]

private theorem ext_regular {δ : ℝ} {r : ℕ} {G : Ext → ℝ} {q : Ext}
    (hG : ContDiffAt ℝ 3 G q) (hs : extSlope δ r G q ≠ 0) (hm : extMass δ r G q ≠ 0) :
    ∀ᶠ w in 𝓝 q, ContDiffAt ℝ 3 G w ∧ extSlope δ r G w ≠ 0 ∧ extMass δ r G w ≠ 0 := by
  have hSlope : ContDiffAt ℝ 1 (extSlope δ r G) q := contDiffAt_const.add
    ((hG.of_le (by exact_mod_cast (show 1 + 1 ≤ (3 : ℕ) by omega) : (1 : ℕ∞ω) + 1 ≤ 3)).fderiv_right_succ.clm_apply
      (smooth_lift contDiffAt_const δ r))
  have hMass : ContDiffAt ℝ 2 (extMass δ r G) q :=
    smooth_trace fun v ↦ ((smooth_vector hG hs v).snd.fst.fst).pow 2
  exact (hG.eventually (by simp)).and
    ((hSlope.continuousAt.eventually_ne hs).and (hMass.continuousAt.eventually_ne hm))

/-- The finite graph polynomial in the independent scale. -/
@[expose] noncomputable def trialGraphPolynomial (N : ℕ) (u : ℕ → ST → ℝ) (q : Point) : ℝ :=
  ∑ m ∈ range (N + 1), q.2 ^ m * u m q.1

private theorem insertScale_pow_deriv (M : ℕ) (s : ℝ) :
    ((↑(M + 1) : ℝ) * s ^ M) * s = (↑(M + 1) : ℝ) * s ^ (M + 1) := by
  rw [pow_succ, mul_assoc]

private theorem coeff_comp_prefix {B : Ext → ℝ} {z : ST} {n M : ℕ} (hn : n ≤ M)
    (hB : ContDiffAt ℝ n B (0, (z, 0))) :
    trialTaylorCoeff (fun H ↦ B (H ^ (M + 1), (z, H))) n =
      trialTaylorCoeff (fun H ↦ B (0, (z, H))) n := by
  let F : ℝ → Ext := fun H ↦ (H ^ (M + 1), (z, H))
  let K : ℝ → Ext := fun H ↦ (0, (z, H))
  have hF : ContDiffAt ℝ n F 0 :=
    (contDiffAt_id.pow _).prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have hK : ContDiffAt ℝ n K 0 :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have h0 : F 0 = K 0 := by simp [F, K]
  have hj (j : ℕ) (hle : j ≤ n) : iteratedDeriv j F 0 = iteratedDeriv j K 0 := by
    let L : ℝ → Ext := fun H ↦ H ^ (M + 1) • (1, 0)
    have hL : ContDiffAt ℝ j L 0 :=
      (contDiffAt_id.pow _).smul contDiffAt_const
    have hsum : F = fun H ↦ L H + K H := by funext H; simp [F, L, K]
    have hlt : j ≠ M + 1 := by omega
    rw [hsum, iteratedDeriv_fun_add hL (hK.of_le (by exact_mod_cast hle))]
    have hLz : iteratedDeriv j L 0 = 0 := by
      rw [show L = (fun H : ℝ ↦ H ^ (M + 1) • ((1, 0) : Ext)) from rfl,
        iteratedDeriv_smul_const (contDiffAt_id.pow (M + 1)), iteratedDeriv_fun_pow_zero,
        ite_eq_right hlt, Nat.cast_zero, zero_smul]
    rw [hLz, zero_add]
  change trialTaylorCoeff (B ∘ F) n = trialTaylorCoeff (B ∘ K) n
  have hBK : ContDiffAt ℝ n B (K 0) := hB
  have hBF : ContDiffAt ℝ n B (F 0) := h0.symm ▸ hBK
  rw [trialTaylorCoeff_comp_of_contDiffAt hBF hF, trialTaylorCoeff_comp_of_contDiffAt hBK hK, h0]
  congr 1
  apply sum_congr rfl
  intro c _
  congr 1
  funext i
  exact hj _ (c.partSize_le i)

private theorem extendedGraph_eq {M N : ℕ} (hMN : M ≤ N) (u : ℕ → ST → ℝ) :
    let G : Ext → ℝ := fun q ↦ trialGraphPolynomial M u q.2 +
      q.1 * ∑ m ∈ range (N + 1) \ range (M + 1), q.2.2 ^ (m - (M + 1)) * u m q.2.1
    (G ∘ insertScale (fun H ↦ H ^ (M + 1))) = trialGraphPolynomial N u ∧
      (G ∘ insertScale (fun _ ↦ 0)) = trialGraphPolynomial M u := by
  dsimp only
  constructor
  · funext q
    change trialGraphPolynomial M u q + q.2 ^ (M + 1) *
      (∑ m ∈ range (N + 1) \ range (M + 1), q.2 ^ (m - (M + 1)) * u m q.1) =
      trialGraphPolynomial N u q
    rw [mul_sum, add_comm, trialGraphPolynomial, trialGraphPolynomial, ← sum_sdiff
      (range_mono (Nat.succ_le_succ hMN))]
    congr 1
    apply sum_congr rfl
    intro m hm
    have hle : M + 1 ≤ m := Nat.le_of_not_gt (fun h ↦ (mem_sdiff.mp hm).2 (mem_range.mpr h))
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  · funext q
    change trialGraphPolynomial M u q + 0 * _ = _
    rw [zero_mul, add_zero]

/-- Each principal, first-order, and zeroth-order Taylor coefficient of the
actual slow graph operator through degree `M` is unchanged by truncating
the graph polynomial at degree `M`. -/
theorem trialTaylorOperatorCoeff_graphTrialSlowWave_prefix
    (α δ : ℝ) (u : ℕ → ST → ℝ) (z : ST) {n M N : ℕ}
    (hn : n ≤ M) (hMN : M ≤ N)
    (hu : ∀ m ≤ N, ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) (u m) z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
      (trialGraphPolynomial N u) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (trialGraphPolynomial N u) (z, 0) ≠ 0) :
    let C := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ (trialGraphPolynomial N u)) n
    let B := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ (trialGraphPolynomial M u)) n
    (∀ i j, C.principal z i j = B.principal z i j) ∧
    (∀ i, C.first z i = B.first z i) ∧ C.zeroth z = B.zeroth z := by
  let r := M + 1
  let G : Ext → ℝ := fun q ↦ trialGraphPolynomial M u q.2 +
    q.1 * ∑ m ∈ range (N + 1) \ range (M + 1), q.2.2 ^ (m - r) * u m q.2.1
  let f : ℝ → ℝ := fun H ↦ H ^ r
  let g : ℝ → ℝ := fun _ ↦ 0
  have hGraphs : G ∘ insertScale f = trialGraphPolynomial N u ∧
      G ∘ insertScale g = trialGraphPolynomial M u := extendedGraph_eq hMN u
  have hf (s : ℝ) : HasDerivAt f ((r : ℝ) * s ^ M) s := hasDerivAt_pow r s
  have hg (s : ℝ) : HasDerivAt g 0 s := hasDerivAt_const s 0
  have hG : ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) G (0, (z, 0)) := by
    have hP : ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) (trialGraphPolynomial M u) (z, 0) :=
      contDiffAt_trialPolynomial_finite M u (fun m hm ↦ hu m (hm.trans hMN))
    refine (hP.comp (0, (z, 0)) contDiffAt_snd).add
      (contDiffAt_fst.mul (ContDiffAt.sum fun m hm ↦ ?_))
    exact (contDiffAt_snd.snd.pow _).mul
      ((hu m (Nat.lt_succ_iff.mp (mem_range.mp (mem_sdiff.mp hm).1))).comp _
        contDiffAt_snd.fst)
  have hbase : insertScale f (z, 0) = (0, (z, 0)) := by simp [insertScale, f, r]
  have hbasic : ContDiffAt ℝ 3 G (0, (z, 0)) :=
    hG.of_le (by exact_mod_cast (show 3 ≤ n + 1 + 1 + 1 by omega))
  have hd : DifferentiableAt ℝ G (insertScale f (z, 0)) :=
    hbase.symm ▸ hbasic.differentiableAt (by simp)
  have hS : extSlope δ r G (0, (z, 0)) ≠ 0 := by
    rw [← hbase, pull_slope (hf 0) (insertScale_pow_deriv M 0) hd, hGraphs.1]
    exact hs
  have hMass : extMass δ r G (0, (z, 0)) ≠ 0 := by
    rw [← hbase, pull_mass (hf 0) (insertScale_pow_deriv M 0) hd, hGraphs.1]
    exact hm
  have hreg := ext_regular hbasic hS hMass
  have hpull {j : ℝ → ℝ} {d : ℝ → ℝ} (hj : ∀ s, HasDerivAt j (d s) s)
      (he : ∀ s, d s * s = (r : ℝ) * j s) (hj0 : insertScale j (z, 0) = (0, (z, 0))) :
      ∀ᶠ H : ℝ in 𝓝 0,
        let C := graphTrialSlowWaveCoeffs α δ (G ∘ insertScale j)
        let B := extCoeffs α δ r G
        (∀ i l, B.principal (insertScale j (z, H)) i l = C.principal (z, H) i l) ∧
        (∀ i, B.first (insertScale j (z, H)) i = C.first (z, H) i) ∧
        B.zeroth (insertScale j (z, H)) = C.zeroth (z, H) := by
    have hproj : ContinuousAt (j ∘ (Prod.snd : Point → ℝ)) (z, 0) :=
      (hj 0).continuousAt.comp_of_eq continuousAt_snd rfl
    have hcont : ContinuousAt (insertScale j) (z, 0) := hproj.prodMk continuousAt_id
    have hnear := hcont.eventually (hj0.symm ▸ hreg)
    have hslice : ContinuousAt (fun H : ℝ ↦ (z, H)) 0 := continuousAt_const.prodMk continuousAt_id
    exact (hslice.eventually hnear.eventually_nhds).mono fun _ h ↦ pull_coeffs hj he h
  have hfull := hpull hf (insertScale_pow_deriv M) hbase
  have htrunc := hpull hg (fun s ↦ by simp [g]) rfl
  rw [hGraphs.1] at hfull
  rw [hGraphs.2] at htrunc
  obtain ⟨h₂, h₁, h₀⟩ := smooth_coeffs (α := α) hG hS hMass
  dsimp only [trialTaylorOperatorCoeff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact (trialTaylorCoeff_congr (hfull.mono fun _ h ↦ (h.1 i j).symm) n).trans
      ((coeff_comp_prefix hn (h₂ i j)).trans
        (trialTaylorCoeff_congr (htrunc.mono fun _ h ↦ h.1 i j) n))
  · exact (trialTaylorCoeff_congr (hfull.mono fun _ h ↦ (h.2.1 i).symm) n).trans
      ((coeff_comp_prefix hn (h₁ i)).trans
        (trialTaylorCoeff_congr (htrunc.mono fun _ h ↦ h.2.1 i) n))
  · exact (trialTaylorCoeff_congr (hfull.mono fun _ h ↦ h.2.2.symm) n).trans
      ((coeff_comp_prefix hn h₀).trans
        (trialTaylorCoeff_congr (htrunc.mono fun _ h ↦ h.2.2) n))

local notation "Profiles" => ℝ → ST → ℝ

private theorem exists_chart_evaluation (z : ST) (i : Fin 4) :
    ∃ d : (ST → ℝ) →ₗ[ℝ] ℝ, ∀ a, DifferentiableAt ℝ a z →
      d a = acousticFieldDeriv (trialChartDirection i) a z := by
  let P : Submodule ℝ (ST → ℝ) :=
    { carrier := {a | DifferentiableAt ℝ a z}
      zero_mem' := differentiableAt_const _
      add_mem' := fun ha hb ↦ DifferentiableAt.add ha hb
      smul_mem' := fun c _ ha ↦ DifferentiableAt.const_smul ha c }
  let d : P →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ acousticFieldDeriv (trialChartDirection i) a.1 z
      map_add' := fun a b ↦ by
        change (fderiv ℝ (a.1 + b.1) z) (trialChartDirection i z) = _
        rw [fderiv_add a.2 b.2]
        rfl
      map_smul' := fun c a ↦ by
        change (fderiv ℝ (c • a.1) z) (trialChartDirection i z) = _
        rw [fderiv_const_smul a.2]
        rfl }
  obtain ⟨D, hD⟩ := d.exists_extend
  exact ⟨D, fun a ha ↦ LinearMap.congr_fun hD (⟨a, ha⟩ : P)⟩

/-- The chart derivatives on differentiable slices have a rational-linear
realization on the full function algebra of formal profiles. -/
theorem exists_trialChartLinear :
    ∃ D : Fin 4 → Profiles →ₗ[ℚ] Profiles, ∀ i (a : Profiles) θ z,
      DifferentiableAt ℝ (a θ) z →
        D i a θ z = acousticFieldDeriv (trialChartDirection i) (a θ) z := by
  choose d hd using exists_chart_evaluation
  let D (i : Fin 4) : Profiles →ₗ[ℝ] Profiles :=
    LinearMap.pi fun θ ↦ (LinearMap.pi fun z ↦ d z i).comp (LinearMap.proj θ)
  exact ⟨fun i ↦ (D i).restrictScalars ℚ, fun i a θ z h ↦ hd z i (a θ) h⟩

/-- A linear realization of the actual chart derivatives on differentiable
profile slices, extended algebraically to the full profile algebra. -/
@[expose] noncomputable def trialChartLinear : Fin 4 → Profiles →ₗ[ℚ] Profiles :=
  exists_trialChartLinear.choose

/-- On a differentiable slice the linear chart realization evaluates to the
Fréchet derivative in the chart direction. -/
theorem trialChartLinear_apply (i : Fin 4) (a : Profiles) (θ : ℝ) (z : ST)
    (ha : DifferentiableAt ℝ (a θ) z) :
    trialChartLinear i a θ z = acousticFieldDeriv (trialChartDirection i) (a θ) z :=
  exists_trialChartLinear.choose_spec i a θ z ha

/-- A finite positive-degree prefix over a fixed degree-zero graph. -/
@[expose] noncomputable def trialGraphPrefix (base : ST → ℝ) {k : ℕ}
    (b : Fin k → ST → ℝ) (q : Point) : ℝ :=
  base q.1 + ∑ i : Fin k, q.2 ^ (i.val + 1) * b i q.1

/-- The prefix indexed by positive degrees gives the corresponding polynomial. -/
theorem trialGraphPrefix_eq_polynomial (u : ℕ → ST → ℝ) (k : ℕ) :
    trialGraphPrefix (u 0) (fun i : Fin k ↦ u (i.val + 1)) = trialGraphPolynomial k u := by
  funext q
  unfold trialGraphPrefix trialGraphPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ q.2 ^ (j + 1) * u (j + 1) q.1),
    sum_range_succ']
  simp only [pow_zero, one_mul, add_comm]

/-- The degree shift of an unlifted chart derivative on formal profiles. -/
@[expose] noncomputable def trialShiftedChart
    (δ : ℝ) (D : Fin 4 → Profiles →ₗ[ℚ] Profiles) (m : ℕ) (i : Fin 4) :
    Profiles →ₗ[ℚ] Profiles :=
  D i - LinearMap.mulLeft ℚ (fun _ _ ↦ (m : ℝ) * δ * (spacetimeBasisDirection i).1)

/-- The slow-wave slot of degree k acting on a profile of degree m. Its
coefficients come from the concrete normalized graph wave on the supplied
prefix, with the clock shift in each ordered profile derivative. -/
@[expose] noncomputable def graphTrialSlowWavePrefixSlot
    (α δ : ℝ) (base : ST → ℝ) (D : Fin 4 → Profiles →ₗ[ℚ] Profiles)
    (k m : ℕ) (b : Fin k → Profiles) : Profiles →ₗ[ℚ] Profiles :=
  let C := fun θ ↦ trialTaylorOperatorCoeff
    (graphTrialSlowWaveCoeffs α δ (trialGraphPrefix base (fun i ↦ b i θ))) k
  let d := trialShiftedChart δ D m
  (∑ i, ∑ j, (LinearMap.mulLeft ℚ (fun θ z ↦ (C θ).principal z i j)).comp
    ((d i).comp (d j))) +
    (∑ i, (LinearMap.mulLeft ℚ (fun θ z ↦ (C θ).first z i)).comp (d i)) +
    LinearMap.mulLeft ℚ (fun θ z ↦ (C θ).zeroth z)

/-- Install the concrete slow wave on function-valued formal profiles, using
the given unshifted chart derivations for the profile derivatives. -/
@[expose] noncomputable def TrialFormalData.withGraphTrialSlowWave {J : Type*}
    [AddCommGroup J] [Module ℚ J] (T : TrialFormalData Profiles J)
    (α δ : ℝ) (base : ST → ℝ) (D : Fin 4 → Profiles →ₗ[ℚ] Profiles) :
    TrialFormalData Profiles J :=
  { T with slowWave := graphTrialSlowWavePrefixSlot α δ base D }

/-- Install the concrete slow wave with the actual chart derivatives on
differentiable profile slices. -/
@[expose] noncomputable def TrialFormalData.withConcreteGraphTrialSlowWave {J : Type*}
    [AddCommGroup J] [Module ℚ J] (T : TrialFormalData Profiles J)
    (α δ : ℝ) (base : ST → ℝ) : TrialFormalData Profiles J :=
  T.withGraphTrialSlowWave α δ base trialChartLinear

private theorem shiftedChart_apply {δ : ℝ} {D : Fin 4 → Profiles →ₗ[ℚ] Profiles}
    {θ : ℝ} {z : ST} {a : Profiles} {m : ℕ} {i : Fin 4}
    (h : D i a θ z = acousticFieldDeriv (trialChartDirection i) (a θ) z) :
    trialShiftedChart δ D m i a θ z =
      trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) m (a θ) z := by
  change D i a θ z - ((m : ℝ) * δ * (spacetimeBasisDirection i).1) * a θ z = _
  rw [h]
  rfl

/-- The concrete formal slot realizes the full graph's slow-wave coefficient
at any cutoff containing its degree. The chart maps need to realize the
ordinary first derivatives of differentiable slices near the evaluation point. -/
theorem graphTrialSlowWavePrefixSlot_apply
    (α δ : ℝ) (D : Fin 4 → Profiles →ₗ[ℚ] Profiles)
    (b : ℕ → Profiles) (base : ST → ℝ) (a : Profiles) (θ : ℝ) (z : ST)
    (m : ℕ) {k N : ℕ} (hk : k ≤ N)
    (u : ℕ → ST → ℝ) (hbase : u 0 = base)
    (hb : ∀ j, 0 < j → j ≤ k → u j = b j θ)
    (hu : ∀ j ≤ N, ContDiffAt ℝ (k + 1 + 1 + 1 : ℕ∞ω) (u j) z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
      (trialGraphPolynomial N u) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (trialGraphPolynomial N u) (z, 0) ≠ 0)
    (ha : ContDiffAt ℝ 2 (a θ) z)
    (hD : ∀ᶠ x in 𝓝 z, ∀ i (v : Profiles), DifferentiableAt ℝ (v θ) x →
      D i v θ x = acousticFieldDeriv (trialChartDirection i) (v θ) x) :
    let C := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ (trialGraphPolynomial N u)) k
    let d := fun i ↦ trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) m
    graphTrialSlowWavePrefixSlot α δ base D k m (fun i ↦ b (i.val + 1)) a θ z =
      (∑ i, ∑ j, C.principal z i j * d i (d j (a θ)) z) +
        (∑ i, C.first z i * d i (a θ) z) + C.zeroth z * a θ z := by
  let d := fun i ↦ trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) m
  let S := trialShiftedChart δ D m
  have h₁ (i : Fin 4) : S i a θ =ᶠ[𝓝 z] d i (a θ) :=
    (hD.and (ha.eventually (by simp))).mono fun x hx ↦
      shiftedChart_apply (hx.1 i a (hx.2.differentiableAt (by simp)))
  have h₂ (i j : Fin 4) : S i (S j a) θ z = d i (d j (a θ)) z := by
    have hreg : DifferentiableAt ℝ (d j (a θ)) z :=
      ((ha.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply
        (differentiableAt_const _)).sub ((ha.differentiableAt (by simp)).const_mul _)
    have hreg' : DifferentiableAt ℝ (S j a θ) z :=
      hreg.congr_of_eventuallyEq (h₁ j)
    calc
      S i (S j a) θ z = d i (S j a θ) z :=
        shiftedChart_apply ((mem_of_mem_nhds hD) i (S j a) hreg')
      _ = d i (d j (a θ)) z := by
        have hv : S j a θ z = d j (a θ) z := mem_of_mem_nhds (h₁ j)
        simp only [d, trialDegreeField, acousticFieldDeriv, (h₁ j).fderiv_eq (𝕜 := ℝ), hv]
  have hp : trialGraphPrefix base (fun i : Fin k ↦ b (i.val + 1) θ) = trialGraphPolynomial k u := by
    rw [← trialGraphPrefix_eq_polynomial u k, hbase]
    congr 1
    funext i
    have hi := i.isLt
    exact (hb _ (by omega) (by omega : i.val + 1 ≤ k)).symm
  obtain ⟨hC₂, hC₁, hC₀⟩ :=
    trialTaylorOperatorCoeff_graphTrialSlowWave_prefix α δ u z le_rfl hk hu hs hm
  dsimp only [graphTrialSlowWavePrefixSlot]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, hp]
  have h₁z (i : Fin 4) : S i a θ z = d i (a θ) z := mem_of_mem_nhds (h₁ i)
  simp only [S, d] at h₂ h₁z
  simp only [← hC₂, ← hC₁, ← hC₀, h₂, h₁z]

/-- At a fixed oscillator angle the actual slow wave has the coefficients
given by convolution with the concrete formal slots on their own prefixes. -/
theorem trialTaylorCoeff_graphTrialSlowWave_eq_prefix_slots
    (α δ : ℝ) (D : Fin 4 → Profiles →ₗ[ℚ] Profiles)
    (b V : ℕ → Profiles) (base : ST → ℝ) (θ : ℝ) (z : ST) {n N : ℕ} (hn : n ≤ N)
    (u : ℕ → ST → ℝ) (hbase : u 0 = base)
    (hb : ∀ j, 0 < j → j ≤ n → u j = b j θ)
    (hu : ∀ j ≤ N, ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) (u j) z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
      (trialGraphPolynomial N u) (z, 0) ≠ 0)
    (hm : 0 < graphTrialMassSq δ (trialGraphPolynomial N u) (z, 0))
    (hV : ∀ j ≤ N, ContDiffAt ℝ 2 (V j θ) z)
    (hD : ∀ᶠ x in 𝓝 z, ∀ i (v : Profiles), DifferentiableAt ℝ (v θ) x →
      D i v θ x = acousticFieldDeriv (trialChartDirection i) (v θ) x) :
    trialTaylorCoeff (fun H ↦ graphTrialSlowWave α δ (trialGraphPolynomial N u)
      (trialGraphPolynomial N (fun m ↦ V m θ)) (z, H)) n =
      ∑ k ∈ range (n + 1),
        graphTrialSlowWavePrefixSlot α δ base D k (n - k) (fun i ↦ b (i.val + 1))
          (V (n - k)) θ z := by
  let ψ := trialGraphPolynomial N u
  have hψ (H : ℝ) : ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) ψ (z, H) :=
    contDiffAt_trialPolynomial_finite N u hu
  have hψ₃ (H : ℝ) : ContDiffAt ℝ 3 ψ (z, H) :=
    (hψ H).of_le (by exact_mod_cast (show 3 ≤ n + 1 + 1 + 1 by omega))
  have hv (v : ST) := contDiffAt_graphTrialVector_finite (n := 2) (hψ₃ 0) hs v
  have hmass := contDiffAt_graphTrialMassSq_finite hv
  have hslope : ContinuousAt
      (fun w ↦ 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ w) (z, 0) := by
    have hd : ContDiffAt ℝ 2 (trialClockField δ 1 (fun _ : ST ↦ (1, 0))) (z, 0) :=
      contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_snd)
    exact (contDiffAt_const.add ((hψ₃ 0).fderiv_right_succ.clm_apply hd)).continuousAt
  have hslice : ContDiffAt ℝ n (fun H : ℝ ↦ (z, H)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hNear : ∀ᶠ H : ℝ in 𝓝 0, ContDiffAt ℝ 3 ψ (z, H) ∧
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (z, H) ≠ 0 ∧
      0 < graphTrialMassSq δ ψ (z, H) ∧
      ContDiffAt ℝ 2 (trialGraphPolynomial N (fun m ↦ V m θ)) (z, H) :=
    (hslice.continuousAt.eventually
      ((hslope.eventually_ne hs).and (hmass.continuousAt.eventually_const_lt hm))).mono
      fun H h ↦ ⟨hψ₃ H, h.1, h.2, contDiffAt_trialPolynomial_finite N (fun m ↦ V m θ) hV
        (z := (z, H))⟩
  change trialTaylorCoeff (fun H ↦ graphTrialSlowWave α δ ψ
    (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * V m θ w.1) (z, H)) n = _
  rw [trialTaylorCoeff_graphTrialSlowWave_polynomial α δ ψ (fun m ↦ V m θ) z hn hV hNear
    (fun i j ↦ (contDiffAt_graphTrialSlowWaveCoeffs_principal_finite
      ((hψ 0).of_le (le_self_add.trans le_self_add)) hs hm.ne' i j).comp 0 hslice)
    (fun i ↦ (contDiffAt_graphTrialSlowWaveCoeffs_first_finite
      ((hψ 0).of_le le_self_add) hs hm.ne' i).comp 0 hslice)
    ((contDiffAt_graphTrialSlowWaveCoeffs_zeroth_finite (hψ 0) hs hm.ne').comp 0 hslice)]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hle : (k + 1 + 1 + 1 : ℕ∞ω) ≤ n + 1 + 1 + 1 := by gcongr
  exact (graphTrialSlowWavePrefixSlot_apply α δ D b base (V (n - k)) θ z (n - k)
    (hkn.trans hn) u hbase (fun j hj hjk ↦ hb j hj (hjk.trans hkn))
    (fun j hj ↦ (hu j hj).of_le hle) hs hm.ne'
    (hV _ ((Nat.sub_le _ _).trans hn)) hD).symm

/-- The actual slow term of the graph residual realizes the slow-wave field
of the installed formal data through the polynomial cutoff. -/
theorem trialTaylorCoeff_graphTrialSlowWave_eq_formal {J : Type*}
    [AddCommGroup J] [Module ℚ J] (T : TrialFormalData Profiles J)
    (α δ : ℝ) (b V : ℕ → Profiles) (base : ST → ℝ) (θ : ℝ) (z : ST) {n N : ℕ}
    (hn : n ≤ N)
    (u : ℕ → ST → ℝ) (hbase : u 0 = base)
    (hb : ∀ j, 0 < j → j ≤ n → u j = b j θ)
    (hu : ∀ j ≤ N, ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) (u j) z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
      (trialGraphPolynomial N u) (z, 0) ≠ 0)
    (hm : 0 < graphTrialMassSq δ (trialGraphPolynomial N u) (z, 0))
    (hV : ∀ j ≤ N, ContDiffAt ℝ 2 (V j θ) z) :
    trialTaylorCoeff (fun H ↦ graphTrialSlowWave α δ (trialGraphPolynomial N u)
      (trialGraphPolynomial N (fun m ↦ V m θ)) (z, H)) n =
      TrialFormalData.trialSlowCoeff (T.withConcreteGraphTrialSlowWave α δ base).slowWave b V n θ z := by
  rw [trialTaylorCoeff_graphTrialSlowWave_eq_prefix_slots α δ trialChartLinear b V base θ z
    hn u hbase hb hu hs hm hV (Eventually.of_forall fun x i a ↦ trialChartLinear_apply i a θ x)]
  simp only [TrialFormalData.trialSlowCoeff, TrialFormalData.withConcreteGraphTrialSlowWave,
    TrialFormalData.withGraphTrialSlowWave, Finset.sum_apply]

end NLW
