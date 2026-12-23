module

public import NLW.Acoustic.PhaseOperator
import NLW.Scalar.Remainder
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The physical wave residual of the density-conjugated correction

The approximate wave and the correction are evaluated in Cartesian spacetime. The physical
normalization recovers the polynomial source of (2.15).
-/

public section

open Filter InnerProductSpace
open ContinuousLinearMap
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

private theorem physical_time_slice {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) : ContDiffAt ℝ 2 (u · x) t :=
  hu.comp t (contDiffAt_id.prodMk contDiffAt_const)

private theorem physical_space_slice {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) : ContDiffAt ℝ 2 (u t) x :=
  hu.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- The physical wave operator is additive on locally `C²` fields. -/
theorem wave_operator_add {u v : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x))
    (hv : ContDiffAt ℝ 2 (Function.uncurry v) (t, x)) :
    waveOperator (fun s y => u s y + v s y) t x =
      waveOperator u t x + waveOperator v t x := by
  have hut := physical_time_slice hu
  have hvt := physical_time_slice hv
  have he : deriv (fun s => u s x + v s x) =ᶠ[𝓝 t]
      fun s => deriv (u · x) s + deriv (v · x) s := by
    filter_upwards [hut.eventually (by simp), hvt.eventually (by simp)] with s hs hs'
    exact deriv_fun_add (hs.differentiableAt (by simp)) (hs'.differentiableAt (by simp))
  have hdu := (hut.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdv := (hvt.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  unfold waveOperator
  rw [he.deriv_eq, deriv_fun_add hdu hdv]
  rw [show Laplacian.laplacian (fun y => u t y + v t y) x =
      Laplacian.laplacian (u t) x + Laplacian.laplacian (v t) x from
    (physical_space_slice hu).laplacian_add (physical_space_slice hv)]
  ring

private theorem directional_deriv_differentiableAt {f : Space → ℝ} {x : Space}
    (hf : ContDiffAt ℝ 2 f x) (e : Space) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y e) x :=
  (ContinuousLinearMap.apply ℝ ℝ e).differentiableAt.comp x
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)

/-- The physical wave product rule with the Cartesian Lorentz pairing. -/
theorem wave_operator_mul {u v : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x))
    (hv : ContDiffAt ℝ 2 (Function.uncurry v) (t, x)) :
    waveOperator (fun s y => u s y * v s y) t x =
      u t x * waveOperator v t x + v t x * waveOperator u t x +
        2 * lorentzPair u v t x := by
  have hut := physical_time_slice hu
  have hvt := physical_time_slice hv
  have hux := physical_space_slice hu
  have hvx := physical_space_slice hv
  have htime : deriv (fun s => u s x * v s x) =ᶠ[𝓝 t]
      fun s => u s x * deriv (v · x) s + v s x * deriv (u · x) s := by
    filter_upwards [hut.eventually (by simp), hvt.eventually (by simp)] with s hs hs'
    rw [((hs.differentiableAt (by simp)).hasDerivAt.fun_mul
      (hs'.differentiableAt (by simp)).hasDerivAt).deriv]
    ring
  have hdu := (hut.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdv := (hvt.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hspace (e : Space) :
      (fun y => fderiv ℝ (fun z => u t z * v t z) y e) =ᶠ[𝓝 x]
      (fun y => u t y * fderiv ℝ (v t) y e + v t y * fderiv ℝ (u t) y e) := by
    filter_upwards [hux.eventually (by simp), hvx.eventually (by simp)] with y hy hy'
    rw [fderiv_fun_mul (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hdiv :
      weightedWaveDivergence (fun _ _ => 1) (fun s y => u s y * v s y) t x =
        weightedWaveDivergence u v t x + weightedWaveDivergence v u t x := by
    unfold weightedWaveDivergence
    simp only [one_mul]
    rw [htime.deriv_eq, deriv_fun_add
      (f := fun s => u s x * deriv (v · x) s) (g := fun s => v s x * deriv (u · x) s)
      ((hut.differentiableAt (by simp)).mul hdv)
      ((hvt.differentiableAt (by simp)).mul hdu)]
    have hb (i : Fin 3) :
        let e := EuclideanSpace.basisFun (Fin 3) ℝ i
        fderiv ℝ (fun y => fderiv ℝ (fun z => u t z * v t z) y e) x e =
          fderiv ℝ (fun y => u t y * fderiv ℝ (v t) y e) x e +
          fderiv ℝ (fun y => v t y * fderiv ℝ (u t) y e) x e := by
      let e := EuclideanSpace.basisFun (Fin 3) ℝ i
      change fderiv ℝ (fun y => fderiv ℝ (fun z => u t z * v t z) y e) x e = _
      rw [(hspace e).fderiv_eq, fderiv_fun_add
          (f := fun y => u t y * fderiv ℝ (v t) y e)
          (g := fun y => v t y * fderiv ℝ (u t) y e)
          ((hux.differentiableAt (by simp)).mul
          (directional_deriv_differentiableAt hvx _))
          ((hvx.differentiableAt (by simp)).mul (directional_deriv_differentiableAt hux _)),
        add_apply]
    rw [Finset.sum_congr rfl (fun i _ => hb i), Finset.sum_add_distrib]
    ring
  have huv : ContDiffAt ℝ 2 (Function.uncurry (fun s y => u s y * v s y)) (t, x) :=
    hu.mul hv
  rw [weighted_wave_divergence_eq
      (show DifferentiableAt ℝ (Function.uncurry (fun (_ : ℝ) (_ : Space) => (1 : ℝ)))
        (t, x) from differentiableAt_const (c := 1)) huv,
    weighted_wave_divergence_eq (hu.differentiableAt (by simp)) hv,
    weighted_wave_divergence_eq (hv.differentiableAt (by simp)) hu] at hdiv
  have hconst : lorentzPair (fun _ _ => 1) (fun s y => u s y * v s y) t x = 0 := by
    simp only [lorentzPair, deriv_const, zero_mul, gradient, fderiv_const_apply,
      map_zero, inner_zero_left, sub_zero]
  have hsymm : lorentzPair v u t x = lorentzPair u v t x := by
    unfold lorentzPair
    rw [mul_comm, real_inner_comm]
  rw [hconst, one_mul, add_zero, hsymm] at hdiv
  rw [hdiv]
  ring

/-- The physical amplitude of the correction, `D = A σ⁻¹ᐟ²`. -/
@[expose] noncomputable def physicalCorrectionAmplitude (A σ : ℝ → Space → ℝ)
    (t : ℝ) (x : Space) : ℝ :=
  A t x * σ t x ^ (-(1 / 2) : ℝ)

/-- The correction amplitude is locally twice continuously differentiable at positive density. -/
theorem contDiffAt_physical_correction_amplitude {A σ : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hA : ContDiffAt ℝ 2 (Function.uncurry A) (t, x))
    (hσ : ContDiffAt ℝ 2 (Function.uncurry σ) (t, x)) (hσpos : 0 < σ t x) :
    ContDiffAt ℝ 2 (Function.uncurry (physicalCorrectionAmplitude A σ)) (t, x) := by
  have hpow : ContDiffAt ℝ 2 (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) (σ t x) :=
    Real.contDiffAt_rpow_const_of_ne hσpos.ne'
  have hcomp := hpow.comp (t, x) hσ
  exact hA.mul hcomp

/-- The physical representative of the density-conjugated linearization
`σ¹ᐟ² ℒ_tr σ⁻¹ᐟ²`, with the local value of the mass supplied as `m`. -/
@[expose] noncomputable def physicalConjugatedLinearized (p : ℕ) (m : ℝ)
    (A σ V q : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  let D := physicalCorrectionAmplitude A σ
  (D t x * waveOperator q t x + q t x * waveOperator D t x + 2 * lorentzPair D q t x +
    (p : ℝ) * (A t x * V t x) ^ (p - 1) * (D t x * q t x)) /
      (m ^ 2 * D t x)

/-- The conjugated differential expression applies the physical linearization to
the correction field `D q` and divides by `m² D`. -/
theorem physical_conjugated_linearized_eq_wave {p : ℕ} {m : ℝ}
    {A σ V q : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hA : ContDiffAt ℝ 2 (Function.uncurry A) (t, x))
    (hσ : ContDiffAt ℝ 2 (Function.uncurry σ) (t, x)) (hσpos : 0 < σ t x)
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (t, x)) :
    let D := physicalCorrectionAmplitude A σ
    physicalConjugatedLinearized p m A σ V q t x =
      (waveOperator (fun s y => D s y * q s y) t x +
        (p : ℝ) * (A t x * V t x) ^ (p - 1) * (D t x * q t x)) / (m ^ 2 * D t x) := by
  simp only [physicalConjugatedLinearized,
    wave_operator_mul (contDiffAt_physical_correction_amplitude hA hσ hσpos) hq]

/-- The physical linearization on `D q` is multiplied by the paper's normalizing factor `σ¹ᐟ² / (m²
A)`. -/
theorem physical_conjugated_linearized_eq_density {p : ℕ} {m : ℝ}
    {A σ V q : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hm : 0 < m) (hApos : 0 < A t x) (hσpos : 0 < σ t x)
    (hA : ContDiffAt ℝ 2 (Function.uncurry A) (t, x))
    (hσ : ContDiffAt ℝ 2 (Function.uncurry σ) (t, x))
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (t, x)) :
    let D := physicalCorrectionAmplitude A σ
    physicalConjugatedLinearized p m A σ V q t x =
      (σ t x ^ (1 / 2 : ℝ) / (m ^ 2 * A t x)) *
        (waveOperator (fun s y => D s y * q s y) t x +
          (p : ℝ) * (A t x * V t x) ^ (p - 1) * (D t x * q t x)) := by
  dsimp only
  rw [physical_conjugated_linearized_eq_wave hA hσ hσpos hq]
  have hroot : σ t x ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hσpos _).ne'
  have hnorm : (m ^ 2 * physicalCorrectionAmplitude A σ t x)⁻¹ =
      σ t x ^ (1 / 2 : ℝ) / (m ^ 2 * A t x) := by
    rw [physicalCorrectionAmplitude, Real.rpow_neg hσpos.le]
    field_simp [hm.ne', hApos.ne', hroot]
  rw [div_eq_mul_inv, hnorm, mul_comm]

/-- The normalized trial error `ℰ` of the trial field `A V`. -/
@[expose] noncomputable def physicalTrialError (p : ℕ) (m H : ℝ) (A V : ℝ → Space → ℝ)
    (t : ℝ) (x : Space) : ℝ :=
  H ^ 2 / (m ^ 2 * A t x) *
    (waveOperator (fun s y => A s y * V s y) t x + (A t x * V t x) ^ p)

/-- The positive-signed nonlinear remainder on the residual side. In the equation
for the correction it is subtracted from the trial source. -/
@[expose] noncomputable def physicalNonlinearRemainder (p : ℕ) (H σ V q : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 p,
    (H ^ 2)⁻¹ * ((p.choose j : ℝ) * σ ^ ((1 - (j : ℝ)) / 2) * V ^ (p - j)) * q ^ j

/-- The finite nonlinear remainder equals the conjugated power with its constant
and linear terms removed. -/
theorem physical_nonlinear_remainder_eq {p : ℕ} (hp : 2 ≤ p) {σ : ℝ} (hσ : 0 < σ)
    (H V q : ℝ) :
    physicalNonlinearRemainder p H σ V q =
      (H ^ 2)⁻¹ * (σ ^ (1 / 2 : ℝ) *
        ((V + q / σ ^ (1 / 2 : ℝ)) ^ p - V ^ p -
          (p : ℝ) * V ^ (p - 1) * (q / σ ^ (1 / 2 : ℝ)))) := by
  rw [density_binomial_remainder V q hσ hp, Finset.mul_sum]
  simp only [physicalNonlinearRemainder, mul_assoc]


/-- The source `ℛ = -σ¹ᐟ² H⁻² ℰ` in (2.15), where `H` is `h` in the paper. -/
@[expose] noncomputable def physicalTrialSource (p : ℕ) (m H : ℝ)
    (A σ V : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  -(σ t x ^ (1 / 2 : ℝ) * (H ^ 2)⁻¹ * physicalTrialError p m H A V t x)

/-- The exact physical residual for `u = A V + D q`. Dividing by `m² D` gives the conjugated linear
term, the negative of the source `ℛ`, and the finite polynomial remainder of (2.15). -/
theorem physical_wave_residual_eq {p : ℕ} {m H : ℝ} {A σ V q : ℝ → Space → ℝ}
    {t : ℝ} {x : Space} (hp : 2 ≤ p) (hm : 0 < m) (hH : 0 < H)
    (hApos : 0 < A t x) (hσpos : 0 < σ t x) (hApow : A t x ^ (p - 1) = m ^ 2 / H ^ 2)
    (hA : ContDiffAt ℝ 2 (Function.uncurry A) (t, x))
    (hσ : ContDiffAt ℝ 2 (Function.uncurry σ) (t, x))
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (t, x))
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (t, x)) :
    let D := physicalCorrectionAmplitude A σ
    let u := fun s y => A s y * V s y + D s y * q s y
    waveOperator u t x + u t x ^ p =
      (m ^ 2 * D t x) * (physicalConjugatedLinearized p m A σ V q t x -
        physicalTrialSource p m H A σ V t x +
        physicalNonlinearRemainder p H (σ t x) (V t x) (q t x)) := by
  dsimp only
  let D := physicalCorrectionAmplitude A σ
  let S := σ t x ^ (1 / 2 : ℝ)
  let av := A t x
  let v := V t x
  let w := q t x
  have hS : 0 < S := Real.rpow_pos_of_pos hσpos _
  have hd : D t x = av * S⁻¹ := by
    change av * σ t x ^ (-(1 / 2) : ℝ) = av * S⁻¹
    rw [Real.rpow_neg hσpos.le]
  have hnormalizer : m ^ 2 * D t x ≠ 0 :=
    (mul_pos (pow_pos hm _) (mul_pos hApos (Real.rpow_pos_of_pos hσpos _))).ne'
  have hAp : av ^ p = av * (m ^ 2 / H ^ 2) := by
    rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_succ', hApow]
  have hnonlinear :
      m ^ 2 * D t x * physicalNonlinearRemainder p H (σ t x) v w =
        (av * v + D t x * w) ^ p - (av * v) ^ p -
          (p : ℝ) * (av * v) ^ (p - 1) * (D t x * w) := by
    rw [physical_nonlinear_remainder_eq hp hσpos, hd]
    change m ^ 2 * (av * S⁻¹) * ((H ^ 2)⁻¹ * (S *
        ((v + w / S) ^ p - v ^ p - (p : ℝ) * v ^ (p - 1) * (w / S)))) = _
    have hfactor : m ^ 2 * (av * S⁻¹) * ((H ^ 2)⁻¹ * S) = av ^ p := by
      rw [hAp]
      field_simp [hS.ne', hH.ne']
    have hsum : av * v + av * S⁻¹ * w = av * (v + w / S) := by
      rw [div_eq_mul_inv]
      ring
    rw [← mul_assoc ((H ^ 2)⁻¹) S, ← mul_assoc, hfactor, hsum, mul_pow, mul_pow, mul_pow]
    have hp_split : av ^ (p - 1) * av = av ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ p by omega)]
    rw [div_eq_mul_inv, ← hp_split]
    ring
  have htrial :
      m ^ 2 * D t x * physicalTrialSource p m H A σ V t x =
        -(waveOperator (fun s y => A s y * V s y) t x + (av * v) ^ p) := by
    unfold physicalTrialSource physicalTrialError
    rw [hd]
    change m ^ 2 * (av * S⁻¹) *
      (-(S * (H ^ 2)⁻¹ * (H ^ 2 / (m ^ 2 * av) *
        (waveOperator (fun s y => A s y * V s y) t x + (av * v) ^ p)))) = _
    have hav_ne : av ≠ 0 := hApos.ne'
    field_simp [hm.ne', hav_ne, hH.ne', hS.ne']
  have hlinear :
      m ^ 2 * D t x * physicalConjugatedLinearized p m A σ V q t x =
        waveOperator (fun s y => D s y * q s y) t x +
          (p : ℝ) * (av * v) ^ (p - 1) * (D t x * w) := by
    rw [physical_conjugated_linearized_eq_wave hA hσ hσpos hq]
    exact mul_div_cancel₀ _ hnormalizer
  have hav : ContDiffAt ℝ 2 (Function.uncurry (fun s y => A s y * V s y)) (t, x) :=
    hA.mul hV
  have hdq : ContDiffAt ℝ 2 (Function.uncurry (fun s y => D s y * q s y)) (t, x) :=
    (contDiffAt_physical_correction_amplitude hA hσ hσpos).mul hq
  change waveOperator (fun s y => A s y * V s y + D s y * q s y) t x +
    (av * v + D t x * w) ^ p = _
  rw [wave_operator_add hav hdq, mul_add, mul_sub, hlinear, htrial, hnonlinear]
  ring

/-- The normalized correction equation and the physical nonlinear wave equation
are equivalent at each point of positive mass, scale, amplitude and density. -/
theorem physical_wave_eq_zero_iff {p : ℕ} {m H : ℝ} {A σ V q : ℝ → Space → ℝ}
    {t : ℝ} {x : Space} (hp : 2 ≤ p) (hm : 0 < m) (hH : 0 < H)
    (hApos : 0 < A t x) (hσpos : 0 < σ t x) (hApow : A t x ^ (p - 1) = m ^ 2 / H ^ 2)
    (hA : ContDiffAt ℝ 2 (Function.uncurry A) (t, x))
    (hσ : ContDiffAt ℝ 2 (Function.uncurry σ) (t, x))
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (t, x))
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (t, x)) :
    let D := physicalCorrectionAmplitude A σ
    let u := fun s y => A s y * V s y + D s y * q s y
    waveOperator u t x + u t x ^ p = 0 ↔
      physicalConjugatedLinearized p m A σ V q t x =
        physicalTrialSource p m H A σ V t x -
          physicalNonlinearRemainder p H (σ t x) (V t x) (q t x) := by
  dsimp only
  rw [physical_wave_residual_eq hp hm hH hApos hσpos hApow hA hσ hV hq]
  have hd : 0 < physicalCorrectionAmplitude A σ t x :=
    mul_pos hApos (Real.rpow_pos_of_pos hσpos _)
  rw [mul_eq_zero, or_iff_right (mul_pos (pow_pos hm _) hd).ne']
  rw [sub_add_eq_add_sub, sub_eq_zero, eq_sub_iff_add_eq]

end NLW

end
