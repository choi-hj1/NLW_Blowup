module

public import NLW.Angular.RoundSlowProjectedBounds

import all NLW.Angular.RoundSlowCauchy
import NLW.Angular.SourceTime
import NLW.Cauchy.CompactIntegral
import NLW.Angular.MixedLaplacian
import NLW.Angular.LowTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical-area energy for the projected round slow equation -/

public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

/-- All ordered rotation words of length at most `m`, including the empty word. -/
@[expose] def roundSlowWords : ℕ → Finset (List (Fin 3 × Fin 3))
  | 0 => {[]}
  | m + 1 => {[]} ∪ Finset.univ.biUnion (fun i : Fin 3 × Fin 3 =>
      (roundSlowWords m).image (List.cons i))

/-- Membership in the energy index set is exactly the length bound. -/
@[simp] theorem mem_roundSlowWords {m : ℕ} {v : List (Fin 3 × Fin 3)} :
    v ∈ roundSlowWords m ↔ v.length ≤ m := by
  induction m generalizing v with
  | zero => simp [roundSlowWords]
  | succ m ih =>
    cases v with
    | nil => simp [roundSlowWords]
    | cons i v => simp [roundSlowWords, ih]

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance (J : ℝ) : IsFiniteMeasure (physicalSphereArea J) := by
  unfold physicalSphereArea
  exact Measure.smul_finite sphereProb ENNReal.ofReal_ne_top

private theorem area_integrable {J : ℝ} {f : Space → ℝ} (hf : Continuous f) :
    Integrable (fun x : UnitSphere => f x) (physicalSphereArea J) :=
  (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem integral_area_eq (J : ℝ) (f : UnitSphere → ℝ) :
    ∫ x, f x ∂physicalSphereArea J =
      (4 * Real.pi * J ^ 2) * ∫ x, f x ∂sphereProb := by
  rw [physicalSphereArea, integral_smul_measure, ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg J)), smul_eq_mul]

/-- The squared gradient of a commuted potential, with each unoriented rotation
counted once by taking half the sum over ordered pairs. -/
@[expose] noncomputable def roundSlowGradientSq (J : ℝ) (v : List (Fin 3 × Fin 3))
    (g : Space → ℝ) (x : Space) : ℝ :=
  (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, scaledAngularWord J (ij :: v) g x ^ 2

/-- The physical-area kinetic and gradient energy through order `m`. -/
@[expose] noncomputable def roundSlowProjectedEnergy (J : ℝ) (m : ℕ)
    (A w g : ℝ → Space → ℝ) (t : ℝ) : ℝ :=
  ∑ v ∈ roundSlowWords m, ∫ x : UnitSphere,
    A t x * scaledAngularWord J v (w t) x ^ 2 +
      roundSlowGradientSq J v (g t) x ∂physicalSphereArea J

/-- Sum of the physical-area gradient energies through order `m`. -/
@[expose] noncomputable def roundSlowProjectedGradientEnergy (J : ℝ) (m : ℕ)
    (g : Space → ℝ) : ℝ :=
  ∑ v ∈ roundSlowWords m, ∫ x : UnitSphere,
    roundSlowGradientSq J v g x ∂physicalSphereArea J

/-- A time slice of a jointly smooth round field is smooth in space. -/
theorem contDiff_roundSlow_time_slice {f : ℝ → Space → ℝ} (t : ℝ)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) : ContDiff ℝ ∞ (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private theorem smooth_time_deriv {f : ℝ → Space → ℝ} (t : ℝ)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun x => deriv (fun s => f s x) t) := by
  simpa only [iteratedDeriv_one] using
    contDiff_roundSlow_time_slice t (contDiff_uncurry_iteratedDeriv_time hf 1)

private theorem smooth_gradient_sq (J : ℝ) (v : List (Fin 3 × Fin 3))
    {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (roundSlowGradientSq J v g) :=
  contDiff_const.mul (ContDiff.sum fun ij _ => (contDiff_scaledAngularWord J (ij :: v) hg).pow 2)

/-- The exact mass commutator in the projected energy identity. -/
@[expose] noncomputable def roundSlowMassCommutator (J : ℝ) (v : List (Fin 3 × Fin 3))
    (A u : Space → ℝ) (x : Space) : ℝ :=
  scaledAngularWord J v (fun z => A z * u z) x - A x * scaledAngularWord J v u x

private theorem smooth_mass_commutator (J : ℝ) (v : List (Fin 3 × Fin 3))
    {A u : Space → ℝ} (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (roundSlowMassCommutator J v A u) :=
  (contDiff_scaledAngularWord J v (hA.mul hu)).sub (hA.mul (contDiff_scaledAngularWord J v hu))

/-- The physical-area energy derivative on a projected solution, summed over all
rotation words through order `m`. -/
theorem hasDerivAt_roundSlowProjectedEnergy {n m : ℕ} {J t : ℝ}
    {A w g : ℝ → Space → ℝ} {f : Space → ℝ}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hf : ContDiff ℝ ∞ f)
    (htw : w t ∈ roundPolynomialSpace n)
    (hp : ∀ x : UnitSphere, deriv (fun s => g s x) t = -(1 / 2 : ℝ) * w t x)
    (he : let u x := deriv (fun s => w s x) t
      ∃ h : Continuous (fun x => A t x * u x + ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) x),
        (roundPolynomialTrial n).starProjection (roundSphereL2 h) =
          (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous)) :
    HasDerivAt (roundSlowProjectedEnergy J m A w g)
      (∑ v ∈ roundSlowWords m, ∫ x : UnitSphere,
        deriv (fun s => A s x) t * scaledAngularWord J v (w t) x ^ 2 +
          2 * (scaledAngularWord J v (w t) x * (scaledAngularWord J v f x -
            roundSlowMassCommutator J v (A t) (fun z => deriv (fun s => w s z) t) x))
          ∂physicalSphereArea J) t := by
  apply HasDerivAt.fun_sum
  intro v _
  simp_rw [integral_area_eq J]
  exact (hasDerivAt_roundSlowProjected_word_energy hA hw hg hf htw hp J v he).const_mul _

/-- At positive time the derivative of the normalized energy includes the
negative gradient energy divided by time squared. -/
theorem hasDerivAt_roundSlowProjectedEnergy_div {n m : ℕ} {J t : ℝ} (ht : 0 < t)
    {A w g : ℝ → Space → ℝ} {f : Space → ℝ}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hf : ContDiff ℝ ∞ f)
    (htw : w t ∈ roundPolynomialSpace n)
    (hp : ∀ x : UnitSphere, deriv (fun s => g s x) t = -(1 / 2 : ℝ) * w t x)
    (he : let u x := deriv (fun s => w s x) t
      ∃ h : Continuous (fun x => A t x * u x + ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) x),
        (roundPolynomialTrial n).starProjection (roundSphereL2 h) =
          (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous)) :
    HasDerivAt (fun s => roundSlowProjectedEnergy J m A w g s / s)
      ((∑ v ∈ roundSlowWords m, ∫ x : UnitSphere,
        (deriv (fun s => A s x) t - A t x / t) * scaledAngularWord J v (w t) x ^ 2 +
          2 * (scaledAngularWord J v (w t) x * (scaledAngularWord J v f x -
            roundSlowMassCommutator J v (A t) (fun z => deriv (fun s => w s z) t) x))
          ∂physicalSphereArea J) / t - roundSlowProjectedGradientEnergy J m (g t) / t ^ 2) t := by
  let W (v : List (Fin 3 × Fin 3)) := scaledAngularWord J v (w t)
  let B (v : List (Fin 3 × Fin 3)) (x : Space) :=
    deriv (fun s => A s x) t * W v x ^ 2 +
      2 * (W v x * (scaledAngularWord J v f x -
        roundSlowMassCommutator J v (A t) (fun z => deriv (fun s => w s z) t) x))
  let K (v : List (Fin 3 × Fin 3)) (x : Space) := A t x * W v x ^ 2
  let G := fun v => roundSlowGradientSq J v (g t)
  have hK v : Continuous (K v) :=
    ((contDiff_roundSlow_time_slice t hA).mul ((contDiff_scaledAngularWord J v (contDiff_roundSlow_time_slice t hw)).pow 2)).continuous
  have hB v : Continuous (B v) := by
    have hW := contDiff_scaledAngularWord J v (contDiff_roundSlow_time_slice t hw)
    exact (((smooth_time_deriv t hA).mul (hW.pow 2)).add
      (contDiff_const.mul (hW.mul ((contDiff_scaledAngularWord J v hf).sub
        (smooth_mass_commutator J v (contDiff_roundSlow_time_slice t hA) (smooth_time_deriv t hw)))))).continuous
  have hsplit v : (∫ x : UnitSphere, K v x + G v x ∂physicalSphereArea J) =
      (∫ x : UnitSphere, K v x ∂physicalSphereArea J) +
      ∫ x : UnitSphere, G v x ∂physicalSphereArea J :=
    integral_add (area_integrable (hK v))
      (area_integrable (smooth_gradient_sq J v (contDiff_roundSlow_time_slice t hg)).continuous)
  have hsub v : (∫ x : UnitSphere,
        (deriv (fun s => A s x) t - A t x / t) * W v x ^ 2 +
          2 * (W v x * (scaledAngularWord J v f x -
            roundSlowMassCommutator J v (A t) (fun z => deriv (fun s => w s z) t) x))
          ∂physicalSphereArea J) =
      (∫ x : UnitSphere, B v x ∂physicalSphereArea J) -
        (∫ x : UnitSphere, K v x ∂physicalSphereArea J) / t := by
    calc
      _ = ∫ x : UnitSphere, B v x - K v x / t ∂physicalSphereArea J := by
        apply integral_congr_ae
        exact .of_forall fun x => by dsimp only [B, K]; ring
      _ = _ := by
        rw [integral_sub (area_integrable (hB v)) (area_integrable ((hK v).div_const t)),
          integral_div]
  refine ((hasDerivAt_roundSlowProjectedEnergy (m := m) hA hw hg hf htw hp he).div
    (hasDerivAt_id t) ht.ne').congr_deriv ?_
  change (((∑ v ∈ roundSlowWords m, ∫ x : UnitSphere, B v x ∂physicalSphereArea J) * t -
    roundSlowProjectedEnergy J m A w g t * 1) / t ^ 2) = _
  simp only [W] at hsub
  simp_rw [hsub]
  unfold roundSlowProjectedEnergy roundSlowProjectedGradientEnergy
  change (_ - (∑ v ∈ roundSlowWords m, ∫ x : UnitSphere,
    K v x + G v x ∂physicalSphereArea J) * 1) / _ =
      _ / _ - (∑ v ∈ roundSlowWords m, ∫ x : UnitSphere, G v x ∂physicalSphereArea J) / _
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  field_simp [ht.ne']
  ring


/-- The physical-area square norm of an ambient field restricted to the sphere. -/
@[expose] noncomputable def roundSlowAreaNorm (J : ℝ) (f : Space → ℝ) : ℝ :=
  √(∫ x : UnitSphere, f x ^ 2 ∂physicalSphereArea J)

private theorem roundSlowAreaNorm_sq (J : ℝ) (f : Space → ℝ) :
    roundSlowAreaNorm J f ^ 2 = ∫ x : UnitSphere, f x ^ 2 ∂physicalSphereArea J :=
  Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (f x))

/-- The intrinsic word norm used for the cutoff data equals its ambient
rotation norm in physical area. -/
theorem roundSlowAreaNorm_scaledAngularWord (J : ℝ) (v : List (Fin 3 × Fin 3))
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    roundSlowAreaNorm J (scaledAngularWord J v f) =
      localSquareNorm (physicalSphereArea J) univ
        (scaledSphereWord J v (fun x => f (x : Space))) := by
  rw [scaledSphereWord_restrict J v hf, localSquareNorm, Measure.restrict_univ]
  unfold roundSlowAreaNorm
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x => by simp only [Real.norm_eq_abs, sq_abs]

private theorem area_norm_nonneg (J : ℝ) (f : Space → ℝ) : 0 ≤ roundSlowAreaNorm J f :=
  Real.sqrt_nonneg _

private theorem gradient_sq_nonneg (J : ℝ) (v : List (Fin 3 × Fin 3)) (g : Space → ℝ)
    (x : Space) : 0 ≤ roundSlowGradientSq J v g x := by
  unfold roundSlowGradientSq
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun ij _ => sq_nonneg _)

/-- The gradient contribution has the sign used in the time normalization. -/
theorem roundSlowProjectedGradientEnergy_nonneg (J : ℝ) (m : ℕ) (g : Space → ℝ) :
    0 ≤ roundSlowProjectedGradientEnergy J m g :=
  Finset.sum_nonneg fun v _ => integral_nonneg fun x => gradient_sq_nonneg J v g x

/-- Positive mass gives nonnegative physical-area energy. -/
theorem roundSlowProjectedEnergy_nonneg {J t : ℝ} {m : ℕ} {A w g : ℝ → Space → ℝ}
    (hA : ∀ x : UnitSphere, 0 ≤ A t x) : 0 ≤ roundSlowProjectedEnergy J m A w g t :=
  Finset.sum_nonneg fun v _ => integral_nonneg fun x =>
    add_nonneg (mul_nonneg (hA x) (sq_nonneg _)) (gradient_sq_nonneg J v (g t) x)

/-- On a trapped slice each kinetic word is controlled by the normalized energy. -/
theorem roundSlowAreaNorm_word_le_energy {J t : ℝ} {m : ℕ} {A w g : ℝ → Space → ℝ}
    (ht : 0 < t) (hA : Continuous (A t)) (hw : ContDiff ℝ ∞ (w t))
    (hg : ContDiff ℝ ∞ (g t)) (hpos : ∀ x : UnitSphere, t / 2 ≤ A t x)
    {v : List (Fin 3 × Fin 3)} (hv : v.length ≤ m) :
    roundSlowAreaNorm J (scaledAngularWord J v (w t)) ≤
      2 * √(roundSlowProjectedEnergy J m A w g t / t) := by
  let W := scaledAngularWord J v (w t)
  let E := roundSlowProjectedEnergy J m A w g t
  have hW := (contDiff_scaledAngularWord J v hw).continuous
  have hG := (smooth_gradient_sq J v hg).continuous
  have h0 : ∀ x : UnitSphere, 0 ≤ A t x := fun x =>
    (div_nonneg ht.le (by norm_num)).trans (hpos x)
  have hE : 0 ≤ E := roundSlowProjectedEnergy_nonneg h0
  have he : (t / 2) * roundSlowAreaNorm J W ^ 2 ≤ E := by
    rw [roundSlowAreaNorm_sq, ← integral_const_mul]
    apply le_trans (b := ∫ x : UnitSphere, A t x * W x ^ 2 +
      roundSlowGradientSq J v (g t) x ∂physicalSphereArea J)
    · apply integral_mono (area_integrable (continuous_const.mul (hW.pow 2)))
        (area_integrable ((hA.mul (hW.pow 2)).add hG))
      intro x
      exact (mul_le_mul_of_nonneg_right (hpos x) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (gradient_sq_nonneg J v (g t) x))
    · unfold E roundSlowProjectedEnergy
      exact Finset.single_le_sum (f := fun p => ∫ x : UnitSphere,
        A t x * scaledAngularWord J p (w t) x ^ 2 +
          roundSlowGradientSq J p (g t) x ∂physicalSphereArea J)
        (fun p _ => integral_nonneg fun x =>
          add_nonneg (mul_nonneg (h0 x) (sq_nonneg _)) (gradient_sq_nonneg J p (g t) x))
        (mem_roundSlowWords.mpr hv)
  have hq : roundSlowAreaNorm J W ^ 2 ≤ 2 * (E / t) := by
    rw [show 2 * (E / t) = (2 * E) / t by ring]
    apply (le_div_iff₀ ht).mpr
    linarith only [he]
  apply (sq_le_sq₀ (area_norm_nonneg J W)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg (E / t)))).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg hE ht.le)]
  nlinarith only [hq, div_nonneg hE ht.le]

/-- Projection of the cutoff velocity data and zero potential perturbation
give the initial physical-area energy bound. -/
theorem exists_roundPolynomialTrial_initial_energy_le {a J B : ℝ} {m n : ℕ}
    (ha : 0 < a) (hB : 0 ≤ B) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hdata : ∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
      localSquareNorm (physicalSphereArea J) univ
        (scaledSphereWord J v (fun x => f (x : Space))) ≤ B) :
    ∃ (p : Space → ℝ) (hp : p ∈ roundPolynomialSpace n),
      (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous) =
        roundSphereL2 (contDiff_of_mem_roundPolynomialSpace hp).continuous ∧
      ∀ {A w g : ℝ → Space → ℝ}, Continuous (A a) →
        (∀ x : UnitSphere, A a x ≤ 2 * a) → w a = p → g a = (fun _ => 0) →
        √(roundSlowProjectedEnergy J m A w g a / a) ≤
          √(2 * (roundSlowWords m).card) * B := by
  obtain ⟨p, hp, he, hcontract⟩ := exists_roundPolynomialTrial_projection_physical_bounds J n hf
  refine ⟨p, hp, he, ?_⟩
  intro A w g hA hpos hw hg
  have hp' := contDiff_of_mem_roundPolynomialSpace hp
  have hgrad (v : List (Fin 3 × Fin 3)) (x : Space) :
      roundSlowGradientSq J v (g a) x = 0 := by
    simp [hg, roundSlowGradientSq, scaledAngularWord_zero]
  have hterm (v : List (Fin 3 × Fin 3)) (hv : v ∈ roundSlowWords m) :
      (∫ x : UnitSphere, A a x * scaledAngularWord J v (w a) x ^ 2 +
        roundSlowGradientSq J v (g a) x ∂physicalSphereArea J) ≤ (2 * a) * B ^ 2 := by
    rw [integral_congr_ae (.of_forall fun x : UnitSphere => by rw [hgrad, add_zero]), hw]
    let W := scaledAngularWord J v p
    have hW := (contDiff_scaledAngularWord J v hp').continuous
    have h0 : roundSlowAreaNorm J W ≤ B := by
      rw [roundSlowAreaNorm_scaledAngularWord J v hp']
      exact (hcontract v).trans (hdata v (mem_roundSlowWords.mp hv))
    calc
      _ ≤ ∫ x : UnitSphere, (2 * a) * W x ^ 2 ∂physicalSphereArea J :=
        integral_mono (area_integrable (hA.mul (hW.pow 2)))
          (area_integrable (continuous_const.mul (hW.pow 2)))
          (fun x => mul_le_mul_of_nonneg_right (hpos x) (sq_nonneg _))
      _ = (2 * a) * roundSlowAreaNorm J W ^ 2 := by rw [roundSlowAreaNorm_sq, integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (area_norm_nonneg J W) h0 _) (by positivity)
  have hE : roundSlowProjectedEnergy J m A w g a ≤
      (roundSlowWords m).card * ((2 * a) * B ^ 2) := by
    simpa only [roundSlowProjectedEnergy, Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * ((roundSlowWords m).card : ℝ))]
  apply Real.sqrt_le_sqrt
  apply (div_le_iff₀ ha).mpr
  exact hE.trans_eq (by ring)

/-- The lower-order velocity bound controls the defect of the time-normalized
mass derivative on a trapped time slice. -/
theorem abs_roundSlow_mass_deriv_sub_div_le {ε c₀ R₀ t K U : ℝ} {R : ℝ → ℝ}
    (hε : 0 < ε) (hR₀ : 1 ≤ R₀) (ht : ε ^ 2 * R₀ ≤ t)
    (hR : 1 / 2 ≤ R t) {v : ℝ} (hRd : HasDerivAt R v t)
    (hv : |v| ≤ U * ε ^ 2 / t) (hU : 0 ≤ U)
    (hA : |outgoingSlowA ε c₀ t (R t) - t| ≤
      K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀)))) :
    |deriv (fun s => outgoingSlowA ε c₀ s (R s)) t -
      outgoingSlowA ε c₀ t (R t) / t| ≤
      (4 * U + K) * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀))) / t := by
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR₀)
  have ht' := ha.trans_le ht
  have hRp : 0 < R t := by linarith only [hR]
  have hRd' : HasDerivAt (fun s => outgoingSlowA ε c₀ s (R s)) (1 - v / R t ^ 2) t := by
    convert (((hRd.inv hRp.ne').sub_const 1).add (hasDerivAt_id' t)).sub_const
      (ε ^ 2 * c₀) using 1
    · simp only [outgoingSlowA, one_div, Pi.add_apply, Pi.inv_apply]
    · ring
  have hm : |v / R t ^ 2| ≤ (4 * U) * ε ^ 2 / t := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (R t))]
    apply (div_le_iff₀ (sq_pos_of_pos hRp)).mpr
    refine hv.trans ?_
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ R t ^ 2 := pow_le_pow_left₀ (by norm_num) hR 2
    have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (4 * U) * ε ^ 2 / t by positivity)
    convert hm using 1
    ring
  have hlog : 0 ≤ Real.log (t / (ε ^ 2 * R₀)) :=
    Real.log_nonneg ((one_le_div ha).mpr ht)
  have hL : 1 ≤ 1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀)) := by
    linarith only [Real.log_nonneg hR₀, hlog]
  rw [hRd'.deriv, show 1 - v / R t ^ 2 - outgoingSlowA ε c₀ t (R t) / t =
    -(v / R t ^ 2) - (outgoingSlowA ε c₀ t (R t) - t) / t by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_div (outgoingSlowA ε c₀ t (R t) - t), abs_of_pos ht']
  apply (add_le_add hm (div_le_div_of_nonneg_right hA ht'.le)).trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ ht'.le
  have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ (4 * U) * ε ^ 2 by positivity)
  nlinarith only [hh]


local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Conversion between physical area and the probability-normalized trial space. -/
theorem roundSlowAreaNorm_eq (J : ℝ) {f : Space → ℝ} (hf : Continuous f) :
    roundSlowAreaNorm J f = √(4 * Real.pi * J ^ 2) * ‖roundSphereL2 hf‖ := by
  have hn := (real_inner_self_eq_norm_sq (roundSphereL2 hf)).symm
  rw [inner_roundSphereL2 hf hf] at hn
  unfold roundSlowAreaNorm
  rw [integral_area_eq, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * J ^ 2),
    ← Real.sqrt_sq (norm_nonneg (roundSphereL2 hf)), hn]
  simp only [pow_two]

/-- A physical-area product estimate with the second factor in the square norm. -/
theorem roundSlowAreaNorm_mul_le {J B : ℝ} {a b : Space → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hB : 0 ≤ B)
    (h : ∀ x : UnitSphere, |a x| ≤ B) :
    roundSlowAreaNorm J (fun x => a x * b x) ≤ B * roundSlowAreaNorm J b := by
  change roundSlowAreaNorm J (a * b) ≤ _
  rw [roundSlowAreaNorm_eq J (ha.mul hb), roundSlowAreaNorm_eq J hb, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (norm_roundSphereL2_mul_le ha hb hB
    (fun x => by simpa only [Real.norm_eq_abs] using h x)) (Real.sqrt_nonneg _)

private theorem area_norm_add_le (J : ℝ) {a b : Space → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    roundSlowAreaNorm J (fun x => a x + b x) ≤ roundSlowAreaNorm J a + roundSlowAreaNorm J b := by
  change roundSlowAreaNorm J (a + b) ≤ _
  rw [roundSlowAreaNorm_eq J (ha.add hb), roundSlowAreaNorm_eq J ha, roundSlowAreaNorm_eq J hb,
    roundSphereL2_add ha hb, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

private theorem area_norm_list_sum_le {ι : Type*} (J : ℝ) (l : List ι)
    (F : ι → Space → ℝ) (hF : ∀ i, Continuous (F i)) :
    (Continuous (fun x => (l.map fun i => F i x).sum)) ∧
      roundSlowAreaNorm J (fun x => (l.map fun i => F i x).sum) ≤
        (l.map fun i => roundSlowAreaNorm J (F i)).sum := by
  induction l with
  | nil =>
    exact ⟨continuous_const, by simp [roundSlowAreaNorm]⟩
  | cons i l ih =>
    exact ⟨(hF i).add ih.1, (area_norm_add_le J (hF i) ih.1).trans (add_le_add le_rfl ih.2)⟩

private theorem area_list_sum_le_length_mul {ι : Type*} (l : List ι) (f : ι → ℝ) (D : ℝ)
    (h : ∀ i ∈ l, f i ≤ D) :
    (l.map f).sum ≤ (l.length : ℝ) * D := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul, List.map_cons, List.sum_cons]
    rw [add_comm _ D]
    exact add_le_add (h i (List.mem_cons_self ..)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- For the commutator through order `m`, positive mass words up to `m-2`
are in supremum norm. Each higher mass word is in physical-area square norm,
paired with a velocity time derivative word of length at most one in supremum norm. -/
theorem roundSlowAreaNorm_massCommutator_le {J Ainf A₂ Uinf U₂ : ℝ} {m : ℕ}
    {A u : Space → ℝ} (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u)
    (hAn : 0 ≤ Ainf) (hA₂n : 0 ≤ A₂) (hUn : 0 ≤ Uinf) (hU₂n : 0 ≤ U₂)
    (hAinf : ∀ v : List (Fin 3 × Fin 3), 0 < v.length → v.length ≤ m - 2 →
      ∀ x : UnitSphere, |scaledAngularWord J v A x| ≤ Ainf)
    (hA₂ : ∀ v : List (Fin 3 × Fin 3), 0 < v.length → v.length ≤ m →
      roundSlowAreaNorm J (scaledAngularWord J v A) ≤ A₂)
    (hUinf : ∀ v : List (Fin 3 × Fin 3), v.length ≤ 1 →
      ∀ x : UnitSphere, |scaledAngularWord J v u x| ≤ Uinf)
    (hU₂ : ∀ v : List (Fin 3 × Fin 3), v.length < m →
      roundSlowAreaNorm J (scaledAngularWord J v u) ≤ U₂)
    {v : List (Fin 3 × Fin 3)} (hv : v.length ≤ m) :
    roundSlowAreaNorm J (roundSlowMassCommutator J v A u) ≤
      ((rotationCoefficientSplits v).length : ℝ) * (Ainf * U₂ + A₂ * Uinf) := by
  let l := rotationCoefficientSplits v
  let F := fun p : List (Fin 3 × Fin 3) × List (Fin 3 × Fin 3) =>
    fun x => scaledAngularWord J p.1 A x * scaledAngularWord J p.2 u x
  have hF p : Continuous (F p) := ((contDiff_scaledAngularWord J p.1 hA).mul
    (contDiff_scaledAngularWord J p.2 hu)).continuous
  have he : roundSlowMassCommutator J v A u = fun x => (l.map fun p => F p x).sum := by
    funext x
    exact scaledAngularWord_mul_sub_eq_coefficient_sum J v hA hu x
  rw [he]
  refine (area_norm_list_sum_le J l F hF).2.trans (area_list_sum_le_length_mul l _ _ ?_)
  intro p hp
  obtain ⟨hp₁, hlen, hp₂⟩ := rotationCoefficientSplits_length (v := v) hp
  have hAs := (contDiff_scaledAngularWord J p.1 hA).continuous
  have hUs := (contDiff_scaledAngularWord J p.2 hu).continuous
  by_cases hlow : p.1.length ≤ m - 2
  · exact (roundSlowAreaNorm_mul_le hAs hUs hAn (hAinf p.1 hp₁ hlow)).trans
      ((mul_le_mul_of_nonneg_left (hU₂ p.2 (hp₂.trans_le hv)) hAn).trans
        (le_add_of_nonneg_right (mul_nonneg hA₂n hUn)))
  · have hshort : p.2.length ≤ 1 := by omega
    have hcomm : F p = fun x => scaledAngularWord J p.2 u x * scaledAngularWord J p.1 A x :=
      funext fun x => mul_comm _ _
    rw [hcomm]
    exact (roundSlowAreaNorm_mul_le hUs hAs hUn (hUinf p.2 hshort)).trans
      ((mul_le_mul_of_nonneg_left (hA₂ p.1 hp₁ (by omega)) hUn).trans
        (by rw [mul_comm Uinf]; exact le_add_of_nonneg_left (mul_nonneg hAn hU₂n)))

/-- Reaction work uses a separate Leibniz estimate. Its zero coefficient word
is measured in supremum and its differentiated words use the same high and
low factor placements as the projected mass commutator. -/
theorem roundSlowAreaNorm_reaction_le {J Q₀ Qinf Q₂ Winf W₂ : ℝ} {m : ℕ}
    {Q w : Space → ℝ} (hQ : ContDiff ℝ ∞ Q) (hw : ContDiff ℝ ∞ w)
    (hQ₀ : 0 ≤ Q₀) (hQn : 0 ≤ Qinf) (hQ₂n : 0 ≤ Q₂) (hWn : 0 ≤ Winf) (hW₂n : 0 ≤ W₂)
    (hQzero : ∀ x : UnitSphere, |Q x| ≤ Q₀)
    (hQinf : ∀ v : List (Fin 3 × Fin 3), 0 < v.length → v.length ≤ m - 2 →
      ∀ x : UnitSphere, |scaledAngularWord J v Q x| ≤ Qinf)
    (hQ₂ : ∀ v : List (Fin 3 × Fin 3), 0 < v.length → v.length ≤ m →
      roundSlowAreaNorm J (scaledAngularWord J v Q) ≤ Q₂)
    (hWinf : ∀ v : List (Fin 3 × Fin 3), v.length ≤ 1 →
      ∀ x : UnitSphere, |scaledAngularWord J v w x| ≤ Winf)
    (hW₂ : ∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
      roundSlowAreaNorm J (scaledAngularWord J v w) ≤ W₂)
    {v : List (Fin 3 × Fin 3)} (hv : v.length ≤ m) :
    roundSlowAreaNorm J (scaledAngularWord J v (fun x => Q x * w x)) ≤
      Q₀ * W₂ + ((rotationCoefficientSplits v).length : ℝ) * (Qinf * W₂ + Q₂ * Winf) := by
  let C := roundSlowMassCommutator J v Q w
  let W := scaledAngularWord J v w
  have he : scaledAngularWord J v (fun x => Q x * w x) =
      fun x => Q x * W x + C x := by
    funext x
    unfold C roundSlowMassCommutator
    dsimp only [W]
    ring
  rw [he]
  have hW := (contDiff_scaledAngularWord J v hw).continuous
  exact (area_norm_add_le J (hQ.continuous.mul hW) (smooth_mass_commutator J v hQ hw).continuous).trans
    (add_le_add ((roundSlowAreaNorm_mul_le hQ.continuous hW hQ₀ hQzero).trans
      (mul_le_mul_of_nonneg_left (hW₂ v hv) hQ₀))
      (roundSlowAreaNorm_massCommutator_le hQ hw hQn hQ₂n hWn hW₂n hQinf hQ₂ hWinf
        (fun p hp => hW₂ p hp.le) hv))

private theorem area_work_le {J : ℝ} {W F : Space → ℝ}
    (hW : Continuous W) (hF : Continuous F) :
    |∫ x : UnitSphere, W x * F x ∂physicalSphereArea J| ≤
      roundSlowAreaNorm J W * roundSlowAreaNorm J F := by
  have h := abs_integral_force_work_le (μ := physicalSphereArea J) (A := fun _ => 1)
    (t := 2) (by norm_num) (.of_forall fun _ => by norm_num)
    (area_integrable hW) (area_integrable (hW.pow 2))
    (area_integrable hF) (area_integrable (hF.pow 2))
    (area_integrable (continuous_const.mul (hW.pow 2)))
  have htwo (z : ℝ) : 2 * (z / 2) = z := by ring
  simpa only [one_mul, htwo, roundSlowAreaNorm] using h

/-- The three work terms enter the normalized energy with separate constants.
The gradient term remains on the dissipative side of the inequality. -/
theorem deriv_roundSlowProjectedEnergy_le_of_area_bounds {n m : ℕ} {J t M D B F : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M)
    {A w g : ℝ → Space → ℝ} {Q S : Space → ℝ}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hQ : ContDiff ℝ ∞ Q)
    (hS : ContDiff ℝ ∞ S)
    (htw : w t ∈ roundPolynomialSpace n)
    (hp : ∀ x : UnitSphere, deriv (fun s => g s x) t = -(1 / 2 : ℝ) * w t x)
    (he : let u x := deriv (fun s => w s x) t
      ∃ h : Continuous (fun x => A t x * u x + ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) x),
        (roundPolynomialTrial n).starProjection (roundSphereL2 h) =
          (roundPolynomialTrial n).starProjection
            (roundSphereL2 (hS.add (hQ.mul (contDiff_roundSlow_time_slice t hw))).continuous))
    (hpos : ∀ x : UnitSphere, t / 2 ≤ A t x)
    (hcoef : ∀ x : UnitSphere, deriv (fun s => A s x) t - A t x / t ≤ M)
    (hcomm : ∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
      roundSlowAreaNorm J (roundSlowMassCommutator J v (A t)
        (fun x => deriv (fun s => w s x) t)) ≤ D)
    (hreact : ∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
      roundSlowAreaNorm J (scaledAngularWord J v (fun x => Q x * w t x)) ≤ B)
    (hsource : ∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
      roundSlowAreaNorm J (scaledAngularWord J v S) ≤ F) :
    let E := roundSlowProjectedEnergy J m A w g
    deriv E t - E t / t + roundSlowProjectedGradientEnergy J m (g t) / t ≤
      (roundSlowWords m).card *
        (4 * M * (E t / t) + 4 * (D + B + F) * √(E t / t)) := by
  intro E
  let q := √(E t / t)
  let u x := deriv (fun s => w s x) t
  let Md x := deriv (fun s => A s x) t - A t x / t
  let R x := Q x * w t x
  let W := fun v => scaledAngularWord J v (w t)
  let C := fun v => roundSlowMassCommutator J v (A t) u
  let f x := S x + R x
  have hf : ContDiff ℝ ∞ f := hS.add (hQ.mul (contDiff_roundSlow_time_slice t hw))
  have hR : ContDiff ℝ ∞ R := hQ.mul (contDiff_roundSlow_time_slice t hw)
  have hMd : ContDiff ℝ ∞ Md := (smooth_time_deriv t hA).sub ((contDiff_roundSlow_time_slice t hA).div_const t)
  have hE₀ : 0 ≤ E t := roundSlowProjectedEnergy_nonneg fun x =>
    (div_nonneg ht.le (by norm_num)).trans (hpos x)
  have hq₀ : 0 ≤ q := Real.sqrt_nonneg _
  have hq₂ : q ^ 2 = E t / t := Real.sq_sqrt (div_nonneg hE₀ ht.le)
  let d := ∑ v ∈ roundSlowWords m, ∫ x : UnitSphere,
    Md x * W v x ^ 2 + 2 * (W v x * (scaledAngularWord J v f x - C v x))
      ∂physicalSphereArea J
  have hnorm := hasDerivAt_roundSlowProjectedEnergy_div (m := m) ht hA hw hg hf htw hp he
  have hden := hasDerivAt_roundSlowProjectedEnergy (m := m) hA hw hg hf htw hp he
  have hder : deriv E t - E t / t + roundSlowProjectedGradientEnergy J m (g t) / t = d := by
    have heq := ((hden.div (hasDerivAt_id t) ht.ne').deriv).symm.trans hnorm.deriv
    rw [← hden.deriv] at heq
    change (deriv E t * t - E t * 1) / t ^ 2 =
      d / t - roundSlowProjectedGradientEnergy J m (g t) / t ^ 2 at heq
    field_simp [ht.ne'] at heq ⊢
    linarith only [heq]
  rw [hder]
  have hterm (v : List (Fin 3 × Fin 3)) (hv : v ∈ roundSlowWords m) :
      (∫ x : UnitSphere, Md x * W v x ^ 2 +
        2 * (W v x * (scaledAngularWord J v f x - C v x)) ∂physicalSphereArea J) ≤
      4 * M * (E t / t) + 4 * (D + B + F) * q := by
    have hvl := mem_roundSlowWords.mp hv
    let Sv := scaledAngularWord J v S
    let Rv := scaledAngularWord J v R
    have hW := (contDiff_scaledAngularWord J v (contDiff_roundSlow_time_slice t hw)).continuous
    have hC := (smooth_mass_commutator J v (contDiff_roundSlow_time_slice t hA) (smooth_time_deriv t hw)).continuous
    have hSv := (contDiff_scaledAngularWord J v hS).continuous
    have hRv := (contDiff_scaledAngularWord J v hR).continuous
    have hWb : roundSlowAreaNorm J (W v) ≤ 2 * q :=
      roundSlowAreaNorm_word_le_energy ht (contDiff_roundSlow_time_slice t hA).continuous
        (contDiff_roundSlow_time_slice t hw) (contDiff_roundSlow_time_slice t hg) hpos hvl
    have hmass : (∫ x : UnitSphere, Md x * W v x ^ 2 ∂physicalSphereArea J) ≤
        4 * M * (E t / t) := by
      calc
        _ ≤ ∫ x : UnitSphere, M * W v x ^ 2 ∂physicalSphereArea J :=
          integral_mono (area_integrable (hMd.continuous.mul (hW.pow 2)))
            (area_integrable (continuous_const.mul (hW.pow 2))) fun x =>
              mul_le_mul_of_nonneg_right (hcoef x) (sq_nonneg _)
        _ = M * roundSlowAreaNorm J (W v) ^ 2 := by rw [roundSlowAreaNorm_sq, integral_const_mul]
        _ ≤ M * (2 * q) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (area_norm_nonneg J _) hWb 2) hM
        _ = _ := by rw [mul_pow, hq₂]; ring
    have hwork {V : Space → ℝ} (hV : Continuous V) {K : ℝ}
        (hVK : roundSlowAreaNorm J V ≤ K) :
        |∫ x : UnitSphere, W v x * V x ∂physicalSphereArea J| ≤ 2 * q * K :=
      (area_work_le hW hV).trans (mul_le_mul hWb hVK (area_norm_nonneg J V)
        (mul_nonneg (by norm_num) hq₀))
    have hs := hwork hSv (K := F) (hsource v hvl)
    have hr := hwork hRv (K := B) (hreact v hvl)
    have hc := hwork hC (K := D) (hcomm v hvl)
    have hsplit :
        (∫ x : UnitSphere, Md x * W v x ^ 2 +
          2 * (W v x * (scaledAngularWord J v f x - C v x)) ∂physicalSphereArea J) =
        (∫ x : UnitSphere, Md x * W v x ^ 2 ∂physicalSphereArea J) +
        2 * ((∫ x : UnitSphere, W v x * Sv x ∂physicalSphereArea J) +
          (∫ x : UnitSphere, W v x * Rv x ∂physicalSphereArea J) -
          ∫ x : UnitSphere, W v x * C v x ∂physicalSphereArea J) := by
      have hf' : scaledAngularWord J v f = fun x => Sv x + Rv x := by
        simpa only [one_mul, f, Sv, Rv] using scaledAngularWord_add_const_mul J 1 v hS hR
      have hpt (x : UnitSphere) : Md x * W v x ^ 2 +
          2 * (W v x * (scaledAngularWord J v f x - C v x)) =
          Md x * W v x ^ 2 + 2 * (W v x * Sv x + W v x * Rv x - W v x * C v x) := by
        rw [hf']
        ring
      rw [integral_congr_ae (.of_forall hpt)]
      have hiS := area_integrable (J := J) (hW.mul hSv)
      have hiR := area_integrable (J := J) (hW.mul hRv)
      have hiC := area_integrable (J := J) (hW.mul hC)
      have hsum := integral_add (area_integrable (hMd.continuous.mul (hW.pow 2)))
        (((hiS.add hiR).sub hiC).const_mul 2)
      have hsub := integral_sub (hiS.add hiR) hiC
      have hadd := integral_add hiS hiR
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at hsum hsub hadd
      rw [hsum, integral_const_mul, hsub, hadd]
    rw [hsplit]
    linarith only [hmass, (abs_le.mp hs).2, (abs_le.mp hr).2, (abs_le.mp hc).1]
  simpa only [d, q, Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm


/-- The exact scalar differential inequality for outgoing comparison follows
from the mass defect, commutator, reaction, and cutoff estimates. The stronger
inequality retains the gradient energy on the left. -/
theorem deriv_roundSlowProjectedEnergy_le_outgoing {n m : ℕ} {J ε R₀ t M D B F : ℝ}
    (hε : 0 < ε) (hR₀ : 1 ≤ R₀) (ht : ε ^ 2 * R₀ ≤ t)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hB : 0 ≤ B)
    {A w g : ℝ → Space → ℝ} {Q S : Space → ℝ}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hQ : ContDiff ℝ ∞ Q)
    (hS : ContDiff ℝ ∞ S)
    (htw : w t ∈ roundPolynomialSpace n)
    (hp : ∀ x : UnitSphere, deriv (fun s => g s x) t = -(1 / 2 : ℝ) * w t x)
    (he : let u x := deriv (fun s => w s x) t
      ∃ h : Continuous (fun x => A t x * u x + ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) x),
        (roundPolynomialTrial n).starProjection (roundSphereL2 h) =
          (roundPolynomialTrial n).starProjection
            (roundSphereL2 (hS.add (hQ.mul (contDiff_roundSlow_time_slice t hw))).continuous))
    (hpos : ∀ x : UnitSphere, t / 2 ≤ A t x)
    (hcoef : ∀ x : UnitSphere, deriv (fun s => A s x) t - A t x / t ≤
      M * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀))) / t)
    (hcomm : ∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
      roundSlowAreaNorm J (roundSlowMassCommutator J v (A t)
        (fun x => deriv (fun s => w s x) t)) ≤
        D * ε ^ 2 / t * √(roundSlowProjectedEnergy J m A w g t / t))
    (hreact : ∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
      roundSlowAreaNorm J (scaledAngularWord J v (fun x => Q x * w t x)) ≤
        B * ε ^ 2 / t * √(roundSlowProjectedEnergy J m A w g t / t))
    (hsource : ∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
      roundSlowAreaNorm J (scaledAngularWord J v S) ≤ F) :
    let E := roundSlowProjectedEnergy J m A w g
    let C := 2 * (roundSlowWords m).card * (M + D + B)
    deriv E t + roundSlowProjectedGradientEnergy J m (g t) / t ≤
      E t / t + 2 * (C * (1 + ε ^ 2 *
        ((1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀))) / t ^ 2))) * E t +
        2 * (2 * (roundSlowWords m).card * F) * √(E t / t) := by
  intro E C
  let L := 1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀))
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR₀)
  have ht' := ha.trans_le ht
  have hL : 1 ≤ L := by
    have hlog := Real.log_nonneg ((one_le_div ha).mpr ht)
    dsimp only [L]
    linarith only [Real.log_nonneg hR₀, hlog]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hE₀ : 0 ≤ E t := roundSlowProjectedEnergy_nonneg fun x =>
    (div_nonneg ht'.le (by norm_num)).trans (hpos x)
  have hq₂ := Real.sq_sqrt (div_nonneg hE₀ ht'.le)
  have hbulk := deriv_roundSlowProjectedEnergy_le_of_area_bounds ht'
    (show 0 ≤ M * ε ^ 2 * L / t by positivity)
    hA hw hg hQ hS htw hp he hpos hcoef hcomm hreact hsource
  change deriv E t - E t / t + _ ≤ _ at hbulk
  have hbetter : M * L + D + B ≤ (M + D + B) * L := by
    nlinarith only [mul_le_mul_of_nonneg_left hL hD, mul_le_mul_of_nonneg_left hL hB]
  have hfactor := mul_le_mul_of_nonneg_right hbetter
    (show 0 ≤ 4 * (roundSlowWords m).card * ε ^ 2 * E t / t ^ 2 by positivity)
  have hrew :
      (roundSlowWords m).card * (4 * (M * ε ^ 2 * L / t) * (E t / t) +
        4 * (D * ε ^ 2 / t * √(E t / t) + B * ε ^ 2 / t * √(E t / t) + F) *
          √(E t / t)) =
      (M * L + D + B) * (4 * (roundSlowWords m).card * ε ^ 2 * E t / t ^ 2) +
        2 * (2 * (roundSlowWords m).card * F) * √(E t / t) := by
    calc
      _ = (roundSlowWords m).card * (4 * (M * ε ^ 2 * L / t) * (E t / t) +
        4 * ((D + B) * ε ^ 2 / t) * (√(E t / t)) ^ 2 + 4 * F * √(E t / t)) := by ring
      _ = _ := by rw [hq₂]; ring
  rw [hrew] at hbulk
  have hnonneg : 0 ≤ 2 * C * E t := by dsimp [C]; positivity
  change _ ≤ _ + 2 * (C * (1 + ε ^ 2 * (L / t ^ 2))) * E t + _
  have heq : 2 * (C * (1 + ε ^ 2 * (L / t ^ 2))) * E t =
      2 * C * E t + (M + D + B) * L *
        (4 * (roundSlowWords m).card * ε ^ 2 * E t / t ^ 2) := by
    dsimp only [C]
    ring
  rw [heq]
  linarith only [hbulk, hfactor, hnonneg]

/-- Energy continuity depends only on smoothness of the fields. This also
applies at a prefix endpoint where the projected equation is one-sided. -/
theorem continuous_roundSlowProjectedEnergy {m : ℕ} {J : ℝ} {A w g : ℝ → Space → ℝ}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    Continuous (roundSlowProjectedEnergy J m A w g) := by
  unfold roundSlowProjectedEnergy
  apply continuous_finsetSum
  intro v _
  let W := fun s => scaledAngularWord J v (w s)
  let G := fun s => roundSlowGradientSq J v (g s)
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := contDiff_uncurry_scaledAngularWord J v hw
  have hG : ContDiff ℝ ∞ (Function.uncurry G) :=
    contDiff_const.mul (ContDiff.sum fun ij _ =>
      (contDiff_uncurry_scaledAngularWord J (ij :: v) hg).pow 2)
  let f (s : ℝ) (x : UnitSphere) := A s x * W s x ^ 2 + G s x
  have hprob (s : ℝ) : ∫ x, f s x ∂physicalSphereArea J =
      (4 * Real.pi * J ^ 2) * ∫ x, f s x ∂sphereProb := integral_area_eq J _
  change Continuous (fun s => ∫ x, f s x ∂physicalSphereArea J)
  simp_rw [hprob]
  have hf : Continuous (Function.uncurry f) :=
    (((hA.mul (hW.pow 2)).add hG).continuous).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  exact continuous_const.mul (continuous_compact_integral (μ := sphereProb) hf)


/-- The physical-area estimate applied to each trapped prefix with the projected
cutoff trace. The time-slice coefficients, commutator, and reaction can vary
with the trial degree while their norm constants remain uniform. -/
theorem eventually_roundSlowProjectedEnergy_lt_of_area_bounds
    {R₀ ν M D B N : ℝ} {m : ℕ}
    (hR₀ : 1 ≤ R₀) (hν : 0 < ν)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hB : 0 ≤ B) (hN : 0 ≤ N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b ∈ Icc (ε ^ 2 * R₀) (3 / 2 : ℝ),
      ∀ {J : ℝ} {n : ℕ} {f S : Space → ℝ},
      ∀ (hf : ContDiff ℝ ∞ f) (hS : ContDiff ℝ ∞ S),
      (∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
        localSquareNorm (physicalSphereArea J) univ
          (scaledSphereWord J v (fun x => f (x : Space))) ≤ N * ε ^ (2 + ν)) →
      (∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
        localSquareNorm (physicalSphereArea J) univ
          (scaledSphereWord J v (fun x => S (x : Space))) ≤ N * ε ^ (2 + ν)) →
      ∃ (p : Space → ℝ) (hpol : p ∈ roundPolynomialSpace n),
        (roundPolynomialTrial n).starProjection (roundSphereL2 hf.continuous) =
          roundSphereL2 (contDiff_of_mem_roundPolynomialSpace hpol).continuous ∧
        ∀ {A w g Q : ℝ → Space → ℝ},
          ∀ (_hA : ContDiff ℝ ∞ (Function.uncurry A))
            (hw : ContDiff ℝ ∞ (Function.uncurry w))
            (_hg : ContDiff ℝ ∞ (Function.uncurry g))
            (hQ : ContDiff ℝ ∞ (Function.uncurry Q)),
          let a := ε ^ 2 * R₀
          w a = p → g a = (fun _ => 0) →
          (∀ x : UnitSphere, A a x ≤ 2 * a) →
          (∀ t ∈ Icc a b, ∀ x : UnitSphere, t / 2 ≤ A t x) →
          (∀ t ∈ Ioo a b, w t ∈ roundPolynomialSpace n) →
          (∀ t ∈ Ioo a b, ∀ x : UnitSphere,
            deriv (fun s => g s x) t = -(1 / 2 : ℝ) * w t x) →
          (∀ t ∈ Ioo a b, let u x := deriv (fun s => w s x) t
            ∃ h : Continuous (fun x => A t x * u x + ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) x),
              (roundPolynomialTrial n).starProjection (roundSphereL2 h) =
                (roundPolynomialTrial n).starProjection
                  (roundSphereL2 (hS.add ((contDiff_roundSlow_time_slice t hQ).mul
                    (contDiff_roundSlow_time_slice t hw))).continuous)) →
          (∀ t ∈ Ioo a b, ∀ x : UnitSphere, deriv (fun s => A s x) t - A t x / t ≤
            M * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) / t) →
          (∀ t ∈ Ioo a b, ∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
            roundSlowAreaNorm J (roundSlowMassCommutator J v (A t)
              (fun x => deriv (fun s => w s x) t)) ≤
              D * ε ^ 2 / t * √(roundSlowProjectedEnergy J m A w g t / t)) →
          (∀ t ∈ Ioo a b, ∀ v : List (Fin 3 × Fin 3), v.length ≤ m →
            roundSlowAreaNorm J (scaledAngularWord J v (fun x => Q t x * w t x)) ≤
              B * ε ^ 2 / t * √(roundSlowProjectedEnergy J m A w g t / t)) →
          √(roundSlowProjectedEnergy J m A w g b / b) < ε ^ (2 + ν / 2) := by
  let c : ℝ := (roundSlowWords m).card
  let C : ℝ := 2 * c * (M + D + B)
  let N' : ℝ := (√(2 * c) + 2 * c) * N
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hN' : 0 ≤ N' := by dsimp [N']; positivity
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_outgoing_slow_normalized_energy_lt hR₀ hC hN' hν] with ε hε himprove
  intro b hb J n f S hf hS hdata hcut
  have hεp : 0 < ε := hε
  let a := ε ^ 2 * R₀
  have ha : 0 < a := mul_pos (sq_pos_of_pos hεp) (zero_lt_one.trans_le hR₀)
  have hpw := Real.rpow_nonneg hεp.le (2 + ν)
  have hNε := mul_nonneg hN hpw
  obtain ⟨p, hpol, hproj, hinit⟩ :=
    exists_roundPolynomialTrial_initial_energy_le (n := n) ha hNε hf hdata
  refine ⟨p, hpol, hproj, ?_⟩
  intro A w g Q hA hw hg hQ a' hw₀ hg₀ hA₀ hpos htrial hpot he hcoef hcomm hreact
  let E := roundSlowProjectedEnergy J m A w g
  have hcut' (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ m) :
      roundSlowAreaNorm J (scaledAngularWord J v S) ≤ N * ε ^ (2 + ν) := by
    rw [roundSlowAreaNorm_scaledAngularWord J v hS]
    exact hcut v hv
  have hE₀ (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ E t :=
    roundSlowProjectedEnergy_nonneg fun x =>
      (div_nonneg (ha.trans_le ht.1).le (by norm_num)).trans (hpos t ht x)
  refine himprove b hb (E := E) (E' := deriv E)
    (continuous_roundSlowProjectedEnergy hA hw hg).continuousOn hE₀ ?_ ?_ ?_
  · intro t ht
    have hQw := (contDiff_roundSlow_time_slice t hQ).mul (contDiff_roundSlow_time_slice t hw)
    exact (hasDerivAt_roundSlowProjectedEnergy (m := m) hA hw hg (hS.add hQw)
      (htrial t ht) (hpot t ht) (he t ht)).differentiableAt.hasDerivAt
  · have hi := hinit (contDiff_roundSlow_time_slice a hA).continuous hA₀ hw₀ hg₀
    have hb' := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0 ≤ 2 * c by positivity) :
        √(2 * c) ≤ √(2 * c) + 2 * c) hNε
    exact hi.trans (hb'.trans_eq (by dsimp only [N']; ring))
  · intro t ht
    have ht' := ha.trans ht.1
    have hdiff := deriv_roundSlowProjectedEnergy_le_outgoing hεp hR₀ ht.1.le
      hM hD hB hA hw hg (contDiff_roundSlow_time_slice t hQ) hS (htrial t ht)
      (hpot t ht) (he t ht) (hpos t (Ioo_subset_Icc_self ht)) (hcoef t ht)
      (hcomm t ht) (hreact t ht) hcut'
    dsimp only at hdiff
    have hgrad := div_nonneg (roundSlowProjectedGradientEnergy_nonneg J m (g t)) ht'.le
    have hb' := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Real.sqrt_nonneg (2 * c)) :
        2 * c ≤ √(2 * c) + 2 * c) hNε
    have hb'' : 2 * c * (N * ε ^ (2 + ν)) ≤ N' * ε ^ (2 + ν) :=
      hb'.trans_eq (by dsimp only [N']; ring)
    have hsource := mul_le_mul_of_nonneg_left hb''
      (show 0 ≤ 2 * √(E t / t) by positivity)
    change deriv E t + _ ≤ E t / t + 2 * (C * _) * E t + _ at hdiff
    linarith only [hdiff, hgrad, hsource]


/-- A positive potential word through order `m+1) appears as one of the
gradient terms in the energy. -/
theorem roundSlowAreaNorm_potential_word_le_energy {J t : ℝ} {m : ℕ}
    {A w g : ℝ → Space → ℝ} (ht : 0 < t) (htmax : t ≤ 3 / 2)
    (hA : Continuous (A t)) (hw : ContDiff ℝ ∞ (w t)) (hg : ContDiff ℝ ∞ (g t))
    (hpos : ∀ x : UnitSphere, 0 ≤ A t x)
    {v : List (Fin 3 × Fin 3)} (hv : 0 < v.length) (hvm : v.length ≤ m + 1) :
    roundSlowAreaNorm J (scaledAngularWord J v (g t)) ≤
      2 * √(roundSlowProjectedEnergy J m A w g t / t) := by
  obtain ⟨i, p, rfl⟩ : ∃ i p, v = i :: p := by
    cases v with
    | nil => simp at hv
    | cons i p => exact ⟨i, p, rfl⟩
  let P := scaledAngularWord J (i :: p) (g t)
  let E := roundSlowProjectedEnergy J m A w g t
  have hE : 0 ≤ E := roundSlowProjectedEnergy_nonneg hpos
  have hterm : (1 / 2 : ℝ) * roundSlowAreaNorm J P ^ 2 ≤ E := by
    rw [roundSlowAreaNorm_sq, ← integral_const_mul]
    apply le_trans (b := ∫ x : UnitSphere, A t x * scaledAngularWord J p (w t) x ^ 2 +
      roundSlowGradientSq J p (g t) x ∂physicalSphereArea J)
    · apply integral_mono (area_integrable (continuous_const.mul
        ((contDiff_scaledAngularWord J (i :: p) hg).continuous.pow 2)))
        (area_integrable ((hA.mul ((contDiff_scaledAngularWord J p hw).continuous.pow 2)).add
          (smooth_gradient_sq J p hg).continuous))
      intro x
      have hsingle : P x ^ 2 ≤ ∑ j : Fin 3 × Fin 3, scaledAngularWord J (j :: p) (g t) x ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (scaledAngularWord J (j :: p) (g t) x))
          (Finset.mem_univ i)
      exact (mul_le_mul_of_nonneg_left hsingle (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        (le_add_of_nonneg_left (mul_nonneg (hpos x) (sq_nonneg _)))
    · unfold E roundSlowProjectedEnergy
      exact Finset.single_le_sum (f := fun q => ∫ x : UnitSphere,
        A t x * scaledAngularWord J q (w t) x ^ 2 +
          roundSlowGradientSq J q (g t) x ∂physicalSphereArea J)
        (fun q _ => integral_nonneg fun x =>
          add_nonneg (mul_nonneg (hpos x) (sq_nonneg _)) (gradient_sq_nonneg J q (g t) x))
        (mem_roundSlowWords.mpr (by simpa only [List.length_cons] using Nat.le_of_succ_le_succ hvm))
  apply (sq_le_sq₀ (area_norm_nonneg J P)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg (E / t)))).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg hE ht.le), show 2 ^ (2 : ℕ) * (E / t) = 4 * E / t by ring]
  apply (le_div_iff₀ ht).mpr
  have hmul := mul_le_mul_of_nonneg_left htmax (sq_nonneg (roundSlowAreaNorm J P))
  linarith only [hterm, hmul, hE]


/-- The reference motion and a low-order pointwise perturbation velocity
control the mass defect of the actual slow coefficient. -/
theorem abs_roundSlow_mass_deriv_sub_div_le_of_reference
    {ε c₀ R₀ t K P V U : ℝ} {r w : ℝ → ℝ} {r' w' : ℝ}
    (hε : 0 < ε) (hR₀ : 1 ≤ R₀) (ht : ε ^ 2 * R₀ ≤ t)
    (hP : 0 ≤ P) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hr : 1 / 2 ≤ r t) (hR : 1 / 2 ≤ r t + w t)
    (hrd : HasDerivAt r r' t) (hwd : HasDerivAt w w' t)
    (hrspeed : |r'| ≤ V * ε ^ 2 / t) (hwspeed : |w'| ≤ U * ε ^ 2 / t)
    (hw : |w t| ≤ P * ε ^ 2)
    (hdefect : |outgoingSlowA ε c₀ t (r t) - t| ≤
      K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀)))) :
    |deriv (fun s => outgoingSlowA ε c₀ s (r s + w s)) t -
      outgoingSlowA ε c₀ t (r t + w t) / t| ≤
      (4 * (V + U) + (K + 4 * P)) * ε ^ 2 *
        (1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀))) / t := by
  let L := 1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀))
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR₀)
  have hL : 1 ≤ L := by
    dsimp only [L]
    linarith only [Real.log_nonneg hR₀, Real.log_nonneg ((one_le_div ha).mpr ht)]
  have hrp : 0 < r t := by linarith only [hr]
  have hRp : 0 < r t + w t := by linarith only [hR]
  have hdisp : |outgoingSlowA ε c₀ t (r t + w t) - outgoingSlowA ε c₀ t (r t)| ≤
      (4 * P) * ε ^ 2 := by
    have he : outgoingSlowA ε c₀ t (r t + w t) - outgoingSlowA ε c₀ t (r t) =
        -(w t) / ((r t + w t) * r t) := by
      unfold outgoingSlowA
      field_simp [hrp.ne', hRp.ne']
      ring
    rw [he, abs_div, abs_neg, abs_of_pos (mul_pos hRp hrp)]
    apply (div_le_iff₀ (mul_pos hRp hrp)).mpr
    have hprod : (1 / 4 : ℝ) ≤ (r t + w t) * r t := by
      calc
        _ = (1 / 2 : ℝ) * (1 / 2) := by norm_num
        _ ≤ _ := mul_le_mul hR hr (by norm_num) hRp.le
    calc
      _ ≤ P * ε ^ 2 := hw
      _ = (4 * P) * ε ^ 2 * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  have hmass : |outgoingSlowA ε c₀ t (r t + w t) - t| ≤ (K + 4 * P) * ε ^ 2 * L := by
    have hd := abs_sub_le (outgoingSlowA ε c₀ t (r t + w t))
      (outgoingSlowA ε c₀ t (r t)) t
    have hmono := mul_le_mul_of_nonneg_left hL (show 0 ≤ (4 * P) * ε ^ 2 by positivity)
    have hsum := add_le_add hdisp hdefect
    change _ ≤ (4 * P) * ε ^ 2 + K * ε ^ 2 * L at hsum
    nlinarith only [hd.trans hsum, hmono]
  have hspeed : |r' + w'| ≤ (V + U) * ε ^ 2 / t := by
    exact (abs_add_le _ _).trans ((add_le_add hrspeed hwspeed).trans_eq (by ring))
  exact abs_roundSlow_mass_deriv_sub_div_le hε hR₀ ht hR (hrd.add hwd) hspeed
    (add_nonneg hV hU) hmass

end NLW
