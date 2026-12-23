module

public import NLW.Angular.InwardNormalCorrector
public import NLW.Angular.CircleDecay

import NLW.Angular.CircleReconstruction
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier estimates for the normalized inward tilt

Fixed-period integration commutes with slow differentiation. Integration by
parts in the two angular variables gives the weighted coefficient estimates
used to take the temporal primitive.
-/

public section

open Set MeasureTheory
open scoped ContDiff ComplexConjugate Interval

namespace NLW

local notation "T₂" => (2 * Real.pi)
local notation "I₂" => (Icc (0 : ℝ) T₂)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem circle_coeff_eq_unit_integral (g : ℝ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos g k =
      ∫ t in (0 : ℝ)..1, AddCircle.fourier (-k) ((t * T₂ : ℝ) : AddCircle T₂) * g (t * T₂) := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [sub_zero, smul_eq_mul, one_div]
  have h := intervalIntegral.integral_comp_mul_right
    (fun t ↦ AddCircle.fourier (-k) (t : AddCircle T₂) * g t)
    (a := 0) (b := 1) Real.two_pi_pos.ne'
  simpa only [AddCircle.fourier_coe_apply, sub_zero, zero_mul, one_mul] using h.symm

private theorem smooth_joint_slice_jet {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : E × A → ℂ} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : E × A ↦ iteratedFDeriv ℝ n (fun y ↦ F (y, p.2)) p.1) := by
  let J := ContinuousLinearMap.inl ℝ E A
  have hj (p : E × A) : iteratedFDeriv ℝ n (fun y ↦ F (y, p.2)) p.1 =
      (iteratedFDeriv ℝ n F p).compContinuousLinearMap (fun _ ↦ J) := by
    have hh : ContDiff ℝ n (F ∘ (· + (0, p.2))) :=
      (hF.of_le (by simp)).comp (by fun_prop)
    rw [show (fun y ↦ F (y, p.2)) = ((F ∘ (· + (0, p.2))) ∘ J) from
      funext fun y ↦ by simp [J, Function.comp_def] ]
    rw [J.iteratedFDeriv_comp_right hh p.1 le_rfl]
    simp only [Function.comp_def, iteratedFDeriv_comp_add_right]
    simp [J]
  simp_rw [hj]
  let L : ((E × A) [×n]→L[ℝ] ℂ) →L[ℝ] (E [×n]→L[ℝ] ℂ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ J)
  exact L.contDiff.comp (hF.iteratedFDeriv_right (by simp))

private theorem smooth_slice_jet {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : E × A → ℂ} (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : E) :
    ContDiff ℝ ∞ (fun t ↦ iteratedFDeriv ℝ n (fun y ↦ F (y, t)) x) :=
  (smooth_joint_slice_jet hF n).comp (contDiff_const.prodMk contDiff_id)

private theorem smooth_circle_kernel (k : ℤ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ AddCircle.fourier (-k) ((t * T₂ : ℝ) : AddCircle T₂)) := by
  simp_rw [AddCircle.fourier_coe_apply]
  have h : ContDiff ℝ ∞ (fun t : ℝ ↦ ((t * T₂ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.mul (contDiff_const (c := T₂)))
  fun_prop

private theorem smooth_circle_coeff {F : E × ℝ → ℂ}
    (hF : ContDiff ℝ ∞ F) (k : ℤ) :
    ContDiff ℝ ∞ (fun x ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ F (x, t)) k) := by
  simp_rw [circle_coeff_eq_unit_integral]
  apply contDiffOn_univ.mp
  apply contDiffOn_unit_intervalIntegral convex_univ uniqueDiffOn_univ
  apply ContDiff.contDiffOn
  change ContDiff ℝ ∞ (fun p : E × ℝ ↦
    AddCircle.fourier (-k) ((p.2 * T₂ : ℝ) : AddCircle T₂) * F (p.1, p.2 * T₂))
  exact ((smooth_circle_kernel k).comp contDiff_snd).mul (hF.comp (by fun_prop))

private theorem iteratedFDeriv_circle_coeff_apply {F : E × ℝ → ℂ}
    (hF : ContDiff ℝ ∞ F) (k : ℤ) (n : ℕ) (x : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun y ↦
      AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ F (y, t)) k) x v =
      AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun t ↦ iteratedFDeriv ℝ n (fun y ↦ F (y, t)) x v) k := by
  let G (y : E) (t : ℝ) :=
    AddCircle.fourier (-k) ((t * T₂ : ℝ) : AddCircle T₂) * F (y, t * T₂)
  have hG : ContDiff ℝ ∞ (Function.uncurry G) := by
    dsimp only [Function.uncurry, G]
    exact ((smooth_circle_kernel k).comp contDiff_snd).mul (hF.comp (by fun_prop))
  have heq := iteratedFDerivWithin_unit_intervalIntegral (F := G)
    convex_univ uniqueDiffOn_univ hG.contDiffOn n (mem_univ x)
  simp only [iteratedFDerivWithin_univ] at heq
  simp_rw [circle_coeff_eq_unit_integral]
  change iteratedFDeriv ℝ n (fun y ↦ ∫ t in (0 : ℝ)..1, G y t) x v = _
  rw [heq]
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) ℂ v
  change L (∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ n (G · t) x) = _
  have hi : IntervalIntegrable (fun t ↦ iteratedFDeriv ℝ n (G · t) x) volume 0 1 :=
    (smooth_slice_jet hG n x).continuous.intervalIntegrable 0 1
  rw [← L.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro t _
  change iteratedFDeriv ℝ n (fun y ↦
    AddCircle.fourier (-k) ((t * T₂ : ℝ) : AddCircle T₂) • F (y, t * T₂)) x v = _
  have hs : ContDiffAt ℝ n (fun y : E ↦ F (y, t * T₂)) x :=
    ((hF.of_le (by simp)).comp (by fun_prop)).contDiffAt
  rw [iteratedFDeriv_const_smul_apply' hs,
    smul_apply, smul_eq_mul]

/-- Normalized Fourier coefficients of a function of two lifted torus angles. -/
@[expose] noncomputable def torusTiltCoeff (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  AddCircle.fourierCoeffOn Real.two_pi_pos
    (fun s ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ f (s, t)) k.2) k.1

/-- Fourier analysis of a jointly smooth family gives smooth scalar coefficient functions. -/
theorem contDiff_torusTiltCoeff {F : E × (ℝ × ℝ) → ℂ}
    (hF : ContDiff ℝ ∞ F) (k : ℤ × ℤ) :
    ContDiff ℝ ∞ (fun x ↦ torusTiltCoeff (fun θ ↦ F (x, θ)) k) := by
  exact smooth_circle_coeff (F := fun p : E × ℝ ↦
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ F (p.1, p.2, t)) k.2)
    (smooth_circle_coeff (F := fun p : (E × ℝ) × ℝ ↦ F (p.1.1, p.1.2, p.2))
      (hF.comp (by fun_prop)) k.2) k.1

/-- Every evaluated slow Fréchet derivative is the Fourier coefficient of the
corresponding differentiated torus function. -/
theorem iteratedFDeriv_torusTiltCoeff_apply {F : E × (ℝ × ℝ) → ℂ}
    (hF : ContDiff ℝ ∞ F) (k : ℤ × ℤ) (n : ℕ) (x : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun y ↦ torusTiltCoeff (fun θ ↦ F (y, θ)) k) x v =
      torusTiltCoeff (fun θ ↦ iteratedFDeriv ℝ n (fun y ↦ F (y, θ)) x v) k := by
  let G (p : (E × ℝ) × ℝ) := F (p.1.1, p.1.2, p.2)
  have hG : ContDiff ℝ ∞ G := hF.comp (by fun_prop)
  have houter := iteratedFDeriv_circle_coeff_apply (F := fun p : E × ℝ ↦
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ G (p, t)) k.2)
    (smooth_circle_coeff hG k.2) k.1 n x v
  unfold torusTiltCoeff
  rw [houter]
  congr 1
  funext s
  exact iteratedFDeriv_circle_coeff_apply (F := fun p : E × ℝ ↦ F (p.1, s, p.2))
    (hF.comp (by fun_prop)) k.2 n x v

private theorem iteratedDeriv_inner_circle {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (k : ℤ) (r : ℕ) (s : ℝ) :
    iteratedDeriv r (fun x ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun y ↦ f (x, y)) k) s =
      AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun y ↦ iteratedDeriv r (fun x ↦ f (x, y)) s) k := by
  simpa only [iteratedDeriv_eq_iteratedFDeriv] using
    iteratedFDeriv_circle_coeff_apply hf k r s (fun _ ↦ 1)

/-- Mixed angular jets of a smooth lifted torus function. -/
@[expose] noncomputable def torusTiltAngularJet (r s : ℕ) (f : ℝ × ℝ → ℂ) (θ : ℝ × ℝ) : ℂ :=
  iteratedDeriv s (fun t ↦ iteratedDeriv r (fun u ↦ f (u, t)) θ.1) θ.2

/-- Bounds on four angular jets, with each angle differentiated either zero or
j times, give a coefficient bound with a polynomial weight in both frequencies. -/
theorem weighted_torusTiltCoeff_le {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp₁ : ∀ t, Function.Periodic (fun s ↦ f (s, t)) T₂)
    (hp₂ : ∀ s, Function.Periodic (fun t ↦ f (s, t)) T₂)
    (j : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ r ∈ ({0, j} : Set ℕ), ∀ u ∈ ({0, j} : Set ℕ),
      ∀ θ ∈ I₂ ×ˢ I₂, ‖torusTiltAngularJet r u f θ‖ ≤ M) (k : ℤ × ℤ) :
    ((1 + |(k.1 : ℝ)|) * (1 + |(k.2 : ℝ)|)) ^ j * ‖torusTiltCoeff f k‖ ≤
      (2 : ℝ) ^ j * ((2 : ℝ) ^ j * M) := by
  let w := (1 + |(k.2 : ℝ)|) ^ j
  have hw : 0 < w := by dsimp [w]; positivity
  have hc : T₂ / Real.pi = 2 := mul_div_cancel_right₀ _ Real.pi_ne_zero
  have hmax (B : ℝ) (hB : 0 ≤ B) : max B ((T₂ / Real.pi) ^ j * B) = 2 ^ j * B := by
    rw [hc, max_eq_right]
    exact le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num))
  let g (x : ℝ) := AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ f (x, t)) k.2
  have hg : ContDiff ℝ j g := (smooth_circle_coeff hf k.2).of_le (by simp)
  have hgp : Function.Periodic g T₂ := fun x ↦
    congrArg (fun a ↦ AddCircle.fourierCoeffOn Real.two_pi_pos a k.2) (funext fun t ↦ hp₁ t x)
  have hinner (r : ℕ) (hr : r ∈ ({0, j} : Set ℕ)) (x : ℝ) (hx : x ∈ I₂) :
      ‖iteratedDeriv r g x‖ ≤ (2 ^ j * M) / w := by
    apply (le_div_iff₀ hw).2
    change ‖iteratedDeriv r _ x‖ * _ ≤ _
    rw [mul_comm, iteratedDeriv_inner_circle hf, ← hmax M hM]
    have hs : ContDiff ℝ j (fun t ↦ iteratedDeriv r (fun u ↦ f (u, t)) x) := by
      simp_rw [iteratedDeriv_eq_iteratedFDeriv]
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ ℝ) ℂ (fun _ ↦ 1)).contDiff.comp
        (smooth_slice_jet hf r x)).of_le (by simp)
    have hp : Function.Periodic (fun t ↦ iteratedDeriv r (fun u ↦ f (u, t)) x) T₂ := fun t ↦
      congrArg (fun a ↦ iteratedDeriv r a x) (funext fun s ↦ hp₂ s t)
    exact one_add_abs_pow_mul_norm_fourierCoeffOn_le Real.two_pi_pos hp j hs
      (fun t ht ↦ by simpa only [torusTiltAngularJet, iteratedDeriv_zero] using hb r hr 0 (Or.inl rfl) (x, t) ⟨hx, ht⟩)
      (fun t ht ↦ hb r hr j (Or.inr rfl) (x, t) ⟨hx, ht⟩) k.2
  have hout := one_add_abs_pow_mul_norm_fourierCoeffOn_le Real.two_pi_pos hgp j hg
    (fun x hx ↦ by simpa only [iteratedDeriv_zero] using hinner 0 (Or.inl rfl) x hx)
    (hinner j (Or.inr rfl)) k.1
  rw [hmax _ (div_nonneg (mul_nonneg (by positivity) hM) hw.le)] at hout
  rw [torusTiltCoeff, mul_pow, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hout hw.le).trans_eq (by
    rw [← mul_div_assoc, div_mul_cancel₀ _ hw.ne'])

/-- Insert a two-angle coefficient family in the zero axial label of the wave lattice. -/
@[expose] noncomputable def torusTiltLatticeCoeff (f : ℝ × ℝ → ℂ) (q : WaveLattice) : ℂ :=
  if q.2 = 0 then torusTiltCoeff f q.1 else 0

private theorem lattice_weight_torus_le (k : ℤ × ℤ) :
    latticeWeight (k, 0) ≤ 2 * ((1 + |(k.1 : ℝ)|) * (1 + |(k.2 : ℝ)|)) := by
  simp only [latticeWeight, quadHeight, Prod.fst_zero, Prod.snd_zero, Int.cast_zero,
    abs_zero, mul_zero, add_zero]
  have h := mul_nonneg (abs_nonneg (k.1 : ℝ)) (abs_nonneg (k.2 : ℝ))
  nlinarith only [h, abs_nonneg (k.1 : ℝ)]

/-- The lattice coefficients are smooth in the parameters at every axial label. -/
theorem contDiff_torusTiltLatticeCoeff {F : E × (ℝ × ℝ) → ℂ}
    (hF : ContDiff ℝ ∞ F) (q : WaveLattice) :
    ContDiff ℝ ∞ (fun x ↦ torusTiltLatticeCoeff (fun θ ↦ F (x, θ)) q) := by
  by_cases hq : q.2 = 0
  · simpa only [torusTiltLatticeCoeff, ite_eq_left hq] using contDiff_torusTiltCoeff hF q.1
  · simpa only [torusTiltLatticeCoeff, ite_eq_right hq] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ (0 : ℂ)))

/-- The lattice norm of the n-th parameter derivative is bounded using only
mixed derivatives of the smooth periodic tilt on one angular period. -/
theorem weighted_iteratedFDeriv_torusTiltLatticeCoeff_le {F : E × (ℝ × ℝ) → ℂ}
    (hF : ContDiff ℝ ∞ F)
    (hp₁ : ∀ x t, Function.Periodic (fun s ↦ F (x, s, t)) T₂)
    (hp₂ : ∀ x s, Function.Periodic (fun t ↦ F (x, s, t)) T₂)
    (n j : ℕ) (x : E) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ r ∈ ({0, j} : Set ℕ), ∀ u ∈ ({0, j} : Set ℕ),
      ∀ θ ∈ I₂ ×ˢ I₂, ∀ v : Fin n → E,
        ‖torusTiltAngularJet r u
          (fun α ↦ iteratedFDeriv ℝ n (fun y ↦ F (y, α)) x v) θ‖ ≤
          M * ∏ i, ‖v i‖) (q : WaveLattice) :
    latticeWeight q ^ j *
      ‖iteratedFDeriv ℝ n (fun y ↦ torusTiltLatticeCoeff (fun θ ↦ F (y, θ)) q) x‖ ≤
      (2 : ℝ) ^ j * ((2 : ℝ) ^ j * ((2 : ℝ) ^ j * M)) := by
  obtain ⟨k, l⟩ := q
  by_cases hl : l = 0
  · subst l
    simp only [torusTiltLatticeCoeff, ite_true]
    have hw := pow_pos (zero_lt_one.trans_le (one_le_lattice_weight (k, 0))) j
    let C := (2 : ℝ) ^ j * ((2 : ℝ) ^ j * ((2 : ℝ) ^ j * M))
    change _ ≤ C
    rw [mul_comm, ← le_div_iff₀ hw]
    apply ContinuousMultilinearMap.opNorm_le_bound (div_nonneg (by dsimp [C]; positivity) hw.le)
    intro v
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hw).2
    rw [mul_comm, iteratedFDeriv_torusTiltCoeff_apply hF]
    let G (θ : ℝ × ℝ) := iteratedFDeriv ℝ n (fun y ↦ F (y, θ)) x v
    have hg : ContDiff ℝ ∞ G :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) ℂ v).contDiff.comp
        (smooth_slice_jet hF n x)
    have hg₁ (t : ℝ) : Function.Periodic (fun s ↦ G (s, t)) T₂ := fun s ↦
      congrArg (fun f ↦ iteratedFDeriv ℝ n f x v) (funext fun y ↦ hp₁ y t s)
    have hg₂ (s : ℝ) : Function.Periodic (fun t ↦ G (s, t)) T₂ := fun t ↦
      congrArg (fun f ↦ iteratedFDeriv ℝ n f x v) (funext fun y ↦ hp₂ y s t)
    have hb' := weighted_torusTiltCoeff_le hg hg₁ hg₂ j
      (mul_nonneg hM (Finset.prod_nonneg fun i _ ↦ norm_nonneg (v i)))
      (fun r hr u hu θ hθ ↦ hb r hr u hu θ hθ v) k
    calc
      _ ≤ (2 * ((1 + |(k.1 : ℝ)|) * (1 + |(k.2 : ℝ)|))) ^ j * ‖torusTiltCoeff G k‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (zero_le_one.trans (one_le_lattice_weight _))
            (lattice_weight_torus_le k) j) (norm_nonneg _)
      _ ≤ C * ∏ i, ‖v i‖ := by
        rw [mul_pow, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq (by dsimp [C]; ring)
  · simp only [torusTiltLatticeCoeff, ite_eq_right hl, iteratedFDeriv_fun_zero, norm_zero, mul_zero]
    positivity

/-- A common spatial bound for the mixed jets passes to all parameter derivatives
of the coefficients. The factor can be chosen independently at each parameter
point, in particular as any prescribed power of the exterior small parameter. -/
theorem exists_weighted_torusTiltLatticeCoeff_family_le {ι : Type*}
    {F : ι → E × (ℝ × ℝ) → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hp₁ : ∀ i x t, Function.Periodic (fun s ↦ F i (x, s, t)) T₂)
    (hp₂ : ∀ i x s, Function.Periodic (fun t ↦ F i (x, s, t)) T₂)
    (U : ι → Set E) (W : ι → E → ℝ) (hW : ∀ i x, x ∈ U i → 0 ≤ W i x)
    (hb : ∀ n r u : ℕ, ∃ M ≥ 0, ∀ i x, x ∈ U i → ∀ θ ∈ I₂ ×ˢ I₂, ∀ v : Fin n → E,
      ‖torusTiltAngularJet r u
        (fun α ↦ iteratedFDeriv ℝ n (fun y ↦ F i (y, α)) x v) θ‖ ≤
        M * W i x * ∏ i, ‖v i‖)
    (n j : ℕ) :
    ∃ C ≥ 0, ∀ i x, x ∈ U i → ∀ q : WaveLattice,
      latticeWeight q ^ j *
        ‖iteratedFDeriv ℝ n (fun y ↦ torusTiltLatticeCoeff (fun θ ↦ F i (y, θ)) q) x‖ ≤
        C * W i x := by
  choose M hM hbound using hb
  let B := max (max (M n 0 0) (M n 0 j)) (max (M n j 0) (M n j j))
  have hB : 0 ≤ B := (hM n 0 0).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨(2 : ℝ) ^ j * ((2 : ℝ) ^ j * ((2 : ℝ) ^ j * B)), by positivity, ?_⟩
  intro i x hx q
  have hBM (r) (hr : r ∈ ({0, j} : Set ℕ)) (u) (hu : u ∈ ({0, j} : Set ℕ)) :
      M n r u ≤ B := by
    rcases hr with rfl | rfl <;> rcases hu with rfl | rfl
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine (weighted_iteratedFDeriv_torusTiltLatticeCoeff_le (hF i) (hp₁ i) (hp₂ i) n j x
    (mul_nonneg hB (hW i x hx)) (fun r hr u hu θ hθ v ↦ ?_) q).trans_eq (by ring)
  exact (hbound n r u i x hx θ hθ v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hBM r hr u hu) (hW i x hx))
    (Finset.prod_nonneg fun k _ ↦ norm_nonneg (v k)))

private theorem fourierCoeffOn_conj_two_pi (g : ℝ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ conj (g t)) (-k) =
      conj (AddCircle.fourierCoeffOn Real.two_pi_pos g k) := by
  simp_rw [AddCircle.fourierCoeffOn_eq_integral, neg_neg, smul_eq_mul, Complex.real_smul,
    map_mul, Complex.conj_ofReal]
  rw [← intervalIntegral.intervalIntegral_conj]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [map_mul, AddCircle.fourier_neg, starRingEnd_apply, star_star]

/-- The coefficients of a real torus function have the lattice conjugate symmetry. -/
theorem torusTiltLatticeCoeff_conjSymmetric (f : ℝ × ℝ → ℝ) :
    LatticeConjSymmetric (torusTiltLatticeCoeff (fun θ ↦ (f θ : ℂ))) := by
  rintro ⟨k, l⟩
  change (if -l = 0 then torusTiltCoeff (fun θ ↦ (f θ : ℂ)) (-k) else 0) =
    conj (if l = 0 then torusTiltCoeff (fun θ ↦ (f θ : ℂ)) k else 0)
  by_cases hl : l = 0
  · simp only [neg_eq_zero, hl, ite_true, torusTiltCoeff, Prod.fst_neg, Prod.snd_neg]
    simp_rw [fourierCoeffOn_neg_eq_conj Real.two_pi_pos (fun _ _ ↦ Complex.ofReal_im _)]
    exact fourierCoeffOn_conj_two_pi _ _
  · simp only [neg_eq_zero, ite_eq_right hl, map_zero]

private theorem circle_phase_eq (k : ℤ) (t : ℝ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑t / ↑T₂) =
      Complex.exp (↑((k : ℝ) * t) * Complex.I) := by
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The two-angle Fourier coefficients reconstruct the source at every lifted
angle. The auxiliary axial coordinate is immaterial for this source. -/
theorem latticeReconstruct_torusTiltLatticeCoeff {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f)
    (hp₁ : ∀ t, Function.Periodic (fun s ↦ f (s, t)) T₂)
    (hp₂ : ∀ s, Function.Periodic (fun t ↦ f (s, t)) T₂)
    (hr : RapidLattice (torusTiltLatticeCoeff f)) (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) :
    latticeReconstruct d (torusTiltLatticeCoeff f) θ x = f θ := by
  let G (y : ℝ) (l : ℤ) := AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ f (y, t)) l
  let phase (k : ℤ) (t : ℝ) := Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑t / ↑T₂)
  let a (p : ℤ × ℤ) := torusTiltCoeff f (p.2, p.1) * (phase p.2 θ.1 * phase p.1 θ.2)
  have hchar (p : ℤ × ℤ) :
      phase p.2 θ.1 * phase p.1 θ.2 = latticeChar d θ x ((p.2, p.1), 0) := by
    simp only [phase, circle_phase_eq, ← Complex.exp_add, latticeChar, quadValue,
      Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero, add_zero, zero_div, zero_mul,
      sub_zero, Complex.ofReal_add, add_mul]
  have hi : Function.Injective (fun p : ℤ × ℤ ↦ (((p.2, p.1), 0) : WaveLattice)) :=
    fun p q h ↦ Prod.ext (congrArg (fun r : WaveLattice ↦ r.1.2) h)
      (congrArg (fun r : WaveLattice ↦ r.1.1) h)
  let term (q : WaveLattice) := torusTiltLatticeCoeff f q * latticeChar d θ x q
  have hsum : Summable term := summable_lattice_series hr (norm_lattice_char d θ x)
  have hzero (q : WaveLattice)
      (hq : q ∉ range (fun p : ℤ × ℤ ↦ (((p.2, p.1), 0) : WaveLattice))) : term q = 0 := by
    have hn : q.2 ≠ 0 := fun h ↦ hq ⟨(q.1.2, q.1.1), Prod.ext (Prod.eta _) h.symm⟩
    simp only [term, torusTiltLatticeCoeff, ite_eq_right hn, zero_mul]
  have ha : HasSum a (latticeReconstruct d (torusTiltLatticeCoeff f) θ x) := by
    refine ((hi.hasSum_iff hzero).2 hsum.hasSum).congr_fun fun p ↦ ?_
    simp only [term, a, hchar, torusTiltLatticeCoeff, Function.comp_apply, ite_true]
  have hrow (l : ℤ) : HasSum (fun k ↦ a (l, k)) (G θ.1 l * phase l θ.2) := by
    have hg : ContDiff ℝ ∞ (fun y ↦ G y l) := smooth_circle_coeff hf l
    have hp : Function.Periodic (fun y ↦ G y l) T₂ := fun y ↦
      congrArg (fun g ↦ AddCircle.fourierCoeffOn Real.two_pi_pos g l) (funext fun t ↦ hp₁ t y)
    exact ((hasSum_fourierCoeffOn_mul_exp Real.two_pi_pos hg.continuous hp
      (summable_fourierCoeffOn Real.two_pi_pos hp hg) θ.1).mul_right (phase l θ.2)).congr_fun
      (fun k ↦ by simp only [a, torusTiltCoeff, G, phase, mul_assoc])
  have hs : ContDiff ℝ ∞ (fun t ↦ f (θ.1, t)) := hf.comp (by fun_prop)
  exact (ha.prod_fiberwise hrow).unique
    (hasSum_fourierCoeffOn_mul_exp Real.two_pi_pos hs.continuous (hp₂ θ.1)
      (summable_fourierCoeffOn Real.two_pi_pos (hp₂ θ.1) hs) θ.2)

private theorem smooth_first_angle_jet {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (r : ℕ) :
    ContDiff ℝ ∞ (fun θ : ℝ × ℝ ↦ iteratedDeriv r (fun u ↦ f (u, θ.2)) θ.1) := by
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ ℝ) ℂ (fun _ ↦ 1)).contDiff.comp
    (smooth_joint_slice_jet hf r)

/-- Mixed angular differentiation preserves smoothness of a lifted torus function. -/
theorem contDiff_torusTiltAngularJet {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r s : ℕ) :
    ContDiff ℝ ∞ (torusTiltAngularJet r s f) :=
  (smooth_first_angle_jet ((smooth_first_angle_jet hf r).comp
    (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2, p.1)))) s).comp
      (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2, p.1)))

/-- Compactness of the fundamental rectangle and integration by parts give
rapid wave-lattice coefficients for every smooth periodic two-angle source. -/
theorem rapidLattice_torusTiltLatticeCoeff {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp₁ : ∀ t, Function.Periodic (fun s ↦ f (s, t)) T₂)
    (hp₂ : ∀ s, Function.Periodic (fun t ↦ f (s, t)) T₂) :
    RapidLattice (torusTiltLatticeCoeff f) := by
  have hbound (r u : ℕ) : ∃ C ≥ 0, ∀ θ ∈ I₂ ×ˢ I₂, ‖torusTiltAngularJet r u f θ‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (contDiff_torusTiltAngularJet hf r u).continuous.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun θ hθ ↦ (hC θ hθ).trans (le_max_left _ _)⟩
  choose M hM hb using hbound
  apply rapid_lattice_iff_weighted_bounded.mpr
  intro j
  let B := max (max (M 0 0) (M 0 j)) (max (M j 0) (M j j))
  have hB : 0 ≤ B := (hM 0 0).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨(2 : ℝ) ^ j * ((2 : ℝ) ^ j * ((2 : ℝ) ^ j * B)), ?_⟩
  rintro ⟨k, l⟩
  by_cases hl : l = 0
  · subst l
    change latticeWeight (k, 0) ^ j * ‖torusTiltCoeff f k‖ ≤ _
    have h := weighted_torusTiltCoeff_le hf hp₁ hp₂ j hB (fun r hr u hu θ hθ ↦
      (hb r u θ hθ).trans (by
        rcases hr with rfl | rfl <;> rcases hu with rfl | rfl
        · exact (le_max_left _ _).trans (le_max_left _ _)
        · exact (le_max_right _ _).trans (le_max_left _ _)
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _))) k
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_lattice_weight _))
        (lattice_weight_torus_le k) j) (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · simp only [torusTiltLatticeCoeff, ite_eq_right hl, norm_zero, mul_zero]
    positivity

/-- The existing inward temporal corrector applies to the Fourier coefficients of
the actual real tilt. Its mean is zero and its derivative recovers the
oscillatory part of that tilt. -/
theorem inward_temporal_corrector_of_torusTilt {f : ProfilePoint → ℝ × ℝ → ℝ}
    {z : ProfilePoint} (hf : ContDiff ℝ ∞ (fun θ ↦ (f z θ : ℂ)))
    (hp₁ : ∀ t, Function.Periodic (fun s ↦ f z (s, t)) T₂)
    (hp₂ : ∀ s, Function.Periodic (fun t ↦ f z (s, t)) T₂)
    {P : ℕ} (hP : 0 < P) (d : ℕ) :
    let c := fun y ↦ torusTiltLatticeCoeff (fun θ ↦ (f y θ : ℂ))
    angularMean (inwardTemporalCorrector P d c z) = 0 ∧
      ∀ θ, HasDerivAt (fun t : ℝ ↦ inwardTemporalCorrector P d c z
        (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))) (f z θ - angularMean (f z)) 0 := by
  intro c
  have hr : RapidLattice (c z) :=
    rapidLattice_torusTiltLatticeCoeff hf
      (fun t s ↦ congrArg Complex.ofReal (hp₁ t s))
      (fun s t ↦ congrArg Complex.ofReal (hp₂ s t))
  have hrec (θ : ℝ × ℝ) :
      latticeReconstruct d (c z) θ 0 = (f z θ : ℂ) :=
    latticeReconstruct_torusTiltLatticeCoeff hf
      (fun t s ↦ congrArg Complex.ofReal (hp₁ t s))
      (fun s t ↦ congrArg Complex.ofReal (hp₂ s t)) hr d θ 0
  have hmean :
      angularMeanComplex (fun θ ↦ layerFastInverse P d c z θ 0) = 0 := by
    rw [layerFastInverse, angular_mean_complex_lattice_reconstruct
      (hr.temporal_primitive P) d 0 0]
    have hzero : (fun q : WaveLattice ↦
        if q.1 = 0 then latticeTemporalPrimitive P (c z) q else 0) = 0 := by
      funext q
      split
      · exact lattice_temporal_primitive_eq_zero P _ ‹q.1 = 0›
      · rfl
    rw [hzero, latticeReconstruct, lattice_series_zero]
  constructor
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← angular_mean_complex_ofReal]
    have hre (θ : ℝ × ℝ) :
        (inwardTemporalCorrector P d c z θ : ℂ) = layerFastInverse P d c z θ 0 := by
      apply Complex.ext
      · simp only [Complex.ofReal_re, inwardTemporalCorrector]
      · rw [Complex.ofReal_im, im_layer_fast_inverse_eq_zero P d
          (torusTiltLatticeCoeff_conjSymmetric (f z)) θ 0]
    simp_rw [hre]
    exact hmean
  · intro θ
    have hs := hasDerivAt_lattice_series d θ (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))
      0 0 (hr.temporal_primitive P)
    have hd : HasDerivAt (fun t : ℝ ↦ layerFastInverse P d c z
        (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) 0)
        (latticeDirectionalDeriv (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
          (latticeReconstruct d (latticeTemporalPrimitive P (c z))) θ 0) 0 := by
      unfold latticeDirectionalDeriv
      simpa only [layerFastInverse, latticeReconstruct, mul_zero, add_zero] using
        hs.differentiableAt.hasDerivAt
    rw [temporal_deriv_lattice_temporal_primitive hP d hr] at hd
    simp_rw [hrec] at hd
    rw [angular_mean_complex_ofReal] at hd
    simpa only [inwardTemporalCorrector, Complex.sub_re, Complex.ofReal_re,
      Complex.reCLM_apply, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd

/-- The exact normalized tilt on the quadratic graph, evaluated in the lifted angles. -/
@[expose] noncomputable def inwardQuadraticNormalizedTilt (ε c : ℝ) (P Λ : ℕ)
    (R : ℝ × InwardTraceParameters → ℝ) (Q : InwardTraceParameters → ℝ)
    (p : InwardTraceParameters) : ℝ :=
  inwardTiltOnGraph ε P Λ R (fun y ↦ 1 + ε ^ 2 * (Q y + c)) p / ε ^ 2

/-- Smoothness of the normalized tilt follows from smooth graph and inward
velocity data wherever the graph trace of the velocity is nonzero. -/
theorem contDiff_inwardQuadraticNormalizedTilt (ε c : ℝ) (P Λ : ℕ)
    {R : ℝ × InwardTraceParameters → ℝ} {Q : InwardTraceParameters → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hU : ∀ p, R (1 + ε ^ 2 * (Q p + c), p) ≠ 0) :
    ContDiff ℝ ∞ (inwardQuadraticNormalizedTilt ε c P Λ R Q) := by
  let B (p : InwardTraceParameters) := 1 + ε ^ 2 * (Q p + c)
  have hB : ContDiff ℝ ∞ B := by unfold B; fun_prop
  have htrace : ContDiff ℝ ∞ (fun p ↦ R (B p, p)) := hR.comp (hB.prodMk contDiff_id)
  have hv (v : InwardTraceParameters) : ContDiff ℝ ∞ (inwardTraceDirectional v B) :=
    contDiff_inwardTraceDirectional hB v
  unfold inwardQuadraticNormalizedTilt inwardTiltOnGraph graphTilt inwardTiltAngular planarNormSq
  change ContDiff ℝ ∞ (fun p ↦
    (B p - 1 / R (B p, p) -
      inwardTraceDirectional (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) B p / ε +
      ((inwardTraceDirectional ((ε, 0), ((Λ : ℝ) / P, 0)) B p) ^ 2 +
        (inwardTraceDirectional ((0, ε), (0, (Λ : ℝ) / P)) B p) ^ 2) / (4 * ε ^ 2)) / ε ^ 2)
  exact (((hB.sub (contDiff_const.div htrace hU)).sub ((hv _).div_const ε)).add
    ((((hv _).pow 2).add ((hv _).pow 2)).div_const _)).div_const _

/-- The cubic height corrector obtained by applying the temporal inverse to the
exact tilt divided by epsilon squared. The slow time slot is unused on this chart. -/
@[expose] noncomputable def inwardQuadraticTiltCorrector (ε c : ℝ) (P Λ : ℕ)
    (R : ℝ × InwardTraceParameters → ℝ) (Q : InwardTraceParameters → ℝ)
    (y θ : ℝ × ℝ) : ℝ :=
  inwardTemporalCorrector P 1
    (fun z ↦ torusTiltLatticeCoeff (fun α ↦
      (inwardQuadraticNormalizedTilt ε c P Λ R Q (z.2, α) : ℂ))) (0, y) θ

/-- The actual cubic height corrector has zero angular mean. Its temporal
derivative is the centered normalized tilt computed with the exact trace. -/
theorem inwardQuadraticTiltCorrector_spec (ε c : ℝ) {P : ℕ} (hP : 0 < P) (Λ : ℕ)
    {R : ℝ × InwardTraceParameters → ℝ} {Q : InwardTraceParameters → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hU : ∀ p, R (1 + ε ^ 2 * (Q p + c), p) ≠ 0) (y : ℝ × ℝ)
    (hp₁ : ∀ t, Function.Periodic (fun s ↦
      inwardQuadraticNormalizedTilt ε c P Λ R Q (y, s, t)) T₂)
    (hp₂ : ∀ s, Function.Periodic (fun t ↦
      inwardQuadraticNormalizedTilt ε c P Λ R Q (y, s, t)) T₂) :
    angularMean (inwardQuadraticTiltCorrector ε c P Λ R Q y) = 0 ∧
      ∀ θ, HasDerivAt (fun t : ℝ ↦ inwardQuadraticTiltCorrector ε c P Λ R Q y
        (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))))
        (inwardQuadraticNormalizedTilt ε c P Λ R Q (y, θ) -
          angularMean (fun α ↦ inwardQuadraticNormalizedTilt ε c P Λ R Q (y, α))) 0 :=
  inward_temporal_corrector_of_torusTilt
    (f := fun z θ ↦ inwardQuadraticNormalizedTilt ε c P Λ R Q (z.2, θ)) (z := (0, y))
    (Complex.ofRealCLM.contDiff.comp
      ((contDiff_inwardQuadraticNormalizedTilt ε c P Λ hR hQ hU).comp (by fun_prop)))
    hp₁ hp₂ hP 1

/-- With one extra source weight, the temporal inverse preserves a weighted
parameter-jet bound, including any multiplicative exterior factor. -/
theorem weighted_iteratedFDeriv_torusTiltTemporalPrimitive_le
    {F : E × (ℝ × ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (P n j : ℕ) (x : E) (q : WaveLattice) :
    latticeWeight q ^ j *
       ‖iteratedFDeriv ℝ n (fun y ↦ latticeTemporalPrimitive P
        (torusTiltLatticeCoeff (fun θ ↦ F (y, θ))) q) x‖ ≤
      (P : ℝ) * (latticeWeight q ^ (j + 1) *
        ‖iteratedFDeriv ℝ n (fun y ↦ torusTiltLatticeCoeff (fun θ ↦ F (y, θ)) q) x‖) := by
  rw [show (fun y ↦ latticeTemporalPrimitive P (torusTiltLatticeCoeff
      (fun θ ↦ F (y, θ))) q) = fun y ↦ latticeTemporalPrimitive P 1 q •
        torusTiltLatticeCoeff (fun θ ↦ F (y, θ)) q from by
    funext y
    simp only [latticeTemporalPrimitive, Pi.one_apply, div_eq_inv_mul, smul_eq_mul, mul_one] ]
  rw [iteratedFDeriv_const_smul_apply'
    ((contDiff_torusTiltLatticeCoeff hF q).of_le (by simp)).contDiffAt, norm_smul]
  calc
    _ ≤ latticeWeight q ^ j * (((P : ℝ) * latticeWeight q) *
      ‖iteratedFDeriv ℝ n (fun y ↦ torusTiltLatticeCoeff (fun θ ↦ F (y, θ)) q) x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (norm_lattice_temporal_primitive_one_le P q) (norm_nonneg _))
          (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) j)
    _ = _ := by rw [pow_succ]; ring

private theorem lattice_weighted_tail_le {b : WaveLattice → ℝ} {C : ℝ} (j : ℕ)
    (hb : ∀ q, 0 ≤ b q) (h : ∀ q, latticeWeight q ^ (j + 8) * b q ≤ C) :
    Summable (fun q ↦ latticeWeight q ^ j * b q) ∧
      (∑' q, latticeWeight q ^ j * b q) ≤ C * ∑' q, (latticeWeight q)⁻¹ ^ 8 := by
  have hdom (q : WaveLattice) : latticeWeight q ^ j * b q ≤ C * (latticeWeight q)⁻¹ ^ 8 := by
    have hw := zero_lt_one.trans_le (one_le_lattice_weight q)
    have hcancel : (latticeWeight q)⁻¹ ^ 8 * latticeWeight q ^ 8 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hw.ne', one_pow]
    calc
      _ = (latticeWeight q)⁻¹ ^ 8 * (latticeWeight q ^ (j + 8) * b q) := by
        rw [pow_add]
        calc
          _ = ((latticeWeight q)⁻¹ ^ 8 * latticeWeight q ^ 8) *
            (latticeWeight q ^ j * b q) := by rw [hcancel, one_mul]
          _ = _ := by ac_rfl
      _ ≤ C * (latticeWeight q)⁻¹ ^ 8 := by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (h q) (by positivity)
  have hs := summable_inv_lattice_weight_pow_eight.mul_left C
  have ht := hs.of_nonneg_of_le (fun q ↦
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) j) (hb q)) hdom
  exact ⟨ht, (ht.tsum_le_tsum hdom hs).trans_eq tsum_mul_left⟩

/-- The mixed tilt jets bound the absolute sum of the parameter derivatives of
its Fourier coefficients with every polynomial lattice weight. -/
theorem exists_weighted_torusTiltLatticeCoeff_sum_le {ι : Type*}
    {F : ι → E × (ℝ × ℝ) → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hp₁ : ∀ i x t, Function.Periodic (fun s ↦ F i (x, s, t)) T₂)
    (hp₂ : ∀ i x s, Function.Periodic (fun t ↦ F i (x, s, t)) T₂)
    (U : ι → Set E) (W : ι → E → ℝ) (hW : ∀ i x, x ∈ U i → 0 ≤ W i x)
    (hb : ∀ n r u : ℕ, ∃ M ≥ 0, ∀ i x, x ∈ U i → ∀ θ ∈ I₂ ×ˢ I₂, ∀ v : Fin n → E,
      ‖torusTiltAngularJet r u
        (fun α ↦ iteratedFDeriv ℝ n (fun y ↦ F i (y, α)) x v) θ‖ ≤
        M * W i x * ∏ i, ‖v i‖)
    (n j : ℕ) :
    ∃ C ≥ 0, ∀ i x, x ∈ U i →
      let b := fun q : WaveLattice ↦ latticeWeight q ^ j *
        ‖iteratedFDeriv ℝ n (fun y ↦ torusTiltLatticeCoeff (fun θ ↦ F i (y, θ)) q) x‖
      Summable b ∧ (∑' q, b q) ≤ C * W i x := by
  obtain ⟨M, hM, hbound⟩ :=
    exists_weighted_torusTiltLatticeCoeff_family_le hF hp₁ hp₂ U W hW hb n (j + 8)
  let S := ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8
  have hS : 0 ≤ S := tsum_nonneg fun q ↦
    pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight q))) 8
  refine ⟨M * S, mul_nonneg hM hS, fun i x hx ↦ ?_⟩
  obtain ⟨hs, he⟩ := lattice_weighted_tail_le j (fun _ ↦ norm_nonneg _) (hbound i x hx)
  exact ⟨hs, he.trans_eq (by ring)⟩

/-- Weighted absolute summability and uniform bounds for every slow derivative
of the primitive coefficients. A choice of the exterior factor as an arbitrary
power of epsilon yields the corresponding estimate with that same power. -/
theorem exists_weighted_torusTiltTemporalPrimitive_sum_le {ι : Type*}
    {F : ι → E × (ℝ × ℝ) → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hp₁ : ∀ i x t, Function.Periodic (fun s ↦ F i (x, s, t)) T₂)
    (hp₂ : ∀ i x s, Function.Periodic (fun t ↦ F i (x, s, t)) T₂)
    (U : ι → Set E) (W : ι → E → ℝ) (hW : ∀ i x, x ∈ U i → 0 ≤ W i x)
    (hb : ∀ n r u : ℕ, ∃ M ≥ 0, ∀ i x, x ∈ U i → ∀ θ ∈ I₂ ×ˢ I₂, ∀ v : Fin n → E,
      ‖torusTiltAngularJet r u
        (fun α ↦ iteratedFDeriv ℝ n (fun y ↦ F i (y, α)) x v) θ‖ ≤
        M * W i x * ∏ i, ‖v i‖)
    (P n j : ℕ) :
    ∃ C ≥ 0, ∀ i x, x ∈ U i →
      let b := fun q : WaveLattice ↦ latticeWeight q ^ j *
        ‖iteratedFDeriv ℝ n (fun y ↦ latticeTemporalPrimitive P
          (torusTiltLatticeCoeff (fun θ ↦ F i (y, θ))) q) x‖
      Summable b ∧ (∑' q, b q) ≤ C * W i x := by
  obtain ⟨M, hM, hbound⟩ :=
    exists_weighted_torusTiltLatticeCoeff_family_le hF hp₁ hp₂ U W hW hb n (j + 8 + 1)
  let S := ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8
  have hS : 0 ≤ S := tsum_nonneg fun q ↦
    pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight q))) 8
  refine ⟨((P : ℝ) * M) * S, by positivity, fun i x hx ↦ ?_⟩
  have h q := (weighted_iteratedFDeriv_torusTiltTemporalPrimitive_le (hF i) P n (j + 8) x q).trans
    (mul_le_mul_of_nonneg_left (hbound i x hx q) (Nat.cast_nonneg P))
  obtain ⟨hs, he⟩ := lattice_weighted_tail_le j (fun _ ↦ norm_nonneg _) h
  exact ⟨hs, he.trans_eq (by ring)⟩

/-- A global mixed-jet majorant that is small on an exterior propagates to the
parameter derivatives of the reconstructed temporal inverse. -/
theorem exists_iteratedFDeriv_reconstruct_torusTiltTemporalPrimitive_le {ι : Type*}
    {F : ι → E × (ℝ × ℝ) → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hp₁ : ∀ i x t, Function.Periodic (fun s ↦ F i (x, s, t)) T₂)
    (hp₂ : ∀ i x s, Function.Periodic (fun t ↦ F i (x, s, t)) T₂)
    (W : ι → E → ℝ) (hW : ∀ i x, 0 ≤ W i x) (hW₁ : ∀ i x, W i x ≤ 1)
    (hb : ∀ n r u : ℕ, ∃ M ≥ 0, ∀ i x, ∀ θ ∈ I₂ ×ˢ I₂, ∀ v : Fin n → E,
      ‖torusTiltAngularJet r u
        (fun α ↦ iteratedFDeriv ℝ n (fun y ↦ F i (y, α)) x v) θ‖ ≤
        M * W i x * ∏ i, ‖v i‖)
    (P d : ℕ) :
    (∀ i θ, ContDiff ℝ ∞ (fun x ↦ latticeReconstruct d
      (latticeTemporalPrimitive P (torusTiltLatticeCoeff (fun α ↦ F i (x, α)))) θ 0)) ∧
    ∀ n : ℕ, ∃ C ≥ 0, ∀ i θ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ latticeReconstruct d
        (latticeTemporalPrimitive P (torusTiltLatticeCoeff (fun α ↦ F i (y, α)))) θ 0) x‖ ≤
        C * W i x := by
  let c (i : ι) (x : E) := torusTiltLatticeCoeff (fun α ↦ F i (x, α))
  let g (i : ι) (θ : ℝ × ℝ) (q : WaveLattice) (x : E) :=
    latticeChar d θ 0 q • latticeTemporalPrimitive P (c i x) q
  have hg (i θ q) : ContDiff ℝ ∞ (g i θ q) := by
    unfold g latticeTemporalPrimitive
    exact ((contDiff_torusTiltLatticeCoeff (hF i) q).div_const _).const_smul _
  have heq (i θ) : (fun y ↦ latticeReconstruct d (latticeTemporalPrimitive P (c i y)) θ 0) =
      fun y ↦ ∑' q, g i θ q y := by
    funext y
    simp only [g, latticeReconstruct, latticeSeries, smul_eq_mul, mul_comm]
  have hnorm (i θ q x) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (g i θ q) x‖ =
        ‖iteratedFDeriv ℝ n (fun y ↦ latticeTemporalPrimitive P (c i y) q) x‖ := by
    have hp : ContDiffAt ℝ n (fun y ↦ latticeTemporalPrimitive P (c i y) q) x :=
      (((contDiff_torusTiltLatticeCoeff (hF i) q).div_const _).of_le (by simp)).contDiffAt
    unfold g
    rw [iteratedFDeriv_const_smul_apply' hp, norm_smul, norm_lattice_char, one_mul]
  have hmixed (n r u : ℕ) : ∃ M ≥ 0, ∀ i x, x ∈ (univ : Set E) →
      ∀ θ ∈ I₂ ×ˢ I₂, ∀ v : Fin n → E,
      ‖torusTiltAngularJet r u
        (fun α ↦ iteratedFDeriv ℝ n (fun y ↦ F i (y, α)) x v) θ‖ ≤
        M * W i x * ∏ i, ‖v i‖ := by
    obtain ⟨M, hM, h⟩ := hb n r u
    exact ⟨M, hM, fun i x _ ↦ h i x⟩
  choose B hB hbound using fun n ↦
    exists_weighted_torusTiltLatticeCoeff_family_le hF hp₁ hp₂ (fun _ ↦ univ) W
      (fun i x _ ↦ hW i x) hmixed n 9
  let V (n : ℕ) (q : WaveLattice) := ((P : ℝ) * B n) * (latticeWeight q)⁻¹ ^ 8
  have hV (n : ℕ) : Summable (V n) := summable_inv_lattice_weight_pow_eight.mul_left _
  have hd (i θ n q x) : ‖iteratedFDeriv ℝ n (g i θ q) x‖ ≤ V n q := by
    rw [hnorm]
    have hbase := (weighted_iteratedFDeriv_torusTiltTemporalPrimitive_le (hF i) P n 8 x q).trans
      (mul_le_mul_of_nonneg_left ((hbound n i x (mem_univ x) q).trans
        (mul_le_of_le_one_right (hB n) (hW₁ i x))) (Nat.cast_nonneg P))
    change _ ≤ ((P : ℝ) * B n) * (latticeWeight q)⁻¹ ^ 8
    rw [inv_pow, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos (zero_lt_one.trans_le (one_le_lattice_weight q)) 8), mul_comm]
    exact hbase
  constructor
  · intro i θ
    rw [heq, contDiff_infty]
    intro n
    exact contDiff_tsum (fun q ↦ (hg i θ q).of_le (by simp))
      (fun k _ ↦ hV k) (fun k q x _ ↦ hd i θ k q x)
  · intro n
    obtain ⟨C, hC, hs⟩ := exists_weighted_torusTiltTemporalPrimitive_sum_le hF hp₁ hp₂
      (fun _ ↦ univ) W (fun i x _ ↦ hW i x) hmixed P n 0
    refine ⟨C, hC, fun i θ x ↦ ?_⟩
    rw [heq, iteratedFDeriv_tsum_apply (N := (n : ℕ∞))
      (fun q ↦ (hg i θ q).of_le (by simp)) (fun k _ ↦ hV k) (fun k q x _ ↦ hd i θ k q x)
      le_rfl]
    obtain ⟨hsum, hle⟩ := hs i x (mem_univ x)
    simp only [pow_zero, one_mul] at hsum hle
    exact (tsum_of_norm_bounded hsum.hasSum
      (fun q ↦ (hnorm i θ q x n).le)).trans hle

private theorem circle_coeff_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ f t - g t) k =
      AddCircle.fourierCoeffOn Real.two_pi_pos f k -
        AddCircle.fourierCoeffOn Real.two_pi_pos g k := by
  simp only [circle_coeff_eq_unit_integral, mul_sub]
  have hc : Continuous (fun t : ℝ ↦ AddCircle.fourier (-k)
      ((t * T₂ : ℝ) : AddCircle T₂)) := (smooth_circle_kernel k).continuous
  exact intervalIntegral.integral_sub
    ((hc.mul (hf.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    ((hc.mul (hg.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)

private theorem circle_coeff_const (b : ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun _ : ℝ ↦ b) k = if k = 0 then b else 0 := by
  refine congrFun (fourierCoeffOn_eq_of_hasSum_mul_exp Real.two_pi_pos
    (f := fun _ : ℝ ↦ b) (c := fun l ↦ if l = 0 then b else 0) (fun _ ↦ rfl) ?_) k
  intro t
  refine (hasSum_ite_eq (0 : ℤ) b).congr_fun fun l ↦ ?_
  by_cases hl : l = 0
  · subst l
    simp
  · simp only [ite_eq_right hl, zero_mul]

/-- Subtracting an angularly constant background leaves the temporal inverse
unchanged. Thus exterior estimates need only bound the difference from such
a background. -/
theorem latticeTemporalPrimitive_torusTiltLatticeCoeff_sub_const
    {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (b : ℂ) (P : ℕ) :
    latticeTemporalPrimitive P (torusTiltLatticeCoeff (fun θ ↦ f θ - b)) =
      latticeTemporalPrimitive P (torusTiltLatticeCoeff f) := by
  funext q
  obtain ⟨⟨m, n⟩, l⟩ := q
  by_cases hl : l = 0
  · subst l
    by_cases hmn : (m, n) = (0 : ℤ × ℤ)
    · exact (lattice_temporal_primitive_eq_zero P _ hmn).trans
        (lattice_temporal_primitive_eq_zero P _ hmn).symm
    · have hsub : torusTiltCoeff (fun θ ↦ f θ - b) (m, n) = torusTiltCoeff f (m, n) := by
        have hinner (s : ℝ) : AddCircle.fourierCoeffOn Real.two_pi_pos
            (fun t ↦ f (s, t) - b) n =
              AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ f (s, t)) n -
                (if n = 0 then b else 0) := by
          have hslice : Continuous (fun t ↦ f (s, t)) :=
            hf.continuous.comp (continuous_const.prodMk continuous_id)
          rw [circle_coeff_sub (f := fun t ↦ f (s, t)) (g := fun _ ↦ b)
            hslice continuous_const, circle_coeff_const]
        unfold torusTiltCoeff
        simp_rw [hinner]
        by_cases hn : n = 0
        · have hm : m ≠ 0 := fun h ↦ hmn (Prod.ext h hn)
          have hc := (smooth_circle_coeff hf n).continuous
          rw [circle_coeff_sub hc continuous_const, circle_coeff_const]
          simp only [ite_eq_right hm, sub_zero]
        · simp only [ite_eq_right hn, sub_zero]
      unfold latticeTemporalPrimitive
      simp only [torusTiltLatticeCoeff, ite_true, hsub]
  · simp only [latticeTemporalPrimitive, torusTiltLatticeCoeff, ite_eq_right hl, zero_div]

open scoped Classical in
/-- If the normalized tilt differs from an angularly constant background by
arbitrarily high powers of epsilon in the exterior mixed jets, the actual
cubic height corrector has the same exterior bounds at every parameter order.
The zeroth power gives the uniform bound on the entire chart. -/
theorem inwardQuadraticTiltCorrector_exterior_bounds {ι : Type*}
    (ε c : ι → ℝ) (P Λ : ℕ)
    (R : ι → ℝ × InwardTraceParameters → ℝ) (Q : ι → InwardTraceParameters → ℝ)
    (b : ι → ℝ × ℝ → ℝ) (U : ι → Set (ℝ × ℝ))
    (hε : ∀ i, ε i ∈ Icc (0 : ℝ) 1)
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hU : ∀ i p, R i (1 + ε i ^ 2 * (Q i p + c i), p) ≠ 0)
    (hp₁ : ∀ i y t, Function.Periodic (fun s ↦
      inwardQuadraticNormalizedTilt (ε i) (c i) P Λ (R i) (Q i) (y, s, t)) T₂)
    (hp₂ : ∀ i y s, Function.Periodic (fun t ↦
      inwardQuadraticNormalizedTilt (ε i) (c i) P Λ (R i) (Q i) (y, s, t)) T₂)
    (hjets : ∀ A n r u : ℕ, ∃ M ≥ 0, ∀ i y, ∀ θ ∈ I₂ ×ˢ I₂, ∀ v : Fin n → ℝ × ℝ,
      ‖torusTiltAngularJet r u (fun α ↦ iteratedFDeriv ℝ n (fun z ↦
        ((inwardQuadraticNormalizedTilt (ε i) (c i) P Λ (R i) (Q i) (z, α) -
          b i z : ℝ) : ℂ)) y v) θ‖ ≤
        M * (if y ∈ U i then ε i ^ A else 1) * ∏ j, ‖v j‖) :
    (∀ i θ, ContDiff ℝ ∞ (fun y ↦ inwardQuadraticTiltCorrector
      (ε i) (c i) P Λ (R i) (Q i) y θ)) ∧
    ∀ A n : ℕ, ∃ C ≥ 0, ∀ i θ y,
      ‖iteratedFDeriv ℝ n (fun z ↦ inwardQuadraticTiltCorrector
        (ε i) (c i) P Λ (R i) (Q i) z θ) y‖ ≤ C * (if y ∈ U i then ε i ^ A else 1) := by
  let f i := inwardQuadraticNormalizedTilt (ε i) (c i) P Λ (R i) (Q i)
  let F (i : ι) (p : InwardTraceParameters) := ((f i p - b i p.1 : ℝ) : ℂ)
  have hf i : ContDiff ℝ ∞ (f i) :=
    contDiff_inwardQuadraticNormalizedTilt (ε i) (c i) P Λ (hR i) (hQ i) (hU i)
  have hF i : ContDiff ℝ ∞ (F i) :=
    Complex.ofRealCLM.contDiff.comp ((hf i).sub ((hb i).comp contDiff_fst))
  have hpF₁ (i y t) : Function.Periodic (fun s ↦ F i (y, s, t)) T₂ := fun s ↦
    congrArg (fun v : ℝ ↦ ((v - b i y : ℝ) : ℂ)) (hp₁ i y t s)
  have hpF₂ (i y s) : Function.Periodic (fun t ↦ F i (y, s, t)) T₂ := fun t ↦
    congrArg (fun v : ℝ ↦ ((v - b i y : ℝ) : ℂ)) (hp₂ i y s t)
  let G (i : ι) (θ y : ℝ × ℝ) :=
    latticeReconstruct 1 (latticeTemporalPrimitive P (torusTiltLatticeCoeff
      (fun α ↦ F i (y, α)))) θ 0
  have hG (A : ℕ) := exists_iteratedFDeriv_reconstruct_torusTiltTemporalPrimitive_le
    hF hpF₁ hpF₂ (fun i y ↦ if y ∈ U i then ε i ^ A else 1)
      (fun i y ↦ by split; exacts [pow_nonneg (hε i).1 _, zero_le_one])
      (fun i y ↦ by
        split
        · exact pow_le_one₀ (hε i).1 (hε i).2
        · exact le_rfl)
      (hjets A) P 1
  have heq (i θ) : (fun y ↦ inwardQuadraticTiltCorrector (ε i) (c i) P Λ (R i) (Q i) y θ) =
      Complex.reCLM ∘ G i θ := by
    funext y
    unfold inwardQuadraticTiltCorrector inwardTemporalCorrector layerFastInverse
    change (latticeReconstruct 1 (latticeTemporalPrimitive P
      (torusTiltLatticeCoeff (fun α ↦ (f i (y, α) : ℂ)))) θ 0).re =
        (latticeReconstruct 1 (latticeTemporalPrimitive P
          (torusTiltLatticeCoeff (fun α ↦ F i (y, α)))) θ 0).re
    simp_rw [F, Complex.ofReal_sub]
    have hslice : ContDiff ℝ ∞ (fun α ↦ (f i (y, α) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hf i).comp (contDiff_const.prodMk contDiff_id))
    rw [latticeTemporalPrimitive_torusTiltLatticeCoeff_sub_const hslice (b i y : ℂ) P]
  refine ⟨fun i θ ↦ ?_, fun A n ↦ ?_⟩
  · rw [heq]
    exact Complex.reCLM.contDiff.comp ((hG 0).1 i θ)
  · obtain ⟨C, hC, hbound⟩ := (hG A).2 n
    refine ⟨‖Complex.reCLM‖ * C, mul_nonneg (norm_nonneg _) hC, fun i θ y ↦ ?_⟩
    rw [heq]
    exact (Complex.reCLM.norm_iteratedFDeriv_comp_left ((hG A).1 i θ).contDiffAt
      (by simp)).trans ((mul_le_mul_of_nonneg_left (hbound i θ y) (norm_nonneg _)).trans_eq
        (by ring))

end NLW
