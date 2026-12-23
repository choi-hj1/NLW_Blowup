module

public import NLW.Acoustic.OuterFlatCauchyTrialField

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy of all derivatives in coordinates

Appendix B.2: the sum of the energies with the matrix `A⁰` over all words of bounded length, its
comparison with the `L²` norms, and its derivative along a curve of coordinates.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

variable {A : Type*} [Fintype A]

namespace FlatSystem

variable {S : FlatSystem A} {c t : ℝ} {u : A → FlatPoint → ℝ} {n : ℕ}

/-- The energy of all words with at most `n` letters. -/
@[expose] noncomputable def flatEnergy (S : FlatSystem A) (n : ℕ) (t : ℝ) (u : A → FlatPoint → ℝ) :
    ℝ := ∑ w ∈ flatWords n, ∑ a, ∫ x, flatSubst (S.mass a) t u x * flatWord w (u a) x ^ 2 ∂flatMeasure

private theorem term_nonneg (hS : S.IsRegular c) (w : List BootLetter) (a : A) :
    0 ≤ ∫ x, flatSubst (S.mass a) t u x * flatWord w (u a) x ^ 2 ∂flatMeasure :=
  integral_nonneg fun _ ↦ mul_nonneg (hS.pos.le.trans (hS.le_mass _ _)) (sq_nonneg _)

theorem flatEnergy_nonneg (hS : S.IsRegular c) : 0 ≤ S.flatEnergy n t u :=
  Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun a _ ↦ term_nonneg hS w a

/-- The energy controls the norms. -/
theorem flatL2_of_energy (hS : S.IsRegular c) (hu : ∀ a, IsFlat (u a)) (a : A) :
    FlatL2 n (u a) √(S.flatEnergy n t u / c) := by
  intro w hw
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀' hS.pos).mpr ?_)
  have h₁ : c * flatNorm (flatWord w (u a)) ^ 2 ≤
      ∫ x, flatSubst (S.mass a) t u x * flatWord w (u a) x ^ 2 ∂flatMeasure := by
    rw [sq_flatNorm, ← integral_const_mul]
    refine integral_mono (integrable_flat ((((hu a).word w).continuous.pow 2).const_mul c))
      (integrable_flat (((hS.mass a).isFlat_subst hu t).continuous.mul
        (((hu a).word w).continuous.pow 2))) fun x ↦ ?_
    exact mul_le_mul_of_nonneg_right (hS.le_mass a _) (sq_nonneg _)
  refine h₁.trans ?_
  have h₂ := Finset.single_le_sum (f := fun a ↦ ∫ x, flatSubst (S.mass a) t u x *
    flatWord w (u a) x ^ 2 ∂flatMeasure) (fun a _ ↦ term_nonneg hS w a) (Finset.mem_univ a)
  refine h₂.trans ?_
  exact Finset.single_le_sum (f := fun w ↦ ∑ a, ∫ x, flatSubst (S.mass a) t u x *
    flatWord w (u a) x ^ 2 ∂flatMeasure)
      (fun w _ ↦ Finset.sum_nonneg fun a _ ↦ term_nonneg hS w a) (mem_flatWords.mpr hw)

/-- The norms control the energy. -/
theorem flatEnergy_le (hS : S.IsRegular c) (hu : ∀ a, IsFlat (u a)) {L K : ℝ}
    (hL : ∀ a x, flatSubst (S.mass a) t u x ≤ L) (hK : ∀ a, FlatL2 n (u a) K) :
    S.flatEnergy n t u ≤ (flatWords n).card * ((Finset.univ : Finset A).card * (L * K ^ 2)) := by
  have h (w : List BootLetter) (hw : w ∈ flatWords n) (a : A) :
      ∫ x, flatSubst (S.mass a) t u x * flatWord w (u a) x ^ 2 ∂flatMeasure ≤ L * K ^ 2 := by
    have hL₀ : 0 ≤ L := (hS.pos.le.trans (hS.le_mass a _)).trans (hL a 0)
    have h₁ : ∫ x, flatSubst (S.mass a) t u x * flatWord w (u a) x ^ 2 ∂flatMeasure ≤
        L * flatNorm (flatWord w (u a)) ^ 2 := by
      rw [sq_flatNorm, ← integral_const_mul]
      exact integral_mono (integrable_flat (((hS.mass a).isFlat_subst hu t).continuous.mul
        (((hu a).word w).continuous.pow 2)))
        (integrable_flat ((((hu a).word w).continuous.pow 2).const_mul L))
        fun x ↦ mul_le_mul_of_nonneg_right (hL a x) (sq_nonneg _)
    exact h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (flatNorm_nonneg _)
      (hK a w (mem_flatWords.mp hw)) 2) hL₀)
  refine (Finset.sum_le_sum fun w hw ↦ (Finset.sum_le_sum fun a _ ↦ h w hw a)).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]

end FlatSystem

variable {d : ℕ} {e : Fin d → FlatPoint → ℝ} {S : FlatSystem A} {c : ℝ} {n : ℕ}

/-- The energy as a function of time and the coordinates. -/
@[expose] noncomputable def trialEnergy (S : FlatSystem A) (e : Fin d → FlatPoint → ℝ) (n : ℕ)
    (p : ℝ × (A × Fin d → ℝ)) : ℝ := S.flatEnergy n p.1 (trialField e p.2)

omit [Fintype A] in
private theorem trialField_line (e : Fin d → FlatPoint → ℝ) (z ζ : A × Fin d → ℝ) (s : ℝ) (a : A)
    (x : FlatPoint) : trialField e (z + s • ζ) a x = trialField e z a x + s * trialField e ζ a x := by
  unfold trialField
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem contDiff_trialEnergy (hS : S.IsRegular c) (he : ∀ k, IsFlat (e k)) (n : ℕ) :
    ContDiff ℝ ∞ (trialEnergy S e n) := by
  refine ContDiff.sum fun w _ ↦ ContDiff.sum fun a _ ↦ contDiff_flat_integral
    (F := fun (p : ℝ × (A × Fin d → ℝ)) x ↦ flatSubst (S.mass a) p.1 (trialField e p.2) x *
      flatWord w (trialField e p.2 a) x ^ 2) (ContDiff.mul ?_ (ContDiff.pow ?_ 2))
  · exact (hS.mass a).smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.prodMk
      (contDiff_pi.mpr fun a ↦ (contDiff_trialField he a).comp
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))))
  · simp only [flatWord_trialField he]
    exact (contDiff_trialField (fun k ↦ (he k).word w) a).comp
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)

/-- The derivative of the energy in the direction of a rate of the coordinates. -/
theorem fderiv_trialEnergy [DecidableEq A] (hS : S.IsRegular c) (he : ∀ k, IsFlat (e k)) (n : ℕ)
    (t : ℝ) (z ζ : A × Fin d → ℝ) :
    fderiv ℝ (trialEnergy S e n) (t, z) (1, ζ) =
      ∑ w ∈ flatWords n, S.energyRate t (trialField e z) (trialField e ζ) w := by
  have hline : HasDerivAt (fun s : ℝ ↦ ((t + s, z + s • ζ) : ℝ × (A × Fin d → ℝ))) (1, ζ) 0 := by
    refine HasDerivAt.prodMk ((hasDerivAt_id (0 : ℝ)).const_add t) ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add z
  have h₁ : HasDerivAt (fun s : ℝ ↦ trialEnergy S e n (t + s, z + s • ζ))
      (fderiv ℝ (trialEnergy S e n) (t, z) (1, ζ)) 0 := by
    have h₂ := ((contDiff_trialEnergy hS he n).differentiable (by simp)
      (t + (0 : ℝ), z + (0 : ℝ) • ζ)).hasFDerivAt
    have h₃ := h₂.comp_hasDerivAt (0 : ℝ) hline
    rwa [add_zero, zero_smul, add_zero] at h₃
  refine h₁.unique ?_
  have hz := isFlat_trialField (A := A) he z
  have hζ := isFlat_trialField (A := A) he ζ
  refine HasDerivAt.fun_sum fun w _ ↦ HasDerivAt.fun_sum fun a _ ↦ ?_
  -- One word and one component.
  let v (s : ℝ) (b : A) (x : FlatPoint) : ℝ := trialField e z b x + s * trialField e ζ b x
  let r (s : ℝ) (x : FlatPoint) : ℝ := flatSubst (inwardTraceDirectional (1, 0, 0) (S.mass a))
      (t + s) (v s) x + ∑ b, flatSubst (inwardTraceDirectional (0, 0, Pi.single b 1) (S.mass a))
        (t + s) (v s) x * trialField e ζ b x
  let g (s : ℝ) (x : FlatPoint) : ℝ := flatSubst (S.mass a) (t + s) (v s) x *
    (flatWord w (trialField e z a) x + s * flatWord w (trialField e ζ a) x) ^ 2
  let g' (s : ℝ) (x : FlatPoint) : ℝ := r s x *
      (flatWord w (trialField e z a) x + s * flatWord w (trialField e ζ a) x) ^ 2 +
    flatSubst (S.mass a) (t + s) (v s) x * (2 * (flatWord w (trialField e z a) x +
      s * flatWord w (trialField e ζ a) x) * flatWord w (trialField e ζ a) x)
  have hv (b : A) : Continuous fun p : ℝ × FlatPoint ↦ v p.1 b p.2 :=
    ((hz b).continuous.comp continuous_snd).add
      (continuous_fst.mul ((hζ b).continuous.comp continuous_snd))
  have hsub {Φ : ℝ × FlatPoint × (A → ℝ) → ℝ} (hΦ : IsFlatCoefficient Φ) :
      Continuous fun p : ℝ × FlatPoint ↦ flatSubst Φ (t + p.1) (v p.1) p.2 :=
    hΦ.smooth.continuous.comp ((continuous_const.add continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_pi hv)))
  have hw₁ : Continuous fun p : ℝ × FlatPoint ↦ flatWord w (trialField e z a) p.2 :=
    ((hz a).word w).continuous.comp continuous_snd
  have hw₂ : Continuous fun p : ℝ × FlatPoint ↦ flatWord w (trialField e ζ a) p.2 :=
    ((hζ a).word w).continuous.comp continuous_snd
  have hgc : Continuous fun p : ℝ × FlatPoint ↦ g p.1 p.2 :=
    (hsub (hS.mass a)).mul ((hw₁.add (continuous_fst.mul hw₂)).pow 2)
  have hrc : Continuous fun p : ℝ × FlatPoint ↦ r p.1 p.2 :=
    (hsub ((hS.mass a).directional _)).add (continuous_finsetSum _ fun b _ ↦
      (hsub ((hS.mass a).directional _)).mul ((hζ b).continuous.comp continuous_snd))
  have hgc' : Continuous fun p : ℝ × FlatPoint ↦ g' p.1 p.2 :=
    (hrc.mul ((hw₁.add (continuous_fst.mul hw₂)).pow 2)).add ((hsub (hS.mass a)).mul
      ((continuous_const.mul (hw₁.add (continuous_fst.mul hw₂))).mul hw₂))
  have hd (s : ℝ) (x : FlatPoint) : HasDerivAt (fun s ↦ g s x) (g' s x) s := by
    have k₁ := (hS.mass a).hasDerivAt_subst (t := t + s) (z := fun τ b ↦ v (τ - t) b x)
      (z' := fun b ↦ trialField e ζ b x) x fun b ↦ by
        have := (((hasDerivAt_id (t + s)).sub_const t).mul_const (trialField e ζ b x)).const_add
          (trialField e z b x)
        exact this.congr_deriv (one_mul _)
    have k₂ : HasDerivAt (fun s : ℝ ↦ t + s) 1 s := (hasDerivAt_id s).const_add t
    have k₃ := k₁.comp s k₂
    have k₄ : HasDerivAt (fun s ↦ flatSubst (S.mass a) (t + s) (v s) x) (r s x) s := by
      refine (k₃.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [Function.comp_apply, add_sub_cancel_left]
        rfl
      · simp only [add_sub_cancel_left, mul_one]
        rfl
    have k₅ : HasDerivAt (fun s : ℝ ↦ flatWord w (trialField e z a) x +
        s * flatWord w (trialField e ζ a) x) (flatWord w (trialField e ζ a) x) s := by
      simpa using ((hasDerivAt_id s).mul_const (flatWord w (trialField e ζ a) x)).const_add
        (flatWord w (trialField e z a) x)
    refine (k₄.mul (k₅.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply, g']
  have h₄ := hasDerivAt_flat_integral (g := g) (g' := g') (t₀ := 0) Filter.univ_mem
    (fun s _ ↦ hgc.comp (continuous_const.prodMk continuous_id)) (fun s _ x ↦ hd s x)
    hgc'.continuousOn
  have e₁ : ∀ s, ∫ x, flatSubst (S.mass a) (t + s) (trialField e (z + s • ζ)) x *
      flatWord w (trialField e (z + s • ζ) a) x ^ 2 ∂flatMeasure = ∫ x, g s x ∂flatMeasure := by
    intro s
    congr 1
    funext x
    have k₁ : trialField e (z + s • ζ) = v s := by
      funext b x
      exact trialField_line e z ζ s b x
    have k₂ : flatWord w (trialField e (z + s • ζ) a) x =
        flatWord w (trialField e z a) x + s * flatWord w (trialField e ζ a) x := by
      rw [flatWord_trialField he, flatWord_trialField he, flatWord_trialField he]
      exact trialField_line _ z ζ s a x
    rw [k₂, k₁]
  refine (h₄.congr_of_eventuallyEq (Filter.Eventually.of_forall e₁)).congr_deriv ?_
  congr 1
  funext x
  simp only [g', r, v, add_zero, zero_mul]
  unfold FlatSystem.massRate
  ring

/-- Bounded energy bounds the coordinates. -/
theorem exists_coordinate_bound (hS : S.IsRegular c) (he : ∀ k, IsFlat (e k))
    (hli : LinearIndependent ℝ e) (n : ℕ) (E : ℝ) :
    ∃ ρ, ∀ t (z : A × Fin d → ℝ), trialEnergy S e n (t, z) ≤ E → ‖z‖ ≤ ρ := by
  let N (z : A × Fin d → ℝ) : ℝ := ∑ a, flatNorm (trialField e z a) ^ 2
  have hN₀ (z : A × Fin d → ℝ) : 0 ≤ N z := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  have hNc : Continuous N := by
    simp only [N, sq_flatNorm]
    refine continuous_finsetSum _ fun a _ ↦ ContDiff.continuous (𝕜 := ℝ) (n := ∞) ?_
    exact contDiff_flat_integral (F := fun z x ↦ trialField e z a x ^ 2)
      ((contDiff_trialField he a).pow 2)
  have hNz (z : A × Fin d → ℝ) (h : N z = 0) : z = 0 := by
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg _).mp h
    funext i
    have h₂ := (pow_eq_zero_iff two_ne_zero).mp (h₁ i.1 (Finset.mem_univ _))
    have h₃ : ∑ k, z (i.1, k) • e k = 0 := by
      funext x
      have := (isFlat_trialField he z i.1).eq_zero h₂ x
      simpa [trialField, Finset.sum_apply] using this
    exact Fintype.linearIndependent_iff.mp hli (fun k ↦ z (i.1, k)) h₃ i.2
  have hNs (r : ℝ) (z : A × Fin d → ℝ) : N (r • z) = r ^ 2 * N z := by
    dsimp only [N]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h₁ : trialField e (r • z) a = fun x ↦ r * trialField e z a x := by
      funext x
      unfold trialField
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h₁, flatNorm_const_mul, mul_pow, sq_abs]
  -- The minimum on the unit sphere.
  obtain ⟨m, hm, hmin⟩ : ∃ m > 0, ∀ z : A × Fin d → ℝ, m * ‖z‖ ^ 2 ≤ N z := by
    rcases (Metric.sphere (0 : A × Fin d → ℝ) 1).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z ↦ ?_⟩
      have hz : z = 0 := by
        by_contra hz
        have : (‖z‖⁻¹ • z) ∈ Metric.sphere (0 : A × Fin d → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
        rw [h] at this
        exact this
      rw [hz, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact hN₀ 0
    · obtain ⟨z₁, hz₁, hle⟩ := (isCompact_sphere _ _).exists_isMinOn h hNc.continuousOn
      have hz₁' : z₁ ≠ 0 := by
        rintro rfl
        simp at hz₁
      refine ⟨N z₁, (hN₀ z₁).lt_of_ne fun h ↦ hz₁' (hNz z₁ h.symm), fun z ↦ ?_⟩
      rcases eq_or_ne z 0 with rfl | hz
      · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
        exact hN₀ 0
      · have hzn := norm_pos_iff.mpr hz
        have h₁ : (‖z‖⁻¹ • z) ∈ Metric.sphere (0 : A × Fin d → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
        have h₂ : N z₁ ≤ N (‖z‖⁻¹ • z) := hle h₁
        rw [hNs, inv_pow, le_inv_mul_iff₀ (pow_pos hzn 2)] at h₂
        linarith only [h₂]
  refine ⟨√((Finset.univ : Finset A).card * (|E| / c) / m), fun t z hz ↦ ?_⟩
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀' hm).mpr ((hmin z).trans ?_))
  have hE : S.flatEnergy n t (trialField e z) ≤ |E| := le_trans hz (le_abs_self E)
  have h₁ (a : A) : flatNorm (trialField e z a) ^ 2 ≤ |E| / c := by
    have h₂ := FlatSystem.flatL2_of_energy (t := t) (n := n) hS (isFlat_trialField he z) a []
      (Nat.zero_le n)
    have h₃ := pow_le_pow_left₀ (flatNorm_nonneg _) h₂ 2
    rw [Real.sq_sqrt (div_nonneg (FlatSystem.flatEnergy_nonneg hS) hS.pos.le)] at h₃
    exact h₃.trans (div_le_div_of_nonneg_right hE hS.pos.le)
  refine (Finset.sum_le_sum fun a _ ↦ h₁ a).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

end NLW
