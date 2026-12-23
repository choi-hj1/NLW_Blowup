module

public import NLW.Oscillator.FreeTransfer

import NLW.Oscillator.LinearEvolution
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# The complex oscillator with a cutoff potential

The position and velocity match free waves at both endpoints. The position is
continuously differentiable on the real line, and the acceleration is prescribed
on each of the three open intervals.
-/

public section

namespace NLW

open Set Filter ContinuousLinearMap
open scoped Topology

/-- Position and velocity at time `t` of the unit-frequency free wave with amplitudes `c`. -/
@[expose] noncomputable def cutoffFreeWave (c : ℂ × ℂ) (t : ℝ) : ℂ × ℂ :=
  (c.1 * Complex.exp (Complex.I * t) + c.2 * Complex.exp (-(Complex.I * t)),
    Complex.I * (c.1 * Complex.exp (Complex.I * t) - c.2 * Complex.exp (-(Complex.I * t))))

/-- The unit-frequency free wave has its prescribed free amplitudes at every time. -/
theorem free_coeff_cutoff_free_wave (c : ℂ × ℂ) (t : ℝ) :
    (freeCoeffA 1 (fun s => (cutoffFreeWave c s).1) (fun s => (cutoffFreeWave c s).2) t,
      freeCoeffB 1 (fun s => (cutoffFreeWave c s).1) (fun s => (cutoffFreeWave c s).2) t) = c := by
  have h := freeCoeff_unique (u := 1)
    (X := fun s => (cutoffFreeWave c s).1) (V := fun s => (cutoffFreeWave c s).2)
    (t := t) (a := c.1) (b := c.2) one_ne_zero
    (by simp only [Complex.ofReal_one, one_mul, cutoffFreeWave])
    (by simp only [Complex.ofReal_one, one_mul, cutoffFreeWave])
  exact Prod.ext h.1 h.2

/-- The phase reconstructed from the two free coefficients equals the given phase. -/
theorem cutoff_free_wave_reconstruct (g v : ℝ → ℂ) (t : ℝ) :
    cutoffFreeWave (freeCoeffA 1 g v t, freeCoeffB 1 g v t) t = (g t, v t) := by
  obtain ⟨hg, hv⟩ := freeCoeff_reconstruct (u := 1) one_ne_zero g v t
  exact Prod.ext (by simpa only [Complex.ofReal_one, one_mul, cutoffFreeWave] using hg)
    (by simpa only [Complex.ofReal_one, one_mul, cutoffFreeWave] using hv)

private theorem hasDerivAt_exp_unit_mode (q : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (q * s)) (q * Complex.exp (q * t)) t := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  simpa only [mul_one, mul_comm _ q] using (hc.const_mul q).cexp

/-- The free wave solves the oscillator equation with zero potential. -/
theorem hasDerivAt_cutoff_free_wave (c : ℂ × ℂ) (t : ℝ) :
    HasDerivAt (fun s => (cutoffFreeWave c s).1) (cutoffFreeWave c t).2 t ∧
    HasDerivAt (fun s => (cutoffFreeWave c s).2) (-(cutoffFreeWave c t).1) t := by
  have hp := (hasDerivAt_exp_unit_mode Complex.I t).const_mul c.1
  have hm := (hasDerivAt_exp_unit_mode (-Complex.I) t).const_mul c.2
  simp only [neg_mul] at hm
  have hpos := hp.add hm
  have hvel := (hp.sub hm).const_mul Complex.I
  unfold cutoffFreeWave
  constructor
  · convert hpos using 1
    ring
  · convert hvel using 1
    calc
      -(c.1 * Complex.exp (Complex.I * t) + c.2 * Complex.exp (-(Complex.I * t))) =
          Complex.I ^ 2 *
            (c.1 * Complex.exp (Complex.I * t) + c.2 * Complex.exp (-(Complex.I * t))) := by
              rw [Complex.I_sq, neg_one_mul]
      _ = _ := by ring

private noncomputable def cutoffPhaseGenerator (w : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (inl ℝ ℂ ℂ).comp (snd ℝ ℂ ℂ) + (-(1 + w)) • ((inr ℝ ℂ ℂ).comp (fst ℝ ℂ ℂ))

private theorem cutoff_phase_generator_apply (w : ℂ) (p : ℂ × ℂ) :
    cutoffPhaseGenerator w p = (p.2, -((1 + w) * p.1)) := by
  simp only [cutoffPhaseGenerator, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', inl_apply, inr_apply,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, zero_add, neg_mul]

private theorem continuousOn_cutoff_phase_generator {V : ℝ → ℂ} {s : Set ℝ}
    (hV : ContinuousOn V s) : ContinuousOn (fun t => cutoffPhaseGenerator (V t)) s := by
  unfold cutoffPhaseGenerator
  exact continuousOn_const.add ((continuousOn_const.add hV).neg.smul continuousOn_const)

private theorem hasDerivAt_of_closed_interval_cover {a b t : ℝ} {g : ℝ → ℂ} {v : ℂ}
    (hab : a ≤ b)
    (hl : t ∈ Iic a → HasDerivWithinAt g v (Iic a) t)
    (hm : t ∈ Icc a b → HasDerivWithinAt g v (Icc a b) t)
    (hr : t ∈ Ici b → HasDerivWithinAt g v (Ici b) t) : HasDerivAt g v t := by
  have within_closed {s : Set ℝ} (hs : IsClosed s)
      (h : t ∈ s → HasDerivWithinAt g v s t) : HasDerivWithinAt g v s t := by
    by_cases ht : t ∈ s
    · exact h ht
    · apply hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
      exact HasFDerivWithinAt.of_notMem_closure (by rwa [hs.closure_eq])
  have h := ((within_closed isClosed_Iic hl).union (within_closed isClosed_Icc hm)).union
    (within_closed (s := Ici b) isClosed_Ici hr)
  rw [Iic_union_Icc_eq_Iic hab, Iic_union_Ici] at h
  exact hasDerivWithinAt_univ.mp h

/-- A continuous complex potential on `[a,b]` has a global cutoff trajectory for any
incoming free amplitudes. Its velocity is continuous and is the position derivative
everywhere. The acceleration is the oscillator acceleration in the interior and
the free acceleration on the two open tails. The free amplitudes are constant on
each closed tail, including its matching endpoint. -/
theorem exists_cutoff_oscillator_solution {V : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hV : ContinuousOn V (Icc a b)) (c : ℂ × ℂ) :
    ∃ (g v : ℝ → ℂ) (d : ℂ × ℂ),
      Continuous v ∧
      (∀ t, HasDerivAt g (v t) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt v (-((1 + V t) * g t)) t) ∧
      (∀ t, t < a ∨ b < t → HasDerivAt v (-(g t)) t) ∧
      (∀ t ≤ a, (freeCoeffA 1 g v t, freeCoeffB 1 g v t) = c) ∧
      (∀ t ≥ b, (freeCoeffA 1 g v t, freeCoeffB 1 g v t) = d) := by
  obtain ⟨u, hua, hu⟩ := exists_hasDerivAt_affine_ode_on_Icc
    (continuousOn_cutoff_phase_generator hV) (g := fun _ => 0) continuousOn_const
    ⟨le_rfl, hab⟩ (cutoffFreeWave c a)
  have hmid (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => (u s).1) (u t).2 t ∧
      HasDerivAt (fun s => (u s).2) (-((1 + V t) * (u t).1)) t := by
    have h := hu t ht
    rw [add_zero, cutoff_phase_generator_apply] at h
    exact ⟨(fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t h,
      (snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t h⟩
  let d := (freeCoeffA 1 (fun s => (u s).1) (fun s => (u s).2) b,
    freeCoeffB 1 (fun s => (u s).1) (fun s => (u s).2) b)
  have hub : cutoffFreeWave d b = u b :=
    cutoff_free_wave_reconstruct (fun s => (u s).1) (fun s => (u s).2) b
  let w (t : ℝ) := if t < a then cutoffFreeWave c t else if b < t then cutoffFreeWave d t else u t
  have wm : EqOn w u (Icc a b) := fun t ht => by
    simp only [w, not_lt.mpr ht.1, not_lt.mpr ht.2, ite_false]
  have wl : EqOn w (cutoffFreeWave c) (Iic a) := by
    intro t ht
    rcases ht.lt_or_eq with h | rfl
    · simp only [w, ite_eq_left h]
    · exact (wm ⟨le_rfl, hab⟩).trans hua
  have wr : EqOn w (cutoffFreeWave d) (Ici b) := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · simp only [w, not_lt.mpr (hab.trans ht), ite_false, ite_eq_left h]
    · subst t
      exact (wm ⟨hab, le_rfl⟩).trans hub.symm
  let g (t : ℝ) := (w t).1
  let v (t : ℝ) := (w t).2
  have hl (t : ℝ) (ht : t ∈ Iic a) :
      HasDerivWithinAt g (v t) (Iic a) t ∧ HasDerivWithinAt v (-(g t)) (Iic a) t := by
    have h := hasDerivAt_cutoff_free_wave c t
    refine ⟨?_, ?_⟩
    · rw [show v t = (cutoffFreeWave c t).2 from congrArg Prod.snd (wl ht)]
      exact h.1.hasDerivWithinAt.congr_of_mem (fun _ hs => congrArg Prod.fst (wl hs)) ht
    · rw [show g t = (cutoffFreeWave c t).1 from congrArg Prod.fst (wl ht)]
      exact h.2.hasDerivWithinAt.congr_of_mem (fun _ hs => congrArg Prod.snd (wl hs)) ht
  have hm (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt g (v t) (Icc a b) t ∧
      HasDerivWithinAt v (-((1 + V t) * g t)) (Icc a b) t := by
    have h := hmid t ht
    refine ⟨?_, ?_⟩
    · rw [show v t = (u t).2 from congrArg Prod.snd (wm ht)]
      exact h.1.hasDerivWithinAt.congr_of_mem (fun _ hs => congrArg Prod.fst (wm hs)) ht
    · rw [show g t = (u t).1 from congrArg Prod.fst (wm ht)]
      exact h.2.hasDerivWithinAt.congr_of_mem (fun _ hs => congrArg Prod.snd (wm hs)) ht
  have hr (t : ℝ) (ht : t ∈ Ici b) :
      HasDerivWithinAt g (v t) (Ici b) t ∧ HasDerivWithinAt v (-(g t)) (Ici b) t := by
    have h := hasDerivAt_cutoff_free_wave d t
    refine ⟨?_, ?_⟩
    · rw [show v t = (cutoffFreeWave d t).2 from congrArg Prod.snd (wr ht)]
      exact h.1.hasDerivWithinAt.congr_of_mem (fun _ hs => congrArg Prod.fst (wr hs)) ht
    · rw [show g t = (cutoffFreeWave d t).1 from congrArg Prod.fst (wr ht)]
      exact h.2.hasDerivWithinAt.congr_of_mem (fun _ hs => congrArg Prod.snd (wr hs)) ht
  refine ⟨g, v, d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hvl : ContinuousOn v (Iic a) := fun t ht => (hl t ht).2.continuousWithinAt
    have hvm : ContinuousOn v (Icc a b) := fun t ht => (hm t ht).2.continuousWithinAt
    have hvr : ContinuousOn v (Ici b) := fun t ht => (hr t ht).2.continuousWithinAt
    have hc := (hvl.union_of_isClosed hvm isClosed_Iic isClosed_Icc).union_of_isClosed
      hvr (isClosed_Iic.union isClosed_Icc) isClosed_Ici
    rwa [Iic_union_Icc_eq_Iic hab, Iic_union_Ici, continuousOn_univ] at hc
  · exact fun t => hasDerivAt_of_closed_interval_cover hab
      (fun ht => (hl t ht).1) (fun ht => (hm t ht).1) (fun ht => (hr t ht).1)
  · exact fun t ht => ((hm t (Ioo_subset_Icc_self ht)).2).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro t ht
    rcases ht with ht | ht
    · exact ((hl t ht.le).2).hasDerivAt (Iic_mem_nhds ht)
    · exact ((hr t ht.le).2).hasDerivAt (Ici_mem_nhds ht)
  · intro t ht
    simpa only [freeCoeffA, freeCoeffB, g, v, wl ht] using free_coeff_cutoff_free_wave c t
  · intro t ht
    simpa only [freeCoeffA, freeCoeffB, g, v, wr ht] using free_coeff_cutoff_free_wave d t

/-- The cutoff problem on `[-R,R]` with incoming amplitudes `(1,0)` has a
continuously differentiable scalar solution. Its second derivative solves the
potential equation on the interior and the free equation on the open tails. -/
theorem exists_normalized_cutoff_oscillator_solution {V : ℝ → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hV : ContinuousOn V (Icc (-R) R)) :
    ∃ (g : ℝ → ℂ) (d : ℂ × ℂ),
      Differentiable ℝ g ∧ Continuous (deriv g) ∧
      (∀ t ∈ Ioo (-R) R, HasDerivAt (deriv g) (-((1 + V t) * g t)) t) ∧
      (∀ t, t < -R ∨ R < t → HasDerivAt (deriv g) (-(g t)) t) ∧
      (∀ t ≤ -R, (freeCoeffA 1 g (deriv g) t, freeCoeffB 1 g (deriv g) t) = (1, 0)) ∧
      (∀ t ≥ R, (freeCoeffA 1 g (deriv g) t, freeCoeffB 1 g (deriv g) t) = d) := by
  obtain ⟨g, v, d, hv, hg, hm, ht, hl, hr⟩ :=
    exists_cutoff_oscillator_solution ((neg_nonpos.mpr hR).trans hR) hV (1, 0)
  have heq : deriv g = v := funext fun t => (hg t).deriv
  refine ⟨g, d, fun t => (hg t).differentiableAt, ?_⟩
  rw [heq]
  exact ⟨hv, hm, ht, hl, hr⟩

private theorem hasDerivWithinAt_Icc_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u F : ℝ → E} {a b : ℝ} (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivAt u (F t) t) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt u (F t) (Icc a b) t := by
  have hmap : Continuous (fun z : E => smulRight (1 : ℝ →L[ℝ] ℝ) z) :=
    (isBoundedBilinearMap_smulRight : IsBoundedBilinearMap ℝ _).continuous_right
  have hcont : ContinuousWithinAt (fun s => smulRight (1 : ℝ →L[ℝ] ℝ) (F s)) (Ioo a b) t :=
    hmap.continuousAt.comp_continuousWithinAt ((hF t ht).mono Ioo_subset_Icc_self)
  have hlim : Tendsto (fun s => fderiv ℝ u s) (𝓝[Ioo a b] t)
      (𝓝 (smulRight (1 : ℝ →L[ℝ] ℝ) (F t))) := by
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h s hs).hasFDerivAt.fderiv.symm
  have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
    (convex_Ioo a b) isOpen_Ioo
    (fun s hs => (hu s (closure_Ioo hab.ne ▸ hs)).mono Ioo_subset_Icc_self) hlim
  rw [closure_Ioo hab.ne] at hh
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr hh

/-- Continuous phase trajectories solving the complex oscillator in the open interval
agree on the closed interval if their initial free amplitudes agree. -/
theorem eqOn_cutoff_oscillator_of_eq_incoming {V g v G U : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hV : ContinuousOn V (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hG : ContinuousOn G (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivAt g (v t) t ∧ HasDerivAt v (-((1 + V t) * g t)) t)
    (H : ∀ t ∈ Ioo a b, HasDerivAt G (U t) t ∧ HasDerivAt U (-((1 + V t) * G t)) t)
    (h₀ : (freeCoeffA 1 g v a, freeCoeffB 1 g v a) =
      (freeCoeffA 1 G U a, freeCoeffB 1 G U a)) :
    EqOn (fun t => (g t, v t)) (fun t => (G t, U t)) (Icc a b) := by
  have ha : (g a, v a) = (G a, U a) := by
    rw [← cutoff_free_wave_reconstruct g v a, ← cutoff_free_wave_reconstruct G U a, h₀]
  rcases hab.lt_or_eq with hab | rfl
  · apply eqOn_of_hasDerivWithinAt_affine_ode (g := fun _ => 0)
      (continuousOn_cutoff_phase_generator hV) ⟨le_rfl, hab.le⟩ _ _ ha
    all_goals simp only [add_zero, cutoff_phase_generator_apply]
    · exact hasDerivWithinAt_Icc_of_continuousOn hab (hg.prodMk hv)
        (hv.prodMk (((continuousOn_const.add hV).mul hg).neg))
        (fun t ht => (h t ht).1.prodMk (h t ht).2)
    · exact hasDerivWithinAt_Icc_of_continuousOn hab (hG.prodMk hU)
        (hU.prodMk (((continuousOn_const.add hV).mul hG).neg))
        (fun t ht => (H t ht).1.prodMk (H t ht).2)
  · intro t ht
    have ht' : t = a := le_antisymm ht.2 ht.1
    subst t
    exact ha

/-- The outgoing free amplitudes at the right cutoff are determined by the incoming
amplitudes among all continuous phase trajectories solving the equation in the interior. -/
theorem cutoff_transfer_output_unique {V g v G U : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hV : ContinuousOn V (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hG : ContinuousOn G (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivAt g (v t) t ∧ HasDerivAt v (-((1 + V t) * g t)) t)
    (H : ∀ t ∈ Ioo a b, HasDerivAt G (U t) t ∧ HasDerivAt U (-((1 + V t) * G t)) t)
    (h₀ : (freeCoeffA 1 g v a, freeCoeffB 1 g v a) =
      (freeCoeffA 1 G U a, freeCoeffB 1 G U a)) :
    (freeCoeffA 1 g v b, freeCoeffB 1 g v b) = (freeCoeffA 1 G U b, freeCoeffB 1 G U b) := by
  have hb := eqOn_cutoff_oscillator_of_eq_incoming hab hV hg hv hG hU h H h₀
    (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  have hp : g b = G b := congrArg Prod.fst hb
  have hvb : v b = U b := congrArg Prod.snd hb
  simp only [freeCoeffA, freeCoeffB, hp, hvb]

end NLW
