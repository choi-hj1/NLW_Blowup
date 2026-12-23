module

public import NLW.Acoustic.SeedTaperGood
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Taylor's formula in the scaled null coordinate

Section 4.2: Taylor's formula in `x = (κ - 1)/ε`, used to compare traces on the moving graphs with
traces at `κ = 1`. The remainder is an average of a derivative along a segment. Averages of families
in the class belong to the class.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {K : Type*} {W : SeedTaperWindow K} {f : K → Lift → ℝ} {n : ℕ}

/-- The average of `t^j f(t x)` over the segment from zero, in the first
variable. -/
@[expose] def seedTaperAvg (j : ℕ) (f : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ j * f k ((t * q.1.1, q.1.2), q.2)

/-- The value at zero of the first variable. -/
@[expose] def seedTaperZero (f : K → Lift → ℝ) (k : K) (q : Lift) : ℝ := f k ((0, q.1.2), q.2)

private def scale (t : ℝ) (q : Lift) : Lift := ((t * q.1.1, q.1.2), q.2)

private def scaleCLM (t : ℝ) : Lift →L[ℝ] Lift :=
  let F := ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)
  (((0 : Lift →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp F)).prod
    (ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))) +
      t • ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp F).prod
        (0 : Lift →L[ℝ] ℝ × ℝ)).prod (0 : Lift →L[ℝ] ℝ × ℝ))

private theorem scaleCLM_apply (t : ℝ) (q : Lift) : scaleCLM t q = scale t q := by
  change (((0 : ℝ) + t * q.1.1, q.1.2 + t • (0 : ℝ × ℝ)), q.2 + t • (0 : ℝ × ℝ)) = _
  rw [zero_add, smul_zero, add_zero, add_zero]
  rfl

private theorem hasFDerivAt_scale (t : ℝ) (q : Lift) : HasFDerivAt (scale t) (scaleCLM t) q :=
  (scaleCLM t).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ (scaleCLM_apply t p).symm)

private theorem scale_mem {k : K} {q : Lift} (hq : q ∈ W.dom k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    scale t q ∈ W.dom k := by
  have h1 : (0 : ℝ) ∈ Ioo (W.lo k) W.hi := ⟨by linarith only [W.lo_lt k], W.hi_pos⟩
  have h2 := (convex_Ioo (W.lo k) W.hi) h1 hq.1.1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [smul_zero, zero_add, smul_eq_mul] at h2
  exact ⟨⟨h2, hq.1.2⟩, mem_univ _⟩

private theorem contDiffOn_scale (h : SeedTaperReg W f) (j : ℕ) (k : K) :
    ContDiffOn ℝ ∞ (Function.uncurry fun (q : Lift) (t : ℝ) ↦ t ^ j * f k (scale t q))
      (W.dom k ×ˢ Icc (0 : ℝ) 1) := by
  refine ContDiffOn.mul (by fun_prop) ((h.smooth k).comp (f := fun p : Lift × ℝ ↦ scale p.2 p.1) ?_
    (fun p hp ↦ scale_mem hp.1 hp.2))
  unfold scale
  fun_prop

theorem SeedTaperReg.avg (h : SeedTaperReg W f) (j : ℕ) : SeedTaperReg W (seedTaperAvg j f) := by
  refine ⟨fun k ↦ contDiffOn_unit_intervalIntegral (W.convex_dom k)
    (W.isOpen_dom k).uniqueDiffOn (contDiffOn_scale h j k), fun k z hz t s ↦ ?_,
      fun k z hz s t ↦ ?_⟩
  · refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    exact congrArg (u ^ j * ·)
      (h.per₁ k _ (scale_mem (q := (z, (s, t))) ⟨hz, mem_univ _⟩ hu).1 t s)
  · refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    exact congrArg (u ^ j * ·)
      (h.per₂ k _ (scale_mem (q := (z, (s, t))) ⟨hz, mem_univ _⟩ hu).1 s t)

/-- The derivatives of the averages are averages of derivatives. -/
theorem SeedTaperReg.dir_avg (h : SeedTaperReg W f) (j : ℕ) (d : Lift) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperDir d (seedTaperAvg j f) k q =
      d.1.1 * seedTaperAvg (j + 1) (seedTaperDir ((1, 0), 0) f) k q +
        seedTaperAvg j (seedTaperDir (seedTaperTangent d) f) k q := by
  have hopen := W.isOpen_dom k
  have h1 := fderivWithin_unit_intervalIntegral (W.convex_dom k) hopen.uniqueDiffOn
    (contDiffOn_scale h j k) hq
  rw [fderivWithin_of_isOpen hopen hq] at h1
  have hslice {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      fderivWithin ℝ (fun p ↦ t ^ j * f k (scale t p)) (W.dom k) q =
        t ^ j • (fderiv ℝ (f k) (scale t q)).comp (scaleCLM t) := by
    rw [fderivWithin_of_isOpen hopen hq]
    exact (((h.differentiableAt (scale_mem hq ht)).hasFDerivAt.comp q
      (hasFDerivAt_scale t q)).const_mul (t ^ j)).fderiv
  have hint : IntervalIntegrable (fun t ↦ fderivWithin ℝ (fun p ↦ t ^ j * f k (scale t p))
      (W.dom k) q) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have h5 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (f k) (scale t q)) (Icc 0 1) :=
      ((h.smooth k).continuousOn_fderiv_of_isOpen hopen (by simp)).comp
        (by unfold scale; fun_prop) fun t ht ↦ scale_mem hq ht
    have h6 : ContinuousOn (fun t : ℝ ↦ scaleCLM t) (Icc 0 1) := by
      unfold scaleCLM
      fun_prop
    exact ((continuousOn_id.pow j).smul (h5.clm_comp h6)).congr fun t ht ↦ hslice ht
  have hline (e : Lift) : IntervalIntegrable
      (fun t ↦ fderiv ℝ (f k) (scale t q) e) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact (((h.smooth k).continuousOn_fderiv_of_isOpen hopen (by simp)).comp
      (by unfold scale; fun_prop) fun t ht ↦ scale_mem hq ht).clm_apply continuousOn_const
  have h2 : seedTaperDir d (seedTaperAvg j f) k q = ∫ t in (0 : ℝ)..1,
      (d.1.1 * (t ^ (j + 1) * fderiv ℝ (f k) (scale t q) ((1, 0), 0)) +
        t ^ j * fderiv ℝ (f k) (scale t q) (seedTaperTangent d)) := by
    refine (DFunLike.congr_fun h1 d).trans ?_
    rw [ContinuousLinearMap.intervalIntegral_apply hint]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    change fderivWithin ℝ (fun p ↦ t ^ j * f k (scale t p)) (W.dom k) q d = _
    rw [hslice ht]
    change t ^ j * fderiv ℝ (f k) (scale t q) (scaleCLM t d) = _
    have h3 : scaleCLM t d = (t * d.1.1) • (((1, 0), 0) : Lift) + seedTaperTangent d := by
      rw [scaleCLM_apply]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · change t * d.1.1 = t * d.1.1 * 1 + 0
        ring
      · change d.1.2 = (t * d.1.1) • (0 : ℝ × ℝ) + d.1.2
        rw [smul_zero, zero_add]
      · change d.2 = (t * d.1.1) • (0 : ℝ × ℝ) + d.2
        rw [smul_zero, zero_add]
    rw [h3, map_add, map_smul, smul_eq_mul]
    ring
  have hpow (i : ℕ) (e : Lift) : IntervalIntegrable
      (fun t ↦ t ^ i * fderiv ℝ (f k) (scale t q) e) MeasureTheory.volume 0 1 :=
    (hline e).continuousOn_mul (by fun_prop)
  rw [h2, intervalIntegral.integral_add ((hpow (j + 1) _).const_mul _) (hpow j _),
    intervalIntegral.integral_const_mul]
  rfl

private theorem avg_zero (h : SeedTaperJets W 0 f) (j : ℕ) :
    SeedTaperJets W 0 (seedTaperAvg j f) := by
  obtain ⟨C, hC, b, hb⟩ := h.exists_abs_le
  have hhi := W.hi_pos
  refine seedTaperJets_zero_of_abs_le (h.1.avg j) (C := C * (1 + W.hi) ^ b) (by positivity) b
    fun k q hq ↦ ?_
  have h1 (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖t ^ j * f k (scale t q)‖ ≤ C * (1 + W.hi) ^ b * W.wt q ^ b := by
    rw [uIoc_of_le zero_le_one] at ht
    have ht' := Ioc_subset_Icc_self ht
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos ht.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht'.1 ht'.2)).trans ?_
    refine (hb k _ (scale_mem hq ht')).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (W.one_le_wt (scale_mem hq ht'))) ?_ _) hC
    have h2 : q.1.1 < W.hi := hq.1.1.2
    change 1 + W.hi - t * q.1.1 ≤ (1 + W.hi) * (1 + W.hi - q.1.1)
    rcases le_total 0 q.1.1 with h3 | h3
    · have h4 := mul_nonneg ht'.1 h3
      nlinarith only [h2, h4, hhi]
    · have h4 := mul_nonneg (sub_nonneg.mpr ht'.2) (neg_nonneg.mpr h3)
      nlinarith only [h2, h3, h4, hhi]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rwa [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h2

/-- The averages preserve the class. -/
theorem SeedTaperClass.avg (h : SeedTaperClass W f) (j : ℕ) :
    SeedTaperClass W (seedTaperAvg j f) := by
  intro n
  induction n generalizing f j with
  | zero => exact avg_zero (h 0) j
  | succ n ih =>
    exact (avg_zero (h 0) j).succ_of_dir fun d ↦
      ((((seedTaperClass_const (W := W) (c := fun _ : K ↦ d.1.1) (C := |d.1.1|)
        (fun _ ↦ le_rfl) n).mul (ih (h.dir _) (j + 1))).add
          (ih (h.dir (seedTaperTangent d)) j)).congr
          fun k q hq ↦ h.reg.dir_avg j d hq)

/-- Taylor's formula of first order in the first variable. -/
theorem SeedTaperReg.eq_zero_add (h : SeedTaperReg W f) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    f k q = seedTaperZero f k q + q.1.1 * seedTaperAvg 0 (seedTaperDir ((1, 0), 0) f) k q := by
  have h1 (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun t ↦ f k (scale t q))
      (q.1.1 * seedTaperDir ((1, 0), 0) f k (scale t q)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h2 : HasDerivAt (fun t : ℝ ↦ scale t q) (q.1.1 • (((1, 0), 0) : Lift)) t := by
      have h3 : HasDerivAt (fun t : ℝ ↦ (((t * q.1.1, q.1.2), q.2) : Lift))
          ((1 * q.1.1, 0), 0) t :=
        (((hasDerivAt_id' t).mul_const q.1.1).prodMk (hasDerivAt_const _ _)).prodMk
          (hasDerivAt_const _ _)
      refine h3.congr_deriv (Prod.ext (Prod.ext ?_ ?_) ?_)
      · exact mul_comm _ _
      · exact (smul_zero _).symm
      · exact (smul_zero _).symm
    have h3 := (h.differentiableAt (scale_mem hq ht)).hasFDerivAt.comp_hasDerivAt t h2
    rw [map_smul, smul_eq_mul] at h3
    exact h3
  have hc : ContinuousOn (fun t ↦ q.1.1 * seedTaperDir ((1, 0), 0) f k (scale t q)) (Icc 0 1) := by
    refine continuousOn_const.mul (((h.dir _).smooth k).continuousOn.comp
      (by unfold scale; fun_prop) fun t ht ↦ scale_mem hq ht)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at h2
  have h3 : scale 1 q = q := by
    unfold scale
    rw [one_mul]
  have h4 : scale 0 q = ((0, q.1.2), q.2) := by
    unfold scale
    rw [zero_mul]
  rw [h3, h4] at h2
  have h5 : seedTaperAvg 0 (seedTaperDir ((1, 0), 0) f) k q =
      ∫ t in (0 : ℝ)..1, seedTaperDir ((1, 0), 0) f k (scale t q) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [pow_zero, one_mul]
      rfl
  rw [h5, h2]
  exact (add_sub_cancel _ _).symm

end NLW
