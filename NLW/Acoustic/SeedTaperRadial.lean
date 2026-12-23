module

public import NLW.Acoustic.SeedTaperRoot
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial primitives in the class of the layer

Section 4.2: the mean of each coefficient of the layer expansion is found by integrating in the
radius from zero. The primitive keeps the class. Its radial derivative is the integrand, and its
derivatives in the other directions are the primitives of the derivatives.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {K : Type*} {W : SeedTaperWindow K} {f : K → Lift → ℝ} {n : ℕ}

/-- The primitive in the radius which vanishes at radius zero. -/
@[expose] def seedTaperPrim (f : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  ∫ s in (0 : ℝ)..q.1.1, f k ((s, q.1.2), q.2)

/-- A direction without its radial component. -/
@[expose] def seedTaperTangent (d : Lift) : Lift := ((0, d.1.2), d.2)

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

private theorem prim_eq (k : K) (q : Lift) :
    seedTaperPrim f k q = q.1.1 * ∫ t in (0 : ℝ)..1, f k (scale t q) := by
  have h := intervalIntegral.smul_integral_comp_mul_right (fun s ↦ f k ((s, q.1.2), q.2))
    (a := 0) (b := 1) q.1.1
  rw [zero_mul, one_mul, smul_eq_mul] at h
  exact h.symm

private theorem contDiffOn_scale (h : SeedTaperReg W f) (k : K) :
    ContDiffOn ℝ ∞ (Function.uncurry fun (q : Lift) (t : ℝ) ↦ f k (scale t q))
      (W.dom k ×ˢ Icc (0 : ℝ) 1) := by
  refine (h.smooth k).comp (f := fun p : Lift × ℝ ↦ scale p.2 p.1) ?_
    (fun p hp ↦ scale_mem hp.1 hp.2)
  unfold scale
  fun_prop

theorem SeedTaperReg.prim (h : SeedTaperReg W f) : SeedTaperReg W (seedTaperPrim f) := by
  refine ⟨fun k ↦ ?_, fun k z hz t s ↦ ?_, fun k z hz s t ↦ ?_⟩
  · have h1 := contDiffOn_unit_intervalIntegral (W.convex_dom k) (W.isOpen_dom k).uniqueDiffOn
      (contDiffOn_scale h k)
    have h2 : ContDiffOn ℝ ∞ (fun q : Lift ↦ q.1.1) (W.dom k) := by fun_prop
    exact (h2.mul h1).congr fun q _ ↦ prim_eq k q
  · refine (prim_eq k _).trans (Eq.trans ?_ (prim_eq k _).symm)
    refine congrArg (z.1 * ·) (intervalIntegral.integral_congr fun u hu ↦ ?_)
    rw [uIcc_of_le zero_le_one] at hu
    exact h.per₁ k _ (scale_mem (q := (z, (s, t))) ⟨hz, mem_univ _⟩ hu).1 t s
  · refine (prim_eq k _).trans (Eq.trans ?_ (prim_eq k _).symm)
    refine congrArg (z.1 * ·) (intervalIntegral.integral_congr fun u hu ↦ ?_)
    rw [uIcc_of_le zero_le_one] at hu
    exact h.per₂ k _ (scale_mem (q := (z, (s, t))) ⟨hz, mem_univ _⟩ hu).1 s t

private theorem line_mem {k : K} {q : Lift} (hq : q ∈ W.dom k) {s : ℝ}
    (hs : s ∈ Ioo (W.lo k) W.hi) : ((s, q.1.2), q.2) ∈ W.dom k := ⟨⟨hs, hq.1.2⟩, mem_univ _⟩

theorem SeedTaperReg.continuousOn_line (h : SeedTaperReg W f) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : ContinuousOn (fun s : ℝ ↦ f k ((s, q.1.2), q.2)) (Ioo (W.lo k) W.hi) :=
  (h.smooth k).continuousOn.comp (by fun_prop) fun _ hs ↦ line_mem hq hs

theorem SeedTaperReg.intervalIntegrable_line (h : SeedTaperReg W f) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) {a b : ℝ} (ha : a ∈ Ioo (W.lo k) W.hi) (hb : b ∈ Ioo (W.lo k) W.hi) :
    IntervalIntegrable (fun s : ℝ ↦ f k ((s, q.1.2), q.2)) MeasureTheory.volume a b :=
  ((h.continuousOn_line hq).mono (ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable

private theorem dir_prim_radial (h : SeedTaperReg W f) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    seedTaperDir ((1, 0), 0) (seedTaperPrim f) k q = f k q := by
  have h0 : (0 : ℝ) ∈ Ioo (W.lo k) W.hi := ⟨by linarith only [W.lo_lt k], W.hi_pos⟩
  have hc : ContinuousAt (fun s : ℝ ↦ f k ((s, q.1.2), q.2)) q.1.1 :=
    (h.continuousOn_line hq).continuousAt (isOpen_Ioo.mem_nhds hq.1.1)
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable_line hq h0 hq.1.1)
    ((h.continuousOn_line hq).stronglyMeasurableAtFilter isOpen_Ioo _ hq.1.1) hc
  have h2 : HasDerivAt (fun s : ℝ ↦ (((s, q.1.2), q.2) : Lift)) ((1, 0), 0) q.1.1 :=
    ((hasDerivAt_id' q.1.1).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have h3 := (h.prim.differentiableAt hq).hasFDerivAt.comp_hasDerivAt q.1.1 h2
  exact h3.unique h1

private theorem dir_prim_tangent (h : SeedTaperReg W f) {k : K} {q : Lift} (hq : q ∈ W.dom k)
    (d : Lift) : seedTaperDir (seedTaperTangent d) (seedTaperPrim f) k q =
      seedTaperPrim (seedTaperDir (seedTaperTangent d) f) k q := by
  have hopen := W.isOpen_dom k
  let A := fun p : Lift ↦ ∫ t in (0 : ℝ)..1, f k (scale t p)
  have hA : ContDiffOn ℝ ∞ A (W.dom k) :=
    contDiffOn_unit_intervalIntegral (W.convex_dom k) hopen.uniqueDiffOn (contDiffOn_scale h k)
  have hAd := (hA.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp)
  have h1 := fderivWithin_unit_intervalIntegral (W.convex_dom k) hopen.uniqueDiffOn
    (contDiffOn_scale h k) hq
  rw [fderivWithin_of_isOpen hopen hq] at h1
  have hr : HasFDerivAt (fun p : Lift ↦ p.1.1) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))) q :=
    hasFDerivAt_fst.comp q hasFDerivAt_fst
  have h2 : fderiv ℝ (seedTaperPrim f k) q = _ :=
    ((hr.mul hAd.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ prim_eq k p)).fderiv
  have h3 : seedTaperDir (seedTaperTangent d) (seedTaperPrim f) k q =
      q.1.1 * fderiv ℝ A q (seedTaperTangent d) := by
    refine (DFunLike.congr_fun h2 (seedTaperTangent d)).trans ?_
    change q.1.1 * fderiv ℝ A q (seedTaperTangent d) + A q * (0 : ℝ) = _
    rw [mul_zero, add_zero]
  rw [h3, h1, prim_eq]
  refine congrArg (q.1.1 * ·) ?_
  have hint : IntervalIntegrable (fun t ↦ fderivWithin ℝ (fun p ↦ f k (scale t p)) (W.dom k) q)
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have h4 : ContinuousOn (fun t : ℝ ↦ (fderiv ℝ (f k) (scale t q)).comp
        (fderiv ℝ (scale t) q)) (Icc 0 1) := by
      have h5 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (f k) (scale t q)) (Icc 0 1) :=
        ((h.smooth k).continuousOn_fderiv_of_isOpen hopen (by simp)).comp
          (by unfold scale; fun_prop) fun t ht ↦ scale_mem hq ht
      have h7 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (scale t) q) (Icc 0 1) := by
        have h6 : (fun t : ℝ ↦ fderiv ℝ (scale t) q) = scaleCLM :=
          funext fun t ↦ (hasFDerivAt_scale t q).fderiv
        rw [h6]
        unfold scaleCLM
        fun_prop
      exact h5.clm_comp h7
    refine h4.congr fun t ht ↦ ?_
    change fderivWithin ℝ (f k ∘ scale t) (W.dom k) q = _
    rw [fderivWithin_of_isOpen hopen hq]
    exact fderiv_comp q (h.differentiableAt (scale_mem hq ht)) (by unfold scale; fun_prop)
  rw [ContinuousLinearMap.intervalIntegral_apply hint]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  change fderivWithin ℝ (f k ∘ scale t) (W.dom k) q (seedTaperTangent d) = _
  rw [fderivWithin_of_isOpen hopen hq, fderiv_comp q (h.differentiableAt (scale_mem hq ht))
    (by unfold scale; fun_prop)]
  change fderiv ℝ (f k) (scale t q) (fderiv ℝ (scale t) q (seedTaperTangent d)) =
    fderiv ℝ (f k) (scale t q) (seedTaperTangent d)
  refine congrArg _ ?_
  rw [(hasFDerivAt_scale t q).fderiv, scaleCLM_apply]
  change (((t * (0 : ℝ), d.1.2), d.2) : Lift) = ((0, d.1.2), d.2)
  rw [mul_zero]

private theorem dir_split (d : Lift) : d = d.1.1 • (((1, 0), 0) : Lift) + seedTaperTangent d := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change d.1.1 = d.1.1 * 1 + 0
    ring
  · change d.1.2 = d.1.1 • (0 : ℝ × ℝ) + d.1.2
    rw [smul_zero, zero_add]
  · change d.2 = d.1.1 • (0 : ℝ × ℝ) + d.2
    rw [smul_zero, zero_add]

/-- The derivatives of the radial primitive. -/
theorem SeedTaperReg.dir_prim (h : SeedTaperReg W f) (d : Lift) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperDir d (seedTaperPrim f) k q =
      d.1.1 * f k q + seedTaperPrim (seedTaperDir (seedTaperTangent d) f) k q := by
  rw [← dir_prim_radial h hq, ← dir_prim_tangent h hq d, ← seedTaperDir_smul_dir,
    ← seedTaperDir_add_dir, ← dir_split]

private theorem prim_zero (h : SeedTaperJets W 0 f) : SeedTaperJets W 0 (seedTaperPrim f) := by
  obtain ⟨C, hC, b, hb⟩ := h.exists_abs_le
  have hhi := W.hi_pos
  refine seedTaperJets_zero_of_abs_le h.1.prim
    (C := (1 + W.hi) * (C * (1 + W.hi) ^ b)) (by positivity) (b + 1) fun k q hq ↦ ?_
  have hw := W.one_le_wt hq
  have hw0 := zero_le_one.trans hw
  have h1 (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖f k (scale t q)‖ ≤ C * (1 + W.hi) ^ b * W.wt q ^ b := by
    rw [uIoc_of_le zero_le_one] at ht
    have ht' := Ioc_subset_Icc_self ht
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
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h2
  rw [prim_eq, abs_mul]
  calc
    _ ≤ (1 + W.hi) * W.wt q * (C * (1 + W.hi) ^ b * W.wt q ^ b) :=
      mul_le_mul (W.abs_radius_le_wt hq) h2 (abs_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- The radial primitive preserves the class. -/
theorem SeedTaperClass.prim (h : SeedTaperClass W f) : SeedTaperClass W (seedTaperPrim f) := by
  intro n
  induction n generalizing f with
  | zero => exact prim_zero (h 0)
  | succ n ih =>
    exact (prim_zero (h 0)).succ_of_dir fun d ↦
      ((((h.const_mul (c := fun _ ↦ d.1.1) (C := |d.1.1|) fun _ ↦ le_rfl) n).add
        (ih (h.dir (seedTaperTangent d)))).congr fun k q hq ↦ h.reg.dir_prim d hq)

end NLW
