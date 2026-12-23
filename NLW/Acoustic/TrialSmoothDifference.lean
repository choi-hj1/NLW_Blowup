module

public import NLW.Acoustic.GraphTrialTaylorCoefficients
public import NLW.Scalar.TrialSmoothedProfile

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stability of trial residual jets under coefficient smoothing -/

public section

open Set Function Filter ContinuousLinearMap
open scoped ContDiff Topology BigOperators

namespace NLW

section Comparison

variable {I X F G Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Two families of germs have bounded jets through order `n`, and their
difference jets are bounded by the same constant times the given weight. -/
structure TrialJetComparison (x : I → X) (w : I → ℝ) (n : ℕ)
    (f g : I → X → F) : Prop where
  smooth_left : ∀ i, ContDiffAt ℝ n (f i) (x i)
  smooth_right : ∀ i, ContDiffAt ℝ n (g i) (x i)
  bounds : ∃ C ≥ (0 : ℝ), ∀ i k, k ≤ n →
    ‖iteratedFDeriv ℝ k (f i) (x i)‖ ≤ C ∧
    ‖iteratedFDeriv ℝ k (g i) (x i)‖ ≤ C ∧
    ‖iteratedFDeriv ℝ k (f i - g i) (x i)‖ ≤ C * w i

namespace TrialJetComparison

variable {x : I → X} {w : I → ℝ} {n : ℕ}
  {f g : I → X → F} {u v : I → X → G}

/-- A jet comparison restricts to lower orders. -/
theorem of_le (h : TrialJetComparison x w n f g) {m : ℕ} (hm : m ≤ n) :
    TrialJetComparison x w m f g := by
  obtain ⟨C, hC, hb⟩ := h.bounds
  exact ⟨fun i => (h.smooth_left i).of_le (Nat.cast_le.mpr hm),
    fun i => (h.smooth_right i).of_le (Nat.cast_le.mpr hm),
    ⟨C, hC, fun i k hk => hb i k (hk.trans hm)⟩⟩

/-- Eventual equality at the evaluation points preserves the comparison. -/
theorem congr (h : TrialJetComparison x w n f g) {f' g' : I → X → F}
    (hf : ∀ i, f i =ᶠ[𝓝 (x i)] f' i) (hg : ∀ i, g i =ᶠ[𝓝 (x i)] g' i) :
    TrialJetComparison x w n f' g' := by
  obtain ⟨C, hC, hb⟩ := h.bounds
  refine ⟨fun i => (h.smooth_left i).congr_of_eventuallyEq (hf i).symm,
    fun i => (h.smooth_right i).congr_of_eventuallyEq (hg i).symm,
    ⟨C, hC, fun i k hk => ?_⟩⟩
  rw [← ((hf i).iteratedFDeriv ℝ k).eq_of_nhds, ← ((hg i).iteratedFDeriv ℝ k).eq_of_nhds,
    ← (((hf i).sub (hg i)).iteratedFDeriv ℝ k).eq_of_nhds]
  exact hb i k hk

/-- A common uniformly bounded family of constant germs has zero error. -/
theorem const (hw : ∀ i, 0 ≤ w i) (c : I → F) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i, ‖c i‖ ≤ B) :
    TrialJetComparison x w n (fun i _ => c i) (fun i _ => c i) := by
  refine ⟨fun _ => contDiffAt_const, fun _ => contDiffAt_const, ⟨B, hB, ?_⟩⟩
  intro i k _
  have hzero : (fun _ : X => c i) - (fun _ => c i) = 0 := sub_self _
  rw [hzero]
  have h0 : ‖iteratedFDeriv ℝ k (0 : X → F) (x i)‖ = 0 := by
    cases k <;> simp
  rw [h0]
  refine ⟨?_, ?_, mul_nonneg hB (hw i)⟩ <;>
    cases k <;> simp [norm_iteratedFDeriv_zero, iteratedFDeriv_const_of_ne, hc, hB]

/-- Applying the Fréchet derivative consumes one available jet order. -/
theorem derivative (h : TrialJetComparison x w (n + 1) f g) :
    TrialJetComparison x w n (fun i => fderiv ℝ (f i)) (fun i => fderiv ℝ (g i)) := by
  obtain ⟨C, hC, hb⟩ := h.bounds
  refine ⟨fun i => (h.smooth_left i).fderiv_right (by exact_mod_cast (le_refl (n + 1))),
    fun i => (h.smooth_right i).fderiv_right (by exact_mod_cast (le_refl (n + 1))),
    ⟨C, hC, fun i k hk => ?_⟩⟩
  have he : fderiv ℝ (f i - g i) =ᶠ[𝓝 (x i)] fderiv ℝ (f i) - fderiv ℝ (g i) := by
    filter_upwards [(h.smooth_left i).eventually (by simp),
      (h.smooth_right i).eventually (by simp)] with y hf hg
    exact fderiv_sub (hf.differentiableAt (by simp))
      (hg.differentiableAt (by simp))
  rw [← (he.iteratedFDeriv ℝ k).eq_of_nhds]
  simp only [norm_iteratedFDeriv_fderiv]
  exact hb i (k + 1) (Nat.succ_le_succ hk)

/-- Linear maps preserve the jet estimate with the operator norm as cost. -/
theorem linear (h : TrialJetComparison x w n f g) (L : F →L[ℝ] G) :
    TrialJetComparison x w n (fun i => L ∘ f i) (fun i => L ∘ g i) := by
  obtain ⟨C, hC, hb⟩ := h.bounds
  refine ⟨fun i => L.contDiff.contDiffAt.comp _ (h.smooth_left i),
    fun i => L.contDiff.contDiffAt.comp _ (h.smooth_right i),
    ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, fun i k hk => ?_⟩⟩
  have hk' : (k : ℕ∞ω) ≤ n := Nat.cast_le.mpr hk
  have ⟨ha, hb, hc⟩ := hb i k hk
  rw [show L ∘ f i - L ∘ g i = L ∘ (f i - g i) by
    funext z; exact (L.map_sub (f i z) (g i z)).symm, mul_assoc]
  exact ⟨(L.norm_iteratedFDeriv_comp_left (h.smooth_left i) hk').trans
      (mul_le_mul_of_nonneg_left ha (norm_nonneg _)),
    (L.norm_iteratedFDeriv_comp_left (h.smooth_right i) hk').trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _)),
    (L.norm_iteratedFDeriv_comp_left ((h.smooth_left i).sub (h.smooth_right i)) hk').trans
      (mul_le_mul_of_nonneg_left hc (norm_nonneg _))⟩

/-- The sum of two pairs of bounded jets has the sum of their error bounds. -/
theorem add {u v : I → X → F} (h : TrialJetComparison x w n f g)
    (h' : TrialJetComparison x w n u v) :
    TrialJetComparison x w n (fun i => f i + u i) (fun i => g i + v i) := by
  obtain ⟨A, hA, hFA⟩ := h.bounds
  obtain ⟨B, hB, hUB⟩ := h'.bounds
  refine ⟨fun i => (h.smooth_left i).add (h'.smooth_left i),
    fun i => (h.smooth_right i).add (h'.smooth_right i),
    ⟨A + B, add_nonneg hA hB, fun i k hk => ?_⟩⟩
  have hf := (h.smooth_left i).of_le (Nat.cast_le.mpr hk)
  have hg := (h.smooth_right i).of_le (Nat.cast_le.mpr hk)
  have hu := (h'.smooth_left i).of_le (Nat.cast_le.mpr hk)
  have hv := (h'.smooth_right i).of_le (Nat.cast_le.mpr hk)
  rw [iteratedFDeriv_add_apply hf hu, iteratedFDeriv_add_apply hg hv,
    show f i + u i - (g i + v i) = (f i - g i) + (u i - v i) by abel,
    iteratedFDeriv_add_apply (f := f i - g i) (g := u i - v i) (hf.sub hg) (hu.sub hv), add_mul]
  exact ⟨(norm_add_le _ _).trans (add_le_add (hFA i k hk).1 (hUB i k hk).1),
    (norm_add_le _ _).trans (add_le_add (hFA i k hk).2.1 (hUB i k hk).2.1),
    (norm_add_le _ _).trans (add_le_add (hFA i k hk).2.2 (hUB i k hk).2.2)⟩

/-- Subtraction preserves bounded jets and the shared error weight. -/
theorem sub {u v : I → X → F} (h : TrialJetComparison x w n f g)
    (h' : TrialJetComparison x w n u v) :
    TrialJetComparison x w n (fun i => f i - u i) (fun i => g i - v i) := by
  have hneg := h'.linear (-ContinuousLinearMap.id ℝ F)
  refine (h.add hneg).congr (fun i => ?_) (fun i => ?_) <;>
    filter_upwards with z <;> simp [sub_eq_add_neg]

/-- Pairing two comparisons preserves their order and error weight. -/
theorem prod (h : TrialJetComparison x w n f g) (h' : TrialJetComparison x w n u v) :
    TrialJetComparison x w n (fun i z => (f i z, u i z)) (fun i z => (g i z, v i z)) :=
  ((h.linear (ContinuousLinearMap.inl ℝ F G)).add
    (h'.linear (ContinuousLinearMap.inr ℝ F G))).congr (fun i => by
      filter_upwards with z; simp) (fun i => by filter_upwards with z; simp)

private theorem bilinear_bound (L : F →L[ℝ] G →L[ℝ] Y)
    {a : X → F} {b : X → G} {z : X} {k : ℕ} {A B : ℝ}
    (ha : ContDiffAt ℝ k a z) (hb : ContDiffAt ℝ k b z) (hA : 0 ≤ A)
    (hba : ∀ j ≤ k, ‖iteratedFDeriv ℝ j a z‖ ≤ A)
    (hbb : ∀ j ≤ k, ‖iteratedFDeriv ℝ j b z‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun y => L (a y) (b y)) z‖ ≤
      (‖L‖ * (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ))) * (A * B) := by
  have hnear := (ha.eventually (by simp)).and (hb.eventually (by simp))
  obtain ⟨t, hts, ho, hst⟩ := mem_nhds_iff.mp hnear
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear
    (fun y hy => (hts hy).1.contDiffWithinAt)
    (fun y hy => (hts hy).2.contDiffWithinAt) ho.uniqueDiffOn hst
    (le_refl (k : ℕ∞ω))
  simp only [iteratedFDerivWithin_of_isOpen _ ho hst] at h
  refine h.trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (norm_nonneg L)
  have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hba j hjk) (hbb _ (Nat.sub_le _ _)) (norm_nonneg _) hA) (Nat.cast_nonneg _)

/-- Bounded bilinear operations preserve jet comparison, including the full
difference by expanding one changed input at a time. -/
theorem bilinear (h : TrialJetComparison x w n f g)
    (h' : TrialJetComparison x w n u v) (hw : ∀ i, 0 ≤ w i)
    (L : F →L[ℝ] G →L[ℝ] Y) :
    TrialJetComparison x w n (fun i z => L (f i z) (u i z)) (fun i z => L (g i z) (v i z)) := by
  obtain ⟨A, hA, hFA⟩ := h.bounds
  obtain ⟨B, hB, hUB⟩ := h'.bounds
  let M (k : ℕ) : ℝ := ‖L‖ * (2 : ℝ) ^ k
  have hM (k : ℕ) : 0 ≤ M k := by unfold M; positivity
  have hMM (k : ℕ) (hk : k ≤ n) : M k ≤ M n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (norm_nonneg L)
  have hc (k : ℕ) : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  refine ⟨fun i => (L.contDiff.contDiffAt.comp _ (h.smooth_left i)).clm_apply (h'.smooth_left i),
    fun i => (L.contDiff.contDiffAt.comp _ (h.smooth_right i)).clm_apply (h'.smooth_right i),
    ⟨M n * (A * B + A * B), by positivity, ?_⟩⟩
  intro i k hk
  have hf := (h.smooth_left i).of_le (Nat.cast_le.mpr hk)
  have hg := (h.smooth_right i).of_le (Nat.cast_le.mpr hk)
  have hu := (h'.smooth_left i).of_le (Nat.cast_le.mpr hk)
  have hv := (h'.smooth_right i).of_le (Nat.cast_le.mpr hk)
  have hmain : M k * (A * B) ≤ M n * (A * B + A * B) :=
    mul_le_mul (hMM k hk) (le_add_of_nonneg_right (mul_nonneg hA hB)) (mul_nonneg hA hB) (hM _)
  refine ⟨?_, ?_, ?_⟩
  · have hval := bilinear_bound L hf hu hA
      (fun j hj => (hFA i j (hj.trans hk)).1) (fun j hj => (hUB i j (hj.trans hk)).1)
    rw [hc] at hval
    exact hval.trans hmain
  · have hval := bilinear_bound L hg hv hA
      (fun j hj => (hFA i j (hj.trans hk)).2.1) (fun j hj => (hUB i j (hj.trans hk)).2.1)
    rw [hc] at hval
    exact hval.trans hmain
  · let P := fun z => L ((f i - g i) z) (u i z)
    let Q := fun z => L (g i z) ((u i - v i) z)
    have he : (fun z => L (f i z) (u i z)) - (fun z => L (g i z) (v i z)) = P + Q := by
      funext z
      simp only [P, Q, Pi.sub_apply, Pi.add_apply, map_sub, sub_apply]
      abel
    rw [he, iteratedFDeriv_add_apply (f := P) (g := Q)
      ((L.contDiff.contDiffAt.comp _ (hf.sub hg)).clm_apply hu)
      ((L.contDiff.contDiffAt.comp _ hg).clm_apply (hu.sub hv))]
    have hp := bilinear_bound L (hf.sub hg) hu (mul_nonneg hA (hw i))
      (fun j hj => (hFA i j (hj.trans hk)).2.2) (fun j hj => (hUB i j (hj.trans hk)).1)
    have hq := bilinear_bound L hg (hu.sub hv) hA
      (fun j hj => (hFA i j (hj.trans hk)).2.1) (fun j hj => (hUB i j (hj.trans hk)).2.2)
    rw [hc] at hp hq
    calc
      _ ≤ M k * ((A * w i) * B) + M k * (A * (B * w i)) :=
        (norm_add_le _ _).trans (add_le_add hp hq)
      _ = M k * (A * B + A * B) * w i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hMM k hk) (by positivity)) (hw i)

/-- Applying a field of continuous linear maps preserves the jet comparison. -/
theorem apply_clm {a b : I → X → F →L[ℝ] G} {u v : I → X → F}
    (ha : TrialJetComparison x w n a b) (hu : TrialJetComparison x w n u v)
    (hw : ∀ i, 0 ≤ w i) :
    TrialJetComparison x w n (fun i z => a i z (u i z)) (fun i z => b i z (v i z)) :=
  hu.bilinear ha hw (ContinuousLinearMap.apply ℝ G)

/-- Scalar multiplication preserves the jet comparison. -/
theorem smul {a b : I → X → ℝ} (ha : TrialJetComparison x w n a b)
    (hf : TrialJetComparison x w n f g) (hw : ∀ i, 0 ≤ w i) :
    TrialJetComparison x w n (fun i z => a i z • f i z) (fun i z => b i z • g i z) :=
  ha.bilinear hf hw (ContinuousLinearMap.lsmul ℝ ℝ)

/-- Products preserve the jet comparison. -/
theorem mul {a b c d : I → X → ℝ} (ha : TrialJetComparison x w n a b)
    (hc : TrialJetComparison x w n c d) (hw : ∀ i, 0 ≤ w i) :
    TrialJetComparison x w n (fun i z => a i z * c i z) (fun i z => b i z * d i z) :=
  ha.smul hc hw

/-- Natural powers preserve the jet comparison. -/
theorem pow {a b : I → X → ℝ} (ha : TrialJetComparison x w n a b)
    (hw : ∀ i, 0 ≤ w i) (p : ℕ) :
    TrialJetComparison x w n (fun i z => a i z ^ p) (fun i z => b i z ^ p) := by
  induction p with
  | zero =>
    simpa only [pow_zero] using (const (x := x) (n := n) hw (fun _ => (1 : ℝ))
      zero_le_one (fun _ => norm_one.le))
  | succ p ih => simpa only [pow_succ] using ih.mul ha hw

private theorem scalar_comp_zero {a b : I → X → ℝ}
    (ha : TrialJetComparison x w 0 a b) (hw : ∀ i, 0 ≤ w i)
    {s K : Set ℝ} (hs : IsOpen s) (hK : IsCompact K) (hc : Convex ℝ K) (hKs : K ⊆ s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ s)
    (hab : ∀ i, a i (x i) ∈ K ∧ b i (x i) ∈ K) :
    TrialJetComparison x w 0 (fun i => φ ∘ a i) (fun i => φ ∘ b i) := by
  obtain ⟨A, hA⟩ := hK.bddAbove_image (hφ.continuousOn.norm.mono hKs)
  have hd := hφ.deriv_of_isOpen hs (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hd.continuousOn.norm.mono hKs)
  obtain ⟨D, hD, hbound⟩ := ha.bounds
  let C := max 0 A + max 0 B * D
  refine ⟨fun i => ((hφ.contDiffAt (hs.mem_nhds (hKs (hab i).1))).of_le (by simp)).comp _
    (ha.smooth_left i), fun i =>
      ((hφ.contDiffAt (hs.mem_nhds (hKs (hab i).2))).of_le (by simp)).comp _
        (ha.smooth_right i), ⟨C, by dsimp [C]; positivity, ?_⟩⟩
  intro i k hk
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  simp only [norm_iteratedFDeriv_zero, comp_apply, Pi.sub_apply]
  have hCA : A ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨(hA ⟨_, (hab i).1, rfl⟩).trans hCA, (hA ⟨_, (hab i).2, rfl⟩).trans hCA, ?_⟩
  have hLip := hc.norm_image_sub_le_of_norm_fderiv_le (C := max 0 B)
    (fun y hy => (hφ.contDiffAt (hs.mem_nhds (hKs hy))).differentiableAt (by simp))
    (fun y hy => by rw [← norm_deriv_eq_norm_fderiv]; exact (hB ⟨y, hy, rfl⟩).trans (le_max_right _ _))
    (hab i).2 (hab i).1
  have hdiff := (hbound i 0 le_rfl).2.2
  simp only [norm_iteratedFDeriv_zero, Pi.sub_apply] at hdiff
  calc
    _ ≤ max 0 B * ‖a i (x i) - b i (x i)‖ := hLip
    _ ≤ max 0 B * (D * w i) := mul_le_mul_of_nonneg_left hdiff (le_max_left _ _)
    _ ≤ C * w i := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (le_max_left _ _)) (hw i)

private theorem scalar_comp_derivative {a : X → ℝ} {z : X} {n : ℕ}
    (ha : ContDiffAt ℝ (n + 1 : ℕ) a z) {s : Set ℝ} (hs : IsOpen s) (haz : a z ∈ s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ s) :
    fderiv ℝ (φ ∘ a) =ᶠ[𝓝 z] fun y => deriv φ (a y) • fderiv ℝ a y := by
  filter_upwards [ha.eventually (by simp), ha.continuousAt (hs.mem_nhds haz)] with y hy hys
  have hd := ((hφ.contDiffAt (hs.mem_nhds hys)).differentiableAt (by simp)).hasDerivAt
  exact (hd.comp_hasFDerivAt y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv

/-- Smooth scalar composition is quantitatively stable on bounded jets when both
values lie in a convex compact subset of the smooth domain. -/
theorem scalar_comp {a b : I → X → ℝ} (ha : TrialJetComparison x w n a b)
    (hw : ∀ i, 0 ≤ w i) {s K : Set ℝ} (hs : IsOpen s) (hK : IsCompact K)
    (hc : Convex ℝ K) (hKs : K ⊆ s) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ s)
    (hab : ∀ i, a i (x i) ∈ K ∧ b i (x i) ∈ K) :
    TrialJetComparison x w n (fun i => φ ∘ a i) (fun i => φ ∘ b i) := by
  induction n generalizing φ with
  | zero => exact scalar_comp_zero ha hw hs hK hc hKs hφ hab
  | succ n ih =>
    have hzero := scalar_comp_zero (ha.of_le (Nat.zero_le _)) hw hs hK hc hKs hφ hab
    have hder := (ih (ha.of_le (Nat.le_succ _))
      (hφ.deriv_of_isOpen hs (by simp))).smul ha.derivative hw
    have hd := hder.congr
      (fun i => (scalar_comp_derivative (ha.smooth_left i) hs (hKs (hab i).1) hφ).symm)
      (fun i => (scalar_comp_derivative (ha.smooth_right i) hs (hKs (hab i).2) hφ).symm)
    obtain ⟨A, hA, hAb⟩ := hzero.bounds
    obtain ⟨B, hB, hBb⟩ := hd.bounds
    have hleft i : ContDiffAt ℝ (n + 1 : ℕ) (φ ∘ a i) (x i) :=
      ((hφ.contDiffAt (hs.mem_nhds (hKs (hab i).1))).of_le (by simp)).comp _ (ha.smooth_left i)
    have hright i : ContDiffAt ℝ (n + 1 : ℕ) (φ ∘ b i) (x i) :=
      ((hφ.contDiffAt (hs.mem_nhds (hKs (hab i).2))).of_le (by simp)).comp _ (ha.smooth_right i)
    refine ⟨hleft, hright, ⟨max A B, hA.trans (le_max_left _ _), ?_⟩⟩
    intro i k hk
    cases k with
    | zero =>
      obtain ⟨ha, hb, he⟩ := hAb i 0 le_rfl
      exact ⟨ha.trans (le_max_left _ _), hb.trans (le_max_left _ _),
        he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw i))⟩
    | succ k =>
      obtain ⟨ha, hb, he⟩ := hBb i k (Nat.le_of_succ_le_succ hk)
      have heq : fderiv ℝ (φ ∘ a i - φ ∘ b i) =ᶠ[𝓝 (x i)]
          fderiv ℝ (φ ∘ a i) - fderiv ℝ (φ ∘ b i) := by
        filter_upwards [(hleft i).eventually (by simp), (hright i).eventually (by simp)]
          with z ha hb
        exact fderiv_sub (ha.differentiableAt (by simp))
          (hb.differentiableAt (by simp))
      rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
        ← norm_iteratedFDeriv_fderiv, (heq.iteratedFDeriv ℝ k).eq_of_nhds]
      exact ⟨ha.trans (le_max_right _ _), hb.trans (le_max_right _ _),
        he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw i))⟩

/-- A fixed linear coordinate is comparable on uniformly bounded evaluation points. -/
theorem coordinate (hw : ∀ i, 0 ≤ w i) {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) :
    TrialJetComparison x w n (fun _ => id) (fun _ => id) := by
  refine ⟨fun _ => contDiffAt_id, fun _ => contDiffAt_id, ⟨max R 1, hR.trans (le_max_left _ _), ?_⟩⟩
  intro i k _
  rw [sub_self]
  have hzero : ‖iteratedFDeriv ℝ k (0 : X → X) (x i)‖ = 0 := by cases k <;> simp
  rw [hzero]
  refine ⟨?_, ?_, mul_nonneg (hR.trans (le_max_left _ _)) (hw i)⟩ <;>
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero, id_eq] using (hx i).trans (le_max_left R 1)
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (id : X → X) =
        fun _ => ContinuousLinearMap.id ℝ X from funext fun _ => fderiv_id]
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact ContinuousLinearMap.norm_id_le.trans (le_max_right R 1)
      | succ k =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _, Pi.zero_apply, norm_zero]
        exact hR.trans (le_max_left _ _)

/-- Scalar composition on the positive half-line with a common positive lower margin. -/
theorem scalar_comp_pos {a b : I → X → ℝ} (ha : TrialJetComparison x w n a b)
    (hw : ∀ i, 0 ≤ w i) {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Ioi 0))
    (hpos : ∀ i, ε ≤ a i (x i) ∧ ε ≤ b i (x i)) :
    TrialJetComparison x w n (fun i => φ ∘ a i) (fun i => φ ∘ b i) := by
  obtain ⟨A, _, hA⟩ := ha.bounds
  refine ha.scalar_comp hw isOpen_Ioi isCompact_Icc (convex_Icc ε A)
    (fun y hy => hε.trans_le hy.1) hφ ?_
  intro i
  obtain ⟨hf, hg, _⟩ := hA i 0 (Nat.zero_le _)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hf hg
  exact ⟨⟨(hpos i).1, (le_abs_self _).trans hf⟩, (hpos i).2, (le_abs_self _).trans hg⟩

/-- Exponentials are stable on bounded real jets. -/
theorem exp {a b : I → X → ℝ} (ha : TrialJetComparison x w n a b) (hw : ∀ i, 0 ≤ w i) :
    TrialJetComparison x w n (fun i z => Real.exp (a i z)) (fun i z => Real.exp (b i z)) := by
  obtain ⟨A, _, hA⟩ := ha.bounds
  refine ha.scalar_comp hw isOpen_univ isCompact_Icc (convex_Icc (-A) A)
    (subset_univ _) Real.contDiff_exp.contDiffOn ?_
  intro i
  obtain ⟨hf, hg, _⟩ := hA i 0 (Nat.zero_le _)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_le] at hf hg
  exact ⟨hf, hg⟩

/-- A bound on the argument jets supplies a positive uniform margin for its exponential. -/
theorem exp_margin {a b : I → X → ℝ} (ha : TrialJetComparison x w n a b) :
    ∃ ε > (0 : ℝ), ∀ i, ε ≤ Real.exp (a i (x i)) ∧ ε ≤ Real.exp (b i (x i)) := by
  obtain ⟨A, _, hA⟩ := ha.bounds
  refine ⟨Real.exp (-A), Real.exp_pos _, fun i => ?_⟩
  obtain ⟨hf, hg, _⟩ := hA i 0 (Nat.zero_le _)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_le] at hf hg
  exact ⟨Real.exp_le_exp.mpr hf.1, Real.exp_le_exp.mpr hg.1⟩

/-- Reciprocals are stable under a common positive margin. -/
theorem inv {a b : I → X → ℝ} (ha : TrialJetComparison x w n a b) (hw : ∀ i, 0 ≤ w i)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ i, ε ≤ a i (x i) ∧ ε ≤ b i (x i)) :
    TrialJetComparison x w n (fun i z => (a i z)⁻¹) (fun i z => (b i z)⁻¹) :=
  ha.scalar_comp_pos hw hε ((contDiffOn_inv (𝕜 := ℝ) (𝕜' := ℝ)).mono fun _ hy => ne_of_gt hy) hpos

/-- Logarithms are stable under a common positive margin. -/
theorem log {a b : I → X → ℝ} (ha : TrialJetComparison x w n a b) (hw : ∀ i, 0 ≤ w i)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ i, ε ≤ a i (x i) ∧ ε ≤ b i (x i)) :
    TrialJetComparison x w n (fun i z => Real.log (a i z)) (fun i z => Real.log (b i z)) :=
  ha.scalar_comp_pos hw hε (Real.contDiffOn_log.mono fun _ hy => ne_of_gt hy) hpos

/-- Finite sums preserve a shared error weight. -/
theorem sum {ι : Type*} {a b : ι → I → X → ℝ} (s : Finset ι)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ j ∈ s, TrialJetComparison x w n (a j) (b j)) :
    TrialJetComparison x w n (fun i z => ∑ j ∈ s, a j i z) (fun i z => ∑ j ∈ s, b j i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using const (x := x) (n := n) hw (fun _ => (0 : ℝ))
      le_rfl (fun _ => norm_zero.le)
  | insert j s hj ih =>
    apply ((h j (Finset.mem_insert_self _ _)).add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).congr <;>
      intro i <;> filter_upwards with z <;> simp only [Pi.add_apply, Finset.sum_insert hj]

/-- First projection of a product comparison. -/
theorem fst {a b : I → X → F × G} (ha : TrialJetComparison x w n a b) :
    TrialJetComparison x w n (fun i z => (a i z).1) (fun i z => (b i z).1) :=
  ha.linear (ContinuousLinearMap.fst ℝ F G)

/-- Second projection of a product comparison. -/
theorem snd {a b : I → X → F × G} (ha : TrialJetComparison x w n a b) :
    TrialJetComparison x w n (fun i z => (a i z).2) (fun i z => (b i z).2) :=
  ha.linear (ContinuousLinearMap.snd ℝ F G)

/-- Multiplication by a fixed scalar preserves the comparison. -/
theorem scale (h : TrialJetComparison x w n f g) (c : ℝ) :
    TrialJetComparison x w n (fun i z => c • f i z) (fun i z => c • g i z) :=
  h.linear (c • ContinuousLinearMap.id ℝ F)

/-- A quotient with a positive lower bound for both denominators is stable. -/
theorem div {a b c d : I → X → ℝ} (ha : TrialJetComparison x w n a b)
    (hc : TrialJetComparison x w n c d) (hw : ∀ i, 0 ≤ w i)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ i, ε ≤ c i (x i) ∧ ε ≤ d i (x i)) :
    TrialJetComparison x w n (fun i z => a i z / c i z) (fun i z => b i z / d i z) := by
  simpa only [div_eq_mul_inv] using ha.mul (hc.inv hw hε hpos) hw

private theorem norm_comp_at {a : X → F} {b : F → G} {z : X} {k : ℕ} {C D : ℝ}
    (ha : ContDiffAt ℝ k a z) (hb : ContDiffAt ℝ k b (a z))
    (hC : ∀ j ≤ k, ‖iteratedFDeriv ℝ j b (a z)‖ ≤ C)
    (hD : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j a z‖ ≤ D ^ j) :
    ‖iteratedFDeriv ℝ k (b ∘ a) z‖ ≤ (k.factorial : ℝ) * C * D ^ k := by
  obtain ⟨t, ht₀, ht, htz⟩ := mem_nhds_iff.mp (hb.eventually (by simp))
  have ht' : ContDiffOn ℝ k b t := fun y hy => (ht₀ hy).contDiffWithinAt
  obtain ⟨s, hs₀, hs, hsz⟩ := mem_nhds_iff.mp
    ((ha.eventually (by simp)).and (ha.continuousAt (ht.mem_nhds htz)))
  have hs' : ContDiffOn ℝ k a s := fun y hy => (hs₀ hy).1.contDiffWithinAt
  have hmap : MapsTo a s t := fun y hy => (hs₀ hy).2
  have h := norm_iteratedFDerivWithin_comp_le ht' hs' le_rfl ht.uniqueDiffOn hs.uniqueDiffOn
    hmap hsz (C := C) (D := D) (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen _ ht htz]; exact hC j hj)
    (fun j hj hjk => by rw [iteratedFDerivWithin_of_isOpen _ hs hsz]; exact hD j hj hjk)
  rwa [iteratedFDerivWithin_of_isOpen _ hs hsz] at h

/-- A common change of coordinates transports bounded jet comparisons. Only
positive-order derivative bounds of the coordinate map enter the estimate. -/
theorem comp {z : I → Y} {P : I → Y → X} (h : TrialJetComparison x w n f g)
    (hw : ∀ i, 0 ≤ w i) (hPx : ∀ i, P i (z i) = x i)
    (hP : ∀ i, ContDiffAt ℝ n (P i) (z i)) {D : ℝ} (hD : 1 ≤ D)
    (hPb : ∀ i k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k (P i) (z i)‖ ≤ D ^ k) :
    TrialJetComparison z w n (fun i => f i ∘ P i) (fun i => g i ∘ P i) := by
  obtain ⟨C, hC, hCb⟩ := h.bounds
  let A : ℝ := (n.factorial : ℝ) * D ^ n
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨fun i => ((hPx i).symm ▸ h.smooth_left i).comp _ (hP i),
    fun i => ((hPx i).symm ▸ h.smooth_right i).comp _ (hP i),
    ⟨A * C, mul_nonneg hA hC, ?_⟩⟩
  intro i k hk
  have hPk := (hP i).of_le (Nat.cast_le.mpr hk)
  have hf : ContDiffAt ℝ k (f i) (P i (z i)) :=
    (hPx i).symm ▸ (h.smooth_left i).of_le (Nat.cast_le.mpr hk)
  have hg : ContDiffAt ℝ k (g i) (P i (z i)) :=
    (hPx i).symm ▸ (h.smooth_right i).of_le (Nat.cast_le.mpr hk)
  have hDk j (hj : 1 ≤ j) (hjk : j ≤ k) := hPb i j hj (hjk.trans hk)
  have hCk j (hj : j ≤ k) := hCb i j (hj.trans hk)
  have hAk : (k.factorial : ℝ) * D ^ k ≤ A :=
    mul_le_mul (by exact_mod_cast Nat.factorial_le hk) (pow_le_pow_right₀ hD hk)
      (pow_nonneg (zero_le_one.trans hD) _) (Nat.cast_nonneg _)
  have hfinal (c : ℝ) (hc : 0 ≤ c) :
      (k.factorial : ℝ) * c * D ^ k ≤ A * c := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hAk hc
  have h₁ := norm_comp_at hPk hf (C := C)
    (fun j hj => by rw [hPx i]; exact (hCk j hj).1) hDk
  have h₂ := norm_comp_at hPk hg (C := C)
    (fun j hj => by rw [hPx i]; exact (hCk j hj).2.1) hDk
  have h₃ := norm_comp_at hPk (hf.sub hg) (C := C * w i)
    (fun j hj => by rw [hPx i]; exact (hCk j hj).2.2) hDk
  rw [show f i ∘ P i - g i ∘ P i = (f i - g i) ∘ P i from rfl]
  exact ⟨h₁.trans (hfinal _ hC), h₂.trans (hfinal _ hC),
    h₃.trans ((hfinal _ (mul_nonneg hC (hw i))).trans_eq (mul_assoc _ _ _).symm)⟩

/-- A common affine restriction transports bounded jet comparisons. -/
theorem comp_affine {z : I → Y} (h : TrialJetComparison x w n f g) (hw : ∀ i, 0 ≤ w i)
    (L : Y →L[ℝ] X) (c : I → X) (hc : ∀ i, L (z i) + c i = x i) :
    TrialJetComparison z w n (fun i y => f i (L y + c i)) (fun i y => g i (L y + c i)) := by
  refine h.comp hw hc (fun i => L.contDiff.contDiffAt.add contDiffAt_const)
    (le_max_left 1 ‖L‖) ?_
  intro i k hk _
  cases k with
  | zero => omega
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun y => L y + c i) = fun _ => L by
      funext y; exact (L.hasFDerivAt.add_const _).fderiv]
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero, Nat.zero_add, pow_one] using le_max_right (1 : ℝ) ‖L‖
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _, Pi.zero_apply, norm_zero]
      positivity

end TrialJetComparison
end Comparison

section GraphResidual

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

variable {I : Type*} {x : I → Point} {w : I → ℝ} {n : ℕ}
  {f g : I → Point → ℝ}

/-- The slow graph slope appearing in the denominator of the lifted graph directions. -/
@[expose] noncomputable def graphTrialSlope (δ : ℝ) (ψ : Point → ℝ) (z : Point) : ℝ :=
  1 + acousticFieldDeriv (trialClockField δ 1 (fun _ : ST => (1, 0))) ψ z

private theorem comparison_trialTrace {a b : ST → I → Point → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ v, TrialJetComparison x w n (a v) (b v)) :
    TrialJetComparison x w n (fun i z => graphWaveTrace (fun v => a v i z))
      (fun i z => graphWaveTrace (fun v => b v i z)) :=
  (h (1, 0)).sub (TrialJetComparison.sum Finset.univ hw
    (fun j _ => h (0, EuclideanSpace.basisFun (Fin 3) ℝ j)))

private theorem comparison_acousticFieldDeriv
    {a b : I → Point → Point} (hf : TrialJetComparison x w (n + 1) f g)
    (ha : TrialJetComparison x w n a b) (hw : ∀ i, 0 ≤ w i) :
    TrialJetComparison x w n (fun i => acousticFieldDeriv (a i) (f i))
      (fun i => acousticFieldDeriv (b i) (g i)) :=
  hf.derivative.apply_clm ha hw

private theorem comparison_graphTrialVector (δ : ℝ)
    (hf : TrialJetComparison x w (n + 1) f g) (hw : ∀ i, 0 ≤ w i)
    {R ε : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hε : 0 < ε)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (f i) (x i) ∧ ε ≤ graphTrialSlope δ (g i) (x i))
    (v : ST) :
    TrialJetComparison x w n (fun i => graphTrialVector δ (f i) v)
      (fun i => graphTrialVector δ (g i) v) := by
  have hz := TrialJetComparison.coordinate (n := n) hw hR hx
  have h0 := hf.of_le (Nat.le_succ n)
  have hTarg := (hz.fst.fst.add h0).scale (-1)
  have hT := hTarg.exp hw
  obtain ⟨η, hη, hTpos⟩ := hTarg.exp_margin
  have hv := (TrialJetComparison.const (x := x) (n := n) hw (fun _ => v.2)
    (norm_nonneg _) (fun _ => le_rfl)).add (hz.fst.snd.scale v.1)
  have h1 := TrialJetComparison.const (x := x) (n := n) hw (fun _ => (1 : ℝ))
    (norm_nonneg _) (fun _ => le_rfl)
  have h0r := TrialJetComparison.const (x := x) (n := n) hw (fun _ => (0 : ℝ))
    (norm_nonneg _) (fun _ => le_rfl)
  have hslow := (h1.prod (TrialJetComparison.const (x := x) (n := n) hw
    (fun _ => (0 : Space)) (norm_nonneg _) (fun _ => le_rfl))).prod (hz.snd.scale (-δ))
  have hS : TrialJetComparison x w n (fun i => graphTrialSlope δ (f i))
      (fun i => graphTrialSlope δ (g i)) := by
    apply (h1.add (hf.derivative.apply_clm hslow hw)).congr <;>
      intro i <;> filter_upwards with z <;>
      simp [graphTrialSlope, trialClockField, acousticFieldDeriv, smul_eq_mul]
  have hn := (TrialJetComparison.const (x := x) (n := n) hw (fun _ => v.1)
    (norm_nonneg _) (fun _ => le_rfl)).sub
      (hf.derivative.apply_clm ((h0r.prod hv).prod h0r) hw)
  have hdpos i :
      η * ε ≤ Real.exp ((-1 : ℝ) • ((x i).1.1 + f i (x i))) * graphTrialSlope δ (f i) (x i) ∧
      η * ε ≤ Real.exp ((-1 : ℝ) • ((x i).1.1 + g i (x i))) * graphTrialSlope δ (g i) (x i) :=
    ⟨mul_le_mul (hTpos i).1 (hs i).1 hε.le (Real.exp_pos _).le,
     mul_le_mul (hTpos i).2 (hs i).2 hε.le (Real.exp_pos _).le⟩
  have hτ := hn.div (hT.mul hS hw) hw (mul_pos hη hε) hdpos
  have hh := (hτ.prod ((hT.inv hw hη hTpos).smul hv hw)).prod ((hτ.scale (-δ)).mul hz.snd hw)
  exact hh.congr (fun i => by
    filter_upwards with z
    simp [graphTrialVector, graphTrialSlope, smul_eq_mul]) (fun i => by
    filter_upwards with z
    simp [graphTrialVector, graphTrialSlope, smul_eq_mul])

private theorem comparison_graphTrialMassSq (δ : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hvec : ∀ v, TrialJetComparison x w n (fun i => graphTrialVector δ (f i) v)
      (fun i => graphTrialVector δ (g i) v)) :
    TrialJetComparison x w n (fun i => graphTrialMassSq δ (f i))
      (fun i => graphTrialMassSq δ (g i)) :=
  comparison_trialTrace hw fun v => (hvec v).fst.fst.pow hw 2

private theorem comparison_graphTrialPhasePair (δ : ℝ) (hw : ∀ i, 0 ≤ w i)
    {u v : I → Point → ℝ} (hu : TrialJetComparison x w (n + 1) u v)
    (hvec : ∀ d, TrialJetComparison x w n (fun i => graphTrialVector δ (f i) d)
      (fun i => graphTrialVector δ (g i) d)) :
    TrialJetComparison x w n (fun i => graphTrialPhasePair δ (f i) (u i))
      (fun i => graphTrialPhasePair δ (g i) (v i)) :=
  comparison_trialTrace hw fun d =>
    (hvec d).fst.fst.mul (comparison_acousticFieldDeriv hu (hvec d) hw) hw

private theorem comparison_graphTrialWave (δ : ℝ) (hw : ∀ i, 0 ≤ w i)
    {u v : I → Point → ℝ} (hu : TrialJetComparison x w (n + 2) u v)
    (hvec : ∀ d, TrialJetComparison x w (n + 1) (fun i => graphTrialVector δ (f i) d)
      (fun i => graphTrialVector δ (g i) d)) :
    TrialJetComparison x w n (fun i => graphTrialWave δ (f i) (u i))
      (fun i => graphTrialWave δ (g i) (v i)) :=
  comparison_trialTrace hw fun d =>
    comparison_acousticFieldDeriv (comparison_acousticFieldDeriv hu (hvec d) hw)
      ((hvec d).of_le (Nat.le_succ n)) hw

/-- The residual in a scale coordinate for which the physical scale is `h * z.2`.
The slow scale differentiation uses the same Euler field in either coordinate. -/
@[expose] noncomputable def graphTrialRescaledResidual (p : ℕ) (δ h : ℝ)
    (ψ : Point → ℝ) (V : ℝ → Point → ℝ) (θ : ℝ) (z : Point) : ℝ :=
  let α := 2 / ((p : ℝ) - 1)
  let Vθ := fun r => deriv (fun η => V η r) θ
  deriv (fun η => deriv (fun ξ => V ξ z) η) θ + V θ z ^ p +
    (h * z.2) * (2 * graphTrialLiftedDrift δ ψ Vθ z + graphTrialAcoustic α δ ψ z * Vθ z) +
    (h * z.2) * ((h * z.2) * graphTrialSlowWave α δ ψ (V θ) z)

/-- Quantitative comparison of the actual independent-angle residual on bounded
jets. The graph needs three extra derivatives, the profile needs two, and the
slope and mass square have uniform positive margins. -/
theorem trialJetComparison_graphTrialRescaledResidual (p : ℕ) (δ : ℝ)
    (h : I → ℝ) (hh : ∀ i, ‖h i‖ ≤ 1)
    (hf : TrialJetComparison x w (n + 3) f g) (hw : ∀ i, 0 ≤ w i)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (f i) (x i) ∧ ε ≤ graphTrialSlope δ (g i) (x i))
    (hm : ∀ i, μ ≤ graphTrialMassSq δ (f i) (x i) ∧ μ ≤ graphTrialMassSq δ (g i) (x i))
    {U W : I → ℝ → Point → ℝ} (θ : I → ℝ)
    (hV : TrialJetComparison x w (n + 2) (fun i => U i (θ i)) (fun i => W i (θ i)))
    (hVθ : TrialJetComparison x w (n + 1)
      (fun i z => deriv (fun η => U i η z) (θ i)) (fun i z => deriv (fun η => W i η z) (θ i)))
    (hVθθ : TrialJetComparison x w n
      (fun i z => deriv (fun η => deriv (fun ξ => U i ξ z) η) (θ i))
      (fun i z => deriv (fun η => deriv (fun ξ => W i ξ z) η) (θ i))) :
    TrialJetComparison x w n (fun i => graphTrialRescaledResidual p δ (h i) (f i) (U i) (θ i))
      (fun i => graphTrialRescaledResidual p δ (h i) (g i) (W i) (θ i)) := by
  let α := 2 / ((p : ℝ) - 1)
  have hz := TrialJetComparison.coordinate (n := n + 2) hw hR hx
  have hn := Nat.le_add_right n 2
  have hvec₂ := comparison_graphTrialVector δ hf hw hR hx hε hs
  have hvec₁ := fun v => (hvec₂ v).of_le (Nat.le_succ (n + 1))
  have hvec₀ := fun v => (hvec₂ v).of_le hn
  have hmass₂ := comparison_graphTrialMassSq δ hw hvec₂
  have hmass₀ := hmass₂.of_le hn
  have hlog := hmass₂.log hw hμ hm
  have harg := ((hlog.scale (1 / 2)).add (hz.fst.fst.scale δ)).scale α
  have hA := (harg.exp hw).congr (f' := fun i => graphTrialRegularAmplitude α δ (f i))
    (g' := fun i => graphTrialRegularAmplitude α δ (g i))
    (fun i => by filter_upwards with z; simp [graphTrialRegularAmplitude, smul_eq_mul, div_eq_mul_inv, mul_comm])
    (fun i => by filter_upwards with z; simp [graphTrialRegularAmplitude, smul_eq_mul, div_eq_mul_inv, mul_comm])
  obtain ⟨a, ha, hapos⟩ := harg.exp_margin
  have hmA i :
      μ * a ≤ graphTrialMassSq δ (f i) (x i) * graphTrialRegularAmplitude α δ (f i) (x i) ∧
      μ * a ≤ graphTrialMassSq δ (g i) (x i) * graphTrialRegularAmplitude α δ (g i) (x i) := by
    have hApos : a ≤ graphTrialRegularAmplitude α δ (f i) (x i) ∧
        a ≤ graphTrialRegularAmplitude α δ (g i) (x i) := by
      simpa [graphTrialRegularAmplitude, smul_eq_mul, div_eq_mul_inv, mul_comm] using hapos i
    exact ⟨mul_le_mul (hm i).1 hApos.1 ha.le (hμ.le.trans (hm i).1),
      mul_le_mul (hm i).2 hApos.2 ha.le (hμ.le.trans (hm i).2)⟩
  have hac := (comparison_graphTrialWave δ hw hz.fst.fst hvec₁).add
    ((comparison_graphTrialPhasePair δ hw (hlog.of_le (Nat.le_succ (n + 1))) hvec₀).scale α)
  have hc := TrialJetComparison.const (x := x) (n := n) hw (fun _ => (1 + 2 * α) * δ)
    (norm_nonneg _) (fun _ => le_rfl)
  have hac := (hac.div hmass₀ hw hμ hm).add hc
  have hdr := (comparison_graphTrialPhasePair δ hw hVθ hvec₀).div hmass₀ hw hμ hm
  have hsl := (comparison_graphTrialWave δ hw (hA.mul hV hw) hvec₁).div
    (hmass₀.mul (hA.of_le hn) hw) hw (mul_pos hμ ha) hmA
  have hH := (TrialJetComparison.const (x := x) (n := n) hw h zero_le_one hh).mul
    (hz.snd.of_le hn) hw
  exact ((hVθθ.add ((hV.of_le hn).pow hw p)).add
    (hH.mul ((hdr.scale 2).add (hac.mul (hVθ.of_le (Nat.le_succ n)) hw)) hw)).add
    (hH.mul (hH.mul hsl hw) hw)

/-- The bounded-jet comparison for the original independent-scale residual. -/
theorem trialJetComparison_graphTrialResidual (p : ℕ) (δ : ℝ)
    (hf : TrialJetComparison x w (n + 3) f g) (hw : ∀ i, 0 ≤ w i)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (f i) (x i) ∧ ε ≤ graphTrialSlope δ (g i) (x i))
    (hm : ∀ i, μ ≤ graphTrialMassSq δ (f i) (x i) ∧ μ ≤ graphTrialMassSq δ (g i) (x i))
    {U W : I → ℝ → Point → ℝ} (θ : I → ℝ)
    (hV : TrialJetComparison x w (n + 2) (fun i => U i (θ i)) (fun i => W i (θ i)))
    (hVθ : TrialJetComparison x w (n + 1)
      (fun i z => deriv (fun η => U i η z) (θ i)) (fun i z => deriv (fun η => W i η z) (θ i)))
    (hVθθ : TrialJetComparison x w n
      (fun i z => deriv (fun η => deriv (fun ξ => U i ξ z) η) (θ i))
      (fun i z => deriv (fun η => deriv (fun ξ => W i ξ z) η) (θ i))) :
    TrialJetComparison x w n (fun i => graphTrialResidual p δ (f i) (U i) (θ i))
      (fun i => graphTrialResidual p δ (g i) (W i) (θ i)) := by
  refine (trialJetComparison_graphTrialRescaledResidual p δ (fun _ => 1) (fun _ => norm_one.le)
      hf hw hR hx hε hμ hs hm θ hV hVθ hVθθ).congr (fun i => ?_) (fun i => ?_) <;>
    filter_upwards with z <;> simp only [graphTrialRescaledResidual, graphTrialResidual, one_mul]

private noncomputable def trialScaleEquiv (h : ℝˣ) : Point ≃L[ℝ] Point :=
  (ContinuousLinearEquiv.refl ℝ ST).prodCongr (ContinuousLinearEquiv.smulLeft h)

private theorem trialScaleEquiv_apply (h : ℝˣ) (z : Point) :
    trialScaleEquiv h z = (z.1, (h : ℝ) * z.2) := rfl

/-- The slope is unchanged by a constant rescaling of the independent scale. -/
theorem graphTrialSlope_comp_scale (h : ℝˣ) (δ : ℝ) (ψ : Point → ℝ) (z : Point) :
    graphTrialSlope δ (fun r => ψ (r.1, (h : ℝ) * r.2)) z =
      graphTrialSlope δ ψ (z.1, (h : ℝ) * z.2) := by
  change graphTrialSlope δ (ψ ∘ trialScaleEquiv h) z =
    graphTrialSlope δ ψ (trialScaleEquiv h z)
  rw [graphTrialSlope, graphTrialSlope, acousticFieldDeriv, acousticFieldDeriv,
    (trialScaleEquiv h).comp_right_fderiv, ContinuousLinearMap.comp_apply]
  congr 2
  change ((1, 0), (h : ℝ) * (-δ * 1 * z.2)) =
    ((1, 0), -δ * 1 * ((h : ℝ) * z.2))
  congr 1
  ring

private theorem graphTrialVector_comp_scale (h : ℝˣ) (δ : ℝ) (ψ : Point → ℝ)
    (d : ST) (z : Point) :
    trialScaleEquiv h (graphTrialVector δ (ψ ∘ trialScaleEquiv h) d z) =
      graphTrialVector δ ψ d (trialScaleEquiv h z) := by
  have hs := graphTrialSlope_comp_scale h δ ψ z
  change graphTrialSlope δ (ψ ∘ trialScaleEquiv h) z =
    graphTrialSlope δ ψ (trialScaleEquiv h z) at hs
  let N := d.2 + d.1 • z.1.2
  let T := Real.exp (-(z.1.1 + ψ (trialScaleEquiv h z)))
  have hnum : fderiv ℝ (ψ ∘ trialScaleEquiv h) z ((0, N), 0) =
      fderiv ℝ ψ (trialScaleEquiv h z) ((0, N), 0) := by
    rw [(trialScaleEquiv h).comp_right_fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ ψ (trialScaleEquiv h z) ((0, N), (h : ℝ) * 0) = _
    rw [mul_zero]
  let τ := (d.1 - fderiv ℝ ψ (trialScaleEquiv h z) ((0, N), 0)) /
    (T * graphTrialSlope δ ψ (trialScaleEquiv h z))
  have hleft : graphTrialVector δ (ψ ∘ trialScaleEquiv h) d z = ((τ, T⁻¹ • N), -δ * τ * z.2) := by
    change ((_, _), _) = _
    simp only [τ, ← hs, ← hnum]
    rfl
  have hright : graphTrialVector δ ψ d (trialScaleEquiv h z) =
      ((τ, T⁻¹ • N), -δ * τ * ((h : ℝ) * z.2)) := rfl
  rw [hleft, hright, trialScaleEquiv_apply]
  congr 1
  ring

private theorem acousticFieldDeriv_comp_scale (h : ℝˣ) (δ : ℝ) (ψ u : Point → ℝ) (d : ST) :
    acousticFieldDeriv (graphTrialVector δ (ψ ∘ trialScaleEquiv h) d) (u ∘ trialScaleEquiv h) =
      acousticFieldDeriv (graphTrialVector δ ψ d) u ∘ trialScaleEquiv h := by
  funext z
  simp only [acousticFieldDeriv, (trialScaleEquiv h).comp_right_fderiv,
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  exact DFunLike.congr_arg (fderiv ℝ u (trialScaleEquiv h z))
    (graphTrialVector_comp_scale h δ ψ d z)

private theorem graphTrialMassSq_comp_scale_equiv (h : ℝˣ) (δ : ℝ) (ψ : Point → ℝ) :
    graphTrialMassSq δ (ψ ∘ trialScaleEquiv h) = graphTrialMassSq δ ψ ∘ trialScaleEquiv h := by
  funext z
  change graphWaveTrace _ = graphWaveTrace _
  congr 1
  funext d
  rw [← graphTrialVector_comp_scale, trialScaleEquiv_apply]

/-- The timelike mass square is unchanged by a constant change of scale units. -/
theorem graphTrialMassSq_comp_scale (h : ℝˣ) (δ : ℝ) (ψ : Point → ℝ) (z : Point) :
    graphTrialMassSq δ (fun r => ψ (r.1, (h : ℝ) * r.2)) z =
      graphTrialMassSq δ ψ (z.1, (h : ℝ) * z.2) :=
  congrFun (graphTrialMassSq_comp_scale_equiv h δ ψ) z

private theorem graphTrialWave_comp_scale (h : ℝˣ) (δ : ℝ) (ψ u : Point → ℝ) (z : Point) :
    graphTrialWave δ (ψ ∘ trialScaleEquiv h) (u ∘ trialScaleEquiv h) z =
      graphTrialWave δ ψ u (trialScaleEquiv h z) := by
  unfold graphTrialWave
  simp only [acousticFieldDeriv_comp_scale, comp_apply]

private theorem graphTrialPhasePair_comp_scale (h : ℝˣ) (δ : ℝ) (ψ u : Point → ℝ) (z : Point) :
    graphTrialPhasePair δ (ψ ∘ trialScaleEquiv h) (u ∘ trialScaleEquiv h) z =
      graphTrialPhasePair δ ψ u (trialScaleEquiv h z) := by
  unfold graphTrialPhasePair
  simp only [acousticFieldDeriv_comp_scale, comp_apply]
  congr 1
  funext d
  rw [← graphTrialVector_comp_scale]
  rfl

/-- Evaluating the residual at physical scale `h * z.2` is the same as
rescaling its graph and profile inputs and retaining the physical scale factors. -/
theorem graphTrialResidual_comp_scale (p : ℕ) (δ : ℝ) (h : ℝˣ)
    (ψ : Point → ℝ) (V : ℝ → Point → ℝ) (θ : ℝ) (z : Point) :
    graphTrialResidual p δ ψ V θ (z.1, (h : ℝ) * z.2) =
      graphTrialRescaledResidual p δ (h : ℝ)
        (fun r => ψ (r.1, (h : ℝ) * r.2))
        (fun η r => V η (r.1, (h : ℝ) * r.2)) θ z := by
  let e := trialScaleEquiv h
  change graphTrialResidual p δ ψ V θ (e z) =
    graphTrialRescaledResidual p δ (h : ℝ) (ψ ∘ e) (fun η => V η ∘ e) θ z
  have ha : ∀ α, graphTrialRegularAmplitude α δ (ψ ∘ e) =
      graphTrialRegularAmplitude α δ ψ ∘ e := by
    intro α
    funext r
    rw [graphTrialRegularAmplitude, graphTrialMassSq_comp_scale_equiv]
    rfl
  let α := 2 / ((p : ℝ) - 1)
  have ht : (fun r : Point => (e r).1.1) = fun r => r.1.1 := rfl
  have hac : graphTrialAcoustic α δ (ψ ∘ e) z = graphTrialAcoustic α δ ψ (e z) := by
    unfold graphTrialAcoustic
    rw [graphTrialMassSq_comp_scale_equiv]
    have htime : (fun r : Point => r.1.1) = (fun r : Point => r.1.1) ∘ e := ht.symm
    conv_lhs => rw [htime]
    rw [graphTrialWave_comp_scale,
      show (fun r => Real.log ((graphTrialMassSq δ ψ ∘ e) r)) =
        (fun r => Real.log (graphTrialMassSq δ ψ r)) ∘ e from rfl,
      graphTrialPhasePair_comp_scale]
    rfl
  have hsl : graphTrialSlowWave α δ (ψ ∘ e) (V θ ∘ e) z =
      graphTrialSlowWave α δ ψ (V θ) (e z) := by
    unfold graphTrialSlowWave
    rw [ha, graphTrialMassSq_comp_scale_equiv]
    rw [show (fun r => (graphTrialRegularAmplitude α δ ψ ∘ e) r * (V θ ∘ e) r) =
      (fun r => graphTrialRegularAmplitude α δ ψ r * V θ r) ∘ e from rfl,
      graphTrialWave_comp_scale]
    rfl
  have hdr : graphTrialLiftedDrift δ (ψ ∘ e)
      (fun r => deriv (fun η => (V η ∘ e) r) θ) z =
        graphTrialLiftedDrift δ ψ (fun r => deriv (fun η => V η r) θ) (e z) := by
    unfold graphTrialLiftedDrift
    rw [graphTrialMassSq_comp_scale_equiv,
      show (fun r => deriv (fun η => (V η ∘ e) r) θ) =
        (fun r => deriv (fun η => V η r) θ) ∘ e from rfl, graphTrialPhasePair_comp_scale]
    rfl
  unfold graphTrialResidual graphTrialRescaledResidual
  dsimp only
  rw [show (2 / ((p : ℝ) - 1)) = α from rfl, hac, hsl, hdr]
  rfl

/-- Bounded normalized input jets give an order-400 comparison for the actual
residual, evaluated at the physical scale. The norm controls all derivatives in
the bounded slow coordinates and in the unit-scale coordinate. -/
theorem exists_graphTrialResidual_rescaled_error_bound
    {I : Type*} (p : ℕ) (δ : ℝ) (H : I → ℝˣ) (z : I → ST) (θ : I → ℝ) (n : ℕ)
    (hH : ∀ i, (H i : ℝ) ∈ Ioc 0 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (ψ χ : I → Point → ℝ) (U W : I → ℝ → Point → ℝ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (ψ i) (z i, H i) ∧
      ε ≤ graphTrialSlope δ (χ i) (z i, H i))
    (hm : ∀ i, μ ≤ graphTrialMassSq δ (ψ i) (z i, H i) ∧
      μ ≤ graphTrialMassSq δ (χ i) (z i, H i))
    (hψ : TrialJetComparison (fun i => (z i, 1)) (fun i => (H i : ℝ) ^ (400 : ℕ)) (n + 3)
      (fun i q => ψ i (q.1, (H i : ℝ) * q.2)) (fun i q => χ i (q.1, (H i : ℝ) * q.2)))
    (hV : TrialJetComparison (fun i => (z i, 1)) (fun i => (H i : ℝ) ^ (400 : ℕ)) (n + 2)
      (fun i q => U i (θ i) (q.1, (H i : ℝ) * q.2))
      (fun i q => W i (θ i) (q.1, (H i : ℝ) * q.2)))
    (hVθ : TrialJetComparison (fun i => (z i, 1)) (fun i => (H i : ℝ) ^ (400 : ℕ)) (n + 1)
      (fun i q => deriv (fun η => U i η (q.1, (H i : ℝ) * q.2)) (θ i))
      (fun i q => deriv (fun η => W i η (q.1, (H i : ℝ) * q.2)) (θ i)))
    (hVθθ : TrialJetComparison (fun i => (z i, 1)) (fun i => (H i : ℝ) ^ (400 : ℕ)) n
      (fun i q => deriv (fun η => deriv (fun ξ => U i ξ (q.1, (H i : ℝ) * q.2)) η) (θ i))
      (fun i q => deriv (fun η => deriv (fun ξ => W i ξ (q.1, (H i : ℝ) * q.2)) η) (θ i))) :
    ∃ C ≥ (0 : ℝ), ∀ i k, k ≤ n →
      ‖iteratedFDeriv ℝ k (fun q =>
        graphTrialResidual p δ (ψ i) (U i) (θ i) (q.1, (H i : ℝ) * q.2) -
        graphTrialResidual p δ (χ i) (W i) (θ i) (q.1, (H i : ℝ) * q.2)) (z i, 1)‖ ≤
        C * (H i : ℝ) ^ (400 : ℕ) := by
  have hw i := pow_nonneg (hH i).1.le 400
  have hZ (i : I) : ‖(z i, (1 : ℝ))‖ ≤ max R 1 :=
    max_le_max (hz i) (by simp)
  have hs' (i : I) :
      ε ≤ graphTrialSlope δ (fun q => ψ i (q.1, (H i : ℝ) * q.2)) (z i, 1) ∧
      ε ≤ graphTrialSlope δ (fun q => χ i (q.1, (H i : ℝ) * q.2)) (z i, 1) := by
    rw [graphTrialSlope_comp_scale, graphTrialSlope_comp_scale]
    simpa only [mul_one] using hs i
  have hm' (i : I) :
      μ ≤ graphTrialMassSq δ (fun q => ψ i (q.1, (H i : ℝ) * q.2)) (z i, 1) ∧
      μ ≤ graphTrialMassSq δ (fun q => χ i (q.1, (H i : ℝ) * q.2)) (z i, 1) := by
    rw [graphTrialMassSq_comp_scale, graphTrialMassSq_comp_scale]
    simpa only [mul_one] using hm i
  have h := trialJetComparison_graphTrialRescaledResidual p δ (fun i => (H i : ℝ))
    (fun i => by rw [Real.norm_of_nonneg (hH i).1.le]; exact (hH i).2) hψ hw
    (hR.trans (le_max_left _ _)) hZ hε hμ hs' hm' θ hV hVθ hVθθ
  obtain ⟨C, hC, hbound⟩ := h.bounds
  refine ⟨C, hC, fun i k hk => ?_⟩
  simp only [graphTrialResidual_comp_scale]
  exact (hbound i k hk).2.2

end GraphResidual

section MixedJets

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private noncomputable def trialPartialDirection (d : ℝ × G) (F : ℝ × G → ℝ) :
    ℝ × G → ℝ := fun q => fderiv ℝ F q d

private theorem contDiffAt_trialPartialDirection {F : ℝ × G → ℝ} {q : ℝ × G} {k : ℕ}
    (hF : ContDiffAt ℝ (k + 1 : ℕ) F q) (d : ℝ × G) :
    ContDiffAt ℝ k (trialPartialDirection d F) q :=
  (hF.fderiv_right (by exact_mod_cast (le_refl (k + 1)))).clm_apply contDiffAt_const

private theorem trialPartialDirection_congr {F U : ℝ × G → ℝ} {q : ℝ × G}
    (h : F =ᶠ[𝓝 q] U) (d : ℝ × G) :
    trialPartialDirection d F =ᶠ[𝓝 q] trialPartialDirection d U :=
  h.fderiv.mono fun _ he => DFunLike.congr_fun he d

private theorem contDiffAt_iterate_trialPartialDirection {F : ℝ × G → ℝ} {q : ℝ × G}
    {k j : ℕ} (hF : ContDiffAt ℝ (k + j : ℕ) F q) (d : ℝ × G) :
    ContDiffAt ℝ k ((trialPartialDirection d)^[j] F) q := by
  induction j generalizing k with
  | zero => exact hF
  | succ j ih =>
    rw [iterate_succ_apply']
    apply contDiffAt_trialPartialDirection
    exact ih (by rwa [show k + 1 + j = k + (j + 1) by omega])

private theorem trialPartialDirection_comm {F : ℝ × G → ℝ} {q : ℝ × G}
    (hF : ContDiffAt ℝ 2 F q) (d e : ℝ × G) :
    trialPartialDirection d (trialPartialDirection e F) =ᶠ[𝓝 q]
      trialPartialDirection e (trialPartialDirection d F) := by
  filter_upwards [hF.eventually (by simp)] with y hy
  have hd := (hy.fderiv_right_succ (n := 1)).differentiableAt_one
  have he (v : ℝ × G) : fderiv ℝ (trialPartialDirection v F) y =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) y) :=
    (ContinuousLinearMap.apply ℝ ℝ v).fderiv_comp_left hd
  change fderiv ℝ (trialPartialDirection e F) y d = fderiv ℝ (trialPartialDirection d F) y e
  rw [he e, he d]
  exact (hy.isSymmSndFDerivAt (by simp)).eq d e

private theorem trialPartialDirection_iterate_comm {F : ℝ × G → ℝ} {q : ℝ × G}
    (d e : ℝ × G) (j : ℕ) (hF : ContDiffAt ℝ (j + 1 : ℕ) F q) :
    (trialPartialDirection d)^[j] (trialPartialDirection e F) =ᶠ[𝓝 q]
      trialPartialDirection e ((trialPartialDirection d)^[j] F) := by
  induction j with
  | zero => exact EventuallyEq.rfl
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply' (f := trialPartialDirection d) (x := F)]
    exact (trialPartialDirection_congr (ih (hF.of_le (by exact_mod_cast Nat.le_succ (j + 1)))) d).trans
      (trialPartialDirection_comm (contDiffAt_iterate_trialPartialDirection
        (k := 2) (by simpa only [Nat.add_comm 2 j, Nat.add_assoc] using hF) d) d e)

private theorem iteratedDeriv_trialPartialDirection {F : ℝ × G → ℝ}
    {t : ℝ} {x : G} (j : ℕ) (hF : ContDiffAt ℝ (j : ℕ) F (t, x)) :
    iteratedDeriv j (fun s => F (s, x)) t =
      (trialPartialDirection (1, 0))^[j] F (t, x) := by
  induction j generalizing F with
  | zero => rfl
  | succ j ih =>
    have he : deriv (fun s => F (s, x)) =ᶠ[𝓝 t] fun s => trialPartialDirection (1, 0) F (s, x) := by
      have ht : Tendsto (fun s : ℝ => (s, x)) (𝓝 t) (𝓝 (t, x)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [ht.eventually (hF.eventually (by simp))] with s hs
      have hd := (hs.differentiableAt (by simp)).hasFDerivAt.comp s
        ((hasFDerivAt_id s).prodMk (hasFDerivAt_const x s))
      rw [← fderiv_apply_one_eq_deriv]
      change fderiv ℝ (fun r => F (r, x)) s 1 = _
      rw [show fderiv ℝ (fun r => F (r, x)) s = _ from hd.fderiv]
      rfl
    rw [iteratedDeriv_succ', (he.iteratedDeriv j).eq_of_nhds, iterate_succ_apply]
    exact ih (contDiffAt_trialPartialDirection hF _)

private theorem norm_iteratedFDeriv_trialSpatialPartial {F : ℝ × G → ℝ}
    {m : ℕ} {t : ℝ} {x v : G} (hF : ContDiffAt ℝ (m + 1 : ℕ) F (t, x)) :
    ‖iteratedFDeriv ℝ m (fun y => trialPartialDirection (0, v) F (t, y)) x‖ ≤
      ‖iteratedFDeriv ℝ (m + 1) (fun y => F (t, y)) x‖ * ‖v‖ := by
  let f := fun y => F (t, y)
  have ht : ContDiffAt ℝ (m + 1 : ℕ) (fun y : G => (t, y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hf : ContDiffAt ℝ (m + 1 : ℕ) f x := hF.comp x ht
  have he : (fun y => trialPartialDirection (0, v) F (t, y)) =ᶠ[𝓝 x] fun y => fderiv ℝ f y v := by
    filter_upwards [ht.continuousAt.eventually (hF.eventually (by simp))] with y hy
    have hd := (hy.differentiableAt (by simp)).hasFDerivAt.comp y
      ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    change _ = fderiv ℝ (fun z => F (t, z)) y v
    rw [show fderiv ℝ (fun z => F (t, z)) y = _ from hd.fderiv]
    rfl
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, ← norm_iteratedFDeriv_fderiv, mul_comm]
  exact norm_iteratedFDeriv_clm_apply_const
    (hf.fderiv_right (by exact_mod_cast (le_refl (m + 1)))) le_rfl

/-- Mixed scale and argument bounds control the full derivative on the product.
The proof uses only the finite order of differentiability of the derivative being bounded. -/
theorem norm_iteratedFDeriv_trial_product_le {F : ℝ × G → ℝ} {n : ℕ}
    {t : ℝ} {x : G} {B : ℝ} (hF : ContDiffAt ℝ n F (t, x)) (hB : 0 ≤ B)
    (hmix : ∀ j m, j + m = n →
      ‖iteratedFDeriv ℝ m (fun y => iteratedDeriv j (fun s => F (s, y)) t) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n F (t, x)‖ ≤ 2 ^ n * B := by
  induction n generalizing F B with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero, iteratedDeriv_zero, pow_zero, one_mul] using hmix 0 0 rfl
  | succ n ih =>
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro a
    let d := a (Fin.last n)
    let P := iteratedFDeriv ℝ n (fderiv ℝ F) (t, x) (Fin.init a)
    have he (v : ℝ × G) :
        P v = iteratedFDeriv ℝ n (trialPartialDirection v F) (t, x) (Fin.init a) := by
      let L := ContinuousLinearMap.apply ℝ ℝ v
      rw [show trialPartialDirection v F = L ∘ fderiv ℝ F from rfl,
        L.iteratedFDeriv_comp_left (hF.fderiv_right (by exact_mod_cast (le_refl (n + 1)))) le_rfl]
      rfl
    have h₁ : ‖iteratedFDeriv ℝ n (trialPartialDirection (1, 0) F) (t, x)‖ ≤ 2 ^ n * B := by
      apply ih (contDiffAt_trialPartialDirection hF _) hB
      intro j m hjm
      have hnear : ∀ᶠ y : G in 𝓝 x, ContDiffAt ℝ (j + 1 : ℕ) F (t, y) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          ((hF.of_le (by exact_mod_cast (show j + 1 ≤ n + 1 by omega))).eventually (by simp))
      have eq : (fun y => iteratedDeriv j (fun s => trialPartialDirection (1, 0) F (s, y)) t)
          =ᶠ[𝓝 x] fun y => iteratedDeriv (j + 1) (fun s => F (s, y)) t := by
        filter_upwards [hnear] with y hy
        rw [iteratedDeriv_trialPartialDirection j (contDiffAt_trialPartialDirection hy _),
          iteratedDeriv_trialPartialDirection (j + 1) hy, iterate_succ_apply]
      rw [(eq.iteratedFDeriv ℝ m).eq_of_nhds]
      exact hmix (j + 1) m (by omega)
    have h₂ : ‖iteratedFDeriv ℝ n (trialPartialDirection (0, d.2) F) (t, x)‖ ≤
        2 ^ n * (B * ‖d.2‖) := by
      apply ih (contDiffAt_trialPartialDirection hF _) (mul_nonneg hB (norm_nonneg _))
      intro j m hjm
      have hjF : ContDiffAt ℝ (j + 1 : ℕ) F (t, x) :=
        hF.of_le (by exact_mod_cast (show j + 1 ≤ n + 1 by omega))
      have hnear : ∀ᶠ y : G in 𝓝 x, ContDiffAt ℝ (j + 1 : ℕ) F (t, y) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually (hjF.eventually (by simp))
      have comm := (trialPartialDirection_iterate_comm (1, 0) (0, d.2) j hjF).comp_tendsto
        ((continuous_const.prodMk continuous_id).continuousAt :
          Tendsto (fun y : G => (t, y)) (𝓝 x) (𝓝 (t, x)))
      have eq : (fun y => iteratedDeriv j (fun s => trialPartialDirection (0, d.2) F (s, y)) t)
          =ᶠ[𝓝 x] fun y => trialPartialDirection (0, d.2) ((trialPartialDirection (1, 0))^[j] F) (t, y) := by
        filter_upwards [hnear, comm] with y hy hc
        exact (iteratedDeriv_trialPartialDirection j (contDiffAt_trialPartialDirection hy _)).trans hc
      rw [(eq.iteratedFDeriv ℝ m).eq_of_nhds]
      refine (norm_iteratedFDeriv_trialSpatialPartial
        (contDiffAt_iterate_trialPartialDirection (k := m + 1)
          (by rw [show m + 1 + j = n + 1 by omega]; exact hF) _)).trans ?_
      have eq' : (fun y => (trialPartialDirection (1, 0))^[j] F (t, y)) =ᶠ[𝓝 x]
          fun y => iteratedDeriv j (fun s => F (s, y)) t := by
        filter_upwards [hnear] with y hy
        exact (iteratedDeriv_trialPartialDirection j (hy.of_le (by exact_mod_cast Nat.le_succ j))).symm
      rw [(eq'.iteratedFDeriv ℝ (m + 1)).eq_of_nhds]
      exact mul_le_mul_of_nonneg_right (hmix j (m + 1) (by omega)) (norm_nonneg _)
    have hsplit : d = d.1 • ((1, 0) : ℝ × G) + (0, d.2) := by ext <;> simp
    have hP : ‖P d‖ ≤ 2 ^ (n + 1) * B * (∏ k : Fin n, ‖Fin.init a k‖) * ‖d‖ := by
      have hu := ContinuousMultilinearMap.le_of_opNorm_le h₁ (Fin.init a)
      have hv := ContinuousMultilinearMap.le_of_opNorm_le h₂ (Fin.init a)
      rw [← he] at hu hv
      calc
        ‖P d‖ = ‖d.1 • P (1, 0) + P (0, d.2)‖ := by
          conv_lhs => rw [hsplit, map_add, map_smul]
        _ ≤ ‖d.1‖ * ‖P (1, 0)‖ + ‖P (0, d.2)‖ := by
          simpa only [norm_smul] using norm_add_le (d.1 • P (1, 0)) (P (0, d.2))
        _ ≤ ‖d.1‖ * (2 ^ n * B * ∏ k : Fin n, ‖Fin.init a k‖) +
            2 ^ n * (B * ‖d.2‖) * ∏ k : Fin n, ‖Fin.init a k‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) hv
        _ ≤ _ := by
          have hD₁ : ‖d.1‖ ≤ ‖d‖ := le_max_left _ _
          have hD₂ : ‖d.2‖ ≤ ‖d‖ := le_max_right _ _
          calc
            _ ≤ ‖d‖ * (2 ^ n * B * ∏ k : Fin n, ‖Fin.init a k‖) +
                2 ^ n * (B * ‖d‖) * ∏ k : Fin n, ‖Fin.init a k‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hD₁ (by positivity))
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD₂ hB) (by positivity))
                  (by positivity))
            _ = _ := by rw [pow_succ]; ring
    rw [iteratedFDeriv_succ_apply_right, Fin.prod_univ_castSucc]
    change ‖P d‖ ≤ 2 ^ (n + 1) * B * ((∏ k : Fin n, ‖Fin.init a k‖) * ‖d‖)
    simpa only [mul_assoc] using hP

private theorem contDiffOn_trialLogDerivative_of_succ {F : ℝ → ℝ} {k : ℕ}
    (hF : ContDiffOn ℝ (k + 1 : ℕ) F (Ioi 0)) :
    ContDiffOn ℝ k (trialLogDerivative F) (Ioi 0) :=
  contDiff_id.contDiffOn.mul (hF.deriv_of_isOpen isOpen_Ioi (by exact_mod_cast le_rfl))

/-- Ordinary derivatives in the logarithmic coordinate are iterates of
`H ∂H` in the positive scale, at finite differentiability order. -/
theorem iteratedDeriv_trial_exp_eq {F : ℝ → ℝ} {j : ℕ}
    (hF : ContDiffOn ℝ j F (Ioi 0)) (t : ℝ) :
    iteratedDeriv j (fun s => F (Real.exp s)) t = trialLogDerivative^[j] F (Real.exp t) := by
  induction j generalizing F with
  | zero => rfl
  | succ j ih =>
    have he : deriv (fun s => F (Real.exp s)) = fun s => trialLogDerivative F (Real.exp s) := by
      funext s
      have hd := ((hF.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos s))).differentiableAt
        (by simp)).hasDerivAt
      rw [show deriv (fun t => F (Real.exp t)) s = _ from (hd.comp s (Real.hasDerivAt_exp s)).deriv]
      exact mul_comm _ _
    rw [iteratedDeriv_succ', he, iterate_succ_apply]
    exact ih (contDiffOn_trialLogDerivative_of_succ hF)

/-- Mixed Euler-scale bounds on the original sum and its change give a
full finite jet comparison in logarithmic coordinates. -/
theorem trialJetComparison_of_mixed_log
    {I : Type*} (q : I → ℝ × G) (w : I → ℝ) (n : ℕ) (hw : ∀ i, w i ∈ Icc 0 1)
    {F U : ℝ → G → ℝ}
    (hF : ContDiff ℝ n (fun r : ℝ × G => F (Real.exp r.1) r.2))
    (hU : ContDiff ℝ n (fun r : ℝ × G => U (Real.exp r.1) r.2))
    (hFs : ∀ y, ContDiffOn ℝ n (fun H => F H y) (Ioi 0))
    (hUs : ∀ y, ContDiffOn ℝ n (fun H => U H y) (Ioi 0))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ i j m, j + m ≤ n →
      ‖iteratedFDeriv ℝ m (fun y => trialLogDerivative^[j] (fun H => U H y)
        (Real.exp (q i).1)) (q i).2‖ ≤ A)
    (he : ∀ i j m, j + m ≤ n →
      ‖iteratedFDeriv ℝ m (fun y => trialLogDerivative^[j] (fun H => F H y - U H y)
        (Real.exp (q i).1)) (q i).2‖ ≤ B * w i) :
    TrialJetComparison q w n
      (fun _ r => F (Real.exp r.1) r.2) (fun _ r => U (Real.exp r.1) r.2) := by
  refine ⟨fun _ => hF.contDiffAt, fun _ => hU.contDiffAt,
    ⟨2 ^ n * (A + B), by positivity, ?_⟩⟩
  intro i k hk
  have hf := hF.contDiffAt (x := q i) |>.of_le (Nat.cast_le.mpr hk)
  have hu := hU.contDiffAt (x := q i) |>.of_le (Nat.cast_le.mpr hk)
  have hpow : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
  have hu₀ := norm_iteratedFDeriv_trial_product_le hu hA (fun j m hjm => by
    have hj : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr (by omega)
    simp_rw [fun y : G => iteratedDeriv_trial_exp_eq ((hUs y).of_le hj) (q i).1]
    exact hb i j m (hjm.le.trans hk))
  have he₀ := norm_iteratedFDeriv_trial_product_le (hf.sub hu) (mul_nonneg hB (hw i).1)
    (fun j m hjm => by
      have hj : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr (by omega)
      change ‖iteratedFDeriv ℝ m (fun y => iteratedDeriv j
        (fun t => F (Real.exp t) y - U (Real.exp t) y) (q i).1) (q i).2‖ ≤ _
      simp_rw [fun y : G => iteratedDeriv_trial_exp_eq (((hFs y).sub (hUs y)).of_le hj) (q i).1]
      exact he i j m (hjm.le.trans hk))
  have hu₁ := hu₀.trans (mul_le_mul_of_nonneg_right hpow hA)
  have he₁ := he₀.trans (mul_le_mul_of_nonneg_right hpow (mul_nonneg hB (hw i).1))
  refine ⟨?_, hu₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) (by positivity)), ?_⟩
  · have hsum : iteratedFDeriv ℝ k (fun r : ℝ × G => F (Real.exp r.1) r.2) (q i) =
        iteratedFDeriv ℝ k (fun r : ℝ × G => U (Real.exp r.1) r.2) (q i) +
        iteratedFDeriv ℝ k (fun r : ℝ × G => F (Real.exp r.1) r.2 - U (Real.exp r.1) r.2) (q i) := by
      rw [← fun_iteratedFDeriv_add_apply hu (hf.sub hu)]
      congr 1
      funext r
      ring
    rw [hsum, mul_add]
    refine (norm_add_le _ _).trans (add_le_add hu₁ (he₁.trans ?_))
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB (hw i).2) (by positivity)
  · rw [mul_assoc]
    exact he₁.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (hw i).1) (by positivity))

/-- Passing from logarithmic coordinates to the unit-scale coordinate
preserves a jet comparison. The translations of the slow and logarithmic
coordinates can vary arbitrarily across the family. -/
theorem trialJetComparison_comp_normalizedScale
    {I D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n : ℕ} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (z : I → D) (t : I → ℝ) (L : D →L[ℝ] G) (c : I → G)
    {F U : I → ℝ × G → ℝ}
    (h : TrialJetComparison (fun i => (t i, L (z i) + c i)) w n F U) :
    TrialJetComparison (fun i => (z i, (1 : ℝ))) w n
      (fun i r => F i (t i + Real.log r.2, L r.1 + c i))
      (fun i r => U i (t i + Real.log r.2, L r.1 + c i)) := by
  let P (i : I) (r : D × ℝ) := (t i + Real.log r.2, L r.1 + c i)
  let Q (r : D × ℝ) := (Real.log r.2, L r.1)
  have hQ (r : D × ℝ) (hr : r.2 ≠ 0) : ContDiffAt ℝ n Q r :=
    ((Real.contDiffAt_log.mpr hr).comp r contDiffAt_snd).prodMk
      (L.contDiff.contDiffAt.comp r contDiffAt_fst)
  let B : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ k Q (0, 1)‖
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hP (i : I) : ContDiffAt ℝ n (P i) (z i, 1) := by
    have hlog : ContDiffAt ℝ n Real.log (1 : ℝ) := Real.contDiffAt_log.mpr one_ne_zero
    exact (contDiffAt_const.add (hlog.comp (z i, 1) contDiffAt_snd)).prodMk
      ((L.contDiff.contDiffAt.comp _ contDiffAt_fst).add contDiffAt_const)
  refine h.comp hw (fun i => by simp) hP hB ?_
  intro i k hk hkn
  let v : D × ℝ := (-z i, 0)
  let a : ℝ × G := (t i, L (z i) + c i)
  have e : P i = fun r => Q (r + v) - (-a) := by
    funext r
    apply Prod.ext
    · simp [P, Q, v, a, sub_eq_add_neg, add_comm]
    · simp [P, Q, v, a, sub_eq_add_neg]
  change ‖iteratedFDeriv ℝ k (P i) (z i, 1)‖ ≤ B ^ k
  rw [e, iteratedFDeriv_sub_const_apply hk _, iteratedFDeriv_comp_add_right]
  have hv : (z i, (1 : ℝ)) + v = (0, 1) := by simp [v]
  rw [hv]
  have hb : ‖iteratedFDeriv ℝ k Q (0, 1)‖ ≤ B :=
    (Finset.single_le_sum (fun j _ => norm_nonneg (iteratedFDeriv ℝ j Q (0, 1)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))).trans (le_add_of_nonneg_left zero_le_one)
  exact hb.trans (le_self_pow₀ hB (Nat.ne_of_gt (Nat.zero_lt_of_lt hk)))

end MixedJets

section SmoothedSeries

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]

/-- The errors proved for the coefficient smoothing control the full
logarithmic-coordinate jets of the finite series with a common leading term.
Taking the leading term zero includes the smoothed trial graph. -/
theorem trialJetComparison_trialSmoothedSum_log
    {I ι : Type*} (q : I → ℝ × G) (n : ℕ) (hn : n ≤ 300)
    (s : Finset ι) (d : ι → ℕ) (c : ι → G → ℝ) (P : G → ℝ)
    (hP : ContDiff ℝ n P)
    (hc : ∀ l ∈ s, ContDiff ℝ (1101 : ℕ) (c l))
    (hcb : ∀ l ∈ s, ∀ k ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (c l) y‖ ≤ B)
    (hq : ∀ i, Real.exp (q i).1 ≤ 1) {A : ℝ} (hA : 0 ≤ A)
    (hU : ∀ i j m, j + m ≤ n →
      ‖iteratedFDeriv ℝ m (fun y => trialLogDerivative^[j]
        (fun H => P y + trialUnsmoothedSum s d c H y) (Real.exp (q i).1)) (q i).2‖ ≤ A) :
    TrialJetComparison q (fun i => Real.exp (q i).1 ^ (400 : ℕ)) n
      (fun _ r => P r.2 + trialSmoothedSum s d c (Real.exp r.1) r.2)
      (fun _ r => P r.2 + trialUnsmoothedSum s d c (Real.exp r.1) r.2) := by
  let F : ℝ → G → ℝ := fun H y => P y + trialSmoothedSum s d c H y
  let U : ℝ → G → ℝ := fun H y => P y + trialUnsmoothedSum s d c H y
  have hFj : ContDiffOn ℝ n (fun r : ℝ × G => F r.1 r.2) (Ioi 0 ×ˢ univ) :=
    (hP.comp contDiff_snd).contDiffOn.add
      ((contDiffOn_trialSmoothedSum s d c (fun i hi => (hc i hi).continuous)).of_le (by simp))
  have hUj : ContDiff ℝ n (fun r : ℝ × G => U r.1 r.2) := by
    apply (hP.comp contDiff_snd).add
    unfold trialUnsmoothedSum
    exact ContDiff.sum fun i hi => (contDiff_fst.pow _).mul
      (((hc i hi).of_le (by exact_mod_cast hn.trans (by decide : 300 ≤ 1101))).comp contDiff_snd)
  have he : ContDiff ℝ n (fun r : ℝ × G => (Real.exp r.1, r.2)) :=
    (Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd
  have hFl : ContDiff ℝ n (fun r : ℝ × G => F (Real.exp r.1) r.2) := by
    rw [← contDiffOn_univ]
    exact hFj.comp he.contDiffOn (fun _ _ => ⟨Real.exp_pos _, trivial⟩)
  have hUl : ContDiff ℝ n (fun r : ℝ × G => U (Real.exp r.1) r.2) := hUj.comp he
  have hFs (y : G) : ContDiffOn ℝ n (fun H => F H y) (Ioi 0) :=
    hFj.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hh => ⟨hh, trivial⟩)
  have hUs (y : G) : ContDiffOn ℝ n (fun H => U H y) (Ioi 0) :=
    (hUj.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
  obtain ⟨B, hB, hdiff⟩ := exists_trialSmoothedSum_error_bound_300 s d c hc hcb
  refine trialJetComparison_of_mixed_log q _ n
    (fun i => ⟨pow_nonneg (Real.exp_pos _).le _, pow_le_one₀ (Real.exp_pos _).le (hq i)⟩)
    hFl hUl hFs hUs hA hB hU ?_
  intro i j m hjm
  have hj : j ≤ 300 := by omega
  have hm : m ≤ 300 := by omega
  simpa only [F, U, add_sub_add_left_eq_sub] using
    hdiff j m hj hm (Real.exp (q i).1) ⟨Real.exp_pos _, hq i⟩ (q i).2

/-- Full logarithmic-coordinate jet comparison for the smoothed trial graph,
including regularization of the base graph. -/
theorem trialJetComparison_trialSmoothedGraph_log
    {I : Type*} (q : I → ℝ × G) (n : ℕ) (hn : n ≤ 300)
    (base : G → ℝ) (f : ℕ → G → ℝ)
    (hbase : ContDiff ℝ (1101 : ℕ) base)
    (hbaseB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hf : ∀ l ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (f l))
    (hfB : ∀ l ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (f l) y‖ ≤ B)
    (hq : ∀ i, Real.exp (q i).1 ≤ 1) {A : ℝ} (hA : 0 ≤ A)
    (hU : ∀ i j m, j + m ≤ n →
      ‖iteratedFDeriv ℝ m (fun y => trialLogDerivative^[j]
        (fun H => trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id
          (trialGraphCoefficient base f) H y) (Real.exp (q i).1)) (q i).2‖ ≤ A) :
    TrialJetComparison q (fun i => Real.exp (q i).1 ^ (400 : ℕ)) n
      (fun _ r => trialSmoothedGraph base f (Real.exp r.1) r.2)
      (fun _ r => trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id
        (trialGraphCoefficient base f) (Real.exp r.1) r.2) := by
  have hcoef (l : ℕ) (hl : l ∈ insert 0 (Finset.Icc 2 199)) :
      ContDiff ℝ (1101 : ℕ) (trialGraphCoefficient base f l) ∧
      ∀ k ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (trialGraphCoefficient base f l) y‖ ≤ B := by
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa only [trialGraphCoefficient, ite_true] using And.intro hbase hbaseB
    · have he : l ≠ 0 := by have := (Finset.mem_Icc.mp hl).1; omega
      simpa only [trialGraphCoefficient, ite_eq_right he] using And.intro (hf l hl) (hfB l hl)
  have h := trialJetComparison_trialSmoothedSum_log q n hn _ id
    (trialGraphCoefficient base f) (fun _ => 0) contDiff_const
    (fun l hl => (hcoef l hl).1) (fun l hl => (hcoef l hl).2) hq hA
    (by simpa only [zero_add] using hU)
  simpa only [zero_add, trialSmoothedGraph] using h

/-- Full logarithmic-coordinate jet comparison for the smoothed trial wave
with the leading oscillation kept fixed. -/
theorem trialJetComparison_trialSmoothedWave_log
    {I : Type*} (q : I → ℝ × G) (n : ℕ) (hn : n ≤ 300)
    (P : G → ℝ) (V : ℕ → G → ℝ) (hP : ContDiff ℝ n P)
    (hV : ∀ l ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (V l))
    (hVB : ∀ l ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (V l) y‖ ≤ B)
    (hq : ∀ i, Real.exp (q i).1 ≤ 1) {A : ℝ} (hA : 0 ≤ A)
    (hU : ∀ i j m, j + m ≤ n →
      ‖iteratedFDeriv ℝ m (fun y => trialLogDerivative^[j]
        (fun H => P y + trialUnsmoothedSum (Finset.Icc 2 200) id V H y)
        (Real.exp (q i).1)) (q i).2‖ ≤ A) :
    TrialJetComparison q (fun i => Real.exp (q i).1 ^ (400 : ℕ)) n
      (fun _ r => trialSmoothedWave P V (Real.exp r.1) r.2)
      (fun _ r => P r.2 + trialUnsmoothedSum (Finset.Icc 2 200) id V (Real.exp r.1) r.2) :=
  trialJetComparison_trialSmoothedSum_log q n hn (Finset.Icc 2 200) id V P hP hV hVB hq hA hU

end SmoothedSeries

section ProfileAngle

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "AnglePoint" => (ℝ × ST) × ℝ

private noncomputable def trialAngleSliceMap (q : Point) (θ : ℝ) : AnglePoint :=
  ((θ, q.1), q.2)

private theorem deriv_trialAngleSliceMap {F : AnglePoint → ℝ} {q : Point} {θ : ℝ}
    (hF : DifferentiableAt ℝ F (trialAngleSliceMap q θ)) :
    deriv (fun η => F (trialAngleSliceMap q η)) θ =
      fderiv ℝ F (trialAngleSliceMap q θ) ((1, 0), 0) := by
  have hmap := (((hasFDerivAt_id (𝕜 := ℝ) θ).prodMk (hasFDerivAt_const q.1 θ)).prodMk
    (hasFDerivAt_const q.2 θ))
  rw [← fderiv_apply_one_eq_deriv]
  have h := (hF.hasFDerivAt.comp θ hmap).fderiv
  change fderiv ℝ (F ∘ trialAngleSliceMap q) θ 1 = _
  rw [h]
  rfl

private theorem fderiv_trialAngleComparison {I : Type*} {x : I → AnglePoint} {w : I → ℝ}
    {n : ℕ} {F U : I → AnglePoint → ℝ}
    (h : TrialJetComparison x w (n + 1) F U) :
    TrialJetComparison x w n
      (fun i r => fderiv ℝ (F i) r ((1, 0), 0))
      (fun i r => fderiv ℝ (U i) r ((1, 0), 0)) :=
  h.derivative.linear (ContinuousLinearMap.apply ℝ ℝ ((1, 0), 0))

private theorem trialJetComparison_angleSlice {I : Type*} (z : I → Point) (θ : I → ℝ)
    {w : I → ℝ} {n : ℕ} {F U : I → AnglePoint → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : TrialJetComparison (fun i => trialAngleSliceMap (z i) (θ i)) w n F U) :
    TrialJetComparison z w n (fun i r => F i (trialAngleSliceMap r (θ i)))
      (fun i r => U i (trialAngleSliceMap r (θ i))) := by
  let fstL := ContinuousLinearMap.fst ℝ ST ℝ
  let sndL := ContinuousLinearMap.snd ℝ ST ℝ
  let L : Point →L[ℝ] AnglePoint := ((0 : Point →L[ℝ] ℝ).prod fstL).prod sndL
  have h' := h.comp_affine (z := z) hw L (fun i => ((θ i, 0), 0))
    (fun i => by simp [L, fstL, sndL, trialAngleSliceMap])
  exact h'.congr (fun i => by filter_upwards with q; simp [L, fstL, sndL, trialAngleSliceMap])
    (fun i => by filter_upwards with q; simp [L, fstL, sndL, trialAngleSliceMap])

private theorem eventually_trialAngleDeriv {F : AnglePoint → ℝ} {r : AnglePoint}
    (hF : ContDiffAt ℝ 2 F r) :
    (fun y : AnglePoint => deriv (fun η => F ((η, y.1.2), y.2)) y.1.1) =ᶠ[𝓝 r]
      fun y => fderiv ℝ F y ((1, 0), 0) := by
  filter_upwards [hF.eventually (by simp)] with y hy
  rcases y with ⟨⟨θ, z⟩, H⟩
  exact deriv_trialAngleSliceMap (q := (z, H)) (θ := θ) (hy.differentiableAt (by simp))

private theorem deriv₂_trialAngleSliceMap {F : AnglePoint → ℝ} {r : AnglePoint}
    (hF : ContDiffAt ℝ 2 F r) :
    deriv (fun η => deriv (fun ξ => F ((ξ, r.1.2), r.2)) η) r.1.1 =
      fderiv ℝ (fun y => fderiv ℝ F y ((1, 0), 0)) r ((1, 0), 0) := by
  have hr : trialAngleSliceMap (r.1.2, r.2) r.1.1 = r := by cases r; rfl
  have hcont : Continuous (trialAngleSliceMap (r.1.2, r.2)) :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  have ht : Tendsto (trialAngleSliceMap (r.1.2, r.2)) (𝓝 r.1.1) (𝓝 r) :=
    hr ▸ hcont.continuousAt
  have he := (eventually_trialAngleDeriv hF).comp_tendsto ht
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ F y ((1, 0), 0))
      (trialAngleSliceMap (r.1.2, r.2) r.1.1) := by
    rw [hr]
    exact ((hF.fderiv_right_succ (n := 1)).clm_apply contDiffAt_const).differentiableAt_one
  exact he.deriv_eq.trans ((deriv_trialAngleSliceMap hd).trans (by rw [hr]))

/-- A joint comparison of the profile jets controls its value, first angular
derivative and second angular derivative on every chosen angle slice. -/
theorem trialJetComparison_profileAngleSlices
    {I : Type*} (z : I → Point) (θ : I → ℝ) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {n : ℕ} {F U : I → AnglePoint → ℝ}
    (h : TrialJetComparison (fun i => ((θ i, (z i).1), (z i).2)) w (n + 2) F U) :
    TrialJetComparison z w (n + 2) (fun i q => F i ((θ i, q.1), q.2))
      (fun i q => U i ((θ i, q.1), q.2)) ∧
    TrialJetComparison z w (n + 1)
      (fun i q => deriv (fun η => F i ((η, q.1), q.2)) (θ i))
      (fun i q => deriv (fun η => U i ((η, q.1), q.2)) (θ i)) ∧
    TrialJetComparison z w n
      (fun i q => deriv (fun η => deriv (fun ξ => F i ((ξ, q.1), q.2)) η) (θ i))
      (fun i q => deriv (fun η => deriv (fun ξ => U i ((ξ, q.1), q.2)) η) (θ i)) := by
  have h₁ := fderiv_trialAngleComparison h
  have h₂ := fderiv_trialAngleComparison h₁
  have hslice (i : I) : Continuous (fun q : Point => trialAngleSliceMap q (θ i)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hev {Y : I → AnglePoint → ℝ} (hY : ∀ i, ContDiffAt ℝ (n + 2 : ℕ) (Y i)
      (trialAngleSliceMap (z i) (θ i))) (i : I) :
      ∀ᶠ q in 𝓝 (z i), ContDiffAt ℝ 2 (Y i) (trialAngleSliceMap q (θ i)) :=
    (hslice i).continuousAt.eventually
      (((hY i).of_le (by exact_mod_cast (show 2 ≤ n + 2 by omega))).eventually (by simp))
  refine ⟨trialJetComparison_angleSlice z θ hw h,
    (trialJetComparison_angleSlice z θ hw h₁).congr (fun i => ?_) (fun i => ?_),
    (trialJetComparison_angleSlice z θ hw h₂).congr (fun i => ?_) (fun i => ?_)⟩
  · filter_upwards [hev h.smooth_left i] with q hq
    exact (deriv_trialAngleSliceMap (hq.differentiableAt (by simp))).symm
  · filter_upwards [hev h.smooth_right i] with q hq
    exact (deriv_trialAngleSliceMap (hq.differentiableAt (by simp))).symm
  · filter_upwards [hev h.smooth_left i] with q hq
    exact (deriv₂_trialAngleSliceMap hq).symm
  · filter_upwards [hev h.smooth_right i] with q hq
    exact (deriv₂_trialAngleSliceMap hq).symm

end ProfileAngle

section ResidualFromSmoothedJets

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

variable {I Gψ GV : Type*} [NormedAddCommGroup Gψ] [NormedSpace ℝ Gψ]
  [NormedAddCommGroup GV] [NormedSpace ℝ GV]

/-- Pull a graph coefficient family back along its affine slow-angle orbit. -/
@[expose] def trialGraphCoefficientOrbit (L : ST →L[ℝ] Gψ) (c : Gψ)
    (Ψ : ℝ → Gψ → ℝ) (q : Point) : ℝ :=
  Ψ q.2 (L q.1 + c)

/-- Pull a profile coefficient family back along its affine slow-angle and
independent fast-angle orbit. -/
@[expose] def trialProfileCoefficientOrbit (L : ℝ × ST →L[ℝ] GV) (c : GV)
    (V : ℝ → GV → ℝ) (θ : ℝ) (q : Point) : ℝ :=
  V q.2 (L (θ, q.1) + c)

/-- The order-400 graph and profile jet comparisons, in coefficient arguments
and logarithmic scale, imply an order-400 comparison of the actual residual.
The logarithmic-jet premises for the smoothed finite sums are furnished by
`trialJetComparison_trialSmoothedSum_log`. -/
theorem exists_graphTrialResidual_error_bound_of_log_jets
    (p : ℕ) (δ : ℝ) (H : I → ℝˣ) (z : I → ST) (θ : I → ℝ) (n : ℕ)
    (hH : ∀ i, (H i : ℝ) ∈ Ioc 0 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (Lψ : ST →L[ℝ] Gψ) (LV : ℝ × ST →L[ℝ] GV) (cψ : I → Gψ) (cV : I → GV)
    (Ψ Χ : ℝ → Gψ → ℝ) (V W : ℝ → GV → ℝ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (trialGraphCoefficientOrbit Lψ (cψ i) Ψ) (z i, H i) ∧
      ε ≤ graphTrialSlope δ (trialGraphCoefficientOrbit Lψ (cψ i) Χ) (z i, H i))
    (hm : ∀ i, μ ≤ graphTrialMassSq δ (trialGraphCoefficientOrbit Lψ (cψ i) Ψ) (z i, H i) ∧
      μ ≤ graphTrialMassSq δ (trialGraphCoefficientOrbit Lψ (cψ i) Χ) (z i, H i))
    (hψ : TrialJetComparison (fun i => (Real.log (H i : ℝ), Lψ (z i) + cψ i))
      (fun i => (H i : ℝ) ^ (400 : ℕ)) (n + 3)
      (fun _ q => Ψ (Real.exp q.1) q.2) (fun _ q => Χ (Real.exp q.1) q.2))
    (hV : TrialJetComparison (fun i => (Real.log (H i : ℝ), LV (θ i, z i) + cV i))
      (fun i => (H i : ℝ) ^ (400 : ℕ)) (n + 2)
      (fun _ q => V (Real.exp q.1) q.2) (fun _ q => W (Real.exp q.1) q.2)) :
    ∃ C ≥ (0 : ℝ), ∀ i k, k ≤ n →
      ‖iteratedFDeriv ℝ k (fun q =>
        graphTrialResidual p δ (trialGraphCoefficientOrbit Lψ (cψ i) Ψ)
          (trialProfileCoefficientOrbit LV (cV i) V) (θ i) (q.1, (H i : ℝ) * q.2) -
        graphTrialResidual p δ (trialGraphCoefficientOrbit Lψ (cψ i) Χ)
          (trialProfileCoefficientOrbit LV (cV i) W) (θ i) (q.1, (H i : ℝ) * q.2))
        (z i, 1)‖ ≤ C * (H i : ℝ) ^ (400 : ℕ) := by
  let w (i : I) := (H i : ℝ) ^ (400 : ℕ)
  have hw (i : I) : 0 ≤ w i := pow_nonneg (hH i).1.le _
  have hψ' := trialJetComparison_comp_normalizedScale hw z (fun i => Real.log (H i : ℝ)) Lψ cψ hψ
  have hV' := trialJetComparison_comp_normalizedScale hw (fun i => (θ i, z i))
    (fun i => Real.log (H i : ℝ)) LV cV hV
  have hscale (i : I) (t : ℝ) (ht : 0 < t) :
      Real.exp (Real.log (H i : ℝ) + Real.log t) = (H i : ℝ) * t := by
    rw [Real.exp_add, Real.exp_log (hH i).1, Real.exp_log ht]
  have hψ'' : TrialJetComparison (fun i => (z i, (1 : ℝ))) w (n + 3)
      (fun i q => trialGraphCoefficientOrbit Lψ (cψ i) Ψ (q.1, (H i : ℝ) * q.2))
      (fun i q => trialGraphCoefficientOrbit Lψ (cψ i) Χ (q.1, (H i : ℝ) * q.2)) := by
    refine hψ'.congr (fun i => ?_) (fun i => ?_) <;>
      filter_upwards [continuous_snd.continuousAt (x := (z i, (1 : ℝ)))
        (Ioi_mem_nhds zero_lt_one)] with q hq <;>
      simp only [trialGraphCoefficientOrbit, hscale i q.2 hq]
  have hV'' : TrialJetComparison (fun i => ((θ i, z i), (1 : ℝ))) w (n + 2)
      (fun i q => V ((H i : ℝ) * q.2) (LV q.1 + cV i))
      (fun i q => W ((H i : ℝ) * q.2) (LV q.1 + cV i)) := by
    refine hV'.congr (fun i => ?_) (fun i => ?_) <;>
      filter_upwards [continuous_snd.continuousAt (x := ((θ i, z i), (1 : ℝ)))
        (Ioi_mem_nhds zero_lt_one)] with q hq <;>
      rw [hscale i q.2 hq]
  obtain ⟨hv, hv₁, hv₂⟩ := trialJetComparison_profileAngleSlices
    (fun i => (z i, (1 : ℝ))) θ hw hV''
  exact exists_graphTrialResidual_rescaled_error_bound p δ H z θ n hH hR hz hε hμ
    (fun i => trialGraphCoefficientOrbit Lψ (cψ i) Ψ)
    (fun i => trialGraphCoefficientOrbit Lψ (cψ i) Χ)
    (fun i => trialProfileCoefficientOrbit LV (cV i) V)
    (fun i => trialProfileCoefficientOrbit LV (cV i) W)
    hs hm hψ'' hv hv₁ hv₂

end ResidualFromSmoothedJets

section TimeTranslation

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

/-- Translate the graph time without changing the spatial or independent scale variables. -/
@[expose] def trialGraphTimeShift (b : ℝ) (z : Point) : Point :=
  z + ((b, 0), 0)

private theorem fderiv_trialGraphTimeShift (b : ℝ) (U : Point → ℝ) (z : Point) :
    fderiv ℝ (U ∘ trialGraphTimeShift b) z = fderiv ℝ U (trialGraphTimeShift b z) :=
  fderiv_comp_add_right ((b, 0), 0)

private theorem graphTrialSlope_timeShift (b δ : ℝ) (ψ : Point → ℝ) (z : Point) :
    graphTrialSlope δ (ψ ∘ trialGraphTimeShift b) z =
      graphTrialSlope δ ψ (trialGraphTimeShift b z) := by
  simp only [graphTrialSlope, acousticFieldDeriv, fderiv_trialGraphTimeShift]
  have he : trialClockField δ 1 (fun _ : ST => (1, 0)) z =
      trialClockField δ 1 (fun _ : ST => (1, 0)) (trialGraphTimeShift b z) := by
    simp [trialClockField, trialGraphTimeShift]
  rw [he]

private theorem graphTrialVector_timeShift (b δ : ℝ) (ψ : Point → ℝ) (d : ST) (z : Point) :
    graphTrialVector δ ψ d (trialGraphTimeShift b z) =
      Real.exp b • graphTrialVector δ (ψ ∘ trialGraphTimeShift b) d z := by
  let N := d.2 + d.1 • z.1.2
  let F := fun r : Point => Real.exp (-(r.1.1 + (ψ ∘ trialGraphTimeShift b) r))
  have hT : Real.exp (-((trialGraphTimeShift b z).1.1 + ψ (trialGraphTimeShift b z))) =
      (Real.exp b)⁻¹ * F z := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    simp [trialGraphTimeShift]
    ring
  let T := F z
  let S := graphTrialSlope δ (ψ ∘ trialGraphTimeShift b) z
  let A := d.1 - fderiv ℝ ψ (trialGraphTimeShift b z) ((0, N), 0)
  have hf : graphTrialVector δ (ψ ∘ trialGraphTimeShift b) d z =
      ((A / (T * S), T⁻¹ • N), -δ * (A / (T * S)) * z.2) := by
    unfold graphTrialVector
    rw [fderiv_trialGraphTimeShift]
    rfl
  have hg : graphTrialVector δ ψ d (trialGraphTimeShift b z) =
      ((A / (((Real.exp b)⁻¹ * T) * S), ((Real.exp b)⁻¹ * T)⁻¹ • N),
        -δ * (A / (((Real.exp b)⁻¹ * T) * S)) * z.2) := by
    unfold graphTrialVector
    dsimp only
    rw [hT]
    simp only [← show graphTrialSlope δ ψ (trialGraphTimeShift b z) =
        1 + acousticFieldDeriv (trialClockField δ 1 (fun _ : ST => (1, 0))) ψ
          (trialGraphTimeShift b z) from rfl, ← graphTrialSlope_timeShift]
    have hN : (trialGraphTimeShift b z).1.2 = z.1.2 := by simp [trialGraphTimeShift]
    have hH : (trialGraphTimeShift b z).2 = z.2 := by simp [trialGraphTimeShift]
    rw [hN, hH]
  rw [hf, hg]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  · simp only [Prod.smul_fst, Prod.smul_snd, mul_inv_rev, inv_inv, smul_smul]
    rw [mul_comm T⁻¹]
  · simp only [Prod.smul_snd, smul_eq_mul, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

private theorem trialField_timeShift (b δ : ℝ) (ψ U : Point → ℝ) (d : ST) :
    acousticFieldDeriv (graphTrialVector δ ψ d) U ∘ trialGraphTimeShift b =
      fun z => Real.exp b *
        acousticFieldDeriv (graphTrialVector δ (ψ ∘ trialGraphTimeShift b) d) (U ∘ trialGraphTimeShift b) z := by
  funext z
  change fderiv ℝ U (trialGraphTimeShift b z) (graphTrialVector δ ψ d (trialGraphTimeShift b z)) =
    Real.exp b * fderiv ℝ (U ∘ trialGraphTimeShift b) z (graphTrialVector δ (ψ ∘ trialGraphTimeShift b) d z)
  rw [fderiv_trialGraphTimeShift, graphTrialVector_timeShift, map_smul, smul_eq_mul]

private theorem acousticFieldDeriv_const_mul_trial (d : Point → Point) (c : ℝ) (U : Point → ℝ) :
    acousticFieldDeriv d (fun z => c * U z) = fun z => c * acousticFieldDeriv d U z := by
  funext z
  change fderiv ℝ (c • U) z (d z) = _
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
  rfl

private theorem acousticFieldDeriv_add_const_trial (d : Point → Point) (c : ℝ) (U : Point → ℝ) :
    acousticFieldDeriv d (fun z => U z + c) = acousticFieldDeriv d U := by
  funext z
  simp only [acousticFieldDeriv, fderiv_add_const]

private theorem trialTrace_mul (c : ℝ) (F : ST → ℝ) :
    graphWaveTrace (fun v => c * F v) = c * graphWaveTrace F :=
  graphWaveTrace.map_smul c F

private theorem trialWave_timeShift (b δ : ℝ) (ψ U : Point → ℝ) (z : Point) :
    graphTrialWave δ ψ U (trialGraphTimeShift b z) =
      Real.exp b ^ 2 * graphTrialWave δ (ψ ∘ trialGraphTimeShift b) (U ∘ trialGraphTimeShift b) z := by
  unfold graphTrialWave
  rw [← trialTrace_mul]
  congr 1
  funext d
  change (acousticFieldDeriv (graphTrialVector δ ψ d)
    (acousticFieldDeriv (graphTrialVector δ ψ d) U) ∘ trialGraphTimeShift b) z = _
  rw [trialField_timeShift, trialField_timeShift, acousticFieldDeriv_const_mul_trial]
  ring

private theorem trialWave_const_mul (δ c : ℝ) (ψ U : Point → ℝ) (z : Point) :
    graphTrialWave δ ψ (fun r => c * U r) z = c * graphTrialWave δ ψ U z := by
  unfold graphTrialWave
  simp_rw [acousticFieldDeriv_const_mul_trial]
  exact trialTrace_mul c _

private theorem trialWave_add_const (δ c : ℝ) (ψ U : Point → ℝ) (z : Point) :
    graphTrialWave δ ψ (fun r => U r + c) z = graphTrialWave δ ψ U z := by
  unfold graphTrialWave
  simp_rw [acousticFieldDeriv_add_const_trial]

private theorem trialWave_eventuallyEq (δ : ℝ) (ψ : Point → ℝ) {U W : Point → ℝ}
    {z : Point} (he : U =ᶠ[𝓝 z] W) :
    graphTrialWave δ ψ U z = graphTrialWave δ ψ W z := by
  unfold graphTrialWave
  congr 1
  funext d
  have h₁ : acousticFieldDeriv (graphTrialVector δ ψ d) U =ᶠ[𝓝 z]
      acousticFieldDeriv (graphTrialVector δ ψ d) W :=
    he.fderiv.mono fun q hq => DFunLike.congr_fun hq _
  exact DFunLike.congr_fun h₁.fderiv_eq _

private theorem trialPhasePair_timeShift (b δ : ℝ) (ψ U : Point → ℝ) (z : Point) :
    graphTrialPhasePair δ ψ U (trialGraphTimeShift b z) =
      Real.exp b ^ 2 * graphTrialPhasePair δ (ψ ∘ trialGraphTimeShift b) (U ∘ trialGraphTimeShift b) z := by
  unfold graphTrialPhasePair
  rw [← trialTrace_mul]
  congr 1
  funext d
  have h := congrFun (trialField_timeShift b δ ψ U d) z
  change acousticFieldDeriv (graphTrialVector δ ψ d) U (trialGraphTimeShift b z) = _ at h
  rw [h, graphTrialVector_timeShift]
  simp only [Prod.smul_fst, smul_eq_mul]
  ring

/-- Under graph-time translation the phase mass square scales by `exp(b)^2`. -/
theorem graphTrialMassSq_timeShift (b δ : ℝ) (ψ : Point → ℝ) (z : Point) :
    graphTrialMassSq δ ψ (trialGraphTimeShift b z) =
      Real.exp b ^ 2 * graphTrialMassSq δ (ψ ∘ trialGraphTimeShift b) z := by
  unfold graphTrialMassSq
  rw [← trialTrace_mul]
  congr 1
  funext d
  rw [graphTrialVector_timeShift]
  simp only [Prod.smul_fst, smul_eq_mul, mul_pow]

/-- Translation in the slow time leaves the normalized residual unchanged
when the graph and wave are translated with it. The mass is positive on a
neighborhood so its logarithm can be differentiated before and after translation. -/
theorem graphTrialResidual_timeShift (p : ℕ) (b δ : ℝ) (ψ : Point → ℝ)
    (V : ℝ → Point → ℝ) (θ : ℝ) (z : Point)
    (hm : ∀ᶠ r in 𝓝 z, 0 < graphTrialMassSq δ (ψ ∘ trialGraphTimeShift b) r) :
    graphTrialResidual p δ ψ V θ (trialGraphTimeShift b z) =
      graphTrialResidual p δ (ψ ∘ trialGraphTimeShift b) (fun η => V η ∘ trialGraphTimeShift b) θ z := by
  let e := trialGraphTimeShift b
  let g := ψ ∘ e
  let C := Real.exp b ^ 2
  let α := 2 / ((p : ℝ) - 1)
  have hC : 0 < C := sq_pos_of_pos (Real.exp_pos b)
  have hmass r : graphTrialMassSq δ ψ (e r) = C * graphTrialMassSq δ g r :=
    graphTrialMassSq_timeShift b δ ψ r
  have hlog : (fun r => Real.log (graphTrialMassSq δ ψ (e r))) =ᶠ[𝓝 z]
      fun r => Real.log (graphTrialMassSq δ g r) + Real.log C := by
    filter_upwards [hm] with r hr
    rw [hmass, Real.log_mul hC.ne' hr.ne', add_comm]
  have htime : (fun r => (e r).1.1) = fun r : Point => r.1.1 + b := rfl
  have hAc : graphTrialAcoustic α δ ψ (e z) = graphTrialAcoustic α δ g z := by
    unfold graphTrialAcoustic
    rw [hmass, trialWave_timeShift, trialPhasePair_timeShift]
    change (C * graphTrialWave δ g (fun r => (e r).1.1) z +
      α * (C * graphTrialPhasePair δ g (fun r => Real.log (graphTrialMassSq δ ψ (e r))) z)) /
        (C * graphTrialMassSq δ g z) + _ = _
    rw [htime, trialWave_add_const]
    have hphase : graphTrialPhasePair δ g (fun r => Real.log (graphTrialMassSq δ ψ (e r))) z =
        graphTrialPhasePair δ g (fun r => Real.log (graphTrialMassSq δ g r)) z := by
      unfold graphTrialPhasePair
      exact congrArg graphWaveTrace (funext fun d => by
        unfold acousticFieldDeriv
        rw [hlog.fderiv_eq, fderiv_add_const])
    rw [hphase, ← mul_assoc, mul_comm α C, mul_assoc, ← mul_add, mul_div_mul_left _ _ hC.ne']
  let c := Real.exp (α * (Real.log C / 2 + δ * b))
  have hc : 0 < c := Real.exp_pos _
  have hA : (fun r => graphTrialRegularAmplitude α δ ψ (e r)) =ᶠ[𝓝 z]
      fun r => c * graphTrialRegularAmplitude α δ g r := by
    filter_upwards [hlog] with r hr
    unfold graphTrialRegularAmplitude
    change Real.exp (α * (Real.log (graphTrialMassSq δ ψ (e r)) / 2 + δ * (r.1.1 + b))) =
      c * Real.exp (α * (Real.log (graphTrialMassSq δ g r) / 2 + δ * r.1.1))
    rw [show Real.log (graphTrialMassSq δ ψ (e r)) =
      Real.log (graphTrialMassSq δ g r) + Real.log C from hr, show c = _ from rfl, ← Real.exp_add]
    congr 1
    ring
  have hSl : graphTrialSlowWave α δ ψ (V θ) (e z) =
      graphTrialSlowWave α δ g (V θ ∘ e) z := by
    unfold graphTrialSlowWave
    rw [hmass, hA.eq_of_nhds, trialWave_timeShift]
    have hW : graphTrialWave δ g
        ((fun r => graphTrialRegularAmplitude α δ ψ r * V θ r) ∘ e) z =
          c * graphTrialWave δ g (fun r => graphTrialRegularAmplitude α δ g r * V θ (e r)) z := by
      refine (trialWave_eventuallyEq δ g (W := fun r =>
        c * (graphTrialRegularAmplitude α δ g r * V θ (e r))) ?_).trans
          (trialWave_const_mul δ c g _ z)
      filter_upwards [hA] with r hr
      change graphTrialRegularAmplitude α δ ψ (e r) * V θ (e r) = _
      rw [show graphTrialRegularAmplitude α δ ψ (e r) = c * graphTrialRegularAmplitude α δ g r
        from hr, mul_assoc]
    rw [hW, ← mul_assoc]
    change ((C * c) * _) / ((C * _) * (c * _)) = _
    rw [mul_mul_mul_comm C _ c, mul_div_mul_left _ _ (mul_ne_zero hC.ne' hc.ne')]
    simp only [Function.comp_apply]
  have hDr : graphTrialLiftedDrift δ ψ (fun q => deriv (fun η => V η q) θ) (e z) =
      graphTrialLiftedDrift δ g (fun q => deriv (fun η => V η (e q)) θ) z := by
    unfold graphTrialLiftedDrift
    rw [trialPhasePair_timeShift, hmass, mul_div_mul_left _ _ hC.ne']
    rfl
  change graphTrialResidual p δ ψ V θ (e z) =
    graphTrialResidual p δ g (fun η => V η ∘ e) θ z
  unfold graphTrialResidual
  dsimp only
  rw [show (2 / ((p : ℝ) - 1)) = α from rfl, hDr, hAc, hSl]
  simp only [Function.comp_apply, show (e z).2 = z.2 by simp [e, trialGraphTimeShift]]

/-- Centering the slow time gives a uniform order-400 residual comparison at
arbitrary time anchors. The mass margin is measured on the centered graph. -/
theorem exists_graphTrialResidual_error_bound_at_time_anchors
    {I Gψ GV : Type*} [NormedAddCommGroup Gψ] [NormedSpace ℝ Gψ]
    [NormedAddCommGroup GV] [NormedSpace ℝ GV]
    (p : ℕ) (δ : ℝ) (H : I → ℝˣ) (a : I → ℝ) (y : I → Space) (θ : I → ℝ) (n : ℕ)
    (hH : ∀ i, (H i : ℝ) ∈ Ioc 0 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (Lψ : ST →L[ℝ] Gψ) (LV : ℝ × ST →L[ℝ] GV) (cψ : I → Gψ) (cV : I → GV)
    (Ψ Χ : ℝ → Gψ → ℝ) (V W : ℝ → GV → ℝ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (trialGraphCoefficientOrbit Lψ (cψ i) Ψ) ((0, y i), H i) ∧
      ε ≤ graphTrialSlope δ (trialGraphCoefficientOrbit Lψ (cψ i) Χ) ((0, y i), H i))
    (hm : ∀ i, ∀ᶠ q : Point in 𝓝 ((0, y i), (H i : ℝ)),
      μ ≤ graphTrialMassSq δ (trialGraphCoefficientOrbit Lψ (cψ i) Ψ) q ∧
      μ ≤ graphTrialMassSq δ (trialGraphCoefficientOrbit Lψ (cψ i) Χ) q)
    (hψ : TrialJetComparison (fun i => (Real.log (H i : ℝ), Lψ (0, y i) + cψ i))
      (fun i => (H i : ℝ) ^ (400 : ℕ)) (n + 3)
      (fun _ q => Ψ (Real.exp q.1) q.2) (fun _ q => Χ (Real.exp q.1) q.2))
    (hV : TrialJetComparison (fun i => (Real.log (H i : ℝ), LV (θ i, (0, y i)) + cV i))
      (fun i => (H i : ℝ) ^ (400 : ℕ)) (n + 2)
      (fun _ q => V (Real.exp q.1) q.2) (fun _ q => W (Real.exp q.1) q.2)) :
    ∃ C ≥ (0 : ℝ), ∀ i k, k ≤ n →
      ‖iteratedFDeriv ℝ k (fun q =>
        graphTrialResidual p δ
          (trialGraphCoefficientOrbit Lψ (cψ i) Ψ ∘ trialGraphTimeShift (-a i))
          (fun η => trialProfileCoefficientOrbit LV (cV i) V η ∘ trialGraphTimeShift (-a i))
          (θ i) (trialGraphTimeShift (a i) (q.1, (H i : ℝ) * q.2)) -
        graphTrialResidual p δ
          (trialGraphCoefficientOrbit Lψ (cψ i) Χ ∘ trialGraphTimeShift (-a i))
          (fun η => trialProfileCoefficientOrbit LV (cV i) W η ∘ trialGraphTimeShift (-a i))
          (θ i) (trialGraphTimeShift (a i) (q.1, (H i : ℝ) * q.2)))
        ((0, y i), 1)‖ ≤ C * (H i : ℝ) ^ (400 : ℕ) := by
  have hz (i : I) : ‖((0 : ℝ), y i)‖ ≤ R := max_le (by simpa only [norm_zero] using hR) (hy i)
  obtain ⟨C, hC, he⟩ := exists_graphTrialResidual_error_bound_of_log_jets
    p δ H (fun i => (0, y i)) θ n hH hR hz hε hμ Lψ LV cψ cV Ψ Χ V W hs
    (fun i => (hm i).self_of_nhds) hψ hV
  refine ⟨C, hC, fun i k hk => ?_⟩
  let A (q : Point) := (q.1, (H i : ℝ) * q.2)
  have hA : Tendsto A (𝓝 ((0, y i), 1)) (𝓝 ((0, y i), H i)) := by
    have hcont : Continuous A := continuous_fst.prodMk (continuous_const.mul continuous_snd)
    have hh : Tendsto A (𝓝 ((0, y i), 1)) (𝓝 (A ((0, y i), 1))) :=
      hcont.continuousAt
    simpa only [A, mul_one] using hh
  have hshift (F : Point → ℝ) : (F ∘ trialGraphTimeShift (-a i)) ∘ trialGraphTimeShift (a i) = F := by
    funext q
    simp only [Function.comp_apply, trialGraphTimeShift, add_assoc]
    have hzero : (((a i, 0), 0) : Point) + ((-a i, 0), 0) = 0 := by ext <;> simp
    rw [hzero, add_zero]
  have hm' : ∀ᶠ q in 𝓝 ((0, y i), (H i : ℝ)), ∀ᶠ r in 𝓝 q,
      0 < graphTrialMassSq δ (trialGraphCoefficientOrbit Lψ (cψ i) Ψ) r ∧
      0 < graphTrialMassSq δ (trialGraphCoefficientOrbit Lψ (cψ i) Χ) r :=
    eventually_eventually_nhds.mpr ((hm i).mono fun _ h => ⟨hμ.trans_le h.1, hμ.trans_le h.2⟩)
  have heq : (fun q : Point =>
      graphTrialResidual p δ (trialGraphCoefficientOrbit Lψ (cψ i) Ψ ∘ trialGraphTimeShift (-a i))
        (fun η => trialProfileCoefficientOrbit LV (cV i) V η ∘ trialGraphTimeShift (-a i))
        (θ i) (trialGraphTimeShift (a i) (A q)) -
      graphTrialResidual p δ (trialGraphCoefficientOrbit Lψ (cψ i) Χ ∘ trialGraphTimeShift (-a i))
        (fun η => trialProfileCoefficientOrbit LV (cV i) W η ∘ trialGraphTimeShift (-a i))
        (θ i) (trialGraphTimeShift (a i) (A q))) =ᶠ[𝓝 ((0, y i), 1)]
        fun q =>
          graphTrialResidual p δ (trialGraphCoefficientOrbit Lψ (cψ i) Ψ)
            (trialProfileCoefficientOrbit LV (cV i) V) (θ i) (A q) -
          graphTrialResidual p δ (trialGraphCoefficientOrbit Lψ (cψ i) Χ)
            (trialProfileCoefficientOrbit LV (cV i) W) (θ i) (A q) := by
    filter_upwards [hA.eventually hm'] with q hq
    have h1 := graphTrialResidual_timeShift p (a i) δ
      (trialGraphCoefficientOrbit Lψ (cψ i) Ψ ∘ trialGraphTimeShift (-a i))
      (fun η => trialProfileCoefficientOrbit LV (cV i) V η ∘ trialGraphTimeShift (-a i)) (θ i) (A q)
      (by simpa only [hshift] using hq.mono fun _ h => h.1)
    have h2 := graphTrialResidual_timeShift p (a i) δ
      (trialGraphCoefficientOrbit Lψ (cψ i) Χ ∘ trialGraphTimeShift (-a i))
      (fun η => trialProfileCoefficientOrbit LV (cV i) W η ∘ trialGraphTimeShift (-a i)) (θ i) (A q)
      (by simpa only [hshift] using hq.mono fun _ h => h.2)
    simpa only [hshift] using congrArg₂ (· - ·) h1 h2
  exact (congrArg norm (heq.iteratedFDeriv ℝ k).eq_of_nhds).trans_le (he i k hk)

end TimeTranslation

section SmoothedResidual

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

variable {I Gψ GV : Type*}
  [NormedAddCommGroup Gψ] [InnerProductSpace ℝ Gψ] [FiniteDimensional ℝ Gψ]
  [MeasureTheory.MeasureSpace Gψ] [BorelSpace Gψ]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure Gψ)]
  [NormedAddCommGroup GV] [InnerProductSpace ℝ GV] [FiniteDimensional ℝ GV]
  [MeasureTheory.MeasureSpace GV] [BorelSpace GV]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure GV)]

/-- Smoothing the finite trial graph and wave by the kernel in the proof of Proposition 2.1 changes
the actual normalized residual by order 400 in every prescribed normalized jet. The same estimate
holds at arbitrary slow time anchors on a bounded spatial domain with uniform centered slope and
timelike mass margins. -/
theorem exists_graphTrialResidual_trialSmoothed_error_bound
    (p : ℕ) (δ : ℝ) (H : I → ℝˣ) (a : I → ℝ) (y : I → Space) (θ : I → ℝ) (n : ℕ)
    (hn : n + 3 ≤ 300) (hH : ∀ i, (H i : ℝ) ∈ Ioc 0 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (Lg : ST →L[ℝ] Gψ) (Lv : ℝ × ST →L[ℝ] GV) (cg : I → Gψ) (cv : I → GV)
    (base : Gψ → ℝ) (f : ℕ → Gψ → ℝ) (P : GV → ℝ) (v : ℕ → GV → ℝ)
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ r, ‖iteratedFDeriv ℝ k base r‖ ≤ B)
    (hf : ∀ l ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (f l))
    (hfB : ∀ l ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ, ∀ r, ‖iteratedFDeriv ℝ k (f l) r‖ ≤ B)
    (hP : ContDiff ℝ (n + 2 : ℕ) P)
    (hv : ∀ l ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (v l))
    (hvB : ∀ l ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ B : ℝ, ∀ r, ‖iteratedFDeriv ℝ k (v l) r‖ ≤ B) :
    let Ψ := trialSmoothedGraph base f
    let Χ := trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base f)
    let V := trialSmoothedWave P v
    let W := fun H r => P r + trialUnsmoothedSum (Finset.Icc 2 200) id v H r
    let ψ i := trialGraphCoefficientOrbit Lg (cg i) Ψ
    let χ i := trialGraphCoefficientOrbit Lg (cg i) Χ
    let U i := trialProfileCoefficientOrbit Lv (cv i) V
    let Z i := trialProfileCoefficientOrbit Lv (cv i) W
    ∀ (Ag Av : ℝ), 0 ≤ Ag → 0 ≤ Av →
      (∀ i j m, j + m ≤ n + 3 →
        ‖iteratedFDeriv ℝ m (fun r => trialLogDerivative^[j] (fun H => Χ H r) (H i : ℝ))
          (Lg (0, y i) + cg i)‖ ≤ Ag) →
      (∀ i j m, j + m ≤ n + 2 →
        ‖iteratedFDeriv ℝ m (fun r => trialLogDerivative^[j] (fun H => W H r) (H i : ℝ))
          (Lv (θ i, (0, y i)) + cv i)‖ ≤ Av) →
      (∀ i, ε ≤ graphTrialSlope δ (ψ i) ((0, y i), H i) ∧
        ε ≤ graphTrialSlope δ (χ i) ((0, y i), H i)) →
      (∀ i, ∀ᶠ q : Point in 𝓝 ((0, y i), (H i : ℝ)),
        μ ≤ graphTrialMassSq δ (ψ i) q ∧ μ ≤ graphTrialMassSq δ (χ i) q) →
      ∃ C ≥ (0 : ℝ), ∀ i k, k ≤ n →
        ‖iteratedFDeriv ℝ k (fun q =>
          graphTrialResidual p δ (ψ i ∘ trialGraphTimeShift (-a i))
            (fun η => U i η ∘ trialGraphTimeShift (-a i)) (θ i)
            (trialGraphTimeShift (a i) (q.1, (H i : ℝ) * q.2)) -
          graphTrialResidual p δ (χ i ∘ trialGraphTimeShift (-a i))
            (fun η => Z i η ∘ trialGraphTimeShift (-a i)) (θ i)
            (trialGraphTimeShift (a i) (q.1, (H i : ℝ) * q.2))) ((0, y i), 1)‖ ≤
          C * (H i : ℝ) ^ (400 : ℕ) := by
  dsimp only
  intro Ag Av hAg hAv hg₀ hv₀ hs hm
  have hscale (i : I) : Real.exp (Real.log (H i : ℝ)) = (H i : ℝ) :=
    Real.exp_log (hH i).1
  have hq (i : I) : Real.exp (Real.log (H i : ℝ)) ≤ 1 := (hscale i).le.trans (hH i).2
  have hg := trialJetComparison_trialSmoothedGraph_log
    (fun i => (Real.log (H i : ℝ), Lg (0, y i) + cg i)) (n + 3) hn base f hb hbB hf hfB hq hAg
    (fun i j m hjm => by simpa only [hscale] using hg₀ i j m hjm)
  have hV := trialJetComparison_trialSmoothedWave_log
    (fun i => (Real.log (H i : ℝ), Lv (θ i, (0, y i)) + cv i)) (n + 2) (by omega)
    P v hP hv hvB hq hAv
    (fun i j m hjm => by simpa only [hscale] using hv₀ i j m hjm)
  simp only [hscale] at hg hV
  exact exists_graphTrialResidual_error_bound_at_time_anchors
    p δ H a y θ n hH hR hy hε hμ Lg Lv cg cv
    (trialSmoothedGraph base f)
    (trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base f))
    (trialSmoothedWave P v) (fun H r => P r + trialUnsmoothedSum (Finset.Icc 2 200) id v H r)
    hs hm hg hV

end SmoothedResidual

end NLW
