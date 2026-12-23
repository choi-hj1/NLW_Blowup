module

public import NLW.Acoustic.SeedWaveCoefficient
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds of the derivatives at one point

Lemma 6.2. The factors of the large coefficient are smooth near the points of the sphere only, and
their bounds are known on the sphere. This file contains the calculus of the bounds of the
derivatives of order at most `n` at one point: sums, products, derivatives along affine fields,
affine changes of variables, and the passage to a small neighborhood.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The function `f` is smooth near `z`, and its derivatives of order at most `n` at `z` are bounded
by `B`. -/
@[expose] def WaveActualJet (n : ℕ) (f : E → ℝ) (z : E) (B : ℝ) : Prop :=
  (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w) ∧ ∀ j ≤ n, ‖iteratedFDeriv ℝ j f z‖ ≤ B

namespace WaveActualJet

variable {n m : ℕ} {f g : E → ℝ} {z : E} {A B : ℝ}

theorem contDiffAt (h : WaveActualJet n f z B) : ContDiffAt ℝ ∞ f z := h.1.self_of_nhds

theorem nonneg (h : WaveActualJet n f z B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.2 0 (Nat.zero_le _))

theorem abs_le (h : WaveActualJet n f z B) : |f z| ≤ B := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h.2 0 (Nat.zero_le _)

theorem mono (h : WaveActualJet n f z A) (hAB : A ≤ B) : WaveActualJet n f z B :=
  ⟨h.1, fun j hj => (h.2 j hj).trans hAB⟩

theorem of_le (h : WaveActualJet n f z B) (hm : m ≤ n) : WaveActualJet m f z B :=
  ⟨h.1, fun j hj => h.2 j (hj.trans hm)⟩

theorem congr (h : WaveActualJet n f z B) (he : g =ᶠ[𝓝 z] f) : WaveActualJet n g z B :=
  ⟨(h.1.and he.eventuallyEq_nhds).mono fun _ hw => hw.1.congr_of_eventuallyEq hw.2, fun j hj => by
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    exact h.2 j hj⟩

theorem const (n : ℕ) (c : ℝ) (z : E) : WaveActualJet n (fun _ : E => c) z |c| := by
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const, fun j _ => ?_⟩
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | succ j =>
    rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact abs_nonneg c

theorem add (hf : WaveActualJet n f z A) (hg : WaveActualJet n g z B) :
    WaveActualJet n (fun w => f w + g w) z (A + B) := by
  refine ⟨(hf.1.and hg.1).mono fun _ hw => hw.1.add hw.2, fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (f + g) z‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj) (hg.2 j hj))

theorem const_mul (hf : WaveActualJet n f z A) (c : ℝ) :
    WaveActualJet n (fun w => c * f w) z (|c| * A) := by
  refine ⟨hf.1.mono fun _ hw => contDiffAt_const.mul hw, fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (fun w => c • f w) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 j hj) (abs_nonneg c)

theorem sub (hf : WaveActualJet n f z A) (hg : WaveActualJet n g z B) :
    WaveActualJet n (fun w => f w - g w) z (A + B) := by
  have h := hf.add (hg.const_mul (-1))
  rw [abs_neg, abs_one, one_mul] at h
  exact h.congr (Eventually.of_forall fun w => by ring)

theorem sum {ι : Type*} (I : Finset ι) {F : ι → E → ℝ} {C : ι → ℝ}
    (h : ∀ i ∈ I, WaveActualJet n (F i) z (C i)) :
    WaveActualJet n (fun w => ∑ i ∈ I, F i w) z (∑ i ∈ I, C i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [abs_zero] using const n (0 : ℝ) z
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr
        (Eventually.of_forall fun w => Finset.sum_insert hi)

private theorem exists_open {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → ℝ}
    {g : E → G} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (n : ℕ) :
    ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ n f U ∧ ContDiffOn ℝ n g U := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  exact ⟨U, ho, hx, hfs.mono (hU.trans inter_subset_left), hgt.mono (hU.trans inter_subset_right)⟩

private theorem leibniz_le {n : ℕ} {a b : ℕ → ℝ} (hA : 0 ≤ A) (hb : ∀ j, 0 ≤ b j)
    (ha : ∀ j ≤ n, a j ≤ A) (hb' : ∀ j ≤ n, b j ≤ B) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤ (2 : ℝ) ^ n * (A * B) := by
  have h : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← h, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i (Finset.mem_range_succ_iff.mp hi))
    (hb' _ (Nat.sub_le _ _)) (hb _) hA) (Nat.cast_nonneg _)

theorem mul (hf : WaveActualJet n f z A) (hg : WaveActualJet n g z B) :
    WaveActualJet n (fun w => f w * g w) z ((2 : ℝ) ^ n * (A * B)) := by
  refine ⟨(hf.1.and hg.1).mono fun _ hw => hw.1.mul hw.2, fun j hj => ?_⟩
  obtain ⟨U, ho, hx, h₁, h₂⟩ := exists_open hf.contDiffAt hg.contDiffAt j
  have h := norm_iteratedFDerivWithin_mul_le h₁ h₂ ho.uniqueDiffOn hx (n := j) le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ ho hx] at h
  refine h.trans ((leibniz_le hf.nonneg (fun _ => norm_nonneg _)
    (fun i hi => hf.2 i (hi.trans hj)) fun i hi => hg.2 i (hi.trans hj)).trans ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
    (mul_nonneg hf.nonneg hg.nonneg)

/-- The derivative along an affine field `w ↦ v + L w`. -/
theorem affine (hf : WaveActualJet (n + 1) f z A) {v : E} {L : E →L[ℝ] E} (hB : 0 ≤ B)
    (hv : ‖v + L z‖ ≤ B) (hL : ‖L‖ ≤ B) :
    WaveActualJet n (fun w => fderiv ℝ f w (v + L w)) z ((2 : ℝ) ^ n * (A * B)) := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.contDiffAt.fderiv_right (by simp)
  have hV : ContDiff ℝ ∞ fun w : E => v + L w := contDiff_const.add L.contDiff
  refine ⟨hf.1.mono fun _ hw => (hw.fderiv_right (m := ∞) (by simp)).clm_apply hV.contDiffAt,
    fun j hj => ?_⟩
  obtain ⟨s, hs, hDs⟩ := hD.contDiffOn (m := (j : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hs
  have h := norm_iteratedFDerivWithin_clm_apply (hDs.mono hU) (hV.contDiffOn.of_le (by simp))
    ho.uniqueDiffOn hx (n := j) le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ ho hx] at h
  refine h.trans ((leibniz_le (a := fun i => ‖iteratedFDeriv ℝ i (fderiv ℝ f) z‖)
    (b := fun i => ‖iteratedFDeriv ℝ i (fun w => v + L w) z‖) hf.nonneg (fun _ => norm_nonneg _)
    (fun i hi => ?_) fun i _ => ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
      (mul_nonneg hf.nonneg hB)))
  · rw [norm_iteratedFDeriv_fderiv]
    exact hf.2 _ (Nat.succ_le_succ (hi.trans hj))
  · cases i with
    | zero => rwa [norm_iteratedFDeriv_zero]
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv]
      have h₁ : fderiv ℝ (fun w : E => v + L w) = fun _ => L :=
        funext fun w => (L.hasFDerivAt.const_add v).fderiv
      rw [h₁]
      cases i with
      | zero => rwa [norm_iteratedFDeriv_zero]
      | succ i =>
        rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        exact hB

/-- The derivative along a fixed direction. -/
theorem directional (hf : WaveActualJet (n + 1) f z A) {v : E} (hv : ‖v‖ ≤ B) :
    WaveActualJet n (fun w => fderiv ℝ f w v) z ((2 : ℝ) ^ n * (A * B)) := by
  have h₀ (w : E) : v + (0 : E →L[ℝ] E) w = v := add_zero v
  have h := hf.affine (v := v) (L := 0) (B := B) ((norm_nonneg v).trans hv) (by rwa [h₀])
    (by simpa only [norm_zero] using (norm_nonneg v).trans hv)
  simpa only [h₀] using h

/-- The derivatives after an affine change of variables. -/
theorem norm_iteratedFDeriv_comp_le {f : E → ℝ} {w : F} {T : F →L[ℝ] E}
    {c : E} (hf : ContDiffAt ℝ ∞ f (T w + c)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun x => f (T x + c)) w‖ ≤
      ‖T‖ ^ j * ‖iteratedFDeriv ℝ j f (T w + c)‖ := by
  have hfc : ContDiffAt ℝ ∞ (fun y => f (y + c)) (T w) :=
    ContDiffAt.comp (T w) (g := f) hf (contDiff_id.add contDiff_const).contDiffAt
  obtain ⟨s, hs, hfs⟩ := hfc.contDiffOn (m := (j : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hs
  have hp : IsOpen (T ⁻¹' U) := ho.preimage T.continuous
  have h := T.iteratedFDerivWithin_comp_right (hfs.mono hU) ho.uniqueDiffOn hp.uniqueDiffOn
    (x := w) hx (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hp hx, iteratedFDerivWithin_of_isOpen _ ho hx] at h
  change ‖iteratedFDeriv ℝ j ((fun y => f (y + c)) ∘ T) w‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm, iteratedFDeriv_comp_add_right]

/-- A change of variables which is affine near the point. -/
theorem comp_affine {g : F → ℝ} {w : F} {T : F →L[ℝ] E} {c : E} (hB : 1 ≤ B) (hT : ‖T‖ ≤ B)
    (hf : WaveActualJet n f (T w + c) A) (he : g =ᶠ[𝓝 w] fun x => f (T x + c)) :
    WaveActualJet n g w (B ^ n * A) := by
  have hS : ContDiff ℝ ∞ fun x : F => T x + c := T.contDiff.add contDiff_const
  refine WaveActualJet.congr ⟨(hS.continuous.continuousAt.eventually hf.1).mono fun x hx =>
    hx.comp x hS.contDiffAt, fun j hj => ?_⟩ he
  exact (norm_iteratedFDeriv_comp_le hf.contDiffAt j).trans
    (mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hT _).trans (pow_le_pow_right₀ hB hj))
      (hf.2 j hj) (norm_nonneg _) (pow_nonneg (zero_le_one.trans hB) n))

/-- On every small open set the derivatives are bounded by twice the bound at the point. -/
theorem eventually_seedWaveJetBound (hf : WaveActualJet n f z B) (hB : 0 < B) :
    ∀ᶠ U in (𝓝 z).smallSets, IsOpen U → ContDiffOn ℝ ∞ f U ∧ SeedWaveJetBound n U f (2 * B) := by
  have h₁ : ∀ᶠ w in 𝓝 z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j f w‖ < 2 * B := by
    refine (Set.finite_Iic n).eventually_all.2 fun j hj => ?_
    have h₂ : ContinuousAt (iteratedFDeriv ℝ j f) z :=
      (hf.contDiffAt.iteratedFDeriv_right (m := 0) (i := j) (by simp)).continuousAt
    exact h₂.norm.eventually (Iio_mem_nhds ((hf.2 j hj).trans_lt (by linarith only [hB])))
  filter_upwards [(hf.1.and h₁).smallSets] with U hU ho
  refine ⟨fun w hw => (hU w hw).1.contDiffWithinAt, fun j hj w hw => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen _ ho hw]
  exact ((hU w hw).2 j hj).le

theorem of_seedWaveJetBound {U : Set E} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (h : SeedWaveJetBound n U f B) {w : E} (hw : w ∈ U) : WaveActualJet n f w B := by
  refine ⟨(ho.mem_nhds hw |> fun h₁ => eventually_of_mem h₁ fun x hx =>
    hf.contDiffAt (ho.mem_nhds hx)), fun j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j ho hw]
  exact h j hj w hw

/-- A function of one real variable, composed with the first coordinate. -/
theorem of_iteratedDeriv {φ : ℝ → ℝ} {t : ℝ × F} (hφ : ∀ᶠ s in 𝓝 t.1, ContDiffAt ℝ ∞ φ s)
    (h : ∀ j ≤ n, |iteratedDeriv j φ t.1| ≤ B) :
    WaveActualJet n (fun w : ℝ × F => φ w.1) t B := by
  have h₁ : WaveActualJet n φ (ContinuousLinearMap.fst ℝ ℝ F t + 0) B := by
    rw [add_zero]
    exact ⟨hφ, fun j hj => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact h j hj⟩
  have h₂ := h₁.comp_affine (g := fun w : ℝ × F => φ w.1) le_rfl
    (ContinuousLinearMap.norm_fst_le ℝ ℝ F)
    (Eventually.of_forall fun w => (congrArg φ (add_zero w.1)).symm)
  rwa [one_pow, one_mul] at h₂

end WaveActualJet

end NLW
