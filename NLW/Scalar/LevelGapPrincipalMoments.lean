module

public import NLW.Scalar.LevelGapHillMoments

import all NLW.Scalar.LevelGapUniformSymbol
import all NLW.Scalar.LevelCutoffSymbol
import all NLW.Scalar.LevelLowerTimeJetEnvelopes
import all NLW.Scalar.LevelGapPhysicalFactors
import all NLW.Scalar.LevelGapReverseAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moment bounds for the physical free principal rows -/

public section

noncomputable section

open Function Filter MeasureTheory Set Metric
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "κ" => (2 * Real.pi)

/-- The Hamilton coefficient changes by the product of the two coordinate
scales, with the scalar multiplier on the first symbol retained. -/
theorem highSignedHamilton_scale_coordinates
    {f q : Space × Space → ℂ} (hf : Differentiable ℝ f) (hq : Differentiable ℝ q)
    (s t : ℝ) (c : ℂ) (p : Space × Space) :
    highSignedHamilton (fun w ↦ c * f (s • w.1, t • w.2))
        (fun w ↦ q (s • w.1, t • w.2)) p =
      c * (s : ℂ) * (t : ℂ) * highSignedHamilton f q (s • p.1, t • p.2) := by
  let L : Space × Space →L[ℝ] Space × Space :=
    (s • ContinuousLinearMap.fst ℝ Space Space).prod (t • ContinuousLinearMap.snd ℝ Space Space)
  have hL (v : Space × Space) : L v = (s • v.1, t • v.2) := rfl
  have hd₁ (v : Space × Space) :
      fderiv ℝ (fun w : Space × Space ↦ c * f (s • w.1, t • w.2)) p v =
        c * fderiv ℝ f (L p) (L v) := by
    have h := (((hf (L p)).hasFDerivAt.comp p L.hasFDerivAt).const_mul c).fderiv
    exact congrFun (congrArg DFunLike.coe h) v
  have hd₂ (v : Space × Space) :
      fderiv ℝ (fun w : Space × Space ↦ q (s • w.1, t • w.2)) p v =
        fderiv ℝ q (L p) (L v) := by
    have h := ((hq (L p)).hasFDerivAt.comp p L.hasFDerivAt).fderiv
    exact congrFun (congrArg DFunLike.coe h) v
  have hL₁ (v : Space) : L (v, 0) = s • (v, (0 : Space)) := by simp [hL, Prod.smul_mk]
  have hL₂ (v : Space) : L (0, v) = t • ((0 : Space), v) := by simp [hL, Prod.smul_mk]
  simp only [highSignedHamilton, hd₁, hd₂, hL₁, hL₂, map_smul, Complex.real_smul, hL, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The free principal rows in physical position and scaled covectors.
The lower-order coefficient and the first Hamilton factor have the
precise scaling needed by the displacement row. -/
@[expose] noncomputable def levelGapScaledPrincipalRows
    (H : ℝ) (q : Fin 3 → Space × Space → ℂ) (f g d : Space × Space → ℂ)
    (p : Space × Space) : ℂ × ℂ :=
  let v := 2 * q 1 p + (κ⁻¹ : ℝ) • (highSignedHamilton f (q 0) p / Complex.I)
  (v, v * d p - ((H : ℂ) * q 2 p + f p * q 1 p +
    (κ⁻¹ : ℝ) • (highSignedHamilton g (q 0) p / Complex.I)))

/-- The physical principal symbol in the insertion lemma is exactly the
scaled principal row. Radian position and the scaled covector cancel the
apparent negative powers of the physical scale in the two Hamilton terms. -/
theorem levelGapPrincipalRowSymbols_eq_scaled
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} (hH : ContDiff ℝ ∞ H)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (lo hi a : ℝ) (hHa : 0 < H a)
    {F G D : Space × Space → ℂ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (x ξ : Space) :
    let q := fun (j : Fin 3) (p : Space × Space) ↦
      (levelPhysicalTimeJet j (physicalLevelMetricComplement H g lo hi)
        ((a, p.1), (H a)⁻¹ • p.2) : ℂ)
    let f := fun p : Space × Space ↦ (H a : ℂ) * F (κ • p.1, (H a)⁻¹ • p.2)
    let k := fun p : Space × Space ↦ (H a : ℂ) ^ 2 * G (κ • p.1, (H a)⁻¹ • p.2)
    let d := fun p : Space × Space ↦ D (κ • p.1, (H a)⁻¹ • p.2)
    levelGapPrincipalRowSymbols H g lo hi a F G D (κ • x) ξ =
      levelGapScaledPrincipalRows (H a) q f k d (x, H a • ξ) := by
  intro q f k d
  let Q : Space × Space → ℂ := fun p ↦
    (physicalLevelMetricComplement H g lo hi ((a, κ⁻¹ • p.1), p.2) : ℂ)
  have hQ : Differentiable ℝ Q := by
    have ht : ContDiff ℝ ∞ (fun p : Space × Space ↦ ((a, κ⁻¹ • p.1), p.2)) :=
      (contDiff_const.prodMk (contDiff_fst.const_smul κ⁻¹)).prodMk contDiff_snd
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_physicalLevelMetricComplement hH hg lo hi).comp ht)).differentiable (by simp)
  have hκ : κ ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hqx : (fun p : Space × Space ↦ Q (κ • p.1, (H a)⁻¹ • p.2)) = q 0 := by
    funext p
    simp only [Q, q, levelPhysicalTimeJet_eq_iteratedDeriv, smul_smul, inv_mul_cancel₀ hκ,
      one_smul, Fin.val_zero, iteratedDeriv_zero]
  have hHcx : (H a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hHa.ne'
  have hξ : (H a)⁻¹ • (H a • ξ) = ξ := by rw [smul_smul, inv_mul_cancel₀ hHa.ne', one_smul]
  have heF : highSignedHamilton f (q 0) (x, H a • ξ) =
      ((κ : ℝ) : ℂ) * highSignedHamilton F Q (κ • x, ξ) := by
    have he := highSignedHamilton_scale_coordinates hF hQ κ (H a)⁻¹ (H a : ℂ) (x, H a • ξ)
    rw [hqx] at he
    simp only [hξ, Complex.ofReal_inv] at he
    have hfactor : (H a : ℂ) * ((κ : ℝ) : ℂ) * (H a : ℂ)⁻¹ = ((κ : ℝ) : ℂ) := by
      calc
        _ = ((H a : ℂ) * (H a : ℂ)⁻¹) * ((κ : ℝ) : ℂ) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hHcx, one_mul]
    rw [hfactor] at he
    exact he
  have heG : highSignedHamilton k (q 0) (x, H a • ξ) =
      (H a : ℂ) * ((κ : ℝ) : ℂ) * highSignedHamilton G Q (κ • x, ξ) := by
    have he := highSignedHamilton_scale_coordinates hG hQ κ (H a)⁻¹ ((H a : ℂ) ^ 2) (x, H a • ξ)
    rw [hqx] at he
    simp only [hξ, Complex.ofReal_inv] at he
    have hfactor : (H a : ℂ) ^ 2 * ((κ : ℝ) : ℂ) * (H a : ℂ)⁻¹ =
        (H a : ℂ) * ((κ : ℝ) : ℂ) := by
      calc
        _ = ((H a : ℂ) * (H a : ℂ)⁻¹) * ((H a : ℂ) * ((κ : ℝ) : ℂ)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hHcx, one_mul]
    rw [hfactor] at he
    exact he
  have hκc : ((κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  unfold levelGapPrincipalRowSymbols levelGapScaledPrincipalRows
  rw [heF, heG]
  simp only [q, f, d, hξ, smul_smul, inv_mul_cancel₀ hκ, one_smul, Complex.real_smul,
    Complex.ofReal_inv, levelPhysicalTimeJet_eq_iteratedDeriv, Fin.val_one,
    show ((2 : Fin 3) : ℕ) = 2 from rfl, iteratedDeriv_succ, iteratedDeriv_zero, Q]
  apply Prod.ext
  · field_simp
  · field_simp

/-- Uniform finite jet bounds over the positions and covectors in a
specified slice domain. Derivatives are taken in the entire ambient
position-covector space. -/
def PrincipalJetBound {ι : Type*} (U : ι → Set (Space × Space)) (n : ℕ)
    (f : ι → Space × Space → ℂ) : Prop :=
  (∀ a, ContDiff ℝ ∞ (f a)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a k, k ≤ n → ∀ p ∈ U a, ‖iteratedFDeriv ℝ k (f a) p‖ ≤ C

namespace PrincipalJetBound

theorem lower {ι : Type*} {U : ι → Set (Space × Space)} {m n : ℕ}
    {f : ι → Space × Space → ℂ} (hf : PrincipalJetBound U n f) (hmn : m ≤ n) :
    PrincipalJetBound U m f := by
  obtain ⟨hfs, C, hC, hb⟩ := hf
  exact ⟨hfs, C, hC, fun a k hk ↦ hb a k (hk.trans hmn)⟩

theorem mul {ι : Type*} {U : ι → Set (Space × Space)} {n : ℕ}
    {f g : ι → Space × Space → ℂ} (hf : PrincipalJetBound U n f) (hg : PrincipalJetBound U n g) :
    PrincipalJetBound U n (fun a p ↦ f a p * g a p) := by
  obtain ⟨hfs, A, hA, hAb⟩ := hf
  obtain ⟨hgs, B, hB, hBb⟩ := hg
  let D (k : ℕ) := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * A * B
  have hD (k : ℕ) : 0 ≤ D k := Finset.sum_nonneg fun j _ ↦ by positivity
  refine ⟨fun a ↦ (hfs a).mul (hgs a), ∑ k ∈ Finset.range (n + 1), D k,
    Finset.sum_nonneg fun k _ ↦ hD k, fun a k hk p hp ↦ ?_⟩
  refine (norm_iteratedFDeriv_mul_le (hfs a) (hgs a) p (by simp)).trans ?_
  refine (show _ ≤ D k from Finset.sum_le_sum fun j hj ↦ ?_).trans
    (Finset.single_le_sum (fun k _ ↦ hD k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hAb a j (hjk.trans hk) p hp) (Nat.cast_nonneg _))
      (hBb a (k - j) ((Nat.sub_le _ _).trans hk) p hp)
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA)

theorem add {ι : Type*} {U : ι → Set (Space × Space)} {n : ℕ}
    {f g : ι → Space × Space → ℂ} (hf : PrincipalJetBound U n f) (hg : PrincipalJetBound U n g) :
    PrincipalJetBound U n (fun a p ↦ f a p + g a p) := by
  obtain ⟨hfs, A, hA, hAb⟩ := hf
  obtain ⟨hgs, B, hB, hBb⟩ := hg
  refine ⟨fun a ↦ (hfs a).add (hgs a), A + B, add_nonneg hA hB, fun a k hk p hp ↦ ?_⟩
  change ‖iteratedFDeriv ℝ k (f a + g a) p‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hfs a).contDiffAt.of_le (by simp)) ((hgs a).contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hAb a k hk p hp) (hBb a k hk p hp))

theorem sub {ι : Type*} {U : ι → Set (Space × Space)} {n : ℕ}
    {f g : ι → Space × Space → ℂ} (hf : PrincipalJetBound U n f) (hg : PrincipalJetBound U n g) :
    PrincipalJetBound U n (fun a p ↦ f a p - g a p) := by
  obtain ⟨hfs, A, hA, hAb⟩ := hf
  obtain ⟨hgs, B, hB, hBb⟩ := hg
  refine ⟨fun a ↦ (hfs a).sub (hgs a), A + B, add_nonneg hA hB, fun a k hk p hp ↦ ?_⟩
  change ‖iteratedFDeriv ℝ k (f a - g a) p‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((hfs a).contDiffAt.of_le (by simp)) ((hgs a).contDiffAt.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (hAb a k hk p hp) (hBb a k hk p hp))

theorem const_mul {ι : Type*} {U : ι → Set (Space × Space)} {n : ℕ}
    {f : ι → Space × Space → ℂ} (hf : PrincipalJetBound U n f)
    {b : ι → ℂ} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ a, ‖b a‖ ≤ M) :
    PrincipalJetBound U n (fun a p ↦ b a * f a p) := by
  obtain ⟨hfs, A, hA, hAb⟩ := hf
  refine ⟨fun a ↦ contDiff_const.mul (hfs a), M * A, mul_nonneg hM hA, fun a k hk p hp ↦ ?_⟩
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (b a)
  have hL : ‖L‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ hM fun z ↦ by
    change ‖b a * z‖ ≤ M * ‖z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb a) (norm_nonneg _)
  change ‖iteratedFDeriv ℝ k (L ∘ f a) p‖ ≤ _
  exact (L.norm_iteratedFDeriv_comp_left (hfs a).contDiffAt (by simp)).trans
    (mul_le_mul hL (hAb a k hk p hp) (norm_nonneg _) hM)

theorem directional {ι : Type*} {U : ι → Set (Space × Space)} {n : ℕ}
    {f : ι → Space × Space → ℂ} (hf : PrincipalJetBound U (n + 1) f) (v : Space × Space) :
    PrincipalJetBound U n (fun a p ↦ fderiv ℝ (f a) p v) := by
  obtain ⟨hfs, A, hA, hAb⟩ := hf
  let L : ((Space × Space) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
  have hL : ‖L‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦ by
    change ‖T v‖ ≤ ‖v‖ * ‖T‖
    rw [mul_comm]
    exact T.le_opNorm v
  have hs (a : ι) : ContDiff ℝ ∞ (fderiv ℝ (f a)) := (hfs a).fderiv_right (by simp)
  refine ⟨fun a ↦ L.contDiff.comp (hs a), ‖v‖ * A, mul_nonneg (norm_nonneg _) hA,
    fun a k hk p hp ↦ ?_⟩
  change ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ (f a)) p‖ ≤ _
  refine (L.norm_iteratedFDeriv_comp_left (hs a).contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul hL (hAb a (k + 1) (Nat.add_le_add_right hk 1) p hp) (norm_nonneg _) (norm_nonneg _)

theorem sum {ι I : Type*} {U : ι → Set (Space × Space)} {n : ℕ} (s : Finset I)
    {f : I → ι → Space × Space → ℂ} (hf : ∀ i ∈ s, PrincipalJetBound U n (f i)) :
    PrincipalJetBound U n (fun a p ↦ ∑ i ∈ s, f i a p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨fun _ ↦ contDiff_const, 0, le_rfl, fun a k hk p hp ↦ by
        simp only [iteratedFDeriv_fun_zero, norm_zero, le_refl]⟩
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact add (hf i (Finset.mem_insert_self i s)) (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem hamilton {ι : Type*} {U : ι → Set (Space × Space)} {n : ℕ}
    {f g : ι → Space × Space → ℂ}
    (hf : PrincipalJetBound U (n + 1) f) (hg : PrincipalJetBound U (n + 1) g) :
    PrincipalJetBound U n (fun a p ↦ highSignedHamilton (f a) (g a) p) := by
  unfold highSignedHamilton
  exact sum Finset.univ fun i _ ↦
    sub (mul (directional hf _) (directional hg _)) (mul (directional hf _) (directional hg _))

end PrincipalJetBound

private theorem level_gap_scaled_hamilton_stretch
    {f q : Space × Space → ℂ} (hf : Differentiable ℝ f) (hq : Differentiable ℝ q)
    (r : ℝ) (p : Space × Space) :
    highSignedHamilton (f ∘ levelJetStretch r) (q ∘ levelJetStretch r) p =
      (r : ℂ) * highSignedHamilton f q (levelJetStretch r p) := by
  change highSignedHamilton (fun w ↦ f (r • w.1, w.2)) (fun w ↦ q (r • w.1, w.2)) p =
    (r : ℂ) * highSignedHamilton f q (r • p.1, p.2)
  simpa only [one_mul, mul_one, Complex.ofReal_one, one_smul] using
    highSignedHamilton_scale_coordinates hf hq r 1 1 p

/-- A spatial stretch costs exactly one inverse stretch in a principal
row. Those are the spatial derivatives in the Hamilton factors. -/
theorem principalJetBound_levelGapScaledPrincipalRows
    {ι : Type*} {U : ι → Set (Space × Space)} {n : ℕ}
    {r H : ι → ℝ} (hr₀ : ∀ a, 0 ≤ r a) (hr₁ : ∀ a, r a ≤ 1)
    (hH₀ : ∀ a, 0 ≤ H a) (hH₁ : ∀ a, H a ≤ 1)
    {q : ι → Fin 3 → Space × Space → ℂ} {f g d : ι → Space × Space → ℂ}
    (hq : ∀ j, PrincipalJetBound U (n + 1) (fun a ↦ q a j ∘ levelJetStretch (r a)))
    (hf : PrincipalJetBound U (n + 1) (fun a ↦ f a ∘ levelJetStretch (r a)))
    (hg : PrincipalJetBound U (n + 1) (fun a ↦ g a ∘ levelJetStretch (r a)))
    (hd : PrincipalJetBound U n (fun a ↦ d a ∘ levelJetStretch (r a)))
    (hqD : ∀ a, Differentiable ℝ (q a 0))
    (hfD : ∀ a, Differentiable ℝ (f a)) (hgD : ∀ a, Differentiable ℝ (g a)) :
    (PrincipalJetBound U n (fun a p ↦ (r a : ℂ) *
      (levelGapScaledPrincipalRows (H a) (q a) (f a) (g a) (d a) (levelJetStretch (r a) p)).1)) ∧
    (PrincipalJetBound U n (fun a p ↦ (r a : ℂ) *
      (levelGapScaledPrincipalRows (H a) (q a) (f a) (g a) (d a) (levelJetStretch (r a) p)).2)) := by
  let Q (a : ι) (j : Fin 3) := q a j ∘ levelJetStretch (r a)
  let F (a : ι) := f a ∘ levelJetStretch (r a)
  let c : ℂ := ((κ⁻¹ : ℝ) : ℂ) / Complex.I
  let V (a : ι) (p : Space × Space) := (2 * (r a : ℂ)) * Q a 1 p +
    c * highSignedHamilton (F a) (Q a 0) p
  have hv : PrincipalJetBound U n V :=
    PrincipalJetBound.add ((hq 1).lower (Nat.le_succ _)|>.const_mul (M := 2) (by norm_num)
      (fun a ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₀ a)]
        simpa only [Complex.norm_ofNat, mul_one] using mul_le_mul_of_nonneg_left (hr₁ a) (by norm_num : (0 : ℝ) ≤ 2)))
      ((hf.hamilton (hq 0)).const_mul (b := fun _ ↦ c) (norm_nonneg _) (fun _ ↦ le_rfl))
  have hH (a : ι) : ‖(r a : ℂ) * (H a : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hr₀ a), Real.norm_of_nonneg (hH₀ a)]
    exact (mul_le_mul_of_nonneg_right (hr₁ a) (hH₀ a)).trans (by simpa only [one_mul] using hH₁ a)
  have hr (a : ι) : ‖(r a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr₀ a)]
    exact hr₁ a
  have ha := ((hq 2).lower (Nat.le_succ _)).const_mul zero_le_one hH
  have hb := (((hf.lower (Nat.le_succ _)).mul ((hq 1).lower (Nat.le_succ _))).const_mul zero_le_one hr)
  have hc := (hg.hamilton (hq 0)).const_mul (b := fun _ ↦ c) (norm_nonneg _) (fun _ ↦ le_rfl)
  have hD := (hv.mul hd).sub ((ha.add hb).add hc)
  have hV (a : ι) (p : Space × Space) :
      (r a : ℂ) * (levelGapScaledPrincipalRows (H a) (q a) (f a) (g a) (d a) (levelJetStretch (r a) p)).1 =
      V a p := by
    dsimp only [levelGapScaledPrincipalRows, V, c, Q]
    rw [show highSignedHamilton (F a) (q a 0 ∘ levelJetStretch (r a)) p =
        (r a : ℂ) * highSignedHamilton (f a) (q a 0) (levelJetStretch (r a) p) from
      level_gap_scaled_hamilton_stretch (hfD a) (hqD a) (r a) p]
    simp only [Complex.real_smul, Function.comp_apply]
    ring
  constructor
  · simpa only [hV] using hv
  · convert hD using 1
    funext a p
    dsimp only [levelGapScaledPrincipalRows, V, c, Q, Function.comp_apply]
    rw [show highSignedHamilton (F a) (q a 0 ∘ levelJetStretch (r a)) p =
        (r a : ℂ) * highSignedHamilton (f a) (q a 0) (levelJetStretch (r a) p) from
      level_gap_scaled_hamilton_stretch (hfD a) (hqD a) (r a) p,
      show highSignedHamilton (g a ∘ levelJetStretch (r a)) (q a 0 ∘ levelJetStretch (r a)) p =
        (r a : ℂ) * highSignedHamilton (g a) (q a 0) (levelJetStretch (r a) p) from
      level_gap_scaled_hamilton_stretch (hgD a) (hqD a) (r a) p]
    simp only [Complex.real_smul]
    ring

/-- The actual cutoff time jets supply the common stretched bounds for
the principal-row algebra. The reserve includes all mixed derivatives
before the spatial and covector directions are selected. -/
theorem principalJetBound_scheduled_cutoff_time_jet
    {s₀ h δ c lo hi : ℝ} (hh : 0 < h) (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ a > s₀, ∀ x ξ : Space, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    {r : ℝ → ℝ} (hr : ∀ a > s₀, 0 < r a)
    {N : WithTop ℕ} {n : ℕ} (hn : (n : WithTop ℕ) ≤ N)
    (hjet : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) N (graphAdjointTimeJet j (g i k)))
    (j : Fin 3) :
    PrincipalJetBound (fun _ : Ioi s₀ ↦ univ) n (fun a p ↦
      (levelPhysicalTimeJet j (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
        ((a, r a • p.1), (sourceScheduleScale h δ a)⁻¹ • p.2) : ℂ)) := by
  let R := hi / Real.sqrt c
  have hR : 0 ≤ R := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hu : hi ^ 2 ≤ c * R ^ 2 := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  have htime (x : Space) : ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x) := by
    let L₀ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] LevelMetric :=
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap.comp
        (Matrix.ofLinearEquiv ℝ).toLinearMap
    let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] LevelMetric := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
    change ContDiff ℝ 2 (L ∘ fun t ↦ fun i j ↦ g i j (t, x))
    exact L.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
      ((hg i j).of_le (by simp)).comp (contDiff_id.prodMk contDiff_const))
  obtain ⟨D, hD, hB⟩ := exists_level_gap_metric_time_jet_budget hg
    (fun a ha ↦ inv_nonneg.mpr (hr a ha).le) hjet
  choose C hC hCb using fun k ↦
    exists_levelPhysicalTimeJet_stretched_bounds hlo hhi hc hR hu (hD n) δ k j
  let H := sourceScheduleScale h δ
  let p := levelPhysicalTimeJet j (physicalLevelMetricComplement H g lo hi)
  let f (a : Ioi s₀) (u : Space × Space) := p ((a, u.1), (H a)⁻¹ • u.2)
  have hf (a : Ioi s₀) : ContDiff ℝ ∞ (f a) :=
    (contDiff_levelPhysicalTimeJet
      (contDiff_physicalLevelMetricComplement (schedule_scale_smooth h δ) hg lo hi) j).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul _))
  refine ⟨fun a ↦ Complex.ofRealCLM.contDiff.comp ((hf a).comp (levelJetStretch (r a)).contDiff),
    ∑ k ∈ Finset.range (n + 1), C k, Finset.sum_nonneg fun k _ ↦ hC k, ?_⟩
  intro a k hk z _
  obtain ⟨hs, hbound⟩ := hB n a hn a.property
  change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ (f a ∘ levelJetStretch (r a))) z‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    ((hf a).comp (levelJetStretch (r a)).contDiff).contDiffAt (by simp)]
  exact (hCb k g h a (r a) hh (hr a a.property) htime (hell a a.property) hs
    (fun i hi y ↦ by simpa only [inv_pow, div_eq_mul_inv] using hbound i (hi.trans hk) y) z).trans
    (Finset.single_le_sum (fun k _ ↦ hC k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- The spatial coefficient bounds lift to joint position-covector
bounds before multiplication by any covector monomial. -/
theorem principalJetBound_scheduled_coefficient
    {s₀ : ℝ} {r : ℝ → ℝ} {N : WithTop ℕ} {n : ℕ} {b : ST → ℝ}
    (hr : ∀ a > s₀, 0 < r a) (hn : (n : WithTop ℕ) ≤ N)
    (hb : GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) N b) :
    PrincipalJetBound (fun _ : Ioi s₀ ↦ univ) n (fun a p ↦ (b (a, r a • p.1) : ℂ)) := by
  obtain ⟨C, hC, hCb⟩ := hb.bounds
  let L (a : Ioi s₀) : Space × Space →L[ℝ] Space := r a • ContinuousLinearMap.fst ℝ Space Space
  let f (a : Ioi s₀) (x : Space) := b (a, x)
  have hfs (a : Ioi s₀) : ContDiff ℝ ∞ (f a) := hb.smooth a a.property
  have hL (a : Ioi s₀) : ‖L a‖ ≤ r a := by
    refine ContinuousLinearMap.opNorm_le_bound _ (hr a a.property).le fun p ↦ ?_
    change ‖r a • p.1‖ ≤ r a * ‖p‖
    rw [norm_smul, Real.norm_of_nonneg (hr a a.property).le, Prod.norm_def]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hr a a.property).le
  refine ⟨fun a ↦ Complex.ofRealCLM.contDiff.comp ((hfs a).comp (L a).contDiff),
    ∑ k ∈ Finset.range (n + 1), C k, Finset.sum_nonneg fun k _ ↦ hC k, ?_⟩
  intro a k hk p _
  change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ (f a ∘ L a)) p‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left ((hfs a).comp (L a).contDiff).contDiffAt (by simp),
    (L a).iteratedFDeriv_comp_right (hfs a) p (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k (f a) (L a p)‖ * ‖L a‖ ^ k := by
      simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k (f a) (L a p)) (fun _ ↦ L a)
    _ ≤ C k * (r a)⁻¹ ^ k * r a ^ k :=
      mul_le_mul (hCb k ((WithTop.coe_le_coe.mpr hk).trans hn) a a.property (L a p))
        (pow_le_pow_left₀ (norm_nonneg _) (hL a) _) (by positivity)
        (mul_nonneg (hC k) (pow_nonneg (inv_nonneg.mpr (hr a a.property).le) _))
    _ = C k := by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (hr a a.property).ne', one_pow, mul_one]
    _ ≤ _ := Finset.single_le_sum (fun k _ ↦ hC k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem PrincipalJetBound.restrict {ι : Type*} {U V : ι → Set (Space × Space)} {n : ℕ}
    {f : ι → Space × Space → ℂ} (hf : PrincipalJetBound U n f) (hUV : ∀ a, V a ⊆ U a) :
    PrincipalJetBound V n f := by
  obtain ⟨hs, C, hC, hb⟩ := hf
  exact ⟨hs, C, hC, fun a k hk p hp ↦ hb a k hk p (hUV a hp)⟩

private theorem principal_jetBound_constant
    {ι : Type*} {U : ι → Set (Space × Space)} {n : ℕ} (b : ι → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ a, ‖b a‖ ≤ C) :
    PrincipalJetBound U n (fun a _ ↦ b a) := by
  refine ⟨fun _ ↦ contDiff_const, C, hC, fun a k _ p _ ↦ ?_⟩
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hb a
  | succ k =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _), Pi.zero_apply, norm_zero]
    exact hC

private theorem principal_jetBound_covector_coordinate
    {ι : Type*} {n : ℕ} {R : ℝ} (_hR : 0 ≤ R) (i : Fin 3) :
    PrincipalJetBound (fun _ : ι ↦ {p : Space × Space | ‖p.2‖ ≤ R}) n
      (fun _ p ↦ (p.2 i : ℂ)) := by
  let T := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
  let L₀ : Space →L[ℝ] ℝ := T.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap)
  let L := Complex.ofRealCLM.comp (L₀.comp (ContinuousLinearMap.snd ℝ Space Space))
  have hL (p : Space × Space) : L p = (p.2 i : ℂ) := rfl
  have hh := exists_iteratedFDeriv_bound_on_closedBall
    (g := fun x : Space ↦ x i) L₀.contDiff n R
  obtain ⟨C, hC, hb⟩ := hh
  let Q : Space × Space →L[ℝ] Space := ContinuousLinearMap.snd ℝ Space Space
  have hQ : ‖Q‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      change ‖p.2‖ ≤ 1 * ‖p‖
      rw [one_mul, Prod.norm_def]
      exact le_max_right _ _
  refine ⟨fun _ ↦ L.contDiff, C, hC, fun a k hk p hp ↦ ?_⟩
  have hQp : Q p ∈ Metric.closedBall (0 : Space) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hp
  change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ (L₀ ∘ Q)) p‖ ≤ C
  have hs : ContDiff ℝ ∞ L₀ := L₀.contDiff
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hs.comp Q.contDiff).contDiffAt (by simp),
    Q.iteratedFDeriv_comp_right hs p (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k L₀ (Q p)‖ * ‖Q‖ ^ k := by
      simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ k L₀ (Q p)) (fun _ ↦ Q)
    _ ≤ ‖iteratedFDeriv ℝ k L₀ (Q p)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ)
    _ ≤ C := hb k hk (Q p) hQp

/-- A covector-linear drift coefficient, and hence either of the free
velocity and inserted drift factors, has uniform derivatives on the
scaled gap annulus. -/
theorem principalJetBound_scheduled_drift_polynomial
    {s₀ : ℝ} {r H : ℝ → ℝ} {N : WithTop ℕ} {n : ℕ} {R b : ℝ} (hR : 0 ≤ R)
    (hr : ∀ a > s₀, 0 < r a) (hn : (n : WithTop ℕ) ≤ N)
    (hH : ∀ a > s₀, H a ∈ Icc (0 : ℝ) 1)
    {B : Fin 3 → ST → ℝ}
    (hB : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) N (B i)) :
    PrincipalJetBound (fun _ : Ioi s₀ ↦ {p : Space × Space | ‖p.2‖ ≤ R}) n (fun a p ↦
      (∑ i : Fin 3, (B i (a, r a • p.1) : ℂ) *
        (((κ : ℝ) : ℂ) * (p.2 i : ℂ) * Complex.I)) + (H a : ℂ) * (b : ℂ)) := by
  let U : Ioi s₀ → Set (Space × Space) := fun _ ↦ {p | ‖p.2‖ ≤ R}
  have hs (i : Fin 3) : PrincipalJetBound U n (fun a p ↦
      (B i (a, r a • p.1) : ℂ) * (((κ : ℝ) : ℂ) * (p.2 i : ℂ) * Complex.I)) := by
    have hcoef := (principalJetBound_scheduled_coefficient hr hn (hB i)).restrict
      (V := U) (fun _ ↦ subset_univ _)
    have hi := principal_jetBound_covector_coordinate (ι := Ioi s₀) (n := n) hR i
    have hκ := hi.const_mul (b := fun _ ↦ ((κ : ℝ) : ℂ)) (norm_nonneg _) (fun _ ↦ le_rfl)
    have hI := principal_jetBound_constant (U := U) (n := n) (fun _ ↦ Complex.I)
      (norm_nonneg _) (fun _ ↦ le_rfl)
    exact hcoef.mul (hκ.mul hI)
  have hb : PrincipalJetBound U n (fun a _ ↦ (H a : ℂ) * (b : ℂ)) := by
    apply principal_jetBound_constant (C := ‖(b : ℂ)‖) _ (norm_nonneg _)
    intro a
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH a a.property).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hH a a.property).2
  exact (PrincipalJetBound.sum Finset.univ fun i _ ↦ hs i).add hb

private theorem principalJetBound_scaled_coefficient
    {s₀ : ℝ} {H r : ℝ → ℝ} {N : WithTop ℕ} {n l : ℕ} {b : ST → ℝ}
    (hr : ∀ a > s₀, 0 < r a) (hn : (n : WithTop ℕ) ≤ N)
    (hH : ∀ a > s₀, H a ∈ Icc 0 (r a))
    (hb : RescaledJets s₀ (fun a ↦ (r a)⁻¹) N l b) :
    PrincipalJetBound (fun _ : Ioi s₀ ↦ univ) n (fun a p ↦
      (H a ^ l * b (a, r a • p.1) : ℂ)) := by
  have h := principalJetBound_scheduled_coefficient hr hn hb
  have hquot (a : Ioi s₀) : ‖((H a / r a) ^ l : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (pow_nonneg (div_nonneg (hH a a.property).1 (hr a a.property).le) _)]
    exact pow_le_one₀ (div_nonneg (hH a a.property).1 (hr a a.property).le)
      ((div_le_one (hr a a.property)).2 (hH a a.property).2)
  have hc := h.const_mul (b := fun a ↦ (((H a / r a) ^ l : ℝ) : ℂ)) zero_le_one
    (fun a ↦ by rw [Complex.norm_real]; exact hquot a)
  convert hc using 1
  funext a p
  dsimp only [RescaledJets]
  rw [div_pow, inv_pow, inv_inv]
  push_cast
  have hnz : (r a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr a a.property).ne'
  field_simp

/-- The scaled Weyl polynomial of the displacement coefficient. The
incoming-frequency convention puts minus signs on the single spatial
derivatives of the coefficients. -/
@[expose] noncomputable def levelGapScaledDisplacementPolynomial
    (H : ℝ → ℝ) (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (W : ST → ℝ) (b a : ℝ) (p : Space × Space) : ℂ :=
  let z : ST := (a, p.1)
  let P (i : Fin 3) := ((κ : ℝ) : ℂ) * (p.2 i : ℂ) * Complex.I
  let C₂ := fun i j y ↦ B i y * B j y - g i j y
  let C₁ := levelDisplacementLinear B g b
  let C₀ := levelDisplacementPotentialRemainder B W b
  (∑ i, ∑ j, ((C₂ i j z : ℂ) * (P i * P j) -
    (1 / 2 : ℂ) * ((H a * physicalLevelSpatialDerivative i (C₂ i j) z : ℂ) * P j +
      (H a * physicalLevelSpatialDerivative j (C₂ i j) z : ℂ) * P i) +
    (1 / 4 : ℂ) * (H a ^ 2 * physicalLevelSpatialDerivative i
      (physicalLevelSpatialDerivative j (C₂ i j)) z : ℝ))) +
    (∑ i, ((H a * C₁ i z : ℂ) * P i -
      (1 / 2 : ℂ) * (H a ^ 2 * physicalLevelSpatialDerivative i (C₁ i) z : ℝ))) +
    (H a ^ 2 * C₀ z : ℂ) + (H a ^ 2 * b ^ 2 : ℂ)

private theorem principal_jetBound_angular_covector
    {ι : Type*} {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (i : Fin 3) :
    PrincipalJetBound (fun _ : ι ↦ {p : Space × Space | ‖p.2‖ ≤ R}) n
      (fun _ p ↦ ((κ : ℝ) : ℂ) * (p.2 i : ℂ) * Complex.I) := by
  have hκ := (principal_jetBound_covector_coordinate (ι := ι) (n := n) hR i).const_mul
    (b := fun _ ↦ ((κ : ℝ) : ℂ)) (norm_nonneg _) (fun _ ↦ le_rfl)
  exact hκ.mul (principal_jetBound_constant (fun _ ↦ Complex.I) (norm_nonneg _) (fun _ ↦ le_rfl))

private theorem principal_rescaled_displacement_quadratic_jets
    {s₀ : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    (hρ : ∀ a > s₀, 1 ≤ ρ a)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hBj : ∀ i, GraphAdjointGlobalJets s₀ ρ (N + 2) (B i))
    (hgj : ∀ i j, GraphAdjointGlobalJets s₀ ρ (N + 2) (g i j))
    (i j : Fin 3) :
    let C := fun z ↦ B i z * B j z - g i j z
    RescaledJets s₀ ρ N 0 C ∧
      (∀ k, RescaledJets s₀ ρ N 1 (physicalLevelSpatialDerivative k C)) ∧
      ∀ k l, RescaledJets s₀ ρ N 2 (physicalLevelSpatialDerivative k
        (physicalLevelSpatialDerivative l C)) := by
  intro C
  have hC : ContDiff ℝ ∞ C := ((hB i).mul (hB j)).sub (hg i j)
  have hb : RescaledJets s₀ ρ (N + 2) 0 C :=
    jets_zero_loss (level_global_jets_sub (level_global_jets_mul (hBj i) (hBj j)) (hgj i j))
  have h₁ (k : Fin 3) : RescaledJets s₀ ρ (N + 1) 1 (physicalLevelSpatialDerivative k C) :=
    jets_spatial hC hb hρ (by rw [add_assoc]; rfl) k
  have hs (k : Fin 3) : ContDiff ℝ ∞ (physicalLevelSpatialDerivative k C) :=
    (hC.fderiv_right (by simp)).clm_apply contDiff_const
  refine ⟨jets_lower hb (by simp), fun k ↦ jets_lower (h₁ k) (by simp), ?_⟩
  intro k l
  exact jets_spatial (hs l) (h₁ l) hρ le_rfl k

/-- The actual displacement polynomial, including the Weyl corrections
from the physical first- and second-order rows, has uniform joint jets
after the physical spatial stretch. -/
theorem principalJetBound_scheduled_displacement_polynomial
    {s₀ b R : ℝ} (hR : 0 ≤ R) {H r : ℝ → ℝ} {N : WithTop ℕ} {n : ℕ}
    (hr : ∀ a > s₀, 0 < r a) (hr₁ : ∀ a > s₀, r a ≤ 1)
    (hn : (n : WithTop ℕ) ≤ N) (hH : ∀ a > s₀, H a ∈ Icc 0 (r a))
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hBj : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1 + 2) (B i))
    (hBt : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1 + 2) (graphAdjointTimeJet 1 (B i)))
    (hgj : ∀ i j, GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1 + 2) (g i j))
    (hWj : GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1) W) :
    PrincipalJetBound (fun _ : Ioi s₀ ↦ {p : Space × Space | ‖p.2‖ ≤ R}) n
      (fun a p ↦ levelGapScaledDisplacementPolynomial H B g W b a (levelJetStretch (r a) p)) := by
  let U : Ioi s₀ → Set (Space × Space) := fun _ ↦ {p | ‖p.2‖ ≤ R}
  let ρ (a : ℝ) := (r a)⁻¹
  have hρ (a : ℝ) (ha : a > s₀) : 1 ≤ ρ a := (one_le_inv₀ (hr a ha)).2 (hr₁ a ha)
  let d := physicalLevelSpatialDerivative
  let C₂ := fun i j (z : ST) ↦ B i z * B j z - g i j z
  let C₁ := levelDisplacementLinear B g b
  let C₀ := levelDisplacementPotentialRemainder B W b
  let P (i : Fin 3) (p : Space × Space) := ((κ : ℝ) : ℂ) * (p.2 i : ℂ) * Complex.I
  let F (k : ℕ) (f : ST → ℝ) (a : Ioi s₀) (p : Space × Space) := (H a ^ k * f (a, r a • p.1) : ℂ)
  have hs (k : ℕ) (f : ST → ℝ) (hf : RescaledJets s₀ ρ N k f) : PrincipalJetBound U n (F k f) :=
    (principalJetBound_scaled_coefficient hr hn hH hf).restrict fun _ ↦ subset_univ _
  have hP (i : Fin 3) : PrincipalJetBound U n (fun _ ↦ P i) :=
    principal_jetBound_angular_covector hR i
  have h₂ (i j : Fin 3) := principal_rescaled_displacement_quadratic_jets (N := N)
    hρ hB hg (fun i ↦ jets_lower (hBj i) (by gcongr; simp))
      (fun i j ↦ jets_lower (hgj i j) (by gcongr; simp)) i j
  obtain ⟨h₁, h₀⟩ := level_displacement_lower_jets (b := b) (N := N + 1) hρ hB hg hBj hBt hgj hWj
  have hC₁ (i : Fin 3) : RescaledJets s₀ ρ (N + 1) 1 (C₁ i) := by
    simpa only [RescaledJets, pow_one] using h₁ i
  have hcs : ContDiff ℝ ∞ (physicalLevelTransportCorrection B b) :=
    ((ContDiff.sum fun i _ ↦ ((hB i).fderiv_right (by simp)).clm_apply contDiff_const).div_const 2).add
      contDiff_const
  have hC₁s (i : Fin 3) : ContDiff ℝ ∞ (C₁ i) := by
    have ht := (physicalLevelTimeDerivative_test (hB i)).1
    have hmul : ContDiff ℝ ∞ (fun z : ST ↦ ∑ j, B j z * d j (B i) z) :=
      ContDiff.sum fun j _ ↦ (hB j).mul
        (((hB i).fderiv_right (by simp)).clm_apply contDiff_const)
    have hcor : ContDiff ℝ ∞ (fun z : ST ↦ 2 * physicalLevelTransportCorrection B b z * B i z) :=
      (contDiff_const.mul hcs).mul (hB i)
    have hdiv : ContDiff ℝ ∞ (fun z : ST ↦ ∑ j, d j (g j i) z) :=
      ContDiff.sum fun j _ ↦ ((hg j i).fderiv_right (by simp)).clm_apply contDiff_const
    exact ((ht.add hmul).add hcor).sub hdiv
  have hD₁ (i : Fin 3) : RescaledJets s₀ ρ N 2 (d i (C₁ i)) :=
    jets_spatial (hC₁s i) (hC₁ i) hρ le_rfl i
  have hbase : N ≤ N + 1 := le_add_of_nonneg_right (by simp)
  have hQ (i j : Fin 3) :=
    (((hs 0 (C₂ i j) (h₂ i j).1).mul ((hP i).mul (hP j))).sub
      ((((hs 1 (d i (C₂ i j)) ((h₂ i j).2.1 i)).mul (hP j)).add
        ((hs 1 (d j (C₂ i j)) ((h₂ i j).2.1 j)).mul (hP i))).const_mul
          (b := fun _ ↦ (1 / 2 : ℂ)) (norm_nonneg _) (fun _ ↦ le_rfl))).add
      ((hs 2 (d i (d j (C₂ i j))) ((h₂ i j).2.2 i j)).const_mul
        (b := fun _ ↦ (1 / 4 : ℂ)) (norm_nonneg _) (fun _ ↦ le_rfl))
  have hL (i : Fin 3) :=
    ((hs 1 (C₁ i) (jets_lower (hC₁ i) hbase)).mul (hP i)).sub
      ((hs 2 (d i (C₁ i)) (hD₁ i)).const_mul (b := fun _ ↦ (1 / 2 : ℂ))
        (norm_nonneg _) (fun _ ↦ le_rfl))
  have hW := hs 2 C₀ (jets_lower h₀ hbase)
  have hb : PrincipalJetBound U n (fun a _ ↦ (H a : ℂ) ^ 2 * (b : ℂ) ^ 2) := by
    apply principal_jetBound_constant (C := ‖(b : ℂ)‖ ^ 2) _ (pow_nonneg (norm_nonneg _) _)
    intro a
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hH a a.property).1]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (hH a a.property).1 ((hH a a.property).2.trans (hr₁ a a.property)))
  have hstretch (t : ℝ) (p : Space × Space) : levelJetStretch t p = (t • p.1, p.2) := rfl
  simpa only [levelGapScaledDisplacementPolynomial, hstretch, F, P, C₀, C₁, C₂, d, pow_zero, pow_one,
    Complex.ofReal_mul, Complex.ofReal_pow, one_mul] using
    (((PrincipalJetBound.sum Finset.univ fun i _ ↦
      PrincipalJetBound.sum Finset.univ fun j _ ↦ hQ i j).add
      (PrincipalJetBound.sum Finset.univ fun i _ ↦ hL i)).add hW).add hb

/-- The normalized Weyl polynomial of the physical spatial transport. -/
@[expose] noncomputable def levelGapScaledDriftPolynomial
    (H : ℝ → ℝ) (B : Fin 3 → ST → ℝ) (b a : ℝ) (p : Space × Space) : ℂ :=
  (∑ i : Fin 3, (B i (a, p.1) : ℂ) * (((κ : ℝ) : ℂ) * (p.2 i : ℂ) * Complex.I)) +
    (H a : ℂ) * (b : ℂ)

/-- The physical principal rows in the scaled covector variable. The
rapid spatially constant potential has zero Hamilton contribution. -/
@[expose] noncomputable def levelGapScaledPhysicalFreeRows
    (h δ : ℝ) (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (W : ST → ℝ)
    (b lo hi a : ℝ) (p : Space × Space) : ℂ × ℂ :=
  let H := sourceScheduleScale h δ
  let q := fun (j : Fin 3) (w : Space × Space) ↦
    (levelPhysicalTimeJet j (physicalLevelMetricComplement H g lo hi)
      ((a, w.1), (H a)⁻¹ • w.2) : ℂ)
  levelGapScaledPrincipalRows (H a) q
    (fun w ↦ 2 * levelGapScaledDriftPolynomial H B b a w)
    (levelGapScaledDisplacementPolynomial H B g W b a)
    (levelGapScaledDriftPolynomial H B 0 a) p

private theorem contDiff_of_principal_jet_stretch
    {f : Space × Space → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContDiff ℝ ∞ (f ∘ levelJetStretch r)) :
    ContDiff ℝ ∞ f := by
  have he : (f ∘ levelJetStretch r) ∘ levelJetStretch r⁻¹ = f := by
    funext p
    change f (r • (r⁻¹ • p.1), p.2) = f p
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [← he]
  exact hf.comp (levelJetStretch r⁻¹).contDiff

/-- Low and half-scale metric and transport jets give the mixed-order
budget for the composed physical free rows on the scaled annulus. -/
theorem principalJetBound_scheduled_free_rows_local
    {s₀ b R h δ lo hi c : ℝ} (hR : 0 ≤ R)
    (hh : 0 < h) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    {r : ℝ → ℝ} {N : WithTop ℕ} {n : ℕ}
    (hr : ∀ a > s₀, 0 < r a) (hr₁ : ∀ a > s₀, r a ≤ 1)
    (hn : ((n + 1 : ℕ) : WithTop ℕ) ≤ N)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ∈ Icc 0 (r a))
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ a > s₀, ∀ x ξ : Space, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hBj : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1 + 2) (B i))
    (hBt : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1 + 2) (graphAdjointTimeJet 1 (B i)))
    (hgj : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1 + 2) (graphAdjointTimeJet j (g i k)))
    (hWj : GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1) W) :
    let U := fun _ : Ioi s₀ ↦ {p : Space × Space | ‖p.2‖ ≤ R}
    let rs := fun a ↦ levelGapScaledPhysicalFreeRows h δ B g W b lo hi a
    PrincipalJetBound U n (fun a p ↦ (r a : ℂ) * (rs a (levelJetStretch (r a) p)).1) ∧
    PrincipalJetBound U n (fun a p ↦ (r a : ℂ) * (rs a (levelJetStretch (r a) p)).2) := by
  intro U rs
  let H := sourceScheduleScale h δ
  let q (a : Ioi s₀) (j : Fin 3) (w : Space × Space) :=
    (levelPhysicalTimeJet j (physicalLevelMetricComplement H g lo hi) ((a, w.1), (H a)⁻¹ • w.2) : ℂ)
  let f (a : Ioi s₀) (w : Space × Space) := 2 * levelGapScaledDriftPolynomial H B b a w
  let k (a : Ioi s₀) := levelGapScaledDisplacementPolynomial H B g W b a
  let d (a : Ioi s₀) := levelGapScaledDriftPolynomial H B 0 a
  have hreserve : N ≤ N + 1 + 2 := (le_add_of_nonneg_right (by simp)).trans (le_add_of_nonneg_right (by simp))
  have hq (j : Fin 3) : PrincipalJetBound U (n + 1) (fun a ↦ q a j ∘ levelJetStretch (r a)) :=
    (principalJetBound_scheduled_cutoff_time_jet hh hc hlo hhi hg hell hr (hn.trans hreserve)
      hgj j).restrict fun _ ↦ subset_univ _
  have hH₁ (a : ℝ) (ha : a > s₀) : H a ∈ Icc 0 1 :=
    ⟨(hH a ha).1, (hH a ha).2.trans (hr₁ a ha)⟩
  have hDrift (b' : ℝ) : PrincipalJetBound U (n + 1)
      (fun a ↦ levelGapScaledDriftPolynomial H B b' a ∘ levelJetStretch (r a)) :=
    principalJetBound_scheduled_drift_polynomial (b := b') hR hr (hn.trans hreserve) hH₁ hBj
  have hf : PrincipalJetBound U (n + 1) (fun a ↦ f a ∘ levelJetStretch (r a)) :=
    (hDrift b).const_mul (b := fun _ ↦ (2 : ℂ)) (norm_nonneg _) (fun _ ↦ le_rfl)
  have hg₀ (i j : Fin 3) : GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1 + 2) (g i j) :=
    by simpa only [graphAdjointTimeJet, ite_true] using hgj 0 i j
  have hk : PrincipalJetBound U (n + 1) (fun a ↦ k a ∘ levelJetStretch (r a)) :=
    principalJetBound_scheduled_displacement_polynomial hR hr hr₁ hn hH hB hg hBj hBt hg₀ hWj
  have hd : PrincipalJetBound U n (fun a ↦ d a ∘ levelJetStretch (r a)) :=
    (hDrift 0).lower (Nat.le_succ _)
  exact principalJetBound_levelGapScaledPrincipalRows (ι := Ioi s₀) (U := U) (q := q) (f := f)
    (g := k) (d := d) (r := fun a ↦ r a) (H := fun a ↦ H a) (fun a ↦ (hr a a.property).le)
    (fun a ↦ hr₁ a a.property) (fun a ↦ (hH₁ a a.property).1) (fun a ↦ (hH₁ a a.property).2)
    hq hf hk hd
    (fun a ↦ (contDiff_of_principal_jet_stretch (hr a a.property) ((hq 0).1 a)).differentiable (by simp))
    (fun a ↦ (contDiff_of_principal_jet_stretch (hr a a.property) (hf.1 a)).differentiable (by simp))
    (fun a ↦ (contDiff_of_principal_jet_stretch (hr a a.property) (hk.1 a)).differentiable (by simp))

private theorem principal_jetBound_of_covector_support
    {ι : Type*} {n : ℕ} {R : ℝ} {f : ι → Space × Space → ℂ}
    (hf : PrincipalJetBound (fun _ ↦ {p | ‖p.2‖ ≤ R}) n f)
    (hs : ∀ a (p : Space × Space), R < ‖p.2‖ → f a p = 0) :
    PrincipalJetBound (fun _ ↦ univ) n f := by
  obtain ⟨hfs, C, hC, hb⟩ := hf
  refine ⟨hfs, C, hC, fun a k hk p _ ↦ ?_⟩
  by_cases hp : ‖p.2‖ ≤ R
  · exact hb a k hk p hp
  · have he : f a =ᶠ[𝓝 p] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds (lt_of_not_ge hp)]
        with q hq
      exact hs a q hq
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] using hC

/-- Beyond the common scaled radius the cutoff, including all its time
jets, is zero. The composed physical free rows therefore vanish there. -/
theorem levelGapScaledPhysicalFreeRows_eq_zero_of_covector
    {h δ lo hi c R a : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hR : 0 ≤ R) (hu : hi ^ 2 ≤ c * R ^ 2)
    {g : Fin 3 → Fin 3 → ST → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ x ξ : Space, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (B : Fin 3 → ST → ℝ) (W : ST → ℝ) (b : ℝ) (p : Space × Space) (hp : R < ‖p.2‖) :
    levelGapScaledPhysicalFreeRows h δ B g W b lo hi a p = (0, 0) := by
  let H := sourceScheduleScale h δ
  let q (j : Fin 3) (w : Space × Space) :=
    (levelPhysicalTimeJet j (physicalLevelMetricComplement H g lo hi) ((a, w.1), (H a)⁻¹ • w.2) : ℂ)
  have htime (x : Space) : ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x) := by
    let L₀ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] LevelMetric :=
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap.comp
        (Matrix.ofLinearEquiv ℝ).toLinearMap
    let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] LevelMetric := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
    change ContDiff ℝ 2 (L ∘ fun t ↦ fun i j ↦ g i j (t, x))
    exact L.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
      ((hg i j).of_le (by simp)).comp (contDiff_id.prodMk contDiff_const))
  have hz (j : Fin 3) (w : Space × Space) (hw : R < ‖w.2‖) : q j w = 0 := by
    have hrad : hi ^ 2 < levelMetricSq (levelScheduleMetric g a w.1) w.2 :=
      hu.trans_lt ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hw hR (by decide : (2 : ℕ) ≠ 0)) hc).trans_le (hell w.1 w.2))
    have hq := levelLowSymbolTimeJet_eq_zero (pow_lt_pow_left₀ hhi hlo (by decide : (2 : ℕ) ≠ 0))
      (fun i ↦ levelMetricTimeJet δ (fun t ↦ levelScheduleMetric g t w.1) i a) j
      (by simpa only [levelMetricTimeJet_zero] using hrad)
    dsimp only [q, H]
    rw [levelPhysicalTimeJet_metricComplement_scaled g lo hi h δ a hh htime, hq, Complex.ofReal_zero]
  have he : q 0 =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hp] with w hw
    exact hz 0 w hw
  have hd : fderiv ℝ (q 0) p = 0 := by
    rw [he.fderiv_eq]
    change fderiv ℝ (0 : Space × Space → ℂ) p = 0
    rw [fderiv_zero, Pi.zero_apply]
  have ham (f : Space × Space → ℂ) : highSignedHamilton f (q 0) p = 0 := by
    simp [highSignedHamilton, hd]
  unfold levelGapScaledPhysicalFreeRows
  change levelGapScaledPrincipalRows (H a) q _ _ _ p = _
  simp only [levelGapScaledPrincipalRows, hz 1 p hp, hz 2 p hp, ham, mul_zero, zero_div,
    smul_zero, add_zero, zero_mul, sub_zero]

/-- The actual free rows have global mixed jet bounds at the same stretch
as the metric. The compact covector support extends the local bound. -/
theorem principalJetBound_scheduled_free_rows
    {s₀ b R h δ lo hi c : ℝ} (hR : 0 ≤ R) (hu : hi ^ 2 ≤ c * R ^ 2)
    (hh : 0 < h) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    {r : ℝ → ℝ} {N : WithTop ℕ} {n : ℕ}
    (hr : ∀ a > s₀, 0 < r a) (hr₁ : ∀ a > s₀, r a ≤ 1)
    (hn : ((n + 1 : ℕ) : WithTop ℕ) ≤ N)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ∈ Icc 0 (r a))
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ a > s₀, ∀ x ξ : Space, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hBj : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1 + 2) (B i))
    (hBt : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1 + 2) (graphAdjointTimeJet 1 (B i)))
    (hgj : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1 + 2) (graphAdjointTimeJet j (g i k)))
    (hWj : GraphAdjointGlobalJets s₀ (fun a ↦ (r a)⁻¹) (N + 1) W)
    (isDisp : Bool) :
    let rs := fun a ↦ levelGapScaledPhysicalFreeRows h δ B g W b lo hi a
    PrincipalJetBound (fun _ : Ioi s₀ ↦ univ) n (fun a p ↦ (r a : ℂ) *
      (if isDisp then (rs a (levelJetStretch (r a) p)).2 else (rs a (levelJetStretch (r a) p)).1)) := by
  intro rs
  obtain ⟨hv, hd⟩ := principalJetBound_scheduled_free_rows_local (b := b) hR
    hh hlo hhi hc hr hr₁ hn hH hB hg hell hBj hBt hgj hWj
  have hz (a : Ioi s₀) (p : Space × Space) (hp : R < ‖p.2‖) :
      rs a (levelJetStretch (r a) p) = (0, 0) :=
    levelGapScaledPhysicalFreeRows_eq_zero_of_covector hh hc hlo hhi hR hu hg
      (hell a a.property) B W b _ hp
  cases isDisp
  · exact principal_jetBound_of_covector_support hv (fun a p hp ↦ by rw [hz a p hp]; simp)
  · exact principal_jetBound_of_covector_support hd (fun a p hp ↦ by rw [hz a p hp]; simp)

private theorem norm_principal_slice_of_stretch
    {f : Space × Space → ℂ} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (n : ℕ)
    (hf : ContDiff ℝ ∞ (fun p ↦ (r : ℂ) * f (levelJetStretch r p)))
    (hb : ∀ p, ‖iteratedFDeriv ℝ n (fun p ↦ (r : ℂ) * f (levelJetStretch r p)) p‖ ≤ C)
    (x ξ : Space) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f (y, ξ)) x‖ ≤ C / r ^ (n + 1) := by
  let L : Space →L[ℝ] Space × Space := (r⁻¹ • ContinuousLinearMap.id ℝ Space).prod 0
  let A (p : Space × Space) := (r : ℂ) * f (levelJetStretch r p)
  let F (p : Space × Space) := A ((0, ξ) + p)
  let T : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ ((r : ℂ)⁻¹)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_const.add contDiff_id)
  have hL : ‖L‖ ≤ r⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le)
    intro y
    simp [L, Prod.norm_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg y)]
  have hT : ‖T‖ ≤ r⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le) fun u ↦ by
    change ‖(r : ℂ)⁻¹ * u‖ ≤ _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have he : (fun y ↦ f (y, ξ)) = T ∘ (F ∘ L) := by
    funext y
    change f (y, ξ) = (r : ℂ)⁻¹ * ((r : ℂ) * f (r • (0 + r⁻¹ • y), ξ + 0))
    rw [zero_add, add_zero, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
  rw [he]
  refine (T.norm_iteratedFDeriv_comp_left (hF.comp L.contDiff).contDiffAt (by simp)).trans ?_
  rw [L.iteratedFDeriv_comp_right hF x (by simp)]
  have hbound : ‖iteratedFDeriv ℝ n F (L x)‖ ≤ C := by
    dsimp only [F]
    rw [iteratedFDeriv_comp_add_left]
    exact hb _
  calc
    _ ≤ ‖T‖ * (‖iteratedFDeriv ℝ n F (L x)‖ * ‖L‖ ^ n) :=
      mul_le_mul_of_nonneg_left (by
        simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ n F (L x)) (fun _ ↦ L)) (norm_nonneg _)
    _ ≤ r⁻¹ * (C * r⁻¹ ^ n) :=
      mul_le_mul hT (mul_le_mul hbound (pow_le_pow_left₀ (norm_nonneg _) hL _)
        (pow_nonneg (norm_nonneg _) _) hC) (by positivity) (inv_nonneg.mpr hr.le)
    _ = _ := by rw [div_eq_mul_inv, pow_succ, mul_inv, inv_pow]; ring

private theorem principal_unit_covector_derivative_stretch
    {f : Space × Space → ℂ} (hf : Differentiable ℝ f) (r : ℝ) (v p : Space × Space)
    (hv : v.1 = 0) :
    fderiv ℝ (fun z ↦ (r : ℂ) * f (levelJetStretch r z)) p v =
      (r : ℂ) * fderiv ℝ f (levelJetStretch r p) v := by
  have h := (((hf (levelJetStretch r p)).hasFDerivAt.comp p
    (levelJetStretch r).hasFDerivAt).const_mul (r : ℂ)).fderiv
  have hv' : levelJetStretch r v = v := by
    change (r • v.1, v.2) = v
    exact Prod.ext (by simp only [hv, smul_zero]) rfl
  have hvd := congrFun (congrArg DFunLike.coe h) v
  change _ = (r : ℂ) * fderiv ℝ f (levelJetStretch r p) (levelJetStretch r v) at hvd
  rwa [hv'] at hvd

/-- Both the row and its first unit scaled-covector derivative have slice
bounds with the same single extra inverse stretch. -/
theorem principalJetBound_to_covector_slices
    {ι : Type*} {n : ℕ} {r : ι → ℝ} (hr : ∀ a, 0 < r a)
    {f : ι → Space × Space → ℂ}
    (hf : PrincipalJetBound (fun _ ↦ univ) (n + 1) (fun a p ↦ (r a : ℂ) * f a (levelJetStretch (r a) p))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a k, k ≤ n →
      (∀ x ξ : Space, ‖iteratedFDeriv ℝ k (fun y ↦ f a (y, ξ)) x‖ ≤ C / r a ^ (k + 1)) ∧
      (∀ v : Space, ‖v‖ ≤ 1 → ∀ x ξ : Space,
        ‖iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ (f a) (y, ξ) (0, v)) x‖ ≤ C / r a ^ (k + 1)) := by
  obtain ⟨hfs, C, hC, hb⟩ := hf
  refine ⟨C, hC, fun a k hk ↦ ⟨fun x ξ ↦
    norm_principal_slice_of_stretch (hr a) hC k (hfs a)
      (fun p ↦ hb a k (hk.trans (Nat.le_succ _)) p (mem_univ _)) x ξ, ?_⟩⟩
  intro v hv x ξ
  let F (p : Space × Space) := (r a : ℂ) * f a (levelJetStretch (r a) p)
  let G (p : Space × Space) := fderiv ℝ (f a) p (0, v)
  let L : ((Space × Space) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (0, v)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
    change ‖t (0, v)‖ ≤ 1 * ‖t‖
    rw [one_mul]
    exact (t.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg t) (by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)]
      exact hv))
  have hs : ContDiff ℝ ∞ (fderiv ℝ F) := (hfs a).fderiv_right (by simp)
  have hf' : Differentiable ℝ (f a) := by
    let T : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ ((r a : ℂ)⁻¹)
    have he : f a ∘ levelJetStretch (r a) = T ∘ F := by
      funext p
      change _ = (r a : ℂ)⁻¹ * ((r a : ℂ) * _)
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hr a).ne'), one_mul]
      rfl
    exact (contDiff_of_principal_jet_stretch (hr a)
      (he.symm ▸ T.contDiff.comp (hfs a))).differentiable (by simp)
  have he : (fun p ↦ (r a : ℂ) * G (levelJetStretch (r a) p)) = L ∘ fderiv ℝ F := by
    funext p
    exact (principal_unit_covector_derivative_stretch hf' (r a) (0, v) p rfl).symm
  refine norm_principal_slice_of_stretch (hr a) hC k (he.symm ▸ L.contDiff.comp hs)
    (fun p ↦ ?_) x ξ
  rw [he]
  refine (L.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans
    (hb a (k + 1) (Nat.add_le_add_right hk 1) p (mem_univ _))

private theorem principal_exterior_spatial_fderiv
    {S : Set Space} (hS : IsClosed S) {x₀ : Space} {f : Space × Space → ℂ}
    (hext : ∀ x ξ, x ∉ S → f (x, ξ) = f (x₀, ξ))
    (hf : ContDiff ℝ ∞ f) {p : Space × Space} (hp : p.1 ∉ S) (v : Space) :
    fderiv ℝ f p (v, 0) = 0 := by
  let P := ContinuousLinearMap.snd ℝ Space Space
  let G (ξ : Space) := f (x₀, ξ)
  have he : f =ᶠ[𝓝 p] G ∘ P := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hS.isOpen_compl.mem_nhds hp)]
      with z hz
    exact hext z.1 z.2 hz
  have hG : Differentiable ℝ G := (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hd := ((hG (P p)).hasFDerivAt.comp p P.hasFDerivAt).fderiv
  rw [he.fderiv_eq, hd]
  change fderiv ℝ G (P p) (0 : Space) = _
  exact map_zero _

private theorem principal_exterior_hamilton
    {S : Set Space} (hS : IsClosed S) {x₀ : Space} {f q : Space × Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)
    (hfe : ∀ x ξ, x ∉ S → f (x, ξ) = f (x₀, ξ))
    (hqe : ∀ x ξ, x ∉ S → q (x, ξ) = q (x₀, ξ))
    {p : Space × Space} (hp : p.1 ∉ S) : highSignedHamilton f q p = 0 := by
  simp only [highSignedHamilton, principal_exterior_spatial_fderiv hS hfe hf hp,
    principal_exterior_spatial_fderiv hS hqe hq hp, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero]

/-- The free principal rows have the actual common spatial exterior.
Their differences from the exterior anchor are therefore supported in
the fixed coefficient extension. -/
theorem levelGapScaledPhysicalFreeRows_eq_exterior
    {S : Set Space} (hS : IsClosed S) {x₀ : Space} (hx₀ : x₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hBo : ∀ a x, x ∉ S → ∀ i, B i (a, x) = 0)
    (hgo : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (hWo : ∀ a x, x ∉ S → W (a, x) = 0)
    (h δ lo hi b a : ℝ)
    (hks : ContDiff ℝ ∞ (levelGapScaledDisplacementPolynomial (sourceScheduleScale h δ) B g W b a))
    (x ξ : Space) (hx : x ∉ S) :
    levelGapScaledPhysicalFreeRows h δ B g W b lo hi a (x, ξ) =
      levelGapScaledPhysicalFreeRows h δ B g W b lo hi a (x₀, ξ) := by
  let H := sourceScheduleScale h δ
  let q (j : Fin 3) (u : Space × Space) :=
    (levelPhysicalTimeJet j (physicalLevelMetricComplement H g lo hi)
      ((a, u.1), (H a)⁻¹ • u.2) : ℂ)
  let f (u : Space × Space) := 2 * levelGapScaledDriftPolynomial H B b a u
  let k := levelGapScaledDisplacementPolynomial H B g W b a
  let d := levelGapScaledDriftPolynomial H B 0 a
  have hqe (j : Fin 3) (x ξ : Space) (hx : x ∉ S) : q j (x, ξ) = q j (x₀, ξ) := by
    simp only [q, levelPhysicalTimeJet_eq_iteratedDeriv]
    congr 2
    funext t
    simp only [physicalLevelMetricComplement, hgo t x hx, hgo t x₀ hx₀]
  have hqs (j : Fin 3) : ContDiff ℝ ∞ (q j) := Complex.ofRealCLM.contDiff.comp
    ((contDiff_levelPhysicalTimeJet (contDiff_physicalLevelMetricComplement (schedule_scale_smooth h δ)
      hg lo hi) j).comp ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul _)))
  have hfe (x ξ : Space) (hx : x ∉ S) : f (x, ξ) = (2 : ℂ) * ((H a : ℂ) * (b : ℂ)) := by
    simp only [f, levelGapScaledDriftPolynomial, hBo a x hx, Complex.ofReal_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
  have hde (x ξ : Space) (hx : x ∉ S) : d (x, ξ) = 0 := by
    simp only [d, levelGapScaledDriftPolynomial, hBo a x hx, Complex.ofReal_zero,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  let C₂ (i j : Fin 3) (z : ST) := B i z * B j z - g i j z
  let C₁ := levelDisplacementLinear B g b
  let C₀ := levelDisplacementPotentialRemainder B W b
  have he₂ (i j : Fin 3) (a : ST) (hx : a.2 ∉ S) :
      C₂ i j a = -(g₀ i j) := by
    simp only [C₂, hBo a.1 a.2 hx, hgo a.1 a.2 hx, zero_mul, zero_sub]
  have hD₂ (i j l : Fin 3) (z : ST) (hz : z.2 ∉ S) :
      physicalLevelSpatialDerivative l (C₂ i j) z = 0 := by
    exact congrFun (congrArg DFunLike.coe (scheduled_fderiv_eq_zero_of_exterior hS
      (fun t y hy ↦ he₂ i j (t, y) hy) hz)) _
  have hDD₂ (i j l l' : Fin 3) (z : ST) (hz : z.2 ∉ S) :
      physicalLevelSpatialDerivative l (physicalLevelSpatialDerivative l' (C₂ i j)) z = 0 := by
    exact congrFun (congrArg DFunLike.coe (scheduled_fderiv_eq_zero_of_exterior hS
      (fun t y hy ↦ hD₂ i j l' (t, y) hy) hz)) _
  have he₁ (z : ST) (hz : z.2 ∉ S) : ∀ i, C₁ i z = 0 :=
    (level_displacement_lower_eq_zero_off hS g₀ hBo hgo hWo b z.1 z.2 hz).1
  have he₀ (z : ST) (hz : z.2 ∉ S) : C₀ z = 0 :=
    (level_displacement_lower_eq_zero_off hS g₀ hBo hgo hWo b z.1 z.2 hz).2
  have hD₁ (i l : Fin 3) (z : ST) (hz : z.2 ∉ S) :
      physicalLevelSpatialDerivative l (C₁ i) z = 0 := by
    exact congrFun (congrArg DFunLike.coe (scheduled_fderiv_eq_zero_of_exterior hS
      (fun t y hy ↦ he₁ (t, y) hy i) hz)) _
  have hke (x ξ : Space) (hx : x ∉ S) : k (x, ξ) = k (x₀, ξ) := by
    have h₂x (i j) := he₂ i j (a, x) hx
    have h₂₀ (i j) := he₂ i j (a, x₀) hx₀
    simp only [k, levelGapScaledDisplacementPolynomial, C₂, C₁, C₀] at *
    simp only [h₂x, h₂₀, hD₂ _ _ _ (a, x) hx, hD₂ _ _ _ (a, x₀) hx₀,
      hDD₂ _ _ _ _ (a, x) hx, hDD₂ _ _ _ _ (a, x₀) hx₀, he₁ (a, x) hx, he₁ (a, x₀) hx₀,
      hD₁ _ _ (a, x) hx, hD₁ _ _ (a, x₀) hx₀, he₀ (a, x) hx, he₀ (a, x₀) hx₀]
  have heF (p : Space × Space) (hp : p.1 ∉ S) :
      highSignedHamilton f (q 0) p = 0 := by
    have he : f =ᶠ[𝓝 p] fun _ ↦ (2 : ℂ) * ((H a : ℂ) * (b : ℂ)) := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hS.isOpen_compl.mem_nhds hp)]
        with z hz
      exact hfe z.1 z.2 hz
    rw [highSignedHamilton, he.fderiv_eq]
    simp only [show (fun _ : Space × Space ↦ (2 : ℂ) * ((H a : ℂ) * (b : ℂ))) =
      Function.const _ _ from rfl, fderiv_const]
    simp
  have heG (p : Space × Space) (hp : p.1 ∉ S) :
      highSignedHamilton k (q 0) p = 0 :=
    principal_exterior_hamilton hS hks (hqs 0) hke (hqe 0) hp
  change levelGapScaledPrincipalRows (H a) q f k d (x, ξ) =
    levelGapScaledPrincipalRows (H a) q f k d (x₀, ξ)
  simp only [levelGapScaledPrincipalRows, hde x ξ hx, hde x₀ ξ hx₀, heF (x, ξ) hx, heF (x₀, ξ) hx₀,
    heG (x, ξ) hx, heG (x₀, ξ) hx₀, hfe x ξ hx, hfe x₀ ξ hx₀, hqe _ x ξ hx]

private theorem principal_sqrt_pow_le {H : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1)
    {m n : ℕ} (hn : n ≤ 2 * (m + 5)) :
    1 / Real.sqrt H ^ (n + 1) ≤ H⁻¹ ^ (m + 6) := by
  have hr : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH.1
  have hr₁ : Real.sqrt H ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa using hH.2⟩
  rw [inv_pow, one_div]
  apply inv_anti₀ (pow_pos hH.1 _)
  rw [show H ^ (m + 6) = Real.sqrt H ^ (2 * (m + 6)) by rw [pow_mul, Real.sq_sqrt hH.1.le]]
  exact pow_le_pow_of_le_one hr.le hr₁ (by omega)

private theorem principal_anchored_jet_le {I : Type*}
    (f : I → Space → Space → ℂ) (x₀ : Space) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i k, k ≤ n → ∀ x ξ, ‖iteratedFDeriv ℝ k (fun y ↦ f i y ξ) x‖ ≤ C) :
    (∀ i k, k ≤ n → ∀ x ξ, ‖iteratedFDeriv ℝ k (fun y ↦ f i y ξ - f i x₀ ξ) x‖ ≤ 2 * C) ∧
    (∀ i ξ, ‖f i x₀ ξ‖ ≤ 2 * C) := by
  have hb₀ (i : I) (x ξ : Space) : ‖f i x ξ‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using hb i 0 (Nat.zero_le _) x ξ
  refine ⟨fun i k hk x ξ ↦ ?_, fun i ξ ↦ (hb₀ i x₀ ξ).trans (by rw [two_mul]; exact le_add_of_nonneg_right hC)⟩
  rw [two_mul]
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (norm_sub_le _ _).trans (add_le_add (hb₀ i x ξ) (hb₀ i x₀ ξ))
  | succ k =>
    rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le k))]
    exact (hb i _ hk x ξ).trans (le_add_of_nonneg_right hC)

private theorem exists_principal_slice_shift_envelope
    {s₀ : ℝ} {H : ℝ → ℝ} (hH : ∀ a > s₀, H a ∈ Ioc (0 : ℝ) 1)
    {S : Set Space} (hS : IsCompact S) (x₀ : Space) {I : Type*}
    (F : Ioi s₀ → I → Space → Space → ℂ)
    (hs : ∀ a i ξ, ContDiff ℝ ∞ (fun x ↦ F a i x ξ))
    (hc : ∀ a i ξ, tsupport (fun x ↦ F a i x ξ - F a i x₀ ξ) ⊆ S)
    (m : ℕ) {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hlo : ∀ a i (n : ℕ), n ≤ 10 → ∀ x ξ, ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ L)
    (hhi : ∀ a i (n : ℕ), n ≤ 2 * (m + 5) → ∀ x ξ,
      ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ D / Real.sqrt (H a) ^ (n + 1)) :
    ∃ B T : ℝ, 0 ≤ B ∧ 0 ≤ T ∧ ∀ a : Ioi s₀,
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ i z ξ, ‖levelGapShiftAmplitude (F a i) (F a i x₀) z ξ‖ ≤ A z) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ B ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ T * (H a)⁻¹ ^ (m + 6) := by
  let J := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
  have hJ : 0 ≤ J := integral_nonneg fun z ↦ zpow_nonneg (japaneseBracket_pos z).le _
  let C₀ := 2 ^ (5 : ℕ) * compactFourierDecayConstant 5 S * (2 * L) * J + 2 * L
  let C₁ := 2 ^ (2 * m + 5) * compactFourierDecayConstant (m + 5) S * (2 * D) * J + 2 * D
  have hC₀ : 0 ≤ C₀ := by unfold C₀ compactFourierDecayConstant; positivity
  have hC₁ : 0 ≤ C₁ := by unfold C₁ compactFourierDecayConstant; positivity
  refine ⟨C₀, C₁, hC₀, hC₁, fun a ↦ ?_⟩
  have hHa := hH a a.property
  obtain ⟨hml, he₀⟩ := principal_anchored_jet_le (F a) x₀ 10 hL (hlo a)
  let E := D * (H a)⁻¹ ^ (m + 6)
  have hinv : 0 ≤ (H a)⁻¹ := inv_nonneg.mpr hHa.1.le
  have hE : 0 ≤ E := mul_nonneg hD (pow_nonneg hinv _)
  have hb (i : I) (n : ℕ) (hn : n ≤ 2 * (m + 5)) (x ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ E :=
    (hhi a i n hn x ξ).trans
      (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (principal_sqrt_pow_le hHa hn) hD)
  obtain ⟨hmh, he₁⟩ := principal_anchored_jet_le (F a) x₀ (2 * (m + 5)) hE hb
  have hE' : 2 * E = (2 * D * (H a)⁻¹) * (H a)⁻¹ ^ (m + 5) := by
    unfold E
    rw [show m + 6 = (m + 5) + 1 by omega, pow_succ]
    ac_rfl
  rw [hE'] at hmh he₁
  have hl' : 0 ≤ 2 * L := mul_nonneg two_pos.le hL
  have hd' : 0 ≤ 2 * D * (H a)⁻¹ := mul_nonneg (mul_nonneg two_pos.le hD) hinv
  obtain ⟨A, hAm, hA, hAb, hAi, hAL, hAi', hAT⟩ := exists_level_gap_shift_envelope_low_high
    (f := F a) (e := fun i ↦ F a i x₀) hS hHa.1 hl' hd' m
    (fun i ξ ↦ (hs a i ξ).sub contDiff_const) (hc a) hml hmh he₀ he₁
  refine ⟨A, hAm, hA, hAb, hAi, hAL, hAi', hAT.trans_eq ?_⟩
  change ((2 ^ (2 * m + 5) * compactFourierDecayConstant (m + 5) S * (2 * D * (H a)⁻¹)) * J +
       2 * D * (H a)⁻¹) * (H a)⁻¹ ^ (m + 5) = C₁ * (H a)⁻¹ ^ (m + 6)
  rw [show (H a)⁻¹ ^ (m + 6) = (H a)⁻¹ ^ (m + 5) * (H a)⁻¹ by
    rw [show m + 6 = (m + 5) + 1 by omega]; exact pow_succ _ _]
  dsimp only [C₁]
  generalize (H a)⁻¹ = X
  generalize X ^ (m + 5) = Y
  ring

/-- For every order of the higher moment, the actual physical free row
has both the uniform low reserve and the mixed half-scale reserve. -/
theorem principalJetBound_scheduled_free_rows_low_high
    {s₀ b h δ lo hi c : ℝ} (hh : 0 < h) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ a > s₀, ∀ x ξ : Space, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hBl : ∀ j ≤ 1, ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (B i)))
    (hgl : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hWl : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 100 W)
    (hBh : ∀ j ≤ 1, ∀ i, GraphAdjointGlobalJets s₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (B i)))
    (hgh : ∀ (j : Fin 3) i k, GraphAdjointGlobalJets s₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (g i k)))
    (hWh : GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ W)
    (isDisp : Bool) (m : ℕ) :
    let H := sourceScheduleScale h δ
    let f (a : Ioi s₀) (p : Space × Space) :=
      let row := levelGapScaledPhysicalFreeRows h δ B g W b lo hi a p
      if isDisp then row.2 else row.1
    PrincipalJetBound (fun _ ↦ univ) 11 (fun a p ↦ (1 : ℂ) * f a (levelJetStretch 1 p)) ∧
    PrincipalJetBound (fun _ ↦ univ) (2 * (m + 5) + 1)
      (fun (a : Ioi s₀) p ↦ (Real.sqrt (H a) : ℂ) * f a (levelJetStretch (Real.sqrt (H a)) p)) := by
  intro H f
  let R := hi / Real.sqrt c
  have hR : 0 ≤ R := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hu : hi ^ 2 ≤ c * R ^ 2 := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  have hp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hsq (a : ℝ) (ha : a > s₀) : Real.sqrt (H a) ≤ 1 :=
    (Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa using hH a ha⟩
  have hHsq (a : ℝ) (ha : a > s₀) : H a ∈ Icc 0 (Real.sqrt (H a)) := by
    refine ⟨(hp a).le, ?_⟩
    calc
      H a = Real.sqrt (H a) ^ 2 := (Real.sq_sqrt (hp a).le).symm
      _ ≤ Real.sqrt (H a) := by
        rw [pow_two]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hsq a ha)
  have hρ : (fun a : ℝ ↦ (Real.sqrt (H a))⁻¹) = (fun a ↦ H a ^ (-(1 / 2) : ℝ)) := by
    funext a
    rw [Real.rpow_neg (hp a).le, Real.sqrt_eq_rpow]
  constructor
  · have hj (i : Fin 3) : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) (12 + 1 + 2) (B i) :=
      jets_lower (by simpa only [graphAdjointTimeJet, ite_true] using hBl 0 (Nat.zero_le _) i) (by decide : (12 : WithTop ℕ) + 1 + 2 ≤ 99)
    exact principalJetBound_scheduled_free_rows (b := b) (N := 12) (r := fun _ ↦ 1) hR hu
      hh hlo hhi hc (fun _ _ ↦ one_pos) (fun _ _ ↦ le_rfl) (by decide)
      (fun a ha ↦ ⟨(hp a).le, hH a ha⟩) hB hg hell
      (fun i ↦ by simpa only [inv_one] using hj i)
      (fun i ↦ by simpa only [inv_one] using jets_lower (hBl 1 le_rfl i) (by decide : (12 : WithTop ℕ) + 1 + 2 ≤ 99))
      (fun j i k ↦ by simpa only [inv_one] using jets_lower (hgl j i k) (by decide : (12 : WithTop ℕ) + 1 + 2 ≤ 99))
      (by simpa only [inv_one] using jets_lower hWl (by decide : (12 : WithTop ℕ) + 1 ≤ 100)) isDisp
  · have hj (i : Fin 3) : GraphAdjointGlobalJets s₀
        (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ (B i) :=
      by simpa only [graphAdjointTimeJet, ite_true] using hBh 0 (Nat.zero_le _) i
    exact principalJetBound_scheduled_free_rows (b := b) (N := ⊤) hR hu hh hlo hhi hc
      (fun a _ ↦ Real.sqrt_pos.mpr (hp a)) hsq le_top hHsq hB hg hell
      (fun i ↦ by simpa only [hρ, top_add] using hj i)
      (fun i ↦ by simpa only [hρ, top_add] using hBh 1 le_rfl i)
      (fun j i k ↦ by simpa only [hρ, top_add] using hgh j i k)
      (by simpa only [hρ, top_add] using hWh) isDisp

private theorem fderiv_principal_covector_slice {f : Space × Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (x ξ v : Space) :
    fderiv ℝ (fun ν ↦ f (x, ν)) ξ v = fderiv ℝ f (x, ξ) (0, v) := by
  let L : Space →L[ℝ] Space × Space := (0 : Space →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ Space)
  have hL : HasFDerivAt (fun ν : Space ↦ (x, ν)) L ξ :=
    (hasFDerivAt_const x ξ).prodMk (hasFDerivAt_id ξ)
  exact congrFun (congrArg DFunLike.coe (((hf.differentiable (by simp) (x, ξ)).hasFDerivAt.comp ξ hL).fderiv)) v

private theorem principal_shift_envelope_from_joint_bounds
    {s₀ : ℝ} {H : ℝ → ℝ} (hH : ∀ a > s₀, H a ∈ Ioc (0 : ℝ) 1)
    {S : Set Space} (hS : IsCompact S) (x₀ : Space)
    (f : Ioi s₀ → Space × Space → ℂ)
    (hext : ∀ a (x ξ : Space), x ∉ S → f a (x, ξ) = f a (x₀, ξ))
    (m : ℕ)
    (hlo : PrincipalJetBound (fun _ ↦ univ) 11 (fun a p ↦ (1 : ℂ) * f a (levelJetStretch 1 p)))
    (hhi : PrincipalJetBound (fun _ ↦ univ) (2 * (m + 5) + 1)
      (fun (a : Ioi s₀) p ↦ (Real.sqrt (H a) : ℂ) * f a (levelJetStretch (Real.sqrt (H a)) p))) :
    ∃ L T : ℝ, 0 ≤ L ∧ 0 ≤ T ∧ ∀ a : Ioi s₀,
      let q := fun (x ξ : Space) ↦ f a (x, H a • ξ)
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ z ξ, ‖levelGapShiftAmplitude q (q x₀) z ξ‖ ≤ A z) ∧
        (∀ z ξ η, ‖levelGapShiftAmplitude q (q x₀) z ξ - levelGapShiftAmplitude q (q x₀) z η‖ ≤
          H a * A z * ‖ξ - η‖) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ T * (H a)⁻¹ ^ (m + 6) := by
  obtain ⟨L, hL, hlo'⟩ := principalJetBound_to_covector_slices (fun _ ↦ one_pos) hlo
  obtain ⟨D, hD, hhi'⟩ := principalJetBound_to_covector_slices
    (fun (a : Ioi s₀) ↦ Real.sqrt_pos.mpr (hH a a.property).1) hhi
  have hs' (r : ℝ) (p : Space × Space) : levelJetStretch r p = (r • p.1, p.2) := rfl
  have hstretch (p : Space × Space) : levelJetStretch 1 p = p := by
    rw [hs', one_smul]
  have hf (a : Ioi s₀) : ContDiff ℝ ∞ (f a) := by
    simpa only [one_mul, hstretch] using (hlo.1 a)
  let I := Unit ⊕ {v : Space | ‖v‖ ≤ 1}
  let F (a : Ioi s₀) (i : I) (x ξ : Space) := i.elim (fun _ ↦ f a (x, ξ))
    (fun (v : {v : Space // ‖v‖ ≤ 1}) ↦ fderiv ℝ (f a) (x, ξ) (0, v.1))
  have hFs (a : Ioi s₀) (i : I) (ξ : Space) : ContDiff ℝ ∞ (fun x ↦ F a i x ξ) := by
    cases i with
    | inl _ => exact (hf a).comp (contDiff_id.prodMk contDiff_const)
    | inr v =>
      exact ((((hf a).fderiv_right (by simp))).clm_apply contDiff_const).comp
        (contDiff_id.prodMk contDiff_const)
  have hFe (a : Ioi s₀) (i : I) (x ξ : Space) (hx : x ∉ S) :
      F a i x ξ = F a i x₀ ξ := by
    cases i with
    | inl _ => exact hext a x ξ hx
    | inr v =>
      change fderiv ℝ (f a) (x, ξ) (0, v.1) = fderiv ℝ (f a) (x₀, ξ) (0, v.1)
      rw [← fderiv_principal_covector_slice (hf a), ← fderiv_principal_covector_slice (hf a)]
      congr 2
      funext η
      exact hext a x η hx
  have hFc (a : Ioi s₀) (i : I) (ξ : Space) : tsupport (fun x ↦ F a i x ξ - F a i x₀ ξ) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_contra h
    exact hx (sub_eq_zero.mpr (hFe a i x ξ h))
  have hb₀ (a : Ioi s₀) (i : I) (n : ℕ) (hn : n ≤ 10) (x ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ L := by
    cases i with
    | inl _ => simpa only [F, Sum.elim_inl, Sum.elim_inr, one_pow, div_one] using (hlo' a n hn).1 x ξ
    | inr v => simpa only [F, Sum.elim_inl, Sum.elim_inr, one_pow, div_one] using (hlo' a n hn).2 v.1 v.property x ξ
  have hb₁ (a : Ioi s₀) (i : I) (n : ℕ) (hn : n ≤ 2 * (m + 5)) (x ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ F a i y ξ) x‖ ≤ D / Real.sqrt (H a) ^ (n + 1) := by
    cases i with
    | inl _ => exact (hhi' a n hn).1 x ξ
    | inr v => exact (hhi' a n hn).2 v.1 v.property x ξ
  obtain ⟨L', T, hL', hT, henv⟩ := exists_principal_slice_shift_envelope hH hS x₀ F hFs hFc m hL hD hb₀ hb₁
  refine ⟨L', T, hL', hT, fun a ↦ ?_⟩
  obtain ⟨A, hAm, hA, hAb, hAi, hAL, hAi', hAT⟩ := henv a
  have hs (z ξ η : Space) :
      ‖levelGapShiftAmplitude (fun x ξ ↦ f a (x, ξ)) (fun ξ ↦ f a (x₀, ξ)) z η -
        levelGapShiftAmplitude (fun x ξ ↦ f a (x, ξ)) (fun ξ ↦ f a (x₀, ξ)) z ξ‖ ≤ A z * ‖η - ξ‖ :=
    norm_level_gap_shift_amplitude_sub_le (f := fun x ξ ↦ f a (x, ξ)) hS (hf a) x₀ (hext a) A
      (fun v hv z ξ ↦ by
        simp only [fderiv_principal_covector_slice (hf a)]
        exact hAb (Sum.inr ⟨v, hv⟩) z ξ) z ξ η
  refine ⟨A, hAm, hA, fun z ξ ↦ hAb (Sum.inl ()) z (H a • ξ), ?_, hAi, hAL, hAi', hAT⟩
  intro z ξ η
  have h := hs z (H a • η) (H a • ξ)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hH a a.property).1.le, ← mul_assoc,
    mul_comm (A z) (H a)] at h
  exact h

/-- The physical free velocity or displacement row has one uniform
envelope for its amplitude and scaled covector variation. The high
shift moment only uses the finite mixed reserve at the given stage. -/
theorem exists_scheduled_free_principal_row_moments
    {s₀ b h δ lo hi c : ℝ} (hh : 0 < h) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ a > s₀, ∀ x ξ : Space, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hBl : ∀ j ≤ 1, ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (B i)))
    (hgl : ∀ (j : Fin 3) i k,
      GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hWl : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 100 W)
    (hBh : ∀ j ≤ 1, ∀ i, GraphAdjointGlobalJets s₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (B i)))
    (hgh : ∀ (j : Fin 3) i k, GraphAdjointGlobalJets s₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (g i k)))
    (hWh : GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ W)
    {S : Set Space} (hS : IsCompact S) {x₀ : Space} (hx₀ : x₀ ∉ S) {g₀ : Fin 3 → Fin 3 → ℝ}
    (hBo : ∀ a x, x ∉ S → ∀ i, B i (a, x) = 0)
    (hgo : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (hWo : ∀ a x, x ∉ S → W (a, x) = 0)
    (isDisp : Bool) (m : ℕ) :
    let H := sourceScheduleScale h δ
    ∃ L T : ℝ, 0 ≤ L ∧ 0 ≤ T ∧ ∀ a > s₀,
      let q (x ξ : Space) :=
        let row := levelGapScaledPhysicalFreeRows h δ B g W b lo hi a (x, H a • ξ)
        if isDisp then row.2 else row.1
      ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
        (∀ z ξ, ‖levelGapShiftAmplitude q (q x₀) z ξ‖ ≤ A z) ∧
        (∀ z ξ η, ‖levelGapShiftAmplitude q (q x₀) z ξ - levelGapShiftAmplitude q (q x₀) z η‖ ≤
          H a * A z * ‖ξ - η‖) ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ T * (H a)⁻¹ ^ (m + 6) := by
  intro H
  obtain ⟨hl, hhg⟩ := principalJetBound_scheduled_free_rows_low_high (b := b) hh hlo hhi hc hH
    hB hg hell hBl hgl hWl hBh hgh hWh isDisp m
  let f (a : Ioi s₀) (p : Space × Space) :=
    let row := levelGapScaledPhysicalFreeRows h δ B g W b lo hi a p
    if isDisp then row.2 else row.1
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hj (i : Fin 3) : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (B i) :=
    by simpa only [graphAdjointTimeJet, ite_true] using hBl 0 (Nat.zero_le _) i
  have hk (i j : Fin 3) : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (g i j) :=
    by simpa only [graphAdjointTimeJet, ite_true] using hgl 0 i j
  have hks := principalJetBound_scheduled_displacement_polynomial
    (b := b) (H := H) (N := 0) (n := 0) (r := fun _ ↦ 1) (R := 0)
    le_rfl (fun _ _ ↦ one_pos) (fun _ _ ↦ le_rfl) (by decide)
    (fun a ha ↦ ⟨(hHp a).le, hH a ha⟩) hB hg
    (fun i ↦ by simpa only [inv_one] using jets_lower (hj i) (by decide : (0 : WithTop ℕ) + 1 + 2 ≤ 99))
    (fun i ↦ by simpa only [inv_one] using jets_lower (hBl 1 le_rfl i) (by decide : (0 : WithTop ℕ) + 1 + 2 ≤ 99))
    (fun i j ↦ by simpa only [inv_one] using jets_lower (hk i j) (by decide : (0 : WithTop ℕ) + 1 + 2 ≤ 99))
    (by simpa only [inv_one] using jets_lower hWl (by decide : (0 : WithTop ℕ) + 1 ≤ 100))
  have hext (a : Ioi s₀) (x ξ : Space) (hx : x ∉ S) : f a (x, ξ) = f a (x₀, ξ) := by
    have hs := contDiff_of_principal_jet_stretch
      (f := levelGapScaledDisplacementPolynomial H B g W b a) one_pos (hks.1 a)
    have h := levelGapScaledPhysicalFreeRows_eq_exterior hS.isClosed hx₀ hg hBo hgo hWo h δ lo hi b a hs x ξ hx
    simp only [f, h]
  obtain ⟨L, T, hL, hT, hb⟩ := principal_shift_envelope_from_joint_bounds
    (fun a ha ↦ ⟨hHp a, hH a ha⟩) hS x₀ f hext m hl hhg
  exact ⟨L, T, hL, hT, fun a ha ↦ hb ⟨a, ha⟩⟩

/-- The common midpoint product of a free principal row and the
inserted Hill cutoff has a first-order error controlled by the product
of their two Fourier envelopes. -/
theorem norm_principal_hill_midpoint_defect_le
    {a q : Space → Space → ℂ} {H : ℝ} (hH : 0 ≤ H)
    {A Q : Space → ℝ} (hA : ∀ z, 0 ≤ A z)
    (ha : ∀ z ξ, ‖a z ξ‖ ≤ A z) (hq : ∀ z ξ, ‖q z ξ‖ ≤ Q z)
    (haL : ∀ z ξ η, ‖a z ξ - a z η‖ ≤ H * A z * ‖ξ - η‖)
    (hqL : ∀ z ξ η, ‖q z ξ - q z η‖ ≤ H * Q z * ‖ξ - η‖)
    (z w ξ : Space) :
    ‖weylComposeAmplitude a q z w ξ - a z ξ * q w ξ‖ ≤
      H * (A z * Q w * (‖z‖ + ‖w‖) / 2) := by
  let x := ξ + (1 / 2 : ℝ) • w
  let y := ξ - (1 / 2 : ℝ) • z
  change ‖a z x * q w y - a z ξ * q w ξ‖ ≤ _
  have hw : ‖x - ξ‖ = ‖w‖ / 2 := by
    dsimp only [x]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    ring
  have hz : ‖y - ξ‖ = ‖z‖ / 2 := by
    dsimp only [y]
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    ring
  calc
    _ = ‖(a z x - a z ξ) * q w y + a z ξ * (q w y - q w ξ)‖ := by
      congr 1
      ring
    _ ≤ ‖a z x - a z ξ‖ * ‖q w y‖ + ‖a z ξ‖ * ‖q w y - q w ξ‖ := by
      simpa only [norm_mul] using norm_add_le ((a z x - a z ξ) * q w y) (a z ξ * (q w y - q w ξ))
    _ ≤ (H * A z * ‖x - ξ‖) * Q w + A z * (H * Q w * ‖y - ξ‖) :=
      add_le_add (mul_le_mul (haL z x ξ) (hq w y) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hH (hA z)) (norm_nonneg _)))
        (mul_le_mul (ha z ξ) (hqL w y ξ) (norm_nonneg _) (hA z))
    _ = _ := by rw [hw, hz]; ring

/-- Fifth moments and two high moments suffice for the principal
midpoint error. One factor uses its low moment in each of the two high
moment terms. The extra inverse scale belongs to the principal row. -/
theorem level_gap_principal_hill_defect_moments
    {A Q : Space → ℝ} (hAm : Measurable A) (hQm : Measurable Q)
    (hA : ∀ z, 0 ≤ A z) (hQ : ∀ z, 0 ≤ Q z)
    {H L₁ L₂ D₁ D₂ : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1) (m : ℕ)
    (ha : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ)
    (hq : Integrable (fun z ↦ Q z * (1 + ‖z‖) ^ 5) Σ)
    (ha' : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * m + 5)) Σ)
    (hq' : Integrable (fun z ↦ Q z * (1 + ‖z‖) ^ (2 * m + 5)) Σ)
    (hLa : (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₁)
    (hLq : (∫ z, Q z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₂)
    (hDa : (∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D₁ * H⁻¹ ^ (m + 6))
    (hDq : (∫ z, Q z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D₂ * H⁻¹ ^ (m + 5)) :
    let size (p : Space × Space) := ‖p.1‖ + ‖p.2‖
    let M (p : Space × Space) := A p.1 * Q p.2 * size p / 2
    Integrable (fun p ↦ M p * size p ^ (2 * m)) (Σ.prod Σ) ∧
      (∫ p, M p * size p ^ (2 * m) ∂(Σ.prod Σ)) ≤
        (2 : ℝ) ^ (2 * m) * (D₁ * L₂ + L₁ * D₂) * H⁻¹ ^ (m + 6) := by
  intro size M
  let U (p : Space × Space) := size p ^ (2 * m) * (A p.1 * Q p.2 * (1 + size p) ^ 5)
  obtain ⟨hUi, hUb⟩ := level_gap_composed_fifth_moment hAm hQm hA hQ (2 * m) ha hq ha' hq'
  have hM : Measurable (fun p ↦ M p * size p ^ (2 * m)) := by
    have hs : Measurable size := measurable_fst.norm.add measurable_snd.norm
    exact ((((hAm.comp measurable_fst).mul (hQm.comp measurable_snd)).mul hs).div_const 2).mul
      (hs.pow_const _)
  have hpt (p : Space × Space) : M p * size p ^ (2 * m) ≤ U p := by
    have hs₀ : 0 ≤ size p := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hp : size p / 2 ≤ (1 + size p) ^ 5 := by
      calc
        _ ≤ 1 + size p := by linarith
        _ ≤ _ := le_self_pow₀ (by linarith) (by decide : (5 : ℕ) ≠ 0)
    have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg (hA p.1) (hQ p.2))
    simpa only [U, M, mul_div_assoc, mul_comm _ (size p ^ (2 * m))] using
      mul_le_mul_of_nonneg_left hmul (pow_nonneg hs₀ _)
  have hMi : Integrable (fun p ↦ M p * size p ^ (2 * m)) (Σ.prod Σ) :=
    hUi.mono' hM.aestronglyMeasurable (.of_forall fun p ↦ by
      have ha₀ := hA p.1
      have hq₀ := hQ p.2
      rw [Real.norm_of_nonneg (show 0 ≤ M p * size p ^ (2 * m) by dsimp only [M, size]; positivity)]
      exact hpt p)
  have hLa₀ : 0 ≤ ∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ :=
    integral_nonneg fun z ↦ mul_nonneg (hA z) (by positivity)
  have hLq₀ : 0 ≤ ∫ z, Q z * (1 + ‖z‖) ^ 5 ∂Σ :=
    integral_nonneg fun z ↦ mul_nonneg (hQ z) (by positivity)
  have hDa₀ : 0 ≤ ∫ z, A z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ :=
    integral_nonneg fun z ↦ mul_nonneg (hA z) (by positivity)
  have hDq₀ : 0 ≤ ∫ z, Q z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ :=
    integral_nonneg fun z ↦ mul_nonneg (hQ z) (by positivity)
  have hDq' : (∫ z, Q z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D₂ * H⁻¹ ^ (m + 6) := by
    have hD₂ : 0 ≤ D₂ := nonneg_of_mul_nonneg_left (hDq₀.trans hDq) (pow_pos (inv_pos.mpr hH.1) _)
    exact hDq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      ((one_le_inv₀ hH.1).2 hH.2) (by omega : m + 5 ≤ m + 6)) hD₂)
  have hb := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hDa hLq hLq₀ (hDa₀.trans hDa))
    (mul_le_mul hLa hDq' hDq₀ (hLa₀.trans hLa))) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * m))
  refine ⟨hMi, (integral_mono hMi hUi hpt).trans (hUb.trans (hb.trans_eq ?_))⟩
  generalize H⁻¹ ^ (m + 6) = X
  ring

/-- The actual first-order midpoint defect moment leaves the exterior
power used in the free principal insertion when the reserve is selected
by the active count. The estimate retains the geometric separation
margin in the constant. -/
theorem level_gap_principal_hill_active_exterior_power
    {H ρ D I : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (n : ℕ)
    (hI : I ≤ D * H⁻¹ ^ (2 * n + 25 + 6)) :
    H * ((H / ρ) ^ (2 * (2 * n + 25)) * I) ≤
      D * ρ⁻¹ ^ (2 * (2 * n + 25)) * H ^ (2 * n + 20) := by
  let m := 2 * n + 25
  have hpow : H ^ (2 * m + 1) * H⁻¹ ^ (m + 6) = H ^ (2 * n + 20) := by
    have hsplit : 2 * m + 1 = (2 * n + 20) + (m + 6) := by dsimp only [m]; omega
    rw [hsplit, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hH.ne', one_pow, mul_one]
  calc
    _ ≤ H * ((H / ρ) ^ (2 * m) * (D * H⁻¹ ^ (m + 6))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hI (pow_nonneg (div_nonneg hH.le hρ.le) _)) hH.le
    _ = D * ρ⁻¹ ^ (2 * m) * (H ^ (2 * m + 1) * H⁻¹ ^ (m + 6)) := by
      rw [div_eq_mul_inv, mul_pow, pow_succ H]
      generalize (H⁻¹ ^ (m + 6)) = X
      generalize (ρ⁻¹ ^ (2 * m)) = Y
      generalize (H ^ (2 * m)) = Z
      ring
    _ = _ := by rw [hpow]

end NLW
