module

public import NLW.Acoustic.VanishCloseLowPreMetric

import all NLW.Acoustic.VanishCloseLowPreJet
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform jets in the dilated covector

Section 8.7, for (8.13) on the face `k = ∞`: tests which are smooth up to `k̂ = ∞` have order zero
in the covector, uniformly in all scales. In the variables `x = ξ / ⟨ξ⟩` and `e = 1 / ⟨ξ⟩` such a
test is a fixed smooth function of parameters in a compact set. The jets are therefore bounded by
compactness, at the points of any index set. This file provides the general bounds for that
argument.

* `exists_region_jet_bound`: the general bound.
* `highJet_position`, `highJet_covector`, `highJet_field`, `LowPreJetClose.pi`: the parameters.
* `norm_iteratedFDeriv_mul_le_of_bounds`: products.
-/

public section

noncomputable section

open Asymptotics Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "J" => japaneseBracket

variable {A : Type*}

/-- The point `(y, ξ / ⟨ξ⟩)` in the position and the dilated covector. -/
@[expose] def highDilatedPoint (y ξ : A → Space) (a : A) : Space × Space :=
  (y a, (J (ξ a))⁻¹ • ξ a)

/-- A smooth function of parameters with bounded jets through order fourteen, which lie in a compact
set, has bounded jets through order fourteen. -/
theorem exists_region_jet_bound {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U Q : Set G} (hU : IsOpen U) (hQ : IsCompact Q)
    (hQU : Q ⊆ U) {Ψ : G → V} (hΨ : ∀ x ∈ U, ContDiffAt ℝ ∞ Ψ x) {f : A → E → G} {e : A → E}
    (hf : LowPreJetClose (⊤ : Filter A) 14 e f f) (hmem : ∀ a, f a (e a) ∈ Q) :
    ∃ C ≥ (0 : ℝ), ∀ a, ∀ n ≤ 14, ‖iteratedFDeriv ℝ n (fun x ↦ Ψ (f a x)) (e a)‖ ≤ C := by
  have hO (n : ℕ) (hn : n ≤ 14) := isBigO_lowPre_family_comp (L := (⊤ : Filter A)) (Ω := Unit)
    (q := fun x : Unit × V ↦ x.2) (m := 14) hn (fun _ ↦ contDiff_id)
    (fun k _ ↦ ((contDiff_id (𝕜 := ℝ) (E := V) (n := ∞)).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).comp continuous_snd) hU hQ hQU hΨ (s := fun _ ↦ ()) (e := e)
    (f := f) hf.left hmem hf.bounded
  choose C hC using fun n : Fin 15 ↦ isBigO_top.1 (hO n (Nat.le_of_lt_succ n.2))
  refine ⟨∑ n, max (C n) 0, Finset.sum_nonneg fun n _ ↦ le_max_right _ _, fun a n hn ↦ ?_⟩
  have h₁ := hC ⟨n, Nat.lt_succ_of_le hn⟩ a
  rw [norm_one, mul_one] at h₁
  exact h₁.trans ((le_max_left _ _).trans (Finset.single_le_sum (f := fun n ↦ max (C n) 0)
    (fun n _ ↦ le_max_right _ _) (Finset.mem_univ _)))

/-- The dilated covector stays in the unit ball. -/
theorem highDilated_mem_closedBall (ξ : Space) : (J ξ)⁻¹ • ξ ∈ closedBall (0 : Space) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
    Real.norm_of_nonneg (japaneseBracket_pos _).le, inv_mul_le_one₀ (japaneseBracket_pos _)]
  exact norm_le_japaneseBracket _

/-- The squares of `x = ξ / ⟨ξ⟩` and of `e = 1 / ⟨ξ⟩` add up to one. -/
theorem highDilated_sq_add (ξ : Space) : ‖(J ξ)⁻¹ • ξ‖ ^ 2 + (J ξ)⁻¹ ^ 2 = 1 := by
  have hs : J ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
    rw [japaneseBracket, Real.sq_sqrt (by positivity)]
  have hp := japaneseBracket_pos ξ
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_pow, ← mul_add_one, inv_pow,
    add_comm, ← hs, inv_mul_cancel₀ (pow_ne_zero _ hp.ne')]

section Parameters

variable {y ξ : A → Space}

/-- The position has bounded jets over a ball. -/
theorem highJet_position {R : ℝ} (hy : ∀ a, y a ∈ closedBall (0 : Space) R) :
    LowPreJetClose (⊤ : Filter A) 14 (highDilatedPoint y ξ) (fun _ x ↦ x.1) fun _ x ↦ x.1 :=
  lowPreJetClose_fixed (contDiff_fst.of_le (by exact_mod_cast le_top))
    ((isCompact_closedBall (0 : Space) R).prod (isCompact_closedBall (0 : Space) 1))
    fun a ↦ ⟨hy a, highDilated_mem_closedBall _⟩

/-- The dilated covector has bounded jets. -/
theorem highJet_covector {R : ℝ} (hy : ∀ a, y a ∈ closedBall (0 : Space) R) :
    LowPreJetClose (⊤ : Filter A) 14 (highDilatedPoint y ξ) (fun _ x ↦ x.2) fun _ x ↦ x.2 :=
  lowPreJetClose_fixed (contDiff_snd.of_le (by exact_mod_cast le_top))
    ((isCompact_closedBall (0 : Space) R).prod (isCompact_closedBall (0 : Space) 1))
    fun a ↦ ⟨hy a, highDilated_mem_closedBall _⟩

/-- A coefficient field with uniform jets in the position has bounded jets. -/
theorem highJet_field {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : A → Space → V}
    (hφ : ∀ a, ContDiff ℝ ∞ (φ a)) {D : ℝ}
    (hD : ∀ a, ∀ n ≤ 14, ∀ x, ‖iteratedFDeriv ℝ n (φ a) x‖ ≤ D) :
    LowPreJetClose (⊤ : Filter A) 14 (highDilatedPoint y ξ) (fun a x ↦ φ a x.1)
      fun a x ↦ φ a x.1 := by
  refine .refl (fun a ↦ (((hφ a).comp contDiff_fst).of_le (by simp)).contDiffAt) fun k hk ↦
    IsBigO.of_bound D (.of_forall fun a ↦ ?_)
  rw [norm_one, mul_one]
  have h := (ContinuousLinearMap.fst ℝ Space Space).iteratedFDeriv_comp_right (hφ a)
    (highDilatedPoint y ξ a) (i := k) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ k (φ a ∘ ContinuousLinearMap.fst ℝ Space Space) _‖ ≤ D
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine le_trans ?_ (hD a k hk (highDilatedPoint y ξ a).1)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))

/-- Constants in a compact set have bounded jets. -/
theorem highJet_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {b : A → V} {K : Set V}
    (hK : IsCompact K) (hb : ∀ a, b a ∈ K) :
    LowPreJetClose (⊤ : Filter A) 14 (highDilatedPoint y ξ) (fun a _ ↦ b a) fun a _ ↦ b a :=
  lowPreJetClose_const_self hK hb

end Parameters

/-- Finite families of functions with bounded jets have bounded jets. -/
theorem LowPreJetClose.pi {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Filter A} {m : ℕ} {e : A → E}
    {f : ι → A → E → V} (hf : ∀ i, LowPreJetClose L m e (f i) (f i)) :
    LowPreJetClose L m e (fun a x i ↦ f i a x) fun a x i ↦ f i a x := by
  classical
  have hs (a : A) : ContDiffAt ℝ m (fun x i ↦ f i a x) (e a) :=
    contDiffAt_pi.mpr fun i ↦ (hf i).left a
  refine .refl hs fun k hk ↦ ?_
  have hkm : (k : ℕ∞ω) ≤ m := by exact_mod_cast hk
  refine (IsBigO.of_norm_le fun a ↦ ?_).trans
    (IsBigO.sum (s := Finset.univ) fun i _ ↦ ((hf i).bounded k hk).norm_left)
  rw [Finset.sum_apply]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).mpr fun i ↦ ?_
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) i).iteratedFDeriv_comp_left
    ((hs a).of_le hkm) le_rfl
  have h' : iteratedFDeriv ℝ k (fun x i ↦ f i a x) (e a) v i =
      iteratedFDeriv ℝ k (f i a) (e a) v :=
    (congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) V ↦ T v) h).symm
  rw [h']
  refine (ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  exact Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ k (f i a) (e a)‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- Products of functions with bounded jets have bounded jets. -/
theorem norm_iteratedFDeriv_mul_le_of_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {C D : ℝ}
    (hC : ∀ n ≤ 14, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (hD : ∀ n ≤ 14, ‖iteratedFDeriv ℝ n g x‖ ≤ D)
    {n : ℕ} (hn : n ≤ 14) : ‖iteratedFDeriv ℝ n (fun x ↦ f x * g x) x‖ ≤ 2 ^ 14 * (C * D) := by
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0 (Nat.zero_le _))
  have h := norm_iteratedFDeriv_mul_le hf hg x (n := n) (by exact_mod_cast le_top)
  refine h.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C * D) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hC i (hi'.trans hn))
          (hD _ ((Nat.sub_le _ _).trans hn)) (norm_nonneg _) hC₀) (Nat.cast_nonneg _)
    _ = 2 ^ n * (C * D) := by
        rw [← Finset.sum_mul]
        exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℝ) * (C * D)) (Nat.sum_range_choose n)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) (mul_nonneg hC₀ hD₀)

end NLW
