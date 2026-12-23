module

public import NLW.Angular.InwardActualMeanError
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise normal coefficient on the cubic inward graph -/

public section

open Filter Set
open scoped BigOperators ContDiff Topology Interval

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane

private theorem norm_iteratedFDeriv_comp_affine_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → ℝ} (hf : ContDiff ℝ ∞ f) (L : X →L[ℝ] Y) (a : Y) (x : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (a + L y)) x‖ ≤
      ‖iteratedFDeriv ℝ n f (a + L x)‖ * ‖L‖ ^ n := by
  let g : Y → ℝ := fun z => f (a + z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ n (g ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg x (by simp)]
  simpa only [g, iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ n g (L x)) (fun _ : Fin n => L))

private theorem norm_iteratedFDeriv_phase_slice_le {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (θ x : Plane) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (θ, y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (θ, x)‖ := by
  let L := ContinuousLinearMap.inr ℝ Plane Plane
  have h := norm_iteratedFDeriv_comp_affine_le hf L (θ, 0) x n
  simp only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_inr_le_one ℝ Plane Plane)))

/-- Centering in the angular variables at most doubles the full phase-jet bound.
The differentiated mean sees only the slow directions. -/
theorem norm_iteratedFDeriv_inward_angular_center_le {F : Phase → ℝ}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) (x θ : Plane) {C : ℝ}
    (hC : ∀ α : Plane, ‖iteratedFDeriv ℝ n F (α, x)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun z : Phase => F z - angularMean (fun α => F (α, z.2)))
      (θ, x)‖ ≤ 2 * C := by
  let m := fun y => angularMean (fun α => F (α, y))
  have hm : ContDiff ℝ ∞ m := contDiff_inward_angularMean hF
  let L := ContinuousLinearMap.snd ℝ Plane Plane
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    change ‖p.2‖ ≤ 1 * ‖p‖
    rw [one_mul, Prod.norm_def]
    exact le_max_right _ _
  have hmean : ‖iteratedFDeriv ℝ n m x‖ ≤ C :=
    norm_iteratedFDeriv_angularMean_slices_le hF n x fun a b _ _ =>
      (norm_iteratedFDeriv_phase_slice_le hF (a, b) x n).trans (hC (a, b))
  have hp := norm_iteratedFDeriv_comp_affine_le hm L 0 (θ, x) n
  simp only [zero_add] at hp
  have hp' : ‖iteratedFDeriv ℝ n (fun z : Phase => m z.2) (θ, x)‖ ≤ C :=
    hp.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) hL)).trans hmean)
  change ‖iteratedFDeriv ℝ n (fun z => F z - (m ∘ Prod.snd) z) (θ, x)‖ ≤ _
  rw [fun_iteratedFDeriv_sub (hF.of_le (by simp))
    ((hm.comp contDiff_snd).of_le (by simp))]
  exact (norm_sub_le _ _).trans ((add_le_add (hC θ) hp').trans_eq (by ring))

/-- In the translated chart, inserting epsilon-scaled directions incurs
only the norm of the scaled linear part at each derivative. -/
theorem norm_scaled_inward_initial_chart_jet_le {F : Phase → ℝ} {ε C D : ℝ}
    {N Λ : ℕ} (hε : 0 < ε) (hF : ContDiff ℝ ∞ F) (θ x : Plane) (n : ℕ)
    (hD : ‖ε • inwardInitialPhaseLift ε N Λ‖ ≤ D)
    (hC : ‖iteratedFDeriv ℝ n F ((θ, 0) + inwardInitialPhaseLift ε N Λ x)‖ ≤ C) :
    ε ^ n * ‖iteratedFDeriv ℝ n
      (fun y => F ((θ, 0) + inwardInitialPhaseLift ε N Λ y)) x‖ ≤ C * D ^ n := by
  let L := inwardInitialPhaseLift ε N Λ
  have h := mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_affine_le hF L (θ, 0) x n)
    (pow_nonneg hε.le n)
  refine h.trans ?_
  calc
    _ = ‖iteratedFDeriv ℝ n F ((θ, 0) + L x)‖ * ‖ε • L‖ ^ n := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow]
      ring
    _ ≤ _ := mul_le_mul hC (pow_le_pow_left₀ (norm_nonneg _) hD _)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans hC)

/-- A positive lower bound for the signed mean absorbs the centered cubic
error on the same corrected graph. -/
theorem inward_initial_round_tilt_le_neg_sq_of_cubic_error
    {J ε c γ C : ℝ} {N Λ : ℕ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (z : Phase)
    (hmean : γ ≤ inwardInitialGamma J ε c N Λ R Q z.2)
    (herr : |inwardInitialRoundTilt J ε c N Λ R Q z +
      ε ^ 2 * inwardInitialGamma J ε c N Λ R Q z.2| ≤ C * ε ^ 3)
    (hsmall : C * ε ≤ γ / 2) :
    inwardInitialRoundTilt J ε c N Λ R Q z ≤ -(γ / 2) * ε ^ 2 ∧
      inwardInitialRoundTilt J ε c N Λ R Q z < 0 := by
  have hp := pow_pos hε 2
  have hm := mul_le_mul_of_nonneg_left hmean hp.le
  have hs := mul_le_mul_of_nonneg_left hsmall hp.le
  have he := (le_abs_self _).trans herr
  have hb : inwardInitialRoundTilt J ε c N Λ R Q z ≤ -(γ / 2) * ε ^ 2 := by
    linarith only [hm, hs, he, show ε ^ 2 * (C * ε) = C * ε ^ 3 by ring,
      show ε ^ 2 * (γ / 2) = (γ / 2) * ε ^ 2 by ring]
  exact ⟨hb, hb.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hγ)) hp)⟩

private def jet {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (x : X) (f : X → F) (M : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ M

private theorem jet.mono {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {x : X} {f : X → F} {M K : ℝ}
    (hf : jet n x f M) (h : M ≤ K) : jet n x f K :=
  ⟨hf.1, fun k hk => (hf.2 k hk).trans h⟩

private theorem jet.add {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {x : X} {f g : X → F} {M K : ℝ}
    (hf : jet n x f M) (hg : jet n x g K) : jet n x (fun y => f y + g y) (M + K) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  rw [fun_iteratedFDeriv_add (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

private theorem jet.scale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f : X → ℝ} {M : ℝ} (hf : jet n x f M) (a : ℝ) :
    jet n x (fun y => a * f y) (|a| * M) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun y => a • f y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hf.1.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 k hk) (abs_nonneg _)

private theorem jet.derivative {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {x : X} {f : X → F} {M : ℝ}
    (hf : jet (n + 1) x f M) : jet n x (fderiv ℝ f) M :=
  ⟨hf.1.fderiv_right (by simp), fun k hk => by
    rw [norm_iteratedFDeriv_fderiv]
    exact hf.2 (k + 1) (Nat.succ_le_succ hk)⟩

private theorem jet.linear {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {x : X} {L : X →L[ℝ] F} {M : ℝ}
    (hL : ‖L‖ ≤ M) (hx : ‖L x‖ ≤ M) : jet n x L M := by
  refine ⟨L.contDiff, fun k _ => ?_⟩
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hx
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv]
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hL
    | succ k => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using
        (norm_nonneg L).trans hL

private theorem leibniz_le {n k : ℕ} (hk : k ≤ n) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    {a b : ℕ → ℝ} (ha : ∀ i ≤ n, a i ≤ M) (hb : ∀ i ≤ n, b i ≤ K)
    (hb₀ : ∀ i, 0 ≤ b i) :
    (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a i * b (k - i)) ≤
      (2 : ℝ) ^ n * (M * K) := by
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (M * K) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ha i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk))
          (hb _ ((Nat.sub_le _ _).trans hk)) (hb₀ _) hM) (Nat.cast_nonneg _)
    _ = 2 ^ k * (M * K) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hM hK)

private theorem jet.eval {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {x : X} {f : X → E →L[ℝ] F} {g : X → E} {M K : ℝ}
    (hf : jet n x f M) (hg : jet n x g K) :
    jet n x (fun y => f y (g y)) ((2 : ℝ) ^ n * (M * K)) :=
  ⟨hf.1.clm_apply hg.1, fun k hk =>
    (norm_iteratedFDeriv_clm_apply hf.1 hg.1 x (by simp)).trans
      (leibniz_le hk ((norm_nonneg _).trans (hf.2 0 (Nat.zero_le _)))
        ((norm_nonneg _).trans (hg.2 0 (Nat.zero_le _))) hf.2 hg.2 (fun _ => norm_nonneg _))⟩

private theorem jet.mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f g : X → ℝ} {M K : ℝ}
    (hf : jet n x f M) (hg : jet n x g K) :
    jet n x (fun y => f y * g y) ((2 : ℝ) ^ n * (M * K)) :=
  ⟨hf.1.mul hg.1, fun k hk =>
    (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by simp)).trans
      (leibniz_le hk ((norm_nonneg _).trans (hf.2 0 (Nat.zero_le _)))
        ((norm_nonneg _).trans (hg.2 0 (Nat.zero_le _))) hf.2 hg.2 (fun _ => norm_nonneg _))⟩

private theorem jet.nonneg {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {x : X} {f : X → Y} {M : ℝ}
    (hf : jet n x f M) : 0 ≤ M :=
  (norm_nonneg _).trans (hf.2 0 (Nat.zero_le n))

private theorem jet.truncate {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n m : ℕ} {x : X} {f : X → Y} {M : ℝ}
    (hf : jet m x f M) (hn : n ≤ m) : jet n x f M :=
  ⟨hf.1, fun k hk => hf.2 k (hk.trans hn)⟩

private theorem jet.const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) (x : X) (a : Y) :
    jet n x (fun _ => a) ‖a‖ := by
  refine ⟨contDiff_const, fun k _ => ?_⟩
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ k => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact norm_nonneg _

private theorem jet.comp_height {A : Phase → ℝ} {V : ℝ × Phase → ℝ}
    {n : ℕ} {z : Phase} {M C : ℝ} (hA : jet n z A M) (hM : 1 ≤ M)
    (hV : jet n (A z, z) V C) :
    jet n z (fun p => V (A p, p)) ((n.factorial : ℝ) * C * M ^ n) := by
  let f := fun p : Phase => (A p, p)
  have hf : ContDiff ℝ ∞ f := hA.1.prodMk contDiff_id
  refine ⟨hV.1.comp hf, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (V ∘ f) z‖ ≤ _
  refine (norm_iteratedFDeriv_comp_le hV.1 hf (by simp) z
    (fun i hi => hV.2 i (hi.trans hk)) (D := M) (fun i hi hik => ?_)).trans ?_
  · rw [show f = fun p => (A p, (ContinuousLinearMap.id ℝ Phase) p) from rfl,
      iteratedFDeriv_prodMk (hA.1.contDiffAt : ContDiffAt ℝ ∞ A z)
        ((ContinuousLinearMap.id ℝ Phase).contDiff.contDiffAt : ContDiffAt ℝ ∞ _ z)
        (by simp),
      ContinuousMultilinearMap.opNorm_prod]
    have hI : ‖iteratedFDeriv ℝ i (ContinuousLinearMap.id ℝ Phase) z‖ ≤ 1 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      rw [← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ (ContinuousLinearMap.id ℝ Phase) =
          fun _ => ContinuousLinearMap.id ℝ Phase from funext fun _ =>
            (ContinuousLinearMap.id ℝ Phase).fderiv]
      cases j with
      | zero => simpa only [norm_iteratedFDeriv_zero] using ContinuousLinearMap.norm_id_le
      | succ j => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact zero_le_one
    exact (max_le (hA.2 i (hik.trans hk)) (hI.trans hM)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hM hi)
  · have hM₀ := zero_le_one.trans hM
    have hC₀ := hV.nonneg
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) hC₀)
      (pow_le_pow_right₀ hM hk) (by positivity) (by positivity)

private theorem jet.inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {V : X → ℝ} {A C : ℝ} (hV : jet n x V C) (hC : 1 ≤ C)
    (hV₀ : ∀ y, V y ≠ 0) (hA : 1 ≤ A) (hval : |(V x)⁻¹| ≤ A) :
    jet n x (fun y => (V y)⁻¹)
      ((n.factorial : ℝ) * ((n.factorial : ℝ) * A ^ (n + 1)) * C ^ n) := by
  let t : Set ℝ := {0}ᶜ
  have ht : IsOpen t := isClosed_singleton.isOpen_compl
  have hVi : ContDiff ℝ ∞ (fun y => (V y)⁻¹) := hV.1.inv hV₀
  let M := (n.factorial : ℝ) * A ^ (n + 1)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨hVi, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k ((Inv.inv : ℝ → ℝ) ∘ V) x‖ ≤ _
  refine (norm_iteratedFDeriv_comp_le' (t := t) (fun w ⟨y, hy⟩ => hy ▸ hV₀ y)
    ht.uniqueDiffOn (contDiffOn_inv ℝ (n := ∞)) hV.1 (by simp) x (C := M) (D := C)
    (fun j hj => ?_) (fun j hj hjk => (hV.2 j (hjk.trans hk)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hC hj))).trans ?_
  · rw [iteratedFDerivWithin_of_isOpen _ ht (show V x ∈ t from hV₀ x),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv]
    have he : (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) := by omega
    rw [he, zpow_neg, zpow_natCast, ← inv_pow]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.factorial)]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (hj.trans hk)))
      ((pow_le_pow_left₀ (abs_nonneg _) hval _).trans
        (pow_le_pow_right₀ hA (Nat.succ_le_succ (hj.trans hk))))
      (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) hM)
      (pow_le_pow_right₀ hC hk) (by positivity) (by positivity)

private theorem jet.unit_integral {F : Phase × ℝ → ℝ} {n : ℕ} {z : Phase}
    {C : ℝ} (hF : ContDiff ℝ ∞ F)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, jet n z (fun p => F (p, t)) C) :
    jet n z (fun p => ∫ t in (0 : ℝ)..1, F (p, t)) C := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [← contDiffOn_univ]
    exact contDiffOn_unit_intervalIntegral (F := fun p t => F (p, t))
      convex_univ uniqueDiffOn_univ hF.contDiffOn
  · have hi := iteratedFDerivWithin_unit_intervalIntegral (F := fun p t => F (p, t))
      convex_univ uniqueDiffOn_univ hF.contDiffOn k (Set.mem_univ z)
    simp only [iteratedFDerivWithin_univ] at hi
    rw [hi]
    simpa only [sub_zero, abs_one, mul_one] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t => iteratedFDeriv ℝ k (fun p => F (p, t)) z)
        (C := C) (a := 0) (b := 1) fun t ht =>
          (hC t (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht))).2 k hk)

private theorem jet.direction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {z : X} {f : X → ℝ} {M : ℝ} (hf : jet (n + 1) z f M) (v : X) :
    jet n z (fun p => fderiv ℝ f p v) (M * ‖v‖) := by
  refine ⟨hf.derivative.1.clm_apply contDiff_const, fun k hk => ?_⟩
  exact (norm_iteratedFDeriv_clm_apply_const hf.derivative.1.contDiffAt (by simp)).trans
    ((mul_le_mul_of_nonneg_left (hf.derivative.2 k hk) (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- The cubic remainder is uniformly bounded in the full phase jets. The
velocity and its radial derivative are measured in the scaled radial
variable at every point of the quadratic-to-cubic height segment. The
velocity margin controls both reciprocal factors in the shift integral. -/
theorem exists_inward_initial_cubic_tilt_jet_bound
    (n N Λ : ℕ) {M A : ℝ} (hM : 1 ≤ M) (hA : 1 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ {ε c : ℝ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ},
      0 < ε → ε ≤ 1 → |c| ≤ M →
      ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q →
      let H := inwardInitialCorrector ε c N Λ R Q
      ContDiff ℝ ∞ H →
      (∀ p, R (1 + ε ^ 2 * (Q p + c), p) ≠ 0) →
      (∀ p, R (inwardInitialHeight ε c N Λ R Q p, p) ≠ 0) →
      ∀ z : Phase,
      (∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k Q z‖ ≤ M) →
      (∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k H z‖ ≤ M) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        let s := (ε * (Q z + c + t * (ε * H z)), z)
        |(R (1 + ε * s.1, s.2))⁻¹| ≤ A ∧
        ∀ k ≤ n,
          ‖iteratedFDeriv ℝ k (fun p : ℝ × Phase => R (1 + ε * p.1, p.2)) s‖ ≤ M ∧
          ‖iteratedFDeriv ℝ k (fun p : ℝ × Phase =>
            fderiv ℝ R (1 + ε * p.1, p.2) (1, 0)) s‖ ≤ M) →
      ‖iteratedFDeriv ℝ n (inwardInitialCubicTiltRemainder ε c N Λ R Q) z‖ ≤ C := by
  let D := (n.factorial : ℝ) * M * (3 * M) ^ n
  let I := (n.factorial : ℝ) * ((n.factorial : ℝ) * A ^ (n + 1)) * D ^ n
  let L := 1 + ‖angularX N Λ‖ + ‖angularY N Λ‖
  let K := (2 : ℝ) ^ n * ((M * L) * (M * L)) + (2 : ℝ) ^ n * ((M * L) * (M * L))
  let B := (2 : ℝ) ^ n * (M * D)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hD : 1 ≤ D := by
    dsimp only [D]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n) hM)
      (one_le_pow₀ (by linarith only [hM] : 1 ≤ 3 * M))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hI : 0 ≤ I := by dsimp only [I]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨M + (|1 / 2| * K) + (1 / 4) * K +
    (2 : ℝ) ^ n * (B * ((2 : ℝ) ^ n * (I * I))), by positivity, ?_⟩
  intro ε c R Q he he₁ hc hR hQ H hH hU₀ hU z hQj hHj hseg
  let b := fun p => 1 + ε ^ 2 * (Q p + c)
  let a (t : ℝ) := fun p => ε * (Q p + c + t * (ε * H p))
  let V := fun p : ℝ × Phase => R (1 + ε * p.1, p.2)
  let W := fun p : ℝ × Phase => fderiv ℝ R (1 + ε * p.1, p.2) (1, 0)
  let U (t : ℝ) := fun p => V (a t p, p)
  have hq : jet (n + 1) z Q M := ⟨hQ, hQj⟩
  have hh : jet (n + 1) z H M := ⟨hH, hHj⟩
  have hq' := hq.truncate (Nat.le_succ n)
  have hh' := hh.truncate (Nat.le_succ n)
  have hεabs : |ε| ≤ 1 := by rwa [abs_of_pos he]
  have hc' := (jet.const n z c).mono (by simpa only [Real.norm_eq_abs] using hc)
  have hj (t : ℝ) (ht : t ∈ Icc 0 1) : jet n z (a t) (3 * M) := by
    have hht := (hh'.scale ε).mono (mul_le_of_le_one_left hM₀ hεabs)
    have ht' := (hht.scale t).mono
      (mul_le_of_le_one_left hM₀ (by rw [abs_of_nonneg ht.1]; exact ht.2))
    exact (((hq'.add hc').add ht').scale ε).mono
      ((mul_le_of_le_one_left (by positivity) hεabs).trans_eq (by ring))
  have ha_eq (t : ℝ) (p : Phase) :
      1 + ε * a t p = b p + t * (ε ^ 3 * H p) := by
    dsimp only [a, b]
    ring
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × Phase => (1 + ε * p.1, p.2)) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hV : ContDiff ℝ ∞ V := hR.comp hmap
  have hW : ContDiff ℝ ∞ W := ((hR.fderiv_right (by simp)).comp hmap).clm_apply contDiff_const
  have hUj (t : ℝ) (ht : t ∈ Icc 0 1) : jet n z (U t) D :=
    (hj t ht).comp_height (by linarith only [hM]) ⟨hV, fun k hk => ((hseg t ht).2 k hk).1⟩
  have hWj (t : ℝ) (ht : t ∈ Icc 0 1) : jet n z (fun p => W (a t p, p)) D :=
    (hj t ht).comp_height (by linarith only [hM]) ⟨hW, fun k hk => ((hseg t ht).2 k hk).2⟩
  have h₀ : U 0 = fun p => R (b p, p) := by
    funext p
    change R (1 + ε * a 0 p, p) = _
    rw [ha_eq, zero_mul, add_zero]
  have h₁ : U 1 = fun p => R (inwardInitialHeight ε c N Λ R Q p, p) := by
    funext p
    change R (1 + ε * a 1 p, p) = _
    rw [ha_eq, one_mul]
    rfl
  have ht₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have ht₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hI₀ := (hUj 0 ht₀).inv hD (by rw [h₀]; exact hU₀) hA (hseg 0 ht₀).1
  have hI₁ := (hUj 1 ht₁).inv hD (by rw [h₁]; exact hU) hA (hseg 1 ht₁).1
  let F := fun p : Phase × ℝ => H p.1 * W (a p.2 p.1, p.1)
  have ha : ContDiff ℝ ∞ (fun p : Phase × ℝ => a p.2 p.1) :=
    contDiff_const.mul (((hQ.comp contDiff_fst).add contDiff_const).add
      (contDiff_snd.mul (contDiff_const.mul (hH.comp contDiff_fst))))
  have hF : ContDiff ℝ ∞ F := (hH.comp contDiff_fst).mul (hW.comp (ha.prodMk contDiff_fst))
  have hJ := jet.unit_integral hF (fun t ht => hh'.mul (hWj t ht))
  let v₁ : Phase := (angularX N Λ, ε • (1, 0))
  let v₂ : Phase := (angularY N Λ, ε • (0, 1))
  have hv₁ : ‖v₁‖ ≤ L := by
    dsimp only [v₁, L]
    rw [Prod.norm_def, norm_smul, Real.norm_eq_abs]
    have h : ‖((1, 0) : Plane)‖ = 1 := by norm_num [Prod.norm_def]
    rw [h, mul_one]
    exact max_le (by linarith only [norm_nonneg (angularX N Λ), norm_nonneg (angularY N Λ)])
      (hεabs.trans (by linarith only [norm_nonneg (angularX N Λ), norm_nonneg (angularY N Λ)]))
  have hv₂ : ‖v₂‖ ≤ L := by
    dsimp only [v₂, L]
    rw [Prod.norm_def, norm_smul, Real.norm_eq_abs]
    have h : ‖((0, 1) : Plane)‖ = 1 := by norm_num [Prod.norm_def]
    rw [h, mul_one]
    exact max_le (by linarith only [norm_nonneg (angularX N Λ), norm_nonneg (angularY N Λ)])
      (hεabs.trans (by linarith only [norm_nonneg (angularX N Λ), norm_nonneg (angularY N Λ)]))
  have hg₁ := (hq.direction v₁).mono (mul_le_mul_of_nonneg_left hv₁ hM₀)
  have hg₂ := (hq.direction v₂).mono (mul_le_mul_of_nonneg_left hv₂ hM₀)
  have hk₁ := (hh.direction v₁).mono (mul_le_mul_of_nonneg_left hv₁ hM₀)
  have hk₂ := (hh.direction v₂).mono (mul_le_mul_of_nonneg_left hv₂ hM₀)
  have hdot := ((hg₁.mul hk₁).add (hg₂.mul hk₂)).scale (1 / 2)
  have hsq := (((hk₁.mul hk₁).add (hk₂.mul hk₂)).scale (ε / 4)).mono (K := (1 / 4) * K)
    (mul_le_mul_of_nonneg_right (by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact div_le_div_of_nonneg_right hεabs (by norm_num)) hK)
  have htotal := (((hh'.add hdot).add hsq).add (hJ.mul (hI₀.mul hI₁)))
  have heq (p : Phase) :
      (R (inwardInitialHeight ε c N Λ R Q p, p) - R (b p, p)) / ε ^ 3 =
        ∫ t in (0 : ℝ)..1, F (p, t) := by
    let r := fun s : ℝ => R (s, p)
    have hr : ContDiff ℝ ∞ r := hR.comp (contDiff_id.prodMk contDiff_const)
    have hd (s : ℝ) : deriv r s = fderiv ℝ R (s, p) (1, 0) := by
      have hl : HasDerivAt (fun a : ℝ => (a, p)) ((1 : ℝ), (0 : Phase)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s p)
      exact ((hR.differentiable (by simp) (s, p)).hasFDerivAt.comp_hasDerivAt s hl).deriv
    have hi := inward_trace_sub_div_eq_integral (b := b p) (A := H p)
      (pow_ne_zero 3 he.ne') hr
    simp only [hd, ← ha_eq] at hi
    exact hi
  have hformula : inwardInitialCubicTiltRemainder ε c N Λ R Q =
      fun p => H p +
        (1 / 2) * (fderiv ℝ Q p v₁ * fderiv ℝ H p v₁ + fderiv ℝ Q p v₂ * fderiv ℝ H p v₂) +
        (ε / 4) * (fderiv ℝ H p v₁ * fderiv ℝ H p v₁ + fderiv ℝ H p v₂ * fderiv ℝ H p v₂) +
        (∫ t in (0 : ℝ)..1, F (p, t)) * ((U 0 p)⁻¹ * (U 1 p)⁻¹) := by
    funext p
    simp only [inwardInitialCubicTiltRemainder, planarDot, planarNormSq, h₀, h₁]
    have hb (r : Phase) : 1 + ε ^ 2 * (Q r + c) = b r := rfl
    rw [hb]
    rw [heq, div_eq_mul_inv (∫ t in (0 : ℝ)..1, F (p, t)), mul_inv_rev]
    dsimp only [v₁, v₂]
    ring
  rw [hformula]
  exact htotal.2 n le_rfl

/-- The centered round tilt is exactly the centered cubic shift and the
centered radial square. Both terms are evaluated at the same phase point. -/
theorem inward_initial_round_centered_tilt_eq
    {ε c J : ℝ} {N Λ : ℕ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (he : ε ≠ 0) (hN : 0 < N) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU₀ : ∀ p, R (1 + ε ^ 2 * (Q p + c), p) ≠ 0)
    (hU : ∀ p, R (inwardInitialHeight ε c N Λ R Q p, p) ≠ 0) :
    let T := inwardQuadraticNormalizedTilt ε c (10 * N) Λ
      (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1))
    (∀ y t, Function.Periodic (fun s => T (y, s, t)) (2 * Real.pi)) →
    (∀ y s, Function.Periodic (fun t => T (y, s, t)) (2 * Real.pi)) →
    let S := inwardInitialCubicTiltRemainder ε c N Λ R Q
    let P := inwardInitialRadialSquare ε c N Λ R Q
    ∀ z : Phase,
      inwardInitialRoundTilt J ε c N Λ R Q z / ε ^ 2 +
        inwardInitialGamma J ε c N Λ R Q z.2 =
      ε * (S z - angularMean (fun α => S (α, z.2))) -
        (1 / (4 * J ^ 2)) * (P z - angularMean (fun α => P (α, z.2))) := by
  intro T hp₁ hp₂ S P z
  have hS := contDiff_inwardInitialCubicTiltRemainder hR hQ hH hU₀ hU
  have hflat := inward_initial_flat_tilt_eq_cubic_remainder he hN hR hQ
    (hH.differentiable (by simp)) hU₀ hU hp₁ hp₂
  have hmean :
      -inwardInitialGamma 0 ε c N Λ R Q z.2 =
        angularMean (fun θ => T (z.2, θ)) + ε * angularMean (fun θ => S (θ, z.2)) := by
    rw [inwardInitialGamma, neg_neg, div_eq_mul_inv, mul_comm,
      ← angularMean_const_mul]
    have hfun : (fun θ => (ε ^ 2)⁻¹ * inwardInitialRoundTilt 0 ε c N Λ R Q (θ, z.2)) =
        fun θ => angularMean (fun β => T (z.2, β)) + ε * S (θ, z.2) := by
      funext θ
      simpa only [div_eq_mul_inv, mul_comm _ ((ε ^ 2)⁻¹)] using hflat (θ, z.2)
    have hslice : Continuous (fun θ : Plane => ε * S (θ, z.2)) :=
      continuous_const.mul (hS.continuous.comp (continuous_id.prodMk continuous_const))
    rw [hfun, angularMean_add continuous_const hslice, angularMean_const, angularMean_const_mul]
  have hround := congrFun (inward_initial_centered_tilt_sub_flat_eq (J := J)
    he hR.continuous hQ hH hU z.1) z.2
  have hf := hflat z
  change _ = _ + ε * S z at hf
  change _ - _ = -(1 / (4 * J ^ 2)) * (P z - angularMean (fun α => P (α, z.2))) at hround
  linear_combination (norm := ring) hround + hf - hmean

private theorem contDiff_inwardInitialRadialSquare
    {ε c : ℝ} {N Λ : ℕ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q)) :
    ContDiff ℝ ∞ (inwardInitialRadialSquare ε c N Λ R Q) := by
  have hd := (ε • inwardInitialPhaseLift ε N Λ).contDiff.comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Phase → Plane))
  exact (((hQ.fderiv_right (by simp)).clm_apply hd).add
    (contDiff_const.mul ((hH.fderiv_right (by simp)).clm_apply hd))).pow 2

/-- The radial square has a polynomial full phase-jet bound in the norm
of the scaled direction and its value at the slow chart point. -/
theorem norm_iteratedFDeriv_inward_initial_radial_square_le
    {ε c M D : ℝ} {N Λ n : ℕ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (he : |ε| ≤ 1) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (z : Phase) (hL : ‖ε • inwardInitialPhaseLift ε N Λ‖ ≤ D)
    (hLz : ‖(ε • inwardInitialPhaseLift ε N Λ) z.2‖ ≤ D)
    (hQj : ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k Q z‖ ≤ M)
    (hHj : ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k (inwardInitialCorrector ε c N Λ R Q) z‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (inwardInitialRadialSquare ε c N Λ R Q) z‖ ≤
      4 * ((2 : ℝ) ^ n) ^ 3 * M ^ 2 * D ^ 2 := by
  let L := (ε • inwardInitialPhaseLift ε N Λ).comp (ContinuousLinearMap.snd ℝ Plane Plane)
  have hLd : ‖L‖ ≤ D := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hL) fun p => ?_
    exact ((ε • inwardInitialPhaseLift ε N Λ).le_opNorm p.2).trans
      (mul_le_mul hL (by exact le_max_right ‖p.1‖ ‖p.2‖) (norm_nonneg _)
        ((norm_nonneg _).trans hL))
  have hdir := jet.linear (n := n) (x := z) hLd hLz
  have hg := (show jet (n + 1) z Q M from ⟨hQ, hQj⟩).derivative.eval hdir
  have hh := (show jet (n + 1) z (inwardInitialCorrector ε c N Λ R Q) M from
    ⟨hH, hHj⟩).derivative.eval hdir
  have hv := hg.add ((hh.scale ε).mono (mul_le_of_le_one_left hh.nonneg he))
  have h := (hv.mul hv).2 n le_rfl
  change ‖iteratedFDeriv ℝ n (fun p => (fderiv ℝ Q p (L p) +
    ε * fderiv ℝ (inwardInitialCorrector ε c N Λ R Q) p (L p)) ^ 2) z‖ ≤ _
  simp only [pow_two]
  exact h.trans_eq (by ring)

/-- The unnormalized centered normal coefficient is bounded by the cubic
shift and the radius-weighted radial square, with full phase derivatives. -/
theorem norm_iteratedFDeriv_inward_initial_round_normal_error_le
    {ε c J C B : ℝ} {N Λ : ℕ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (he : 0 < ε) (hN : 0 < N) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU₀ : ∀ p, R (1 + ε ^ 2 * (Q p + c), p) ≠ 0)
    (hU : ∀ p, R (inwardInitialHeight ε c N Λ R Q p, p) ≠ 0) :
    let T := inwardQuadraticNormalizedTilt ε c (10 * N) Λ
      (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1))
    (∀ y t, Function.Periodic (fun s => T (y, s, t)) (2 * Real.pi)) →
    (∀ y s, Function.Periodic (fun t => T (y, s, t)) (2 * Real.pi)) →
    ∀ (n : ℕ) (θ x : Plane),
    (∀ α : Plane, ‖iteratedFDeriv ℝ n (inwardInitialCubicTiltRemainder ε c N Λ R Q)
      (α, x)‖ ≤ C) →
    (∀ α : Plane, ‖iteratedFDeriv ℝ n (inwardInitialRadialSquare ε c N Λ R Q)
      (α, x)‖ ≤ B) →
    ‖iteratedFDeriv ℝ n (fun z : Phase => inwardInitialRoundTilt J ε c N Λ R Q z +
      ε ^ 2 * inwardInitialGamma J ε c N Λ R Q z.2) (θ, x)‖ ≤
      2 * C * ε ^ 3 + ε ^ 2 * (1 / (4 * J ^ 2) * (2 * B)) := by
  intro T hp₁ hp₂ n θ x hC hB
  let S := inwardInitialCubicTiltRemainder ε c N Λ R Q
  let P := inwardInitialRadialSquare ε c N Λ R Q
  let Sc := fun z : Phase => S z - angularMean (fun α => S (α, z.2))
  let Pc := fun z : Phase => P z - angularMean (fun α => P (α, z.2))
  let w := 1 / (4 * J ^ 2)
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hS := contDiff_inwardInitialCubicTiltRemainder hR hQ hH hU₀ hU
  have hP := contDiff_inwardInitialRadialSquare hQ hH
  have hSc : ContDiff ℝ ∞ Sc :=
    hS.sub ((contDiff_inward_angularMean hS).comp contDiff_snd)
  have hPc : ContDiff ℝ ∞ Pc :=
    hP.sub ((contDiff_inward_angularMean hP).comp contDiff_snd)
  have hsc := norm_iteratedFDeriv_inward_angular_center_le hS n x θ hC
  have hpc := norm_iteratedFDeriv_inward_angular_center_le hP n x θ hB
  have heq : (fun z : Phase => inwardInitialRoundTilt J ε c N Λ R Q z +
      ε ^ 2 * inwardInitialGamma J ε c N Λ R Q z.2) =
      fun z => ε ^ 3 * Sc z - (ε ^ 2 * w) * Pc z := by
    funext z
    have h := inward_initial_round_centered_tilt_eq (J := J)
      he.ne' hN hR hQ hH hU₀ hU hp₁ hp₂ z
    change _ = ε * Sc z - w * Pc z at h
    have hh := congrArg (fun r : ℝ => ε ^ 2 * r) h
    change ε ^ 2 * (_ / ε ^ 2 + _) = ε ^ 2 * (ε * Sc z - w * Pc z) at hh
    rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 he.ne')] at hh
    linear_combination (norm := ring) hh
  rw [heq]
  have hscale (a : ℝ) {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) :
      ‖iteratedFDeriv ℝ n (fun z => a * f z) (θ, x)‖ =
        |a| * ‖iteratedFDeriv ℝ n f (θ, x)‖ := by
    change ‖iteratedFDeriv ℝ n (fun z => a • f z) (θ, x)‖ = _
    rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_eq_abs]
  rw [fun_iteratedFDeriv_sub ((contDiff_const.mul hSc).of_le (by simp))
    ((contDiff_const.mul hPc).of_le (by simp))]
  refine (norm_sub_le _ _).trans ?_
  rw [hscale _ hSc, hscale _ hPc, abs_of_pos (pow_pos he 3),
    abs_of_nonneg (mul_nonneg (pow_nonneg he.le 2) hw)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hsc (by positivity))
    (mul_le_mul_of_nonneg_left hpc (by positivity))).trans_eq (by ring)

private theorem inward_initial_phase_lift_snd {ε : ℝ} (he : ε ≠ 0) (N Λ : ℕ)
    (x : Plane) : (inwardInitialPhaseLift ε N Λ x).2 = x := by
  have h := congrArg Prod.snd (inwardInitialPhaseLift_smul he N Λ x)
  change ε • (inwardInitialPhaseLift ε N Λ x).2 = ε • x at h
  have h' := congrArg (fun p : Plane => ε⁻¹ • p) h
  simpa only [inv_smul_smul₀ he] using h'

private theorem norm_scaled_inward_initial_phase_lift_le {ε : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (N Λ : ℕ) :
    ‖ε • inwardInitialPhaseLift ε N Λ‖ ≤ 1 + ‖inwardInitialFastRadialDirection N Λ‖ := by
  let Y := ε • inwardInitialPhaseLift ε N Λ
  let Z := inwardInitialFastRadialDirection N Λ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hy : Y y = Z y + (0, ε • y) := by
    rw [show Y y = ε • inwardInitialPhaseLift ε N Λ y from rfl,
      inwardInitialPhaseLift_smul he.ne',
      show Z y = _ from inwardInitialFastRadialDirection_apply N Λ y]
    change (_, ε • y) =
      ((y.1 • angularX N Λ + y.2 • angularY N Λ) + 0, (0 : Plane) + ε • y)
    rw [add_zero, zero_add]
  have hslow : ‖((0 : Plane), ε • y)‖ ≤ ‖y‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_pos he]
    exact mul_le_of_le_one_left (norm_nonneg _) he₁
  rw [hy]
  exact (norm_add_le _ _).trans
    ((add_le_add (Z.le_opNorm y) hslow).trans_eq (by ring))

/-- On the rounded spherical chart the cometric defect absorbs the
polynomial chart loss. The normal error has the same cubic bound before
translation and after taking scaled derivatives in the translated chart. -/
theorem eventually_inward_initial_round_normal_error_le
    (n N Λ loss : ℕ) (hN : 0 < N) {ℓ M A : ℝ} (hℓ : 0 < ℓ) (hM : 1 ≤ M) (hA : 1 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
      ∀ {c : ℝ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ},
        |c| ≤ M → ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q →
        let H := inwardInitialCorrector ε c N Λ R Q
        ContDiff ℝ ∞ H →
        (∀ p, R (1 + ε ^ 2 * (Q p + c), p) ≠ 0) →
        (∀ p, R (inwardInitialHeight ε c N Λ R Q p, p) ≠ 0) →
        let T := inwardQuadraticNormalizedTilt ε c (10 * N) Λ
          (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1))
        (∀ y t, Function.Periodic (fun s => T (y, s, t)) (2 * Real.pi)) →
        (∀ y s, Function.Periodic (fun t => T (y, s, t)) (2 * Real.pi)) →
        ∀ x : Plane, frameChartPlanarNorm x ≤ (ε ^ loss)⁻¹ →
        (∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k Q (θ, x)‖ ≤ M) →
        (∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k H (θ, x)‖ ≤ M) →
        (∀ θ : Plane, ∀ t ∈ Icc (0 : ℝ) 1,
          let z := (θ, x)
          let s := (ε * (Q z + c + t * (ε * H z)), z)
          |(R (1 + ε * s.1, s.2))⁻¹| ≤ A ∧
          ∀ k ≤ n,
            ‖iteratedFDeriv ℝ k (fun p : ℝ × Phase => R (1 + ε * p.1, p.2)) s‖ ≤ M ∧
            ‖iteratedFDeriv ℝ k (fun p : ℝ × Phase =>
              fderiv ℝ R (1 + ε * p.1, p.2) (1, 0)) s‖ ≤ M) →
        let E := fun z : Phase => inwardInitialRoundTilt J ε c N Λ R Q z +
          ε ^ 2 * inwardInitialGamma J ε c N Λ R Q z.2
        (∀ θ : Plane, ‖iteratedFDeriv ℝ n E (θ, x)‖ ≤ C * ε ^ 3) ∧
        (∀ θ : Plane, ε ^ n * ‖iteratedFDeriv ℝ n
          (fun y => E ((θ, 0) + inwardInitialPhaseLift ε N Λ y)) x‖ ≤ C * ε ^ 3) := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_inward_initial_cubic_tilt_jet_bound n N Λ hM hA
  let K := 8 * ((2 : ℝ) ^ n) ^ 3 * M ^ 2
  let L := 1 + ‖inwardInitialFastRadialDirection N Λ‖
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hL : 1 ≤ L := le_add_of_nonneg_right (norm_nonneg _)
  refine ⟨(2 * C₀ + 1) * L ^ n, by positivity, ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hsmall,
    eventually_inward_initial_chart_direction_budget N Λ loss,
    eventually_inward_initial_round_weight_mul_le_pow (C := K) hℓ ((loss + 1) * 2) 1]
    with ε he he₁ hdir hweight
  intro α hα hround J c R Q hc hR hQ H hH hU₀ hU T hp₁ hp₂ x hx hQj hHj hseg E
  let B := (K * (ε ^ ((loss + 1) * 2))⁻¹) / 2
  have hε : 0 < ε := he
  have habs : |ε| ≤ 1 := by rw [abs_of_pos hε]; exact he₁.le
  have hS (θ : Plane) := hC hε he₁.le hc hR hQ hH hU₀ hU (θ, x)
    (hQj θ) (hHj θ) (hseg θ)
  obtain ⟨_, _, _, _, hD, hDx⟩ := hdir x hx
  have hP (θ : Plane) : ‖iteratedFDeriv ℝ n (inwardInitialRadialSquare ε c N Λ R Q)
      (θ, x)‖ ≤ B := by
    refine (norm_iteratedFDeriv_inward_initial_radial_square_le habs hQ hH (θ, x)
      hD hDx (hQj θ) (hHj θ)).trans_eq ?_
    dsimp only [B, K]
    rw [pow_mul, inv_pow]
    ring
  have hW : 1 / (4 * J ^ 2) * (2 * B) ≤ ε := by
    have h := hweight α hα hround
    rw [pow_one] at h
    convert h using 1
    congr 1
    dsimp only [B]
    ring
  have hb (θ : Plane) : ‖iteratedFDeriv ℝ n E (θ, x)‖ ≤ (2 * C₀ + 1) * ε ^ 3 := by
    refine (norm_iteratedFDeriv_inward_initial_round_normal_error_le (J := J)
      hε hN hR hQ hH hU₀ hU hp₁ hp₂ n θ x hS hP).trans ?_
    calc
      _ ≤ 2 * C₀ * ε ^ 3 + ε ^ 2 * ε :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hW (pow_nonneg hε.le 2))
      _ = _ := by ring
  have hCs : 0 ≤ 2 * C₀ + 1 := by positivity
  constructor
  · intro θ
    exact (hb θ).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hCs (one_le_pow₀ hL)) (pow_nonneg hε.le 3))
  · intro θ
    have hSdiff := contDiff_inwardInitialCubicTiltRemainder hR hQ hH hU₀ hU
    have hPdiff := contDiff_inwardInitialRadialSquare hQ hH
    have hE : ContDiff ℝ ∞ E := by
      have heq := inward_initial_round_centered_tilt_eq (J := J)
        hε.ne' hN hR hQ hH hU₀ hU hp₁ hp₂
      let S := inwardInitialCubicTiltRemainder ε c N Λ R Q
      let P := inwardInitialRadialSquare ε c N Λ R Q
      have hfun : E = fun z : Phase =>
          ε ^ 3 * (S z - angularMean (fun a => S (a, z.2))) -
          (ε ^ 2 * (1 / (4 * J ^ 2))) * (P z - angularMean (fun a => P (a, z.2))) := by
        funext z
        have h := congrArg (fun r : ℝ => ε ^ 2 * r) (heq z)
        change ε ^ 2 * (_ / ε ^ 2 + _) = ε ^ 2 * _ at h
        rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne')] at h
        dsimp only [E, S, P]
        linear_combination (norm := ring) h
      rw [hfun]
      exact (contDiff_const.mul
        (hSdiff.sub ((contDiff_inward_angularMean hSdiff).comp contDiff_snd))).sub
        (contDiff_const.mul
          (hPdiff.sub ((contDiff_inward_angularMean hPdiff).comp contDiff_snd)))
    let z := (θ, 0) + inwardInitialPhaseLift ε N Λ x
    have hz : z.2 = x := by
      change (0 : Plane) + (inwardInitialPhaseLift ε N Λ x).2 = x
      rw [zero_add, inward_initial_phase_lift_snd hε.ne']
    have hz' : z = (z.1, x) := Prod.ext rfl hz
    have hzB : ‖iteratedFDeriv ℝ n E z‖ ≤ (2 * C₀ + 1) * ε ^ 3 := by
      rw [hz']
      exact hb _
    exact (norm_scaled_inward_initial_chart_jet_le hε hE θ x n
      (norm_scaled_inward_initial_phase_lift_le hε he₁.le N Λ) hzB).trans_eq (by ring)

/-- Uniform core and exterior margins give strict pointwise negativity
throughout the translated chart. The same smallness threshold works on
both regions and all phases. -/
theorem eventually_inward_initial_round_tilt_neg_of_core_exterior_margins
    {N Λ : ℕ} {C γcore γext : ℝ} {J c : ℝ → ℝ}
    {R : ℝ → ℝ × Phase → ℝ} {Q : ℝ → Phase → ℝ} {X core : ℝ → Set Plane}
    (hcore : 0 < γcore) (hext : 0 < γext)
    (hmean : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ X ε,
      (x ∈ core ε → γcore ≤ inwardInitialGamma (J ε) ε (c ε) N Λ (R ε) (Q ε) x) ∧
      (x ∉ core ε → γext ≤ inwardInitialGamma (J ε) ε (c ε) N Λ (R ε) (Q ε) x))
    (herr : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ X ε, ∀ θ : Plane,
      |inwardInitialRoundTilt (J ε) ε (c ε) N Λ (R ε) (Q ε) (θ, x) +
        ε ^ 2 * inwardInitialGamma (J ε) ε (c ε) N Λ (R ε) (Q ε) x| ≤ C * ε ^ 3) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ X ε, ∀ θ : Plane,
      let z := (θ, 0) + inwardInitialPhaseLift ε N Λ x
      inwardInitialRoundTilt (J ε) ε (c ε) N Λ (R ε) (Q ε) z ≤
        -(min γcore γext / 2) * ε ^ 2 ∧
      inwardInitialRoundTilt (J ε) ε (c ε) N Λ (R ε) (Q ε) z < 0 := by
  let γ := min γcore γext
  have hγ : 0 < γ := lt_min hcore hext
  have hC : 0 < |C| + 1 := by positivity
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < (γ / 2) / (|C| + 1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (half_pos hγ) hC))
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hs, hmean, herr]
    with ε he hs hm hr
  intro x hx θ z
  have hε : 0 < ε := he
  have hsmall : C * ε ≤ γ / 2 := by
    have hc' : C ≤ |C| + 1 :=
      (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
    have h := (lt_div_iff₀ hC).mp hs
    exact (mul_le_mul_of_nonneg_right hc' hε.le).trans (by simpa only [mul_comm ε (|C| + 1)] using h.le)
  have hb : γ ≤ inwardInitialGamma (J ε) ε (c ε) N Λ (R ε) (Q ε) x := by
    by_cases hc : x ∈ core ε
    · exact (min_le_left _ _).trans ((hm x hx).1 hc)
    · exact (min_le_right _ _).trans ((hm x hx).2 hc)
  have hz : z.2 = x := by
    change (0 : Plane) + (inwardInitialPhaseLift ε N Λ x).2 = x
    rw [zero_add, inward_initial_phase_lift_snd hε.ne']
  have hzx : z = (z.1, x) := Prod.ext rfl hz
  rw [hzx]
  exact inward_initial_round_tilt_le_neg_sq_of_cubic_error
    hε hγ (z.1, x) hb (hr x hx z.1) hsmall

/-- On a rounded packet-chart family the core and exterior mean margins
imply strict negativity on the actual translated cubic height. The
pointwise error used for absorption comes from the source velocity jets. -/
theorem eventually_inward_initial_round_tilt_neg
    {N Λ loss : ℕ} (hN : 0 < N) {ℓ M A γcore γext : ℝ}
    (hℓ : 0 < ℓ) (hM : 1 ≤ M) (hA : 1 ≤ A) (hcore : 0 < γcore) (hext : 0 < γext)
    {α c : ℝ → ℝ} {Q : ℝ → Phase → ℝ} {R : ℝ → ℝ × Phase → ℝ}
    {X core : ℝ → Set Plane} :
    let J (ε : ℝ) := nullSphereRadius (α ε * (ε ^ 2 * ℓ))
    (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < α ε ∧ |1 / α ε - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 ∧
      |c ε| ≤ M ∧ ContDiff ℝ ∞ (R ε) ∧ ContDiff ℝ ∞ (Q ε) ∧
      let H := inwardInitialCorrector ε (c ε) N Λ (R ε) (Q ε)
      ContDiff ℝ ∞ H ∧
      (∀ p, R ε (1 + ε ^ 2 * (Q ε p + c ε), p) ≠ 0) ∧
      (∀ p, R ε (inwardInitialHeight ε (c ε) N Λ (R ε) (Q ε) p, p) ≠ 0) ∧
      let T := inwardQuadraticNormalizedTilt ε (c ε) (10 * N) Λ
        (fun p => R ε (p.1, (p.2.2, p.2.1))) (fun p => Q ε (p.2, p.1))
      (∀ y t, Function.Periodic (fun s => T (y, s, t)) (2 * Real.pi)) ∧
      (∀ y s, Function.Periodic (fun t => T (y, s, t)) (2 * Real.pi)) ∧
      ∀ x ∈ X ε, frameChartPlanarNorm x ≤ (ε ^ loss)⁻¹ ∧
        (∀ θ : Plane, ∀ k ≤ 1, ‖iteratedFDeriv ℝ k (Q ε) (θ, x)‖ ≤ M) ∧
        (∀ θ : Plane, ∀ k ≤ 1, ‖iteratedFDeriv ℝ k H (θ, x)‖ ≤ M) ∧
        (∀ θ : Plane, ∀ t ∈ Icc (0 : ℝ) 1,
          let z := (θ, x)
          let s := (ε * (Q ε z + c ε + t * (ε * H z)), z)
          |(R ε (1 + ε * s.1, s.2))⁻¹| ≤ A ∧
          |R ε (1 + ε * s.1, s.2)| ≤ M ∧
          |fderiv ℝ (R ε) (1 + ε * s.1, s.2) (1, 0)| ≤ M)) →
    (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ X ε,
      (x ∈ core ε → γcore ≤ inwardInitialGamma (J ε) ε (c ε) N Λ (R ε) (Q ε) x) ∧
      (x ∉ core ε → γext ≤ inwardInitialGamma (J ε) ε (c ε) N Λ (R ε) (Q ε) x)) →
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ X ε, ∀ θ : Plane,
      let z := (θ, 0) + inwardInitialPhaseLift ε N Λ x
      inwardInitialRoundTilt (J ε) ε (c ε) N Λ (R ε) (Q ε) z ≤
        -(min γcore γext / 2) * ε ^ 2 ∧
      inwardInitialRoundTilt (J ε) ε (c ε) N Λ (R ε) (Q ε) z < 0 := by
  intro J hdata hmean
  obtain ⟨C, _, hC⟩ := eventually_inward_initial_round_normal_error_le
    0 N Λ loss hN hℓ hM hA
  refine eventually_inward_initial_round_tilt_neg_of_core_exterior_margins
    (C := C) hcore hext hmean ?_
  filter_upwards [hdata, hC] with ε hd hc
  obtain ⟨ha, har, hconst, hR, hQ, hH, hU₀, hU, hp₁, hp₂, hcharts⟩ := hd
  intro x hx θ
  obtain ⟨hgeom, hQj, hHj, hseg⟩ := hcharts x hx
  have hj := hc (α ε) ha har hconst hR hQ hH hU₀ hU hp₁ hp₂ x hgeom hQj hHj
    (fun φ t ht => by
      obtain ⟨hi, hv, hd⟩ := hseg φ t ht
      refine ⟨hi, fun k hk => ?_⟩
      obtain rfl := Nat.eq_zero_of_le_zero hk
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using And.intro hv hd)
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, J] using hj.1 θ

end NLW
