module

public import NLW.Oscillator.TrialProjectionRecursion
public import NLW.Acoustic.GraphTrialCoefficientMatch

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.Perm.Sign

/-! # Finite jet bounds for the lower trial residual -/

public section

open Set Finset
open scoped ContDiff

namespace NLW

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem iteratedFDeriv_adjacent {n : ℕ} {F : E → G} (hF : ContDiff ℝ n F)
    (x : E) (w : Fin n → E) :
    ∀ i : Fin (n - 1),
      iteratedFDeriv ℝ n F x (w ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin n)
        ⟨i.val + 1, by omega⟩) = iteratedFDeriv ℝ n F x w := by
  induction n generalizing F x with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    cases n with
    | zero => exact fun i => i.elim0
    | succ n =>
      intro i
      by_cases hi : i.val = 0
      · cases n with
        | zero =>
          have hs : IsSymmSndFDerivAt ℝ F x :=
            hF.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; rfl)
          rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
          simpa [Function.comp_def, show (⟨i.val, by omega⟩ : Fin 2) = 0 by ext; exact hi,
            show (⟨i.val + 1, by omega⟩ : Fin 2) = 1 by ext; simp] using hs (w 1) (w 0)
        | succ n =>
          let a : Fin (n + 3) := 0
          let b : Fin (n + 3) := 1
          have ha : (⟨i.val, by omega⟩ : Fin (n + 3)) = a := Fin.ext hi
          have hb : (⟨i.val + 1, by omega⟩ : Fin (n + 3)) = b :=
            Fin.ext (by change i.val + 1 = 1; omega)
          rw [ha, hb, iteratedFDeriv_succ_apply_right (w ∘ Equiv.swap a b),
            iteratedFDeriv_succ_apply_right w]
          have hd : ContDiff ℝ (↑(n + 2) : ℕ∞ω) (fderiv ℝ F) :=
            hF.fderiv_right (by exact_mod_cast (le_rfl : n + 2 + 1 ≤ n + 2 + 1))
          have eLast : (w ∘ Equiv.swap a b) (Fin.last (n + 2)) = w (Fin.last (n + 2)) := by
            exact congrArg w (Equiv.swap_apply_of_ne_of_ne (by intro h; have hval := congrArg Fin.val h; change n + 2 = 0 at hval; omega)
              (by intro h; have hval := congrArg Fin.val h; change n + 2 = 1 at hval; omega))
          have eInit : Fin.init (w ∘ Equiv.swap a b) =
              Fin.init w ∘ Equiv.swap (0 : Fin (n + 2)) 1 := by
            funext j
            change w (Equiv.swap a b j.castSucc) =
              w ((Equiv.swap 0 1 j).castSucc)
            congr 1
            exact (Fin.castSucc_injective (n := n + 2)).map_swap 0 1 j |>.symm
          rw [eLast, eInit]
          rw [← iteratedFDeriv_clm_apply_const_apply hd le_rfl,
            ← iteratedFDeriv_clm_apply_const_apply hd le_rfl]
          exact ih (hd.clm_apply contDiff_const) x (Fin.init w) (0 : Fin (n + 1))
      · let j : Fin n := ⟨i.val - 1, by omega⟩
        let a : Fin (n + 1) := ⟨j.val, by have := j.isLt; omega⟩
        let b : Fin (n + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
        have ha : (⟨i.val, by omega⟩ : Fin (n + 2)) = a.succ :=
          Fin.ext (by change i.val = i.val - 1 + 1; omega)
        have hb : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = b.succ :=
          Fin.ext (by change i.val + 1 = i.val - 1 + 1 + 1; omega)
        have eFirst : (w ∘ Equiv.swap a.succ b.succ) 0 = w 0 :=
          congrArg w (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm
            (Fin.succ_ne_zero b).symm)
        have eTail : Fin.tail (w ∘ Equiv.swap a.succ b.succ) =
            Fin.tail w ∘ Equiv.swap a b := by
          funext l
          change w (Equiv.swap a.succ b.succ l.succ) = w ((Equiv.swap a b l).succ)
          congr 1
          exact (Fin.succ_injective (n := n + 1)).map_swap a b l |>.symm
        have hF' : ContDiff ℝ (↑(n + 1) : ℕ∞ω) F := hF.of_le (by gcongr; omega)
        have hdiff (y : E) : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 1) F) y :=
          (hF.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (n + 1))) y
        rw [ha, hb, (hdiff x).iteratedFDeriv_succ_apply_left',
          (hdiff x).iteratedFDeriv_succ_apply_left', eFirst, eTail]
        rw [show (fun y => iteratedFDeriv ℝ (n + 1) F y (Fin.tail w ∘ Equiv.swap a b)) =
            (fun y => iteratedFDeriv ℝ (n + 1) F y (Fin.tail w)) from
          funext fun y => ih hF' y (Fin.tail w) j]

private theorem iteratedFDeriv_perm {n : ℕ} {F : E → G} (hF : ContDiff ℝ n F)
    (x : E) (w : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv ℝ n F x (w ∘ σ) = iteratedFDeriv ℝ n F x w := by
  cases n with
  | zero => congr 1; funext i; exact i.elim0
  | succ n =>
    have hmem : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    revert w
    induction hmem using Submonoid.closure_induction with
    | mem τ hτ =>
      intro w
      obtain ⟨i, rfl⟩ := hτ
      exact iteratedFDeriv_adjacent hF x w ⟨i.val, by simp⟩
    | one => intro w; rfl
    | mul τ υ _ _ hτ hυ =>
      intro w
      change iteratedFDeriv ℝ (n + 1) F x ((w ∘ τ) ∘ υ) = _
      exact (hυ (w ∘ τ)).trans (hτ w)

private theorem iteratedFDeriv_slow_section {k : ℕ} {F : E → ℝ → G}
    (hF : ContDiff ℝ k (Function.uncurry F)) (x : E) (t : ℝ) :
    iteratedFDeriv ℝ k (fun y => F y t) x =
      (iteratedFDeriv ℝ k (Function.uncurry F) (x, t)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E ℝ) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  let H := fun z : E × ℝ => Function.uncurry F (z + (0, t))
  have hH : ContDiff ℝ k H := hF.comp (contDiff_id.add contDiff_const)
  have he : (fun y => F y t) = H ∘ L := by
    funext y
    simp [H, L]
  rw [he, L.iteratedFDeriv_comp_right hH x le_rfl]
  have ha := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
    (f := Function.uncurry F) k (0, t) (L x)
  simpa [H, L] using congrArg
    (fun D : (E × ℝ) [×k]→L[ℝ] G => D.compContinuousLinearMap (fun _ => L)) ha

private def trialMixedDirections {k : ℕ} (w : Fin k → E) :
    (j : ℕ) → Fin (k + j) → E × ℝ
  | 0 => fun i => (w i, 0)
  | j + 1 => Fin.cons (0, 1) (trialMixedDirections w j)

private theorem iteratedDeriv_slow_section_apply {k j : ℕ} {F : E → ℝ → G}
    (hF : ContDiff ℝ (↑(k + j) : ℕ∞ω) (Function.uncurry F))
    (x : E) (t : ℝ) (w : Fin k → E) :
    iteratedDeriv j (fun u => iteratedFDeriv ℝ k (fun y => F y u) x) t w =
      iteratedFDeriv ℝ (k + j) (Function.uncurry F) (x, t) (trialMixedDirections w j) := by
  induction j generalizing t with
  | zero =>
    rw [iteratedDeriv_zero, iteratedFDeriv_slow_section (k := k) hF]
    rfl
  | succ j ih =>
    have hF' : ContDiff ℝ (↑(k + j) : ℕ∞ω) (Function.uncurry F) :=
      hF.of_le (by exact_mod_cast Nat.le_succ (k + j))
    let H := iteratedFDeriv ℝ (k + j) (Function.uncurry F)
    have hdiff : Differentiable ℝ H :=
      hF.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (k + j))
    have hline : HasDerivAt (fun u : ℝ => (x, u)) ((0, 1) : E × ℝ) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hD := ((hdiff (x, t)).hasFDerivAt.comp_hasDerivAt t hline)
    rw [iteratedDeriv_succ]
    change _ = iteratedFDeriv ℝ ((k + j) + 1) (Function.uncurry F) (x, t)
      (Fin.cons (0, 1) (trialMixedDirections w j))
    rw [iteratedFDeriv_succ_apply_left]
    change deriv (fun u => iteratedDeriv j (fun r => iteratedFDeriv ℝ k (fun y => F y r) x) u)
      t w = fderiv ℝ H (x, t) (0, 1) (trialMixedDirections w j)
    -- Differentiate after applying a constant tuple of slow directions.
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) G w
    have hleft : DifferentiableAt ℝ
        (iteratedDeriv j (fun r => iteratedFDeriv ℝ k (fun y => F y r) x)) t :=
      ((contDiff_iteratedFDeriv_angle_section (m := j + 1)
        (by simpa only [Nat.add_comm] using hF) x).differentiable_iteratedDeriv j
          (by exact_mod_cast Nat.lt_succ_self j)) t
    have ha := (L.hasFDerivAt.comp_hasDerivAt t hleft.hasDerivAt).deriv
    change deriv (fun u => iteratedDeriv j (fun r => iteratedFDeriv ℝ k
      (fun y => F y r) x) u w) t =
        deriv (fun u => iteratedDeriv j (fun r => iteratedFDeriv ℝ k (fun y => F y r) x) u) t w at ha
    rw [← ha]
    simp_rw [ih hF']
    let R := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + j) => E × ℝ) G
      (trialMixedDirections w j)
    exact (R.hasFDerivAt.comp_hasDerivAt t hD).deriv

omit [NormedSpace ℝ E] in
private theorem trialMixedDirections_prod_norm {k : ℕ} (w : Fin k → E) (j : ℕ) :
    (∏ i : Fin (k + j), ‖trialMixedDirections w j i‖) = ∏ i : Fin k, ‖w i‖ := by
  induction j with
  | zero => simp [trialMixedDirections, Prod.norm_def]
  | succ j ih =>
    change (∏ i : Fin (k + j + 1), ‖Fin.cons (α := fun _ => E × ℝ) (0, 1) (trialMixedDirections w j) i‖) = _
    rw [Fin.prod_univ_succ]
    simpa [Prod.norm_def] using ih

omit [NormedSpace ℝ E] in
private theorem exists_trialMixedDirections_perm {n : ℕ} (u : Fin n → E × ℝ)
    (hu : ∀ i, (u i).2 = 0 ∨ u i = (0, 1)) :
    ∃ (k j : ℕ) (e : k + j = n) (w : Fin k → E) (σ : Equiv.Perm (Fin n)),
      u ∘ σ ∘ Fin.cast e = trialMixedDirections w j := by
  induction n with
  | zero => exact ⟨0, 0, rfl, Fin.elim0, 1, funext fun i => i.elim0⟩
  | succ n ih =>
    by_cases ha : ∃ i, u i = (0, 1)
    · obtain ⟨i, hi⟩ := ha
      let v := Fin.tail (u ∘ Equiv.swap 0 i)
      obtain ⟨k, j, e, w, τ, he⟩ := ih v
        (fun l => hu (Equiv.swap 0 i l.succ))
      cases e
      refine ⟨k, j + 1, rfl, w, Equiv.Perm.decomposeFin.symm (i, τ), ?_⟩
      funext l
      refine Fin.cases ?_ (fun a => ?_) l
      · simpa only [Function.comp_apply, Fin.cast_refl, id_eq,
          Equiv.Perm.decomposeFin_symm_apply_zero, trialMixedDirections, Fin.cons_zero] using hi
      · simpa only [Function.comp_apply, Fin.cast_refl, id_eq,
          Equiv.Perm.decomposeFin_symm_apply_succ, trialMixedDirections, Fin.cons_succ, v,
          Fin.tail] using congrFun he a
    · refine ⟨n + 1, 0, rfl, fun i => (u i).1, 1, ?_⟩
      funext i
      change u i = ((u i).1, 0)
      exact Prod.ext rfl ((hu i).resolve_right fun e => ha ⟨i, e⟩)

/-- Uniform joint derivatives on the full slow space and one closed angle period. -/
structure TrialJointJets (periods : Set E) (T : ℝ) (m : ℕ)
    (F : E → ℝ → ℝ) (B : ℝ) : Prop where
  contDiff : ContDiff ℝ m (Function.uncurry F)
  anglePeriodic : ∀ x, Function.Periodic (F x) T
  slowPeriodic : ∀ a ∈ periods, Function.Periodic F a
  bound : ∀ x t, t ∈ Icc 0 T → ∀ k ≤ m, ‖iteratedFDeriv ℝ k (Function.uncurry F) (x, t)‖ ≤ B

/-- Mixed derivatives of retained total order are controlled by the joint jet. -/
theorem TrialJointJets.to_mixedJets {periods : Set E} {T B : ℝ} {m : ℕ}
    {F : E → ℝ → ℝ} (hF : TrialJointJets periods T m F B) :
    TrialMixedJets periods T m 0 F B := by
  refine ⟨hF.contDiff, hF.anglePeriodic, hF.slowPeriodic, ?_⟩
  intro x k hk j hj t ht
  have hkj : k + j ≤ m := by omega
  have hdiff : ContDiff ℝ (↑(k + j) : ℕ∞ω) (Function.uncurry F) :=
    hF.contDiff.of_le (by exact_mod_cast hkj)
  apply ContinuousMultilinearMap.opNorm_le_bound
    ((norm_nonneg _).trans (hF.bound x t ht (k + j) hkj))
  intro w
  rw [iteratedDeriv_slow_section_apply hdiff, ← trialMixedDirections_prod_norm w j]
  exact ContinuousMultilinearMap.le_of_opNorm_le (hF.bound x t ht (k + j) hkj) _

/-- The mixed profile bounds control the joint jet, by splitting each direction
into its slow and angle components. -/
theorem TrialMixedJets.to_jointJets {periods : Set E} {T B : ℝ} {m gain : ℕ}
    {F : E → ℝ → ℝ} (hB : 0 ≤ B) (hF : TrialMixedJets periods T m gain F B) :
    TrialJointJets periods T m F (2 ^ m * B) := by
  classical
  refine ⟨hF.contDiff, hF.anglePeriodic, hF.slowPeriodic, ?_⟩
  intro x t ht n hn
  let D := iteratedFDeriv ℝ n (Function.uncurry F) (x, t)
  have hdiff : ContDiff ℝ n (Function.uncurry F) := hF.contDiff.of_le (by exact_mod_cast hn)
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (by positivity) hB)
  intro z
  change ‖D z‖ ≤ _
  let s : Fin n → E × ℝ := fun i => ((z i).1, 0)
  let a : Fin n → E × ℝ := fun i => (0, (z i).2)
  have ez : s + a = z := by funext i; simp [s, a]
  have eD : D z = ∑ I : Finset (Fin n), D (I.piecewise s a) := by
    rw [← ez]
    exact D.toMultilinearMap.map_add_univ s a
  rw [eD]
  apply (norm_sum_le _ _).trans
  have hterm (I : Finset (Fin n)) : ‖D (I.piecewise s a)‖ ≤ B * ∏ i, ‖z i‖ := by
    let u : Fin n → E × ℝ := I.piecewise s (fun _ => (0, 1))
    let c : Fin n → ℝ := I.piecewise (fun _ => 1) (fun i => (z i).2)
    have e : I.piecewise s a = fun i => c i • u i := by
      funext i
      by_cases hi : i ∈ I <;> simp [u, c, s, a, hi]
    obtain ⟨k, j, eN, w, σ, he⟩ := exists_trialMixedDirections_perm u
      (fun i => by by_cases hi : i ∈ I <;> simp [u, s, hi])
    have hnorm (i : Fin n) : ‖c i‖ * ‖u i‖ ≤ ‖z i‖ := by
      by_cases hi : i ∈ I
      · simp [c, u, s, hi, Prod.norm_def]
      · simp [c, u, hi, Prod.norm_def]
    have hDu : ‖D u‖ ≤ B * ∏ i, ‖u i‖ := by
      cases eN
      change ‖iteratedFDeriv ℝ (k + j) (Function.uncurry F) (x, t) u‖ ≤ _
      rw [← iteratedFDeriv_perm hdiff (x, t) u σ]
      have he' : u ∘ σ = trialMixedDirections w j := by
        simpa only [Fin.cast_refl, Function.comp_id] using he
      rw [he', ← iteratedDeriv_slow_section_apply hdiff]
      have hmp := hF.bound x k (by omega) j (by omega) t ht
      have hp : (∏ i : Fin (k + j), ‖u i‖) = ∏ i : Fin k, ‖w i‖ := by
        rw [← Fintype.prod_equiv σ (fun i => ‖u (σ i)‖) (fun i => ‖u i‖) (fun _ => rfl)]
        change (∏ i, ‖(u ∘ σ) i‖) = _
        rw [he', trialMixedDirections_prod_norm]
      rw [hp]
      exact ContinuousMultilinearMap.le_of_opNorm_le hmp w
    rw [e, D.map_smul_univ, norm_smul, norm_prod]
    calc
      _ ≤ (∏ i, ‖c i‖) * (B * ∏ i, ‖u i‖) := mul_le_mul_of_nonneg_left hDu (by positivity)
      _ = B * ∏ i, ‖c i‖ * ‖u i‖ := by rw [Finset.prod_mul_distrib]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hnorm i)) hB
  calc
    _ ≤ ∑ I ∈ (univ : Finset (Fin n)).powerset, B * ∏ i, ‖z i‖ :=
      sum_le_sum fun I _ => hterm I
    _ = 2 ^ n * B * ∏ i, ‖z i‖ := by simp [mul_assoc]
    _ ≤ _ := by gcongr; norm_num

/-- The angle period persists after any slow and angle differentiation. -/
theorem TrialMixedJets.periodic_angle_slowJet {periods : Set E} {T B : ℝ} {m gain : ℕ}
    {F : E → ℝ → ℝ} (hF : TrialMixedJets periods T m gain F B) (x : E) (k j : ℕ) :
    Function.Periodic
      (iteratedDeriv j (fun t => iteratedFDeriv ℝ k (fun y => F y t) x)) T := by
  let u := fun t => iteratedFDeriv ℝ k (fun y => F y t) x
  have e : (fun t => u (t + T)) = u := funext (hF.periodic_slowJet x k)
  intro t
  change iteratedDeriv j u (t + T) = iteratedDeriv j u t
  exact (congrFun (iteratedDeriv_comp_add_const (n := j) (f := u) (s := T)) t).symm.trans
    (congrFun (congrArg (iteratedDeriv j) e) t)

/-- Every specified slow period persists after any slow and angle differentiation. -/
theorem TrialMixedJets.slowPeriodic_angle_slowJet {periods : Set E} {T B : ℝ}
    {m gain : ℕ} {F : E → ℝ → ℝ} (hF : TrialMixedJets periods T m gain F B)
    {a : E} (ha : a ∈ periods) (k j : ℕ) :
    Function.Periodic
      (fun x => iteratedDeriv j (fun t => iteratedFDeriv ℝ k (fun y => F y t) x)) a := by
  intro x
  have e (t : ℝ) : (fun y => F (y + a) t) = fun y => F y t :=
    funext fun y => congrFun (hF.slowPeriodic a ha y) t
  simp_rw [← iteratedFDeriv_comp_add_right, e]

namespace TrialJointJets

variable {periods : Set E} {T A B : ℝ} {m n : ℕ} {F U : E → ℝ → ℝ}

/-- A joint bound can be restricted to any smaller differentiation order. -/
theorem of_le (h : TrialJointJets periods T n F B) (hm : m ≤ n) :
    TrialJointJets periods T m F B :=
  ⟨h.contDiff.of_le (by exact_mod_cast hm), h.anglePeriodic, h.slowPeriodic,
    fun x t ht k hk => h.bound x t ht k (hk.trans hm)⟩

/-- Constants contribute only to the order-zero jet. -/
theorem const (c : ℝ) :
    TrialJointJets periods T m (fun _ _ => c) ‖c‖ := by
  refine ⟨contDiff_const, fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro x t _ k _
  cases k with
  | zero => simp [Function.uncurry, norm_iteratedFDeriv_zero]
  | succ k =>
    change ‖iteratedFDeriv ℝ (k + 1) (fun _ : E × ℝ => c) (x, t)‖ ≤ _
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
    exact norm_nonneg _

/-- Derivatives of a sum are bounded by the sum of the two jet bounds. -/
theorem add (hF : TrialJointJets periods T m F A) (hU : TrialJointJets periods T m U B) :
    TrialJointJets periods T m (F + U) (A + B) := by
  refine ⟨hF.contDiff.add hU.contDiff,
    fun x t => congrArg₂ (· + ·) (hF.anglePeriodic x t) (hU.anglePeriodic x t),
    fun a ha x => congrArg₂ (· + ·) (hF.slowPeriodic a ha x) (hU.slowPeriodic a ha x), ?_⟩
  intro x t ht k hk
  have hk' : (k : ℕ∞ω) ≤ m := by exact_mod_cast hk
  change ‖iteratedFDeriv ℝ k (Function.uncurry F + Function.uncurry U) (x, t)‖ ≤ _
  rw [iteratedFDeriv_add_apply (hF.contDiff.of_le hk').contDiffAt
    (hU.contDiff.of_le hk').contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hF.bound x t ht k hk) (hU.bound x t ht k hk))

/-- The total-order Leibniz estimate for a product on the angle strip. -/
theorem mul (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : TrialJointJets periods T m F A)
    (hU : TrialJointJets periods T m U B) :
    TrialJointJets periods T m (F * U) (2 ^ m * A * B) := by
  refine ⟨hF.contDiff.mul hU.contDiff,
    fun x t => congrArg₂ (· * ·) (hF.anglePeriodic x t) (hU.anglePeriodic x t),
    fun a ha x => congrArg₂ (· * ·) (hF.slowPeriodic a ha x) (hU.slowPeriodic a ha x), ?_⟩
  intro x t ht k hk
  have h := norm_iteratedFDeriv_mul_le hF.contDiff hU.contDiff (x, t)
    (n := k) (by exact_mod_cast hk)
  apply h.trans
  calc
    _ ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) * A * B := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hF.bound x t ht j (by have := mem_range.mp hj; omega))
          (Nat.cast_nonneg _)) (hU.bound x t ht _ (by omega)) (norm_nonneg _) (by positivity)
    _ = 2 ^ k * A * B := by
      simp only [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by gcongr; norm_num

private theorem lift_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : X → ℝ} (hq : ContDiff ℝ m q)
    (L : Y →L[ℝ] X) (hL : ‖L‖ ≤ 1) (y : Y) (k : ℕ) (hk : k ≤ m) :
    ‖iteratedFDeriv ℝ k (q ∘ L) y‖ ≤ ‖iteratedFDeriv ℝ k q (L y)‖ := by
  rw [L.iteratedFDeriv_comp_right hq y (by exact_mod_cast hk)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using pow_le_one₀ (norm_nonneg L) hL)

/-- Lift a bounded slow coefficient to an angle-independent joint jet. -/
theorem of_slowJets {q : E → ℝ} (hq : TrialSlowJets periods m q B) :
    TrialJointJets periods T m (TrialFormalData.liftSlow q) B := by
  refine ⟨hq.contDiff.comp contDiff_fst, fun _ _ => rfl,
    fun a ha x => funext fun _ => hq.periodic a ha x, ?_⟩
  intro x t _ k hk
  exact (lift_bound hq.contDiff (ContinuousLinearMap.fst ℝ E ℝ)
    (ContinuousLinearMap.norm_fst_le ℝ E ℝ) (x, t) k hk).trans (hq.bound x k hk)

/-- A smooth periodic leading profile has bounded joint jets on an angle period. -/
theorem exists_of_angle {P : ℝ → ℝ} (hP : ContDiff ℝ m P)
    (hper : Function.Periodic P T) :
    ∃ B ≥ 0, TrialJointJets periods T m (fun _ => P) B := by
  have hbounds (i : Fin (m + 1)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ‖iteratedFDeriv ℝ i.val P t‖ ≤ C := by
    have hc := (hP.continuous_iteratedFDeriv
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).norm
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hc).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun t ht => (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  choose C hC hbound using hbounds
  refine ⟨∑ i, C i, sum_nonneg (fun i _ => hC i), hP.comp contDiff_snd,
    fun _ => hper, fun _ _ _ => rfl, ?_⟩
  intro x t ht k hk
  exact (lift_bound hP (ContinuousLinearMap.snd ℝ E ℝ)
    (ContinuousLinearMap.norm_snd_le ℝ E ℝ) (x, t) k hk).trans
    ((hbound ⟨k, Nat.lt_succ_of_le hk⟩ t ht).trans
      (single_le_sum (fun i _ => hC i) (mem_univ _)))

/-- A constant-direction derivative uses exactly one joint differentiation order. -/
theorem directional (hF : TrialJointJets periods T (m + 1) F B) (d : E × ℝ) :
    TrialJointJets periods T m (fun x t => fderiv ℝ (Function.uncurry F) (x, t) d) (‖d‖ * B) := by
  have hp (a : E × ℝ) (ha : ∀ z, Function.uncurry F (z + a) = Function.uncurry F z)
      (z : E × ℝ) : fderiv ℝ (Function.uncurry F) (z + a) =
        fderiv ℝ (Function.uncurry F) z := by
    rw [← fderiv_comp_add_right a, show (fun y => Function.uncurry F (y + a)) =
      Function.uncurry F from funext ha]
  refine ⟨(hF.contDiff.fderiv_right (by exact_mod_cast (le_rfl : m + 1 ≤ m + 1))).clm_apply
    contDiff_const, ?_, ?_, ?_⟩
  · intro x t
    have h := hp (0, T) (fun z => by simpa [Function.uncurry] using hF.anglePeriodic z.1 z.2) (x, t)
    simpa using congrArg (fun L : E × ℝ →L[ℝ] ℝ => L d) h
  · intro a ha x
    funext t
    have h := hp (a, 0) (fun z => by simpa [Function.uncurry] using congrFun (hF.slowPeriodic a ha z.1) z.2) (x, t)
    simpa using congrArg (fun L : E × ℝ →L[ℝ] ℝ => L d) h
  · intro x t ht k hk
    apply (norm_iteratedFDeriv_clm_apply_const (c := d)
      (hF.contDiff.fderiv_right (m := (m : ℕ∞ω)) (by exact_mod_cast
        (le_rfl : m + 1 ≤ m + 1))).contDiffAt (by exact_mod_cast hk)).trans
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hF.bound x t ht _ (by omega)) (norm_nonneg _)

/-- On smooth fibers, the angle derivative is the joint derivative in the angle direction. -/
theorem angle_derivative_eq {F : E → ℝ → ℝ}
    (hF : Differentiable ℝ (Function.uncurry F)) (x : E) (t : ℝ) :
    deriv (F x) t = fderiv ℝ (Function.uncurry F) (x, t) (0, 1) := by
  have hline : HasDerivAt (fun u : ℝ => (x, u)) ((0, 1) : E × ℝ) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact ((hF (x, t)).hasFDerivAt.comp_hasDerivAt t hline).deriv

/-- The slow directional derivative acts on the slow variables with angle held fixed. -/
theorem slow_derivative_eq {F : E → ℝ → ℝ}
    (hF : Differentiable ℝ (Function.uncurry F)) (x : E) (t : ℝ) (d : E) :
    fderiv ℝ (fun y => F y t) x d = fderiv ℝ (Function.uncurry F) (x, t) (d, 0) := by
  have hline : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact congrArg (fun L : E →L[ℝ] ℝ => L d)
    ((hF (x, t)).hasFDerivAt.comp x hline).fderiv

end TrialJointJets

private abbrev HasTrialJointJets (periods : Set E) (T : ℝ) (m : ℕ)
    (F : E → ℝ → ℝ) : Prop := ∃ B ≥ 0, TrialJointJets periods T m F B

namespace HasTrialJointJets

variable {periods : Set E} {T : ℝ} {m n : ℕ} {F U : E → ℝ → ℝ}

private theorem of_le (h : HasTrialJointJets periods T n F) (hm : m ≤ n) :
    HasTrialJointJets periods T m F :=
  let ⟨B, hB, hF⟩ := h
  ⟨B, hB, hF.of_le hm⟩

private theorem const (c : ℝ) :
    HasTrialJointJets periods T m (fun _ _ => c) :=
  ⟨‖c‖, norm_nonneg _, TrialJointJets.const c⟩

private theorem add (hF : HasTrialJointJets periods T m F)
    (hU : HasTrialJointJets periods T m U) : HasTrialJointJets periods T m (F + U) :=
  let ⟨A, hA, hf⟩ := hF
  let ⟨B, hB, hu⟩ := hU
  ⟨A + B, add_nonneg hA hB, hf.add hu⟩

private theorem mul (hF : HasTrialJointJets periods T m F)
    (hU : HasTrialJointJets periods T m U) : HasTrialJointJets periods T m (F * U) :=
  let ⟨A, hA, hf⟩ := hF
  let ⟨B, hB, hu⟩ := hU
  ⟨2 ^ m * A * B, by positivity, hf.mul hA hB hu⟩

private theorem sum {ι : Type*} (s : Finset ι) (u : ι → E → ℝ → ℝ)
    (hu : ∀ i ∈ s, HasTrialJointJets periods T m (u i)) :
    HasTrialJointJets periods T m (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact const 0
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact add (hu a (mem_insert_self _ _)) (ih fun i hi => hu i (mem_insert_of_mem hi))

private theorem sum_pointwise {ι : Type*} [Fintype ι] (u : ι → E → ℝ → ℝ)
    (hu : ∀ i, HasTrialJointJets periods T m (u i)) :
    HasTrialJointJets periods T m (fun x t => ∑ i, u i x t) := by
  have he : (fun x t => ∑ i, u i x t) = ∑ i, u i := by
    funext x t
    simp only [Finset.sum_apply]
  rw [he]
  exact sum univ u (fun i _ => hu i)

private theorem of_slowJets {u : E → ℝ} (hu : ∃ B ≥ 0, TrialSlowJets periods m u B) :
    HasTrialJointJets periods T m (TrialFormalData.liftSlow u) :=
  let ⟨B, hB, h⟩ := hu
  ⟨B, hB, TrialJointJets.of_slowJets h⟩

private theorem cauchyPowCoeff (p : ℕ) {U : ℕ → E → ℝ → ℝ} {k : ℕ}
    (hU : ∀ j ≤ k, HasTrialJointJets periods T m (U j)) :
    HasTrialJointJets periods T m (NLW.cauchyPowCoeff U p k) := by
  induction p generalizing k with
  | zero =>
    rw [cauchyPowCoeff_zero]
    split
    · exact const 1
    · exact const 0
  | succ p ih =>
    rw [cauchyPowCoeff_succ]
    apply sum
    intro i hi
    exact mul (hU i (by have := mem_range.mp hi; omega))
      (ih fun j hj => hU j (hj.trans (Nat.sub_le _ _)))

private theorem angle (hF : HasTrialJointJets periods T (m + 1) F) :
    HasTrialJointJets periods T m (fun x => deriv (F x)) := by
  obtain ⟨B, hB, h⟩ := hF
  have he : (fun x => deriv (F x)) =
      fun x t => fderiv ℝ (Function.uncurry F) (x, t) (0, 1) := by
    funext x t
    exact TrialJointJets.angle_derivative_eq (h.contDiff.differentiable (by simp)) x t
  rw [he]
  exact ⟨_, mul_nonneg (norm_nonneg _) hB, h.directional (0, 1)⟩

private theorem degreeField (hF : HasTrialJointJets periods T (m + 1) F)
    (δ r : ℝ) (d : E) (q : ℕ) :
    HasTrialJointJets periods T m
      (fun x t => trialDegreeField δ r (fun _ => d) q (fun y => F y t) x) := by
  obtain ⟨B, hB, h⟩ := hF
  let L : E → ℝ → ℝ := fun x t => fderiv ℝ (Function.uncurry F) (x, t) (d, 0)
  have hL : HasTrialJointJets periods T m L :=
    ⟨_, mul_nonneg (norm_nonneg _) hB, h.directional (d, 0)⟩
  have he : (fun x t => trialDegreeField δ r (fun _ => d) q (fun y => F y t) x) =
      L + (fun _ _ => -((q : ℝ) * δ * r)) * F := by
    funext x t
    change fderiv ℝ (fun y => F y t) x d - (q : ℝ) * δ * r * F x t =
      L x t + (-((q : ℝ) * δ * r)) * F x t
    rw [TrialJointJets.slow_derivative_eq (h.contDiff.differentiable (by simp)),
      neg_mul, sub_eq_add_neg]
  rw [he]
  exact add hL (mul (const _) ⟨_, hB, h.of_le (Nat.le_succ _)⟩)

end HasTrialJointJets

namespace TrialFormalData

variable {J : Type*} [AddCommGroup J] [Module ℚ J]

/-- The already bounded slow coefficients of the acoustic, drift and wave operators
at the truncated phase. The operator identities identify the drift with a finite
sum of shifted first derivatives, and the wave with a finite sum of shifted
second, first and zeroth derivatives. The angle is held fixed in each slow derivative. -/
structure ResidualOperatorJets (D : TrialFormalData (E → ℝ → ℝ) J)
    (periods : Set E) (m n : ℕ) (f : ℕ → E → ℝ) (δ : ℝ)
    (d : Fin 4 → E) (r : Fin 4 → ℝ) where
  /-- The slow acoustic coefficients. -/
  acoustic : ℕ → E → ℝ
  /-- The four drift coefficients at each degree. -/
  drift : ℕ → Fin 4 → E → ℝ
  /-- The principal slow-wave coefficients at each degree. -/
  principal : ℕ → Fin 4 → Fin 4 → E → ℝ
  /-- The first-order slow-wave coefficients at each degree. -/
  first : ℕ → Fin 4 → E → ℝ
  /-- The zeroth-order slow-wave coefficients at each degree. -/
  zeroth : ℕ → E → ℝ
  /-- Acoustic coefficients are the formal Taylor coefficients of the truncated phase. -/
  acoustic_eq : ∀ k ≤ n - 1,
    D.acousticCoeff (fun j => if 0 < j ∧ j < n - 1 then liftSlow (f j) else 0) k =
      liftSlow (acoustic k)
  /-- Acoustic Taylor coefficients have bounded slow jets. -/
  acoustic_bound : ∀ k ≤ n - 1, ∃ B ≥ 0, TrialSlowJets periods m (acoustic k) B
  /-- Drift coefficients have bounded slow jets. -/
  drift_bound : ∀ k ≤ n - 1, ∀ i, ∃ B ≥ 0, TrialSlowJets periods m (drift k i) B
  /-- Principal wave coefficients have bounded slow jets. -/
  principal_bound : ∀ k ≤ n - 2, ∀ i j, ∃ B ≥ 0, TrialSlowJets periods m (principal k i j) B
  /-- First-order wave coefficients have bounded slow jets. -/
  first_bound : ∀ k ≤ n - 2, ∀ i, ∃ B ≥ 0, TrialSlowJets periods m (first k i) B
  /-- Zeroth-order wave coefficients have bounded slow jets. -/
  zeroth_bound : ∀ k ≤ n - 2, ∃ B ≥ 0, TrialSlowJets periods m (zeroth k) B
  /-- The drift realization uses the shifted derivatives at the profile degree. -/
  drift_eq : ∀ k q, k + q = n - 1 → ∀ U : E → ℝ → ℝ,
    ContDiff ℝ 1 (Function.uncurry U) →
    D.drift k q (fun j => if 0 < j.val + 1 ∧ j.val + 1 < n - 1
      then liftSlow (f (j.val + 1)) else 0) U =
      fun x t => ∑ i, drift k i x *
        trialDegreeField δ (r i) (fun _ => d i) q (fun y => U y t) x
  /-- The wave realization uses the same profile degree in both derivatives. -/
  wave_eq : ∀ k q, k + q = n - 2 → ∀ U : E → ℝ → ℝ,
    ContDiff ℝ 2 (Function.uncurry U) →
    D.slowWave k q (fun j => if 0 < j.val + 1 ∧ j.val + 1 < n - 1
      then liftSlow (f (j.val + 1)) else 0) U =
      fun x t =>
        (∑ i, ∑ j, principal k i j x *
          trialDegreeField δ (r i) (fun _ => d i) q
            (trialDegreeField δ (r j) (fun _ => d j) q (fun y => U y t)) x) +
        (∑ i, first k i x * trialDegreeField δ (r i) (fun _ => d i) q (fun y => U y t) x) +
        zeroth k x * U x t


/-- Finite jets of the actual lower residual. The power needs no profile
derivatives beyond the output order. The acoustic product uses one angle
derivative, the drift uses one angle and one slow derivative, and the wave
uses at most two slow derivatives. -/
theorem lowerResidualCoeff_jets
    (D : TrialFormalData (E → ℝ → ℝ) J) (p : ℕ) {m n : ℕ} (hn : 2 ≤ n)
    {periods : Set E} {T δ : ℝ} {d : Fin 4 → E} {r : Fin 4 → ℝ}
    {f : ℕ → E → ℝ} {V : ℕ → E → ℝ → ℝ}
    (C : D.ResidualOperatorJets periods m n f δ d r)
    (hAngle : ∀ U : E → ℝ → ℝ, ∀ x, Differentiable ℝ (U x) → D.angle U x = deriv (U x))
    (hV : ∀ j < n, ∃ B ≥ 0, TrialJointJets periods T (m + 2) (V j) B) :
    ∃ B ≥ 0, TrialMixedJets periods T m 0 (D.lowerResidualCoeff p (fun j => liftSlow (f j)) V n) B := by
  classical
  let F : ℕ → E → ℝ → ℝ := fun j => if 0 < j ∧ j < n - 1 then liftSlow (f j) else 0
  let W : ℕ → E → ℝ → ℝ := fun j => if j < n then V j else 0
  have hW (j : ℕ) : HasTrialJointJets periods T (m + 2) (W j) := by
    dsimp only [W]
    split
    next hj => exact hV j hj
    next => exact HasTrialJointJets.const 0
  have hA (j : ℕ) : HasTrialJointJets periods T (m + 1) (D.angle (W j)) := by
    have e : D.angle (W j) = fun x => deriv (W j x) := by
      obtain ⟨_, _, h⟩ := hW j
      funext x
      exact hAngle _ x ((h.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    rw [e]
    exact (hW j).angle
  have hPow : HasTrialJointJets periods T m (cauchyPowCoeff W p n) :=
    HasTrialJointJets.cauchyPowCoeff p (fun j _ => (hW j).of_le (by omega))
  have hAcoustic : HasTrialJointJets periods T m
      (layerCauchyCoeff (D.acousticCoeff F) (fun j => D.angle (W j)) (n - 1)) := by
    unfold layerCauchyCoeff
    apply HasTrialJointJets.sum
    intro k hk
    rw [C.acoustic_eq k (by have := mem_range.mp hk; omega)]
    exact (HasTrialJointJets.of_slowJets (C.acoustic_bound k (by have := mem_range.mp hk; omega))).mul
      ((hA _).of_le (Nat.le_succ _))
  have hDrift : HasTrialJointJets periods T m
      (trialSlowCoeff D.drift F (fun j => D.angle (W j)) (n - 1)) := by
    unfold trialSlowCoeff
    apply HasTrialJointJets.sum
    intro k hk
    have hk' : k ≤ n - 1 := by have := mem_range.mp hk; omega
    let q := n - 1 - k
    obtain ⟨_, _, hU⟩ := hA q
    rw [C.drift_eq k q (by dsimp [q]; omega) _ (hU.contDiff.of_le (by exact_mod_cast
      (show 1 ≤ m + 1 by omega)))]
    apply HasTrialJointJets.sum_pointwise
    intro i
    exact (HasTrialJointJets.of_slowJets (C.drift_bound k hk' i)).mul
      ((hA q).degreeField δ (r i) (d i) q)
  have hWave : HasTrialJointJets periods T m (trialSlowCoeff D.slowWave F W (n - 2)) := by
    unfold trialSlowCoeff
    apply HasTrialJointJets.sum
    intro k hk
    have hk' : k ≤ n - 2 := by have := mem_range.mp hk; omega
    let q := n - 2 - k
    obtain ⟨_, _, hU⟩ := hW q
    rw [C.wave_eq k q (by dsimp [q]; omega) _ (hU.contDiff.of_le (by exact_mod_cast
      (show 2 ≤ m + 2 by omega)))]
    let L := fun i => trialDegreeField δ (r i) (fun _ => d i) q
    let A : E → ℝ → ℝ := fun x t =>
      ∑ i, ∑ j, C.principal k i j x * L i (L j (fun y => W q y t)) x
    let B : E → ℝ → ℝ := fun x t =>
      ∑ i, C.first k i x * L i (fun y => W q y t) x
    let Z : E → ℝ → ℝ := fun x t => C.zeroth k x * W q x t
    change HasTrialJointJets periods T m (A + B + Z)
    have hPrincipal : HasTrialJointJets periods T m A := by
      apply HasTrialJointJets.sum_pointwise
      intro i
      apply HasTrialJointJets.sum_pointwise
      intro j
      exact (HasTrialJointJets.of_slowJets (C.principal_bound k hk' i j)).mul
        (((hW q).degreeField δ (r j) (d j) q).degreeField δ (r i) (d i) q)
    have hFirst : HasTrialJointJets periods T m B := by
      apply HasTrialJointJets.sum_pointwise
      intro i
      exact (HasTrialJointJets.of_slowJets (C.first_bound k hk' i)).mul
        (((hW q).of_le (by omega : m + 1 ≤ m + 2)).degreeField δ (r i) (d i) q)
    have hZeroth : HasTrialJointJets periods T m Z :=
      (HasTrialJointJets.of_slowJets (C.zeroth_bound k hk')).mul ((hW q).of_le (by omega))
    exact (hPrincipal.add hFirst).add hZeroth
  have eW : W n = 0 := ite_eq_right (lt_irrefl n)
  have eR : D.lowerResidualCoeff p (fun j => liftSlow (f j)) V n =
      cauchyPowCoeff W p n + (2 * trialSlowCoeff D.drift F (fun j => D.angle (W j)) (n - 1) +
        layerCauchyCoeff (D.acousticCoeff F) (fun j => D.angle (W j)) (n - 1)) +
      trialSlowCoeff D.slowWave F W (n - 2) := by
    change D.residualCoeff p F W n = _
    rw [residualCoeff, eW, map_zero, map_zero, zero_add]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rfl
  rw [eR]
  obtain ⟨B, hB, h⟩ := (hPow.add ((HasTrialJointJets.const 2).mul hDrift |>.add hAcoustic)).add hWave
  exact ⟨B, hB, h.to_mixedJets⟩

private theorem contDiff_trial_leading_profile {p : ℕ} {P v : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (m : ℕ) :
    ContDiff ℝ m P ∧ ContDiff ℝ m v := by
  induction m with
  | zero =>
    exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt),
      contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)⟩
  | succ m ih =>
    have eP : deriv P = v := funext fun t => (hP t).deriv
    have ev : deriv v = fun t => -(P t ^ p) := funext fun t => (hv t).deriv
    push_cast
    exact ⟨contDiff_succ_iff_deriv.mpr ⟨fun t => (hP t).differentiableAt, by simp, eP ▸ ih.2⟩,
      contDiff_succ_iff_deriv.mpr ⟨fun t => (hv t).differentiableAt, by simp,
        ev ▸ (ih.1.pow p).neg⟩⟩

/-- The source estimate in the signature of the trial recursion. The phase
budget reserves three graph derivatives for the operator coefficients. The
profile budget reserves two total derivatives, with both periodicities
inherited by the resulting source. -/
theorem lowerResidualCoeff_source_jets
    (D : TrialFormalData (E → ℝ → ℝ) J) (p N : ℕ)
    {periods : Set E} {T δ : ℝ} {d : Fin 4 → E} {r : Fin 4 → ℝ}
    {P v : ℝ → ℝ} {sourceOrder phaseOrder : ℕ → ℕ}
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hPT : Function.Periodic P T)
    (hAngle : ∀ U : E → ℝ → ℝ, ∀ x, Differentiable ℝ (U x) → D.angle U x = deriv (U x))
    (hPhaseOrder : ∀ i j, 2 ≤ i → i ≤ N → 2 ≤ j → j < i - 1 →
      sourceOrder i + 3 ≤ phaseOrder j)
    (hProfileOrder : ∀ i j, 2 ≤ i → i ≤ N → 2 ≤ j → j < i →
      sourceOrder i + 2 ≤ sourceOrder j)
    (hOperators : ∀ i, 2 ≤ i → i ≤ N → ∀ f : ℕ → E → ℝ, f 1 = 0 →
      (∀ j, 2 ≤ j → j < i - 1 → ∃ A ≥ 0, TrialSlowJets periods (sourceOrder i + 3) (f j) A) →
      Nonempty (D.ResidualOperatorJets periods (sourceOrder i) i f δ d r)) :
    ∀ i, 2 ≤ i → i ≤ N → ∀ (f : ℕ → E → ℝ) (V : ℕ → E → ℝ → ℝ),
      f 1 = 0 → V 0 = (fun _ => P) → V 1 = 0 →
      (∀ n, 2 ≤ n → n < i - 1 → ∃ A ≥ 0, TrialSlowJets periods (phaseOrder n) (f n) A) →
      (∀ n, 2 ≤ n → n < i → ∃ A ≥ 0, TrialCorrectorJets periods T v (sourceOrder n) (V n) A) →
      ∃ B ≥ 0, TrialMixedJets periods T (sourceOrder i) 0
        (D.lowerResidualCoeff p (fun j => liftSlow (f j)) V i) B := by
  intro i hi hiN f V hf₁ hV₀ hV₁ hf hV
  obtain ⟨C⟩ := hOperators i hi hiN f hf₁ (fun j hj hji => by
    obtain ⟨A, hA, H⟩ := hf j hj hji
    have ho := hPhaseOrder i j hi hiN hj hji
    exact ⟨A, hA, H.contDiff.of_le (by exact_mod_cast ho), H.periodic,
      fun x k hk => H.bound x k (hk.trans ho)⟩)
  apply D.lowerResidualCoeff_jets p hi C hAngle
  intro j hji
  rcases j with _ | j
  · rw [hV₀]
    exact TrialJointJets.exists_of_angle (contDiff_trial_leading_profile hP hv _).1 hPT
  rcases j with _ | j
  · rw [hV₁]
    exact HasTrialJointJets.const 0
  · obtain ⟨A, hA, H⟩ := hV (j + 2) (by omega) hji
    exact ⟨_, by positivity, (H.toTrialMixedJets.to_jointJets hA).of_le
      (hProfileOrder i (j + 2) hi hiN (by omega) hji)⟩

/-- A backward gap of seventy orders covers two profile derivatives and,
after an inverse loss of sixty, three graph derivatives for earlier phases. -/
theorem trial_residual_order_gaps (N M i : ℕ) (hi : i ≤ N) :
    (∀ j < i, M + 70 * (N - i) + 2 ≤ M + 70 * (N - j)) ∧
    (∀ j < i - 1, M + 70 * (N - i) + 3 ≤ M + 70 * (N - (j + 1)) - 60) := by
  constructor <;> intro j hj <;> omega

end TrialFormalData

end NLW
