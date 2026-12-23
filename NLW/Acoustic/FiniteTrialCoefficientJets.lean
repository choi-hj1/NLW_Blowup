module

public import NLW.Acoustic.FiniteNonlinearGalerkin

import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedTorusContinuation
import all NLW.Radial.OuterAverage
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Spatial coefficient words of the finite acoustic trial system -/

public section

namespace NLW

open Set Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal NNReal

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter

/-- The spatial flow of a torus or scaled spherical generator. -/
@[expose] noncomputable def finiteTrialFlow (J : ℝ) (j : L) (s : ℝ) (x : X) : X :=
  torusSphereTransform (shiftedAcousticTangentialPhase j s)
    (shiftedAcousticTangentialRotation J j s) x

@[simp] private theorem finiteTrialFlow_zero (J : ℝ) (j : L) (x : X) :
    finiteTrialFlow J j 0 x = x := by
  cases j <;> simp [finiteTrialFlow, shiftedAcousticTangentialPhase,
    shiftedAcousticTangentialRotation, torusSphereTransform, sphereMap, outerPhaseShift_zero]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial rotation and translation words on vector-valued sections. -/
@[expose] noncomputable def finiteTrialWord (J : ℝ) : List L → (X → E) → X → E
  | [], u => u
  | j :: w, u => fun x => deriv (fun s => finiteTrialWord J w u (finiteTrialFlow J j s x)) 0

/-- Scalar words agree with the representative words of the trial system. -/
theorem finiteTrialWord_eq_representativeWord (J : ℝ) (w : List L) (u : X → ℝ) :
    finiteTrialWord J w u = shiftedAcousticRepresentativeWord J w u := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [finiteTrialWord, shiftedAcousticRepresentativeWord, ih, finiteTrialFlow]

private structure ChainTerm where
  arity : ℕ
  word : Fin arity → List L

private def ChainTerm.order (t : ChainTerm) : ℕ := ∑ i, (t.word i).length

private def ChainTerm.extend (j : L) (t : ChainTerm) : ChainTerm :=
  ⟨t.arity + 1, Fin.cons [j] t.word⟩

private def ChainTerm.update (j : L) (t : ChainTerm) (i : Fin t.arity) : ChainTerm :=
  ⟨t.arity, Function.update t.word i (j :: t.word i)⟩

private noncomputable def chainTerms : List L → List ChainTerm
  | [] => [⟨0, Fin.elim0⟩]
  | j :: w => (chainTerms w).flatMap fun t =>
      t.extend j :: (Finset.univ.toList.map (t.update j))

private theorem chainTerm_order (w : List L) {t : ChainTerm} (ht : t ∈ chainTerms w) :
    t.order = w.length ∧ ∀ i, 0 < (t.word i).length := by
  classical
  induction w generalizing t with
  | nil =>
    simp only [chainTerms, List.mem_singleton] at ht
    subst t
    exact ⟨by simp [ChainTerm.order], fun i => i.elim0⟩
  | cons j w ih =>
    simp only [chainTerms, List.mem_flatMap, List.mem_cons, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and] at ht
    obtain ⟨r, hr, rfl | ⟨i, rfl⟩⟩ := ht
    · obtain ⟨he, hp⟩ := ih hr
      refine ⟨?_, ?_⟩
      · change (∑ i : Fin (r.arity + 1), (Fin.cons (α := fun _ => List L) [j] r.word i).length) = w.length + 1
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, List.length_singleton]
        change 1 + r.order = w.length + 1
        omega
      · change ∀ i : Fin (r.arity + 1), 0 < (Fin.cons (α := fun _ => List L) [j] r.word i).length
        exact Fin.cases (by simp) (fun i => by simpa only [Fin.cons_succ] using hp i)
    · obtain ⟨he, hp⟩ := ih hr
      have hsum := Finset.sum_erase_add Finset.univ (fun k => (r.word k).length)
        (Finset.mem_univ i)
      refine ⟨?_, ?_⟩
      · unfold ChainTerm.order at he ⊢
        change (∑ k : Fin r.arity, (Function.update r.word i (j :: r.word i) k).length) =
          (j :: w).length
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
        rw [Function.update_self, List.length_cons, List.length_cons, ← he, ← hsum]
        have hrest : ∑ k ∈ Finset.univ.erase i,
            (Function.update r.word i (j :: r.word i) k).length =
            ∑ k ∈ Finset.univ.erase i, (r.word k).length :=
          Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest, Nat.add_assoc]
      · change ∀ k : Fin r.arity, 0 < (Function.update r.word i (j :: r.word i) k).length
        intro k
        by_cases hk : k = i
        · subst k
          simp
        · rw [Function.update_of_ne hk]
          exact hp k

private noncomputable def ChainTerm.eval (J : ℝ) (f : E → F) (u : X → E)
    (t : ChainTerm) (x : X) : F :=
  iteratedFDeriv ℝ t.arity f (u x) (fun i => finiteTrialWord J (t.word i) u x)

private theorem hasDerivAt_chainTerm (J : ℝ) (j : L) (f : E → F) (u : X → E)
    (t : ChainTerm) (x : X) (hf : ContDiffAt ℝ ∞ f (u x))
    (hu : HasDerivAt (fun s => u (finiteTrialFlow J j s x)) (finiteTrialWord J [j] u x) 0)
    (hv : ∀ i, HasDerivAt (fun s => finiteTrialWord J (t.word i) u (finiteTrialFlow J j s x))
      (finiteTrialWord J (j :: t.word i) u x) 0) :
    HasDerivAt (fun s => t.eval J f u (finiteTrialFlow J j s x))
      ((t.extend j).eval J f u x + ∑ i, (t.update j i).eval J f u x) 0 := by
  classical
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ t.arity f) (u x) :=
    (hf.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hu (congrArg u (finiteTrialFlow_zero J j x).symm)
  have h := (hc.hasFDerivAt.continuousMultilinearMap_apply
    (fun i => (hv i).hasFDerivAt)).hasDerivAt
  have h' : HasDerivAt (fun s => t.eval J f u (finiteTrialFlow J j s x))
      ((fderiv ℝ (iteratedFDeriv ℝ t.arity f) (u x) (finiteTrialWord J [j] u x))
        (fun i => finiteTrialWord J (t.word i) u x) +
        ∑ i, iteratedFDeriv ℝ t.arity f (u x)
          (Function.update (fun k => finiteTrialWord J (t.word k) u x) i
            (finiteTrialWord J (j :: t.word i) u x))) 0 := by
    simpa [ChainTerm.eval, Function.comp_def] using h
  apply h'.congr_deriv
  simp only [ChainTerm.extend, ChainTerm.eval]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ = iteratedFDeriv ℝ t.arity f (u x)
    (fun k => finiteTrialWord J (Function.update t.word i (j :: t.word i) k) u x)
  congr 1
  funext k
  by_cases hk : k = i
  · subst k
    simp
  · simp [Function.update_of_ne hk]

private theorem hasDerivAt_listSum {T : Type*} (ts : List T)
    (a : T → ℝ → F) (a' : T → F)
    (ha : ∀ t ∈ ts, HasDerivAt (a t) (a' t) 0) :
    HasDerivAt (fun s => (ts.map fun t => a t s).sum) (ts.map a').sum 0 := by
  induction ts with
  | nil => simpa only [List.map_nil, List.sum_nil] using hasDerivAt_const 0 (0 : F)
  | cons t ts ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (ha t List.mem_cons_self).fun_add (ih fun r hr => ha r (List.mem_cons_of_mem _ hr))

omit [NormedSpace ℝ F] in
private theorem sum_flatMap_eq {T : Type*} (ts : List T) (g : T → List F) :
    (ts.flatMap g).sum = (ts.map fun t => (g t).sum).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem chain_expansion (J : ℝ) (f : E → F) (u : X → E) (w : List L)
    (hf : ∀ x, ContDiffAt ℝ ∞ f (u x))
    (hu : ∀ (v : List L) (j : L) (x : X), v.length < w.length →
      DifferentiableAt ℝ (fun s => finiteTrialWord J v u (finiteTrialFlow J j s x)) 0) :
    ∀ x, finiteTrialWord J w (f ∘ u) x =
      ((chainTerms w).map fun t => t.eval J f u x).sum := by
  classical
  induction w with
  | nil =>
    intro x
    simp [finiteTrialWord, chainTerms, ChainTerm.eval, iteratedFDeriv_zero_apply]
  | cons j w ih =>
    intro x
    have hw := ih (fun v k y hv => hu v k y (by simp only [List.length_cons]; omega))
    have hterm (t : ChainTerm) (ht : t ∈ chainTerms w) :
        HasDerivAt (fun s => t.eval J f u (finiteTrialFlow J j s x))
          ((t.extend j).eval J f u x + ∑ i, (t.update j i).eval J f u x) 0 := by
      apply hasDerivAt_chainTerm J j f u t x (hf x)
      · exact (hu [] j x (by simp)).hasDerivAt
      · intro i
        have hi : (t.word i).length ≤ w.length := by
          rw [← (chainTerm_order w ht).1, ChainTerm.order]
          exact Finset.single_le_sum (fun k _ => Nat.zero_le (t.word k).length) (Finset.mem_univ i)
        exact (hu (t.word i) j x (by simp only [List.length_cons]; omega)).hasDerivAt
    have hd := hasDerivAt_listSum (chainTerms w)
      (fun t s => t.eval J f u (finiteTrialFlow J j s x))
      (fun t => (t.extend j).eval J f u x + ∑ i, (t.update j i).eval J f u x) hterm
    rw [finiteTrialWord]
    simp only [hw, hd.deriv, chainTerms, List.map_flatMap, sum_flatMap_eq,
      List.map_cons, List.sum_cons]
    congr 1
    apply List.map_congr_left
    intro t _
    congr 1
    simpa only [List.map_map, Function.comp_def, Finset.sum, Finset.toList] using (Multiset.sum_map_toList (Finset.univ : Finset (Fin t.arity)).val
      (fun i => (t.update j i).eval J f u x)).symm

private theorem ChainTerm.word_length_le (t : ChainTerm) (i : Fin t.arity) :
    (t.word i).length ≤ t.order :=
  Finset.single_le_sum (fun k _ => Nat.zero_le (t.word k).length) (Finset.mem_univ i)

private theorem ChainTerm.arity_le (t : ChainTerm) (ht : ∀ i, 0 < (t.word i).length) :
    t.arity ≤ t.order := by
  simpa [ChainTerm.order] using
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t.arity)))
      (f := fun _ => (1 : ℕ)) (g := fun i => (t.word i).length) fun i _ => ht i)

private theorem ChainTerm.eval_continuous (J : ℝ) (f : E → F) (u : X → E)
    (t : ChainTerm) (hf : ∀ x, ContDiffAt ℝ ∞ f (u x)) (hu : Continuous u)
    (hw : ∀ i, Continuous (finiteTrialWord J (t.word i) u)) :
    Continuous (t.eval J f u) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ha : ContinuousAt (fun y => iteratedFDeriv ℝ t.arity f (u y)) x :=
    ((hf x).continuousAt_iteratedFDeriv (k := t.arity) (by simp)).comp hu.continuousAt
  exact continuous_eval.continuousAt.comp
    (ha.prodMk (continuousAt_pi.mpr fun i => (hw i).continuousAt))

private theorem ChainTerm.eLpNorm_eval_le (J : ℝ) (f : E → F) (u : X → E)
    (t : ChainTerm) {m low : ℕ} (ht : t.order ≤ m) (hlow : m < 2 * (low + 1))
    (htpos : ∀ i, 0 < (t.word i).length) {C B : ℝ} (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hbound : ∀ x, ‖iteratedFDeriv ℝ t.arity f (u x)‖ ≤ C)
    (hc : Continuous (t.eval J f u)) (hcw : ∀ i, Continuous (finiteTrialWord J (t.word i) u))
    {M : ℝ≥0∞}
    (h₂ : ∀ i, eLpNorm (finiteTrialWord J (t.word i) u) 2 outerTransverseMeasure ≤ M)
    (hSup : ∀ i, (t.word i).length ≤ low → ∀ x, ‖finiteTrialWord J (t.word i) u x‖ ≤ B) :
    eLpNorm (t.eval J f u) 2 outerTransverseMeasure ≤
      ENNReal.ofReal (C * B ^ m) * max 1 M := by
  classical
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have harity := (t.arity_le htpos).trans ht
  let A := C * B ^ m
  have hA : 0 ≤ A := mul_nonneg hC (pow_nonneg hB0 _)
  by_cases hall : ∀ i, (t.word i).length ≤ low
  · have hpoint (x : X) : ‖t.eval J f u x‖ ≤ A := by
      apply ((iteratedFDeriv ℝ t.arity f (u x)).le_opNorm_mul_pow_of_le
        ((pi_norm_le_iff_of_nonneg hB0).mpr fun i => hSup i (hall i) x)).trans
      exact mul_le_mul (hbound x) (pow_le_pow_right₀ hB harity) (pow_nonneg hB0 _) hC
    have hmono := eLpNorm_mono_ae_real (p := 2) hc.aestronglyMeasurable
      (ae_of_all outerTransverseMeasure hpoint)
    calc
      _ ≤ eLpNorm (fun _ : X => A) 2 outerTransverseMeasure := hmono
      _ = ENNReal.ofReal A := by rw [eLpNorm_const' _ (by norm_num) (by simp), measure_univ,
          ENNReal.one_rpow, mul_one, Real.eNorm_of_nonneg hA]
      _ ≤ _ := by
        conv_lhs => rw [← mul_one (ENNReal.ofReal A)]
        gcongr
        exact le_max_left 1 M
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hi' := lt_of_not_ge hi
    have hother (k : Fin t.arity) (hk : k ∈ Finset.univ.erase i) :
        (t.word k).length ≤ low := by
      have hsum := Finset.sum_erase_add Finset.univ (fun k => (t.word k).length)
        (Finset.mem_univ i)
      have hk' := Finset.single_le_sum (fun k _ => Nat.zero_le (t.word k).length) hk
      change _ + _ = t.order at hsum
      omega
    have hpoint (x : X) :
        ‖t.eval J f u x‖ ≤ A * ‖finiteTrialWord J (t.word i) u x‖ := by
      let d (k : Fin t.arity) := ‖finiteTrialWord J (t.word k) u x‖
      have hprod : ∏ k ∈ Finset.univ.erase i, d k ≤ B ^ m := by
        calc
          _ ≤ ∏ _k ∈ Finset.univ.erase i, B :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => hSup k (hother k hk) x
          _ ≤ _ := by
            rw [Finset.prod_const]
            exact pow_le_pow_right₀ hB
              ((Finset.card_le_card (Finset.erase_subset i Finset.univ)).trans
                (by simpa only [Finset.card_univ, Fintype.card_fin] using harity))
      calc
        _ ≤ ‖iteratedFDeriv ℝ t.arity f (u x)‖ * ∏ k, d k :=
          (iteratedFDeriv ℝ t.arity f (u x)).le_opNorm _
        _ = (‖iteratedFDeriv ℝ t.arity f (u x)‖ * ∏ k ∈ Finset.univ.erase i, d k) * d i := by
          rw [← Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i), mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (hbound x) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC)
          (norm_nonneg _)
    calc
      _ ≤ eLpNorm (A • fun x => ‖finiteTrialWord J (t.word i) u x‖) 2 outerTransverseMeasure :=
        eLpNorm_mono_ae_real hc.aestronglyMeasurable (ae_of_all _ hpoint)
      _ = ENNReal.ofReal A * eLpNorm (finiteTrialWord J (t.word i) u) 2 outerTransverseMeasure := by
        rw [eLpNorm_const_smul, eLpNorm_norm, Real.eNorm_of_nonneg hA]
        exact (hcw i).aestronglyMeasurable
      _ ≤ _ := by
        gcongr
        exact (h₂ i).trans (le_max_right 1 M)

omit [NormedSpace ℝ F] in
private theorem eLpNorm_list_sum_le {T : Type*} (ts : List T) (f : T → X → F)
    {D : ℝ≥0∞} (hc : ∀ t ∈ ts, Continuous (f t))
    (hb : ∀ t ∈ ts, eLpNorm (f t) 2 outerTransverseMeasure ≤ D) :
    eLpNorm (fun x => (ts.map fun t => f t x).sum) 2 outerTransverseMeasure ≤ ts.length * D := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    calc
      _ ≤ eLpNorm (f t) 2 outerTransverseMeasure +
          eLpNorm (fun x => (ts.map fun r => f r x).sum) 2 outerTransverseMeasure :=
        eLpNorm_add_le (f := f t) (g := fun x => (ts.map fun r => f r x).sum) (by norm_num)
      _ ≤ D + ts.length * D :=
        add_le_add (hb t List.mem_cons_self)
          (ih (fun r hr => hc r (List.mem_cons_of_mem _ hr))
            (fun r hr => hb r (List.mem_cons_of_mem _ hr)))
      _ = _ := by rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

omit [NormedSpace ℝ F] in
private theorem norm_listSum_le {T : Type*} (ts : List T) (a : T → F) {A : ℝ}
    (ha : ∀ t ∈ ts, ‖a t‖ ≤ A) : ‖(ts.map a).sum‖ ≤ ts.length * A := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    rw [add_comm (ts.length * A) A]
    exact (norm_add_le _ _).trans (add_le_add (ha t List.mem_cons_self)
      (ih fun r hr => ha r (List.mem_cons_of_mem _ hr)))

/-- The mixed bound for a smooth coefficient substitution on a compact point range.
The constant is uniform in the scale and section. Each term uses at most one
state word above the stated supremum threshold. -/
theorem exists_eLpNorm_finiteTrialWord_comp_le
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    {m low : ℕ} (hlow : m < 2 * (low + 1)) (w : List L) (hw : w.length ≤ m)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ≥0, ∀ (J : ℝ) (u : X → E), MapsTo u univ K →
      (∀ v : List L, v.length ≤ m → Continuous (finiteTrialWord J v u)) →
      (∀ (v : List L) (j : L) (x : X), v.length < m →
        DifferentiableAt ℝ (fun s => finiteTrialWord J v u (finiteTrialFlow J j s x)) 0) →
      ∀ M : ℝ≥0∞,
      (∀ v : List L, v.length ≤ m → eLpNorm (finiteTrialWord J v u) 2 outerTransverseMeasure ≤ M) →
      (∀ v : List L, v.length ≤ low → ∀ x, ‖finiteTrialWord J v u x‖ ≤ B) →
      (eLpNorm (finiteTrialWord J w (f ∘ u)) 2 outerTransverseMeasure ≤
        (C : ℝ≥0∞) * max 1 M) ∧
      (w.length ≤ low → ∀ x, ‖finiteTrialWord J w (f ∘ u) x‖ ≤ (C : ℝ)) := by
  classical
  have hcompact (k : ℕ) : ∃ A : ℝ, ∀ p ∈ K, ‖iteratedFDeriv ℝ k f p‖ ≤ A :=
    hK.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hf hU (by simp)).mono hKU)
  choose A hA using hcompact
  let A₀ : ℝ := ∑ k ∈ Finset.range (m + 1), max 0 (A k)
  have ha₀ : 0 ≤ A₀ := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hbound (k : ℕ) (hk : k ≤ m) (p : E) (hp : p ∈ K) :
      ‖iteratedFDeriv ℝ k f p‖ ≤ A₀ :=
    (hA k p hp).trans ((le_max_right 0 (A k)).trans
      (Finset.single_le_sum (fun j _ => le_max_left 0 (A j)) (Finset.mem_range.mpr (by omega))))
  let D : ℝ≥0 := ⟨A₀ * B ^ m, mul_nonneg ha₀ (pow_nonneg (zero_le_one.trans hB) _)⟩
  refine ⟨(chainTerms w).length * D, ?_⟩
  intro J u hu hc hd M h₂ hSup
  have hf' (x : X) : ContDiffAt ℝ ∞ f (u x) :=
    hf.contDiffAt (hU.mem_nhds (hKU (hu (mem_univ x))))
  have hword (v : List L) (j : L) (x : X) (hv : v.length < w.length) :=
    hd v j x (hv.trans_le hw)
  have hex := chain_expansion J f u w hf' hword
  rw [show finiteTrialWord J w (f ∘ u) =
    (fun x => ((chainTerms w).map fun t => t.eval J f u x).sum) from funext hex]
  have hcont (t : ChainTerm) (ht : t ∈ chainTerms w) : Continuous (t.eval J f u) := by
    refine t.eval_continuous J f u hf' (hc [] (Nat.zero_le m)) fun i => hc _ ?_
    exact (t.word_length_le i).trans ((chainTerm_order w ht).1.trans_le hw)
  have hD : ENNReal.ofReal (A₀ * B ^ m) = (D : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal]
    rfl
  constructor
  · calc
      _ ≤ ((chainTerms w).length : ℝ≥0∞) * ((D : ℝ≥0∞) * max 1 M) := by
        apply eLpNorm_list_sum_le _ _ hcont
        intro t ht
        obtain ⟨he, hp⟩ := chainTerm_order w ht
        have ht' := he.trans_le hw
        rw [← hD]
        exact t.eLpNorm_eval_le J f u ht' hlow hp ha₀ hB
          (fun x => hbound t.arity ((t.arity_le hp).trans ht') (u x) (hu (mem_univ x)))
          (hcont t ht) (fun i => hc _ ((t.word_length_le i).trans ht'))
          (fun i => h₂ _ ((t.word_length_le i).trans ht')) (fun i => hSup _)
      _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc]
  · intro hwl x
    push_cast
    apply norm_listSum_le
    intro t ht
    obtain ⟨he, hp⟩ := chainTerm_order w ht
    have htm := he.trans_le hw
    have hta := (t.arity_le hp).trans htm
    have hpi : ‖fun i => finiteTrialWord J (t.word i) u x‖ ≤ B :=
      (pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)).mpr fun i =>
        hSup _ ((t.word_length_le i).trans (he.trans_le hwl)) x
    exact ((iteratedFDeriv ℝ t.arity f (u x)).le_opNorm_mul_pow_of_le hpi).trans
      (mul_le_mul (hbound t.arity hta (u x) (hu (mem_univ x)))
        (pow_le_pow_right₀ hB hta) (pow_nonneg (zero_le_one.trans hB) _) ha₀)


/-- The tuple of mass, flux, lower and source coefficients of the trial system. -/
abbrev FiniteAcousticCoefficientTuple :=
  (Fin 6 → Fin 6 → ℝ) × (Fin 4 → Fin 6 → Fin 6 → ℝ) ×
    (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)

/-- A compact subset of the positive trial tube has a compact range of
substituted point jets contained in the admissible point domain. -/
theorem exists_compact_finiteAcousticTrialPoint_range
    (N : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {background : ℝ → C(X, FiniteAcousticBackground)}
    (hb : ContDiff ℝ ∞ background) {Q : Set (ℝ × shiftedAcousticTrial N)}
    (hQ : IsCompact Q) (hQt : Q ⊆ finiteAcousticPositiveTube N mode hε α ℓ δ γ background) :
    ∃ K : Set FiniteAcousticPoint, IsCompact K ∧
      K ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧
      ∀ q ∈ Q, ∀ x, finiteAcousticTrialPoint N background q x ∈ K := by
  let a (z : (ℝ × shiftedAcousticTrial N) × X) := finiteAcousticTrialPoint N background z.1 z.2
  have ha : Continuous a :=
    continuous_eval.comp (((contDiff_finiteAcousticTrialPoint N hb).continuous.comp continuous_fst).prodMk
      continuous_snd)
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  refine ⟨a '' (Q ×ˢ univ), (hQ.prod isCompact_univ).image ha, ?_, ?_⟩
  · rintro _ ⟨⟨q, x⟩, hq, rfl⟩
    exact (hQt hq.1).1 x
  · exact fun q hq x => ⟨(q, x), ⟨hq, mem_univ x⟩, rfl⟩

/-- On a compact admissible jet range, a smooth product of actual finite
acoustic coefficients has an L² bound through order `m` using the state
L² words through `m` and the state supremum words through `m - 4`.
A smooth map of the coefficient tuple can select any entry or form a finite
product of entries. -/
theorem exists_eLpNorm_finiteAcousticCoefficientWord_le
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    {G : FiniteAcousticCoefficientTuple → F} (hG : ContDiff ℝ ∞ G)
    {m : ℕ} (hm : 7 ≤ m) (w : List L) (hw : w.length ≤ m)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ≥0, ∀ (J : ℝ) (u : X → FiniteAcousticPoint), MapsTo u univ K →
      (∀ v : List L, v.length ≤ m → Continuous (finiteTrialWord J v u)) →
      (∀ (v : List L) (j : L) (x : X), v.length < m →
        DifferentiableAt ℝ (fun s => finiteTrialWord J v u (finiteTrialFlow J j s x)) 0) →
      ∀ M : ℝ≥0∞,
      (∀ v : List L, v.length ≤ m → eLpNorm (finiteTrialWord J v u) 2 outerTransverseMeasure ≤ M) →
      (∀ v : List L, v.length ≤ m - 4 → ∀ x, ‖finiteTrialWord J v u x‖ ≤ B) →
      (eLpNorm (finiteTrialWord J w (G ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘ u))
        2 outerTransverseMeasure ≤ (C : ℝ≥0∞) * max 1 M) ∧
      (w.length ≤ m - 4 → ∀ x,
        ‖finiteTrialWord J w (G ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘ u) x‖ ≤
          (C : ℝ)) := by
  exact exists_eLpNorm_finiteTrialWord_comp_le
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) hK hKU
    (hG.comp_contDiffOn (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ))
    (low := m - 4) (by omega) w hw hB

/-- The word of a lifted finite trial array is the lift of the same word
in the finite Galerkin generators. -/
theorem finiteTrialWord_arrayLift (N : ℕ) (J : ℝ) (w : List L)
    (z : shiftedAcousticTrial N) (x : X) :
    finiteTrialWord J w (shiftedAcousticTrialArrayLift N z) x =
      shiftedAcousticTrialArrayLift N
        (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w z) x := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    rw [finiteTrialWord]
    simp only [ih]
    apply HasDerivAt.deriv
    apply hasDerivAt_pi.mpr
    intro i
    exact (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_shiftedAcousticTrialLift N J j
        (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w z) i)

/-- The reconstructed point word splits into the prescribed background word
and the lift of the word in the finite trial state. -/
theorem finiteTrialWord_trialPoint (N : ℕ) (J : ℝ) (w : List L)
    (background : ℝ → C(X, FiniteAcousticBackground)) (q : ℝ × shiftedAcousticTrial N)
    (hb : ∀ (v : List L) (j : L) (x : X), v.length < w.length →
      DifferentiableAt ℝ (fun s => finiteTrialWord J v (background q.1)
        (finiteTrialFlow J j s x)) 0) (x : X) :
    finiteTrialWord J w (finiteAcousticTrialPoint N background q) x =
      (finiteTrialWord J w (background q.1) x,
        shiftedAcousticTrialArrayLift N
          (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w q.2) x) := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    have htail (v : List L) (k : L) (y : X) (hv : v.length < w.length) :=
      hb v k y (by simp only [List.length_cons]; omega)
    rw [finiteTrialWord]
    simp only [ih htail]
    apply HasDerivAt.deriv
    apply HasDerivAt.prodMk
    · exact (hb w j x (by simp)).hasDerivAt
    · apply hasDerivAt_pi.mpr
      intro i
      exact (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_shiftedAcousticTrialLift N J j
          (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w q.2) i)

/-- Uniform coefficient-product bounds for actual trial states in a compact
subset of the positive tube. Only the prescribed background needs separate
spatial regularity hypotheses. The derivative bounds are on the reconstructed
point words, which split by `finiteTrialWord_trialPoint`. -/
theorem exists_finiteAcousticTrialCoefficientWord_bounds
    (N : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {background : ℝ → C(X, FiniteAcousticBackground)} (hb : ContDiff ℝ ∞ background)
    {Q : Set (ℝ × shiftedAcousticTrial N)} (hQ : IsCompact Q)
    (hQt : Q ⊆ finiteAcousticPositiveTube N mode hε α ℓ δ γ background)
    {G : FiniteAcousticCoefficientTuple → F} (hG : ContDiff ℝ ∞ G)
    {m : ℕ} (hm : 7 ≤ m) (w : List L) (hw : w.length ≤ m) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ≥0, ∀ (J : ℝ) (q : ℝ × shiftedAcousticTrial N), q ∈ Q →
      (∀ v : List L, v.length ≤ m → Continuous (finiteTrialWord J v (background q.1))) →
      (∀ (v : List L) (j : L) (x : X), v.length < m →
        DifferentiableAt ℝ (fun s => finiteTrialWord J v (background q.1)
          (finiteTrialFlow J j s x)) 0) →
      ∀ M : ℝ≥0∞,
      let u : X → FiniteAcousticPoint := finiteAcousticTrialPoint N background q
      let a : X → F := G ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘ u
      (∀ v : List L, v.length ≤ m → eLpNorm (finiteTrialWord J v u) 2 outerTransverseMeasure ≤ M) →
      (∀ v : List L, v.length ≤ m - 4 → ∀ x, ‖finiteTrialWord J v u x‖ ≤ B) →
      (eLpNorm (finiteTrialWord J w a) 2 outerTransverseMeasure ≤ (C : ℝ≥0∞) * max 1 M) ∧
      (w.length ≤ m - 4 → ∀ x, ‖finiteTrialWord J w a x‖ ≤ (C : ℝ)) := by
  obtain ⟨K, hK, hKU, hqK⟩ :=
    exists_compact_finiteAcousticTrialPoint_range N mode hε α ℓ δ γ hb hQ hQt
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_finiteAcousticCoefficientWord_le mode hε α ℓ δ γ hK hKU hG hm w hw hB
  refine ⟨C, ?_⟩
  intro J q hq hbc hbd M
  dsimp only
  let u : X → FiniteAcousticPoint := finiteAcousticTrialPoint N background q
  have hsplit (v : List L) (hv : v.length ≤ m) (x : X) :=
    finiteTrialWord_trialPoint N J v background q
      (fun r j x hr => hbd r j x (hr.trans_le hv)) x
  apply hC J u (fun x _ => hqK q hq x) _ _ M
  · intro v hv
    rw [show finiteTrialWord J v u = _ from funext (hsplit v hv)]
    exact (hbc v hv).prodMk
      (shiftedAcousticTrialArrayLift N
        (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) v q.2)).continuous
  · intro v j x hv
    have ha : HasDerivAt
        (fun s => shiftedAcousticTrialArrayLift N
          (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) v q.2)
          (finiteTrialFlow J j s x))
        (shiftedAcousticTrialArrayLift N
          (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) (j :: v) q.2) x) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      exact (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_shiftedAcousticTrialLift N J j
          (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) v q.2) i)
    simpa only [u, hsplit v hv.le] using (hbd v j x hv).prodMk ha.differentiableAt

end NLW
