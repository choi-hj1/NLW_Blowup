module

public import NLW.Angular.OutgoingDifference
public import NLW.Angular.InwardTraceMixed
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cauchy jets at the outgoing initial graph

The velocity and gradient differences are compared with the transition layer.
The induction uses `ε ∂ᵣ` after dividing the differences by `ε ^ (j + 1)`
and `ε ^ (j + 3)`, respectively. Each step uses one spare tangential order.
-/

public section

open scoped ContDiff

namespace NLW

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Cauchy jet word uses `none` for the normal direction and `some v` for
the tangential direction `v`. The head acts on the derivative of the tail. -/
@[expose] def outgoingJetWord (δ : ℝ) (w : List (Option E)) (f : ℝ × E → ℝ) :
    ℝ × E → ℝ :=
  inwardTraceWord (w.map fun o => o.elim (δ, 0) (fun v => (0, v))) f

/-- Uniform bounds on Cauchy jets of bounded normal and total orders, on the
indicated slices. The directions allowed in the tangential slots can vary
with the member of the family. -/
@[expose] def OutgoingJetBound (δ t : I → ℝ) (S V : I → Set E) (n N : ℕ)
    (f : I → ℝ × E → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a x, x ∈ S a → ∀ w : List (Option E),
    w.length ≤ N → w.countP Option.isNone ≤ n →
    (∀ v, some v ∈ w → v ∈ V a) → |outgoingJetWord (δ a) w (f a) (t a, x)| ≤ C

private abbrev D (v : ℝ × E) (f : ℝ × E → ℝ) := inwardTraceDirectional v f

private theorem word_cons (δ : ℝ) (o : Option E) (w : List (Option E)) (f : ℝ × E → ℝ) :
    outgoingJetWord δ (o :: w) f =
      D (o.elim (δ, 0) (fun v => (0, v))) (outgoingJetWord δ w f) := rfl

private theorem word_cons_right (δ : ℝ) (o : Option E) (w : List (Option E))
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) :
    outgoingJetWord δ (o :: w) f =
      outgoingJetWord δ w (D (o.elim (δ, 0) (fun v => (0, v))) f) :=
  (inwardTraceWord_directional _ _ hf).symm

private theorem word_smooth {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (δ : ℝ)
    (w : List (Option E)) : ContDiff ℝ ∞ (outgoingJetWord δ w f) :=
  contDiff_inwardTraceWord hf _

private theorem direction_add (v : ℝ × E) {f g : ℝ × E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    D v (fun q => f q + g q) = fun q => D v f q + D v g q := by
  funext q
  exact congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L v)
    ((hf.differentiable (by simp) q).hasFDerivAt.add
      (hg.differentiable (by simp) q).hasFDerivAt).fderiv

private theorem direction_mul (v : ℝ × E) {f g : ℝ × E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    D v (fun q => f q * g q) = fun q => D v f q * g q + f q * D v g q := by
  funext q
  have h := congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L v)
    ((hf.differentiable (by simp) q).hasFDerivAt.mul
      (hg.differentiable (by simp) q).hasFDerivAt).fderiv
  change fderiv ℝ (f * g) q v = _
  simpa only [D, inwardTraceDirectional, add_apply,
    smul_apply, smul_eq_mul, mul_comm, add_comm] using h

private theorem word_add (δ : ℝ) (w : List (Option E)) {f g : ℝ × E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    outgoingJetWord δ w (fun q => f q + g q) =
      fun q => outgoingJetWord δ w f q + outgoingJetWord δ w g q := by
  induction w with
  | nil => rfl
  | cons o w ih =>
    simp only [word_cons, ih]
    exact direction_add _ (word_smooth hf δ w) (word_smooth hg δ w)

private theorem word_const_mul (δ : ℝ) (w : List (Option E)) (c : ℝ)
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) :
    outgoingJetWord δ w (fun q => c * f q) = fun q => c * outgoingJetWord δ w f q := by
  induction w with
  | nil => rfl
  | cons o w ih =>
    rw [word_cons, ih, word_cons]
    funext q
    simp only [D, inwardTraceDirectional, fderiv_const_mul
      ((word_smooth hf δ w).differentiable (by simp) q), smul_apply,
      smul_eq_mul]

private theorem word_const (δ : ℝ) (w : List (Option E)) (c : ℝ) (q : ℝ × E) :
    |outgoingJetWord δ w (fun _ => c) q| ≤ |c| := by
  cases w with
  | nil => exact le_rfl
  | cons o w =>
    have hz (w : List (Option E)) (c : ℝ) :
        outgoingJetWord δ w (fun _ => c) = fun _ => if w.isEmpty then c else 0 := by
      induction w with
      | nil => rfl
      | cons v w ih =>
        rw [word_cons, ih]
        funext q
        simp [D, inwardTraceDirectional]
    rw [hz]
    simpa only [List.isEmpty_cons, Bool.false_eq_true, ite_false, abs_zero] using abs_nonneg c

private theorem word_mul_estimate (δ : ℝ) (w : List (Option E)) (q : ℝ × E)
    {f g : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hfA : ∀ u, u.Sublist w → |outgoingJetWord δ u f q| ≤ A)
    (hgB : ∀ u, u.Sublist w → u.length < w.length → |outgoingJetWord δ u g q| ≤ B) :
    |outgoingJetWord δ w (fun p => f p * g p) q - f q * outgoingJetWord δ w g q| ≤
      (2 ^ w.length - 1) * A * B := by
  induction w generalizing f g with
  | nil => simp [outgoingJetWord, inwardTraceWord]
  | cons o w ih =>
    let v : ℝ × E := o.elim (δ, 0) (fun y => (0, y))
    have hfd := contDiff_inwardTraceDirectional hf v
    have hgd := contDiff_inwardTraceDirectional hg v
    have h1 := ih hfd hg
      (fun u hu => by rw [← word_cons_right δ o u hf]; exact hfA _ (hu.cons_cons o))
      (fun u hu hl => hgB u (hu.cons o) (by simp only [List.length_cons]; omega))
    have h2 := ih hf hgd (fun u hu => hfA u (hu.cons o))
      (fun u hu hl => by
        rw [← word_cons_right δ o u hg]
        exact hgB _ (hu.cons_cons o) (by simp only [List.length_cons]; omega))
    have h3 : |D v f q * outgoingJetWord δ w g q| ≤ A * B := by
      rw [abs_mul]
      exact mul_le_mul (hfA [o] ((List.nil_sublist w).cons_cons o))
        (hgB w (List.Sublist.cons _ (List.Sublist.refl _)) (by simp)) (abs_nonneg _) hA
    rw [word_cons_right δ o w (hf.mul hg), direction_mul _ hf hg,
      word_add _ _ (hfd.mul hg) (hf.mul hgd), word_cons_right δ o w hg]
    calc
      _ = |(outgoingJetWord δ w (fun p => D v f p * g p) q -
          D v f q * outgoingJetWord δ w g q) + D v f q * outgoingJetWord δ w g q +
          (outgoingJetWord δ w (fun p => f p * D v g p) q -
            f q * outgoingJetWord δ w (D v g) q)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))
      _ ≤ _ := add_le_add (add_le_add h1 h3) h2
      _ = _ := by rw [List.length_cons, pow_succ]; ring

variable {δ t : I → ℝ} {S V : I → Set E} {n N : ℕ}
  {f g : I → ℝ × E → ℝ}

private theorem OutgoingJetBound.mono (hf : OutgoingJetBound δ t S V n N f)
    {m M : ℕ} (hm : m ≤ n) (hM : M ≤ N) : OutgoingJetBound δ t S V m M f := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun a x hx w hw hn hv => hf a x hx w (hw.trans hM) (hn.trans hm) hv⟩

private theorem OutgoingJetBound.add (hf : OutgoingJetBound δ t S V n N f)
    (hg : OutgoingJetBound δ t S V n N g)
    (hfs : ∀ a, ContDiff ℝ ∞ (f a)) (hgs : ∀ a, ContDiff ℝ ∞ (g a)) :
    OutgoingJetBound δ t S V n N (fun a q => f a q + g a q) := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨A + B, add_nonneg hA hB, fun a x hx w hw hn hv => ?_⟩
  rw [word_add _ _ (hfs a) (hgs a)]
  exact (abs_add_le ..).trans (add_le_add (hf a x hx w hw hn hv) (hg a x hx w hw hn hv))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem subword_count {u w : List (Option E)} (h : u.Sublist w) :
    u.countP Option.isNone ≤ w.countP Option.isNone := h.countP_le

private theorem OutgoingJetBound.mul (hf : OutgoingJetBound δ t S V n N f)
    (hg : OutgoingJetBound δ t S V n N g)
    (hfs : ∀ a, ContDiff ℝ ∞ (f a)) (hgs : ∀ a, ContDiff ℝ ∞ (g a)) :
    OutgoingJetBound δ t S V n N (fun a q => f a q * g a q) := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨2 ^ N * A * B, by positivity, fun a x hx w hw hn hv => ?_⟩
  have hf' (u) (hu : u.Sublist w) := hf a x hx u (hu.length_le.trans hw)
    ((subword_count hu).trans hn) (fun v he => hv v (hu.subset he))
  have hg' (u) (hu : u.Sublist w) := hg a x hx u (hu.length_le.trans hw)
    ((subword_count hu).trans hn) (fun v he => hv v (hu.subset he))
  have htop : |f a (t a, x) * outgoingJetWord (δ a) w (g a) (t a, x)| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul (hf' [] (List.nil_sublist _)) (hg' w (List.Sublist.refl _)) (abs_nonneg _) hA
  have he := word_mul_estimate (δ a) w (t a, x) (hfs a) (hgs a) hA hB hf'
    (fun u hu _ => hg' u hu)
  let z := outgoingJetWord (δ a) w (fun q => f a q * g a q) (t a, x)
  let y := f a (t a, x) * outgoingJetWord (δ a) w (g a) (t a, x)
  change |z| ≤ _
  calc
    |z| = |z - y + y| := by rw [sub_add_cancel]
    _ ≤ (2 ^ w.length - 1) * A * B + A * B := (abs_add_le ..).trans (add_le_add he htop)
    _ = 2 ^ w.length * A * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) hA) hB

private theorem OutgoingJetBound.const {c : I → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ a, |c a| ≤ C) : OutgoingJetBound δ t S V n N (fun a _ => c a) :=
  ⟨C, hC, fun a _x _ _w _ _ _ => (word_const _ _ _ _).trans (hc a)⟩

private theorem OutgoingJetBound.direction (hf : OutgoingJetBound δ t S V n (N + 1) f)
    (hfs : ∀ a, ContDiff ℝ ∞ (f a)) {v : I → E} (hv : ∀ a, v a ∈ V a) :
    OutgoingJetBound δ t S V n N (fun a => D (0, v a) (f a)) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun a x hx w hw hn hwV => ?_⟩
  change |outgoingJetWord (δ a) w (D (0, v a) (f a)) (t a, x)| ≤ C
  have he : outgoingJetWord (δ a) (some (v a) :: w) (f a) =
      outgoingJetWord (δ a) w (D (0, v a) (f a)) :=
    word_cons_right (δ a) (some (v a)) w (hfs a)
  rw [← he]
  apply hf a x hx (some (v a) :: w) (by simpa using hw) (by simpa using hn)
  intro y hy
  rcases List.mem_cons.mp hy with he | he
  · exact Option.some.inj he ▸ hv a
  · exact hwV y he

private theorem word_eventuallyEq (δ : ℝ) (w : List (Option E))
    {f g : ℝ × E → ℝ} {q : ℝ × E} (h : f =ᶠ[nhds q] g) :
    outgoingJetWord δ w f =ᶠ[nhds q] outgoingJetWord δ w g := by
  induction w with
  | nil => exact h
  | cons o w ih =>
    exact ih.fderiv.mono (fun _ he => congrArg (fun L : (ℝ × E) →L[ℝ] ℝ =>
      L (o.elim (δ, 0) (fun v => (0, v)))) he)

private theorem OutgoingJetBound.congr (hf : OutgoingJetBound δ t S V n N f)
    (he : ∀ a x, x ∈ S a → f a =ᶠ[nhds (t a, x)] g a) :
    OutgoingJetBound δ t S V n N g := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun a x hx w hw hn hv => ?_⟩
  rw [← (word_eventuallyEq (δ a) w (he a x hx)).eq_of_nhds]
  exact hf a x hx w hw hn hv

private theorem word_eventuallyEqWithin (δ : ℝ) (w : List (Option E))
    {f g : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {q : ℝ × E} {U : Set (ℝ × E)} (hU : UniqueDiffOn ℝ U)
    (h : f =ᶠ[nhdsWithin q U] g) :
    outgoingJetWord δ w f =ᶠ[nhdsWithin q U] outgoingJetWord δ w g := by
  induction w with
  | nil => exact h
  | cons o w ih =>
    filter_upwards [ih.fderivWithin (𝕜 := ℝ), self_mem_nhdsWithin] with y he hy
    rw [((word_smooth hf δ w).differentiable (by simp) y).fderivWithin (hU y hy),
      ((word_smooth hg δ w).differentiable (by simp) y).fderivWithin (hU y hy)] at he
    exact congrArg (fun L : (ℝ × E) →L[ℝ] ℝ =>
      L (o.elim (δ, 0) (fun v => (0, v)))) he

private theorem OutgoingJetBound.congr_right (hf : OutgoingJetBound δ t S V n N f)
    (hfs : ∀ i, ContDiff ℝ ∞ (f i)) (hgs : ∀ i, ContDiff ℝ ∞ (g i))
    (he : ∀ i x, x ∈ S i →
      f i =ᶠ[nhdsWithin (t i, x) (Set.Ici (t i) ×ˢ Set.univ)] g i) :
    OutgoingJetBound δ t S V n N g := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun i x hx w hw hn hv => ?_⟩
  rw [← (word_eventuallyEqWithin (δ i) w (hfs i) (hgs i)
    ((uniqueDiffOn_Ici (t i)).prod uniqueDiffOn_univ) (he i x hx)).eq_of_nhdsWithin
    ⟨le_rfl, Set.mem_univ _⟩]
  exact hf i x hx w hw hn hv

private theorem OutgoingJetBound.of_mul (hf : OutgoingJetBound δ t S V n N f)
    (hfg : OutgoingJetBound δ t S V n N (fun a q => f a q * g a q))
    (hfs : ∀ a, ContDiff ℝ ∞ (f a)) (hgs : ∀ a, ContDiff ℝ ∞ (g a))
    {b : ℝ} (hb : 0 < b) (hlower : ∀ a x, x ∈ S a → b ≤ |f a (t a, x)|) :
    OutgoingJetBound δ t S V n N g := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨C, hC, hfg⟩ := hfg
  have recBound (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a x, x ∈ S a →
      ∀ w : List (Option E), w.length ≤ k → w.length ≤ N → w.countP Option.isNone ≤ n →
      (∀ v, some v ∈ w → v ∈ V a) → |outgoingJetWord (δ a) w (g a) (t a, x)| ≤ B := by
    induction k with
    | zero =>
      refine ⟨C / b, div_nonneg hC hb.le, fun a x hx w hw _ _ _ => ?_⟩
      have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      subst w
      change |g a (t a, x)| ≤ C / b
      rw [le_div_iff₀ hb, mul_comm]
      refine (mul_le_mul_of_nonneg_right (hlower a x hx) (abs_nonneg _)).trans ?_
      rw [← abs_mul]
      exact hfg a x hx [] (by simp) (by simp) (by simp)
    | succ k ih =>
      obtain ⟨B, hB, ih⟩ := ih
      have hp : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
      refine ⟨(C + (2 ^ N - 1) * A * B) / b,
        div_nonneg (add_nonneg hC (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) hA) hB)) hb.le,
        fun a x hx w hk hw hn hv => ?_⟩
      have hrem := word_mul_estimate (δ a) w (t a, x) (hfs a) (hgs a) hA hB
        (fun u hu => hf a x hx u (hu.length_le.trans hw) ((subword_count hu).trans hn)
          (fun v he => hv v (hu.subset he)))
        (fun u hu hlu => ih a x hx u (by omega) (hu.length_le.trans hw)
          ((subword_count hu).trans hn) (fun v he => hv v (hu.subset he)))
      rw [le_div_iff₀ hb, mul_comm]
      refine (mul_le_mul_of_nonneg_right (hlower a x hx) (abs_nonneg _)).trans ?_
      rw [← abs_mul]
      let z := outgoingJetWord (δ a) w (fun q => f a q * g a q) (t a, x)
      let y := f a (t a, x) * outgoingJetWord (δ a) w (g a) (t a, x)
      change |y| ≤ _
      calc
        |y| = |z - (z - y)| := by rw [sub_sub_cancel]
        _ ≤ |z| + |z - y| := abs_sub _ _
        _ ≤ C + (2 ^ w.length - 1) * A * B := add_le_add (hfg a x hx w hw hn hv) hrem
        _ ≤ _ := add_le_add (le_refl C) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (sub_le_sub_right (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hw) 1) hA) hB)
  obtain ⟨B, hB, h⟩ := recBound N
  exact ⟨B, hB, fun a x hx w hw => h a x hx w hw hw⟩

private theorem word_zeroTrace (δ t₀ : ℝ) (w : List (Option E)) {x : E}
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hw : w.countP Option.isNone = 0) (hz : (fun y => f (t₀, y)) =ᶠ[nhds x] fun _ => 0) :
    outgoingJetWord δ w f (t₀, x) = 0 := by
  let v : Option E → E := fun o => o.getD 0
  have hmap : (w.map v).map (ContinuousLinearMap.inr ℝ ℝ E) =
      w.map (fun o => o.elim (δ, 0) (fun y => (0, y))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro o ho
    cases o with
    | none => exact False.elim ((List.countP_eq_zero.mp hw) _ ho (by simp))
    | some y => rfl
  have hslice (y : E) : HasFDerivAt (fun y : E => (t₀, y))
      (ContinuousLinearMap.inr ℝ ℝ E) y :=
    (hasFDerivAt_const t₀ y).prodMk (hasFDerivAt_id y)
  unfold outgoingJetWord
  rw [← hmap]
  have hc := congrFun (inwardTraceWord_comp (w.map v) hslice hf) x
  simp only [Function.comp_apply] at hc
  rw [← hc]
  have he (l : List E) : inwardTraceWord l (fun y => f (t₀, y)) =ᶠ[nhds x] fun _ => 0 := by
    induction l with
    | nil => exact hz
    | cons v l ih =>
      exact ih.fderiv.mono (fun y h => (congrArg (fun L : E →L[ℝ] ℝ => L v) h).trans
        ((congrArg (fun L : E →L[ℝ] ℝ => L v)
          (fderiv_const_apply (𝕜 := ℝ) (x := y) (0 : ℝ))).trans (zero_apply _)))
  exact (he (w.map v)).eq_of_nhds

private theorem word_peel_normal (δ : ℝ) (left right : List (Option E))
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) :
    outgoingJetWord δ (left ++ none :: right) f =
      outgoingJetWord δ (left ++ right) (D (δ, 0) f) := by
  induction left with
  | nil => exact word_cons_right δ none right hf
  | cons o l ih => simp only [List.cons_append, word_cons, ih]

private theorem OutgoingJetBound.of_normal (hfs : ∀ a, ContDiff ℝ ∞ (f a))
    (hz : ∀ a x, x ∈ S a → (fun y => f a (t a, y)) =ᶠ[nhds x] fun _ => 0)
    (hnormal : OutgoingJetBound δ t S V n N (fun a => D (δ a, 0) (f a))) :
    OutgoingJetBound δ t S V (n + 1) (N + 1) f := by
  obtain ⟨C, hC, h⟩ := hnormal
  refine ⟨C, hC, fun a x hx w hw hn hv => ?_⟩
  by_cases hh : none ∈ w
  · obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hh
    rw [word_peel_normal _ _ _ (hfs a)]
    apply h a x hx (l ++ r)
    · simp only [List.length_append, List.length_cons] at hw ⊢
      omega
    · simp only [List.countP_append, List.countP_cons, Option.isNone_none, ite_true] at hn ⊢
      omega
    · intro v he
      exact hv v (List.mem_append.mpr ((List.mem_append.mp he).imp id (List.mem_cons_of_mem none)))
  · have he : w.countP Option.isNone = 0 := List.countP_eq_zero.mpr (fun o ho => by
      cases o with
      | none => exact False.elim (hh ho)
      | some v => simp)
    rw [word_zeroTrace _ _ _ (hfs a) he (hz a x hx), abs_zero]
    exact hC

private theorem OutgoingJetBound.zero_normal (hfs : ∀ a, ContDiff ℝ ∞ (f a))
    (hz : ∀ a x, x ∈ S a → (fun y => f a (t a, y)) =ᶠ[nhds x] fun _ => 0) :
    OutgoingJetBound δ t S V 0 N f := by
  refine ⟨0, le_rfl, fun a x hx w _ hn _ => ?_⟩
  rw [word_zeroTrace _ _ _ (hfs a) (Nat.eq_zero_of_le_zero hn) (hz a x hx), abs_zero]

private theorem direction_smooth {v : ℝ × E} {f₀ : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f₀) :
    ContDiff ℝ ∞ (D v f₀) :=
  contDiff_inwardTraceDirectional hf v

private theorem normalized_cauchy_jets
    {u p₁ p₂ a c₁ c₂ c₃ c₄ c₅ c₆ F d : I → ℝ × E → ℝ}
    {v₀ v₁ v₂ : I → E} {m l : ℕ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hp₁ : ∀ i, ContDiff ℝ ∞ (p₁ i))
    (hp₂ : ∀ i, ContDiff ℝ ∞ (p₂ i)) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hc₁ : ∀ i, ContDiff ℝ ∞ (c₁ i)) (hc₂ : ∀ i, ContDiff ℝ ∞ (c₂ i))
    (hc₃ : ∀ i, ContDiff ℝ ∞ (c₃ i)) (hc₄ : ∀ i, ContDiff ℝ ∞ (c₄ i))
    (hc₅ : ∀ i, ContDiff ℝ ∞ (c₅ i)) (hc₆ : ∀ i, ContDiff ℝ ∞ (c₆ i))
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hz : ∀ i x, x ∈ S i → (fun y => u i (t i, y)) =ᶠ[nhds x] fun _ => 0)
    (hz₁ : ∀ i x, x ∈ S i → (fun y => p₁ i (t i, y)) =ᶠ[nhds x] fun _ => 0)
    (hz₂ : ∀ i x, x ∈ S i → (fun y => p₂ i (t i, y)) =ᶠ[nhds x] fun _ => 0)
    (hv₀ : ∀ i, v₀ i ∈ V i) (hv₁ : ∀ i, v₁ i ∈ V i) (hv₂ : ∀ i, v₂ i ∈ V i)
    {b : ℝ} (hb : 0 < b) (hlo : ∀ i x, x ∈ S i → b ≤ |a i (t i, x)|)
    (haB : ∀ k N, k < m → N ≤ m + l - 1 → OutgoingJetBound δ t S V k (N + 1) u →
      OutgoingJetBound δ t S V k N a)
    (hB₁ : ∀ k N, k < m → N ≤ m + l - 1 → OutgoingJetBound δ t S V k (N + 1) u →
      OutgoingJetBound δ t S V k N c₁)
    (hB₂ : ∀ k N, k < m → N ≤ m + l - 1 → OutgoingJetBound δ t S V k (N + 1) u →
      OutgoingJetBound δ t S V k N c₂)
    (hB₃ : ∀ k N, k < m → N ≤ m + l - 1 → OutgoingJetBound δ t S V k (N + 1) u →
      OutgoingJetBound δ t S V k N c₃)
    (hB₄ : ∀ k N, k < m → N ≤ m + l - 1 → OutgoingJetBound δ t S V k (N + 1) u →
      OutgoingJetBound δ t S V k N c₄)
    (hB₅ : ∀ k N, k < m → N ≤ m + l - 1 → OutgoingJetBound δ t S V k (N + 1) u →
      OutgoingJetBound δ t S V k N c₅)
    (hB₆ : ∀ k N, k < m → N ≤ m + l - 1 → OutgoingJetBound δ t S V k (N + 1) u →
      OutgoingJetBound δ t S V k N c₆)
    (hFB : ∀ k N, k < m → N ≤ m + l - 1 → OutgoingJetBound δ t S V k (N + 1) u →
      OutgoingJetBound δ t S V k N F)
    (hdB : OutgoingJetBound δ t S V m (m + l) d)
    (hvel : ∀ i x, x ∈ S i →
      (fun q => F i q + c₁ i q * D (0, v₀ i) (u i) q +
        c₂ i q * D (0, v₁ i) (u i) q + c₃ i q * D (0, v₂ i) (u i) q +
        c₄ i q * D (0, v₁ i) (p₁ i) q + c₅ i q * D (0, v₂ i) (p₂ i) q + c₆ i q * u i q)
        =ᶠ[nhdsWithin (t i, x) (Set.Ici (t i) ×ˢ Set.univ)]
          fun q => a i q * D (δ i, 0) (u i) q)
    (hgrad₁ : ∀ i x, x ∈ S i → D (0, v₁ i) (fun q => d i q * u i q)
      =ᶠ[nhds (t i, x)] D (δ i, 0) (p₁ i))
    (hgrad₂ : ∀ i x, x ∈ S i → D (0, v₂ i) (fun q => d i q * u i q)
      =ᶠ[nhds (t i, x)] D (δ i, 0) (p₂ i)) :
    OutgoingJetBound δ t S V m (m + l) u ∧
      OutgoingJetBound δ t S V m (m + l) p₁ ∧ OutgoingJetBound δ t S V m (m + l) p₂ := by
  have step (k : ℕ) (hk : k ≤ m) :
      OutgoingJetBound δ t S V k (m + l) u ∧
      OutgoingJetBound δ t S V k (m + l) p₁ ∧ OutgoingJetBound δ t S V k (m + l) p₂ := by
    induction k with
    | zero =>
      exact ⟨OutgoingJetBound.zero_normal hu hz, OutgoingJetBound.zero_normal hp₁ hz₁,
        OutgoingJetBound.zero_normal hp₂ hz₂⟩
    | succ k ih =>
      obtain ⟨bu, bp₁, bp₂⟩ := ih (by omega)
      let N := m + l - 1
      have hN : N + 1 = m + l := by dsimp [N]; omega
      have bu' : OutgoingJetBound δ t S V k (N + 1) u := hN ▸ bu
      have bp₁' : OutgoingJetBound δ t S V k (N + 1) p₁ := hN ▸ bp₁
      have bp₂' : OutgoingJetBound δ t S V k (N + 1) p₂ := hN ▸ bp₂
      have hd' : OutgoingJetBound δ t S V k (N + 1) (fun i q => d i q * u i q) :=
        (hdB.mono (by omega) hN.le).mul bu' hd hu
      have hP₁ := (hd'.direction (fun i => (hd i).mul (hu i)) hv₁).congr hgrad₁
      have hP₂ := (hd'.direction (fun i => (hd i).mul (hu i)) hv₂).congr hgrad₂
      have hkm : k < m := by omega
      have h₁ := (hB₁ k N hkm le_rfl bu').mul (bu'.direction hu hv₀) hc₁
        (fun i => direction_smooth (hu i))
      have h₂ := (hB₂ k N hkm le_rfl bu').mul (bu'.direction hu hv₁) hc₂
        (fun i => direction_smooth (hu i))
      have h₃ := (hB₃ k N hkm le_rfl bu').mul (bu'.direction hu hv₂) hc₃
        (fun i => direction_smooth (hu i))
      have h₄ := (hB₄ k N hkm le_rfl bu').mul (bp₁'.direction hp₁ hv₁) hc₄
        (fun i => direction_smooth (hp₁ i))
      have h₅ := (hB₅ k N hkm le_rfl bu').mul (bp₂'.direction hp₂ hv₂) hc₅
        (fun i => direction_smooth (hp₂ i))
      have h₆ := (hB₆ k N hkm le_rfl bu').mul (bu'.mono le_rfl (Nat.le_succ _)) hc₆ hu
      have s₁ i := (hc₁ i).mul (direction_smooth (v := (0, v₀ i)) (hu i))
      have s₂ i := (hc₂ i).mul (direction_smooth (v := (0, v₁ i)) (hu i))
      have s₃ i := (hc₃ i).mul (direction_smooth (v := (0, v₂ i)) (hu i))
      have s₄ i := (hc₄ i).mul (direction_smooth (v := (0, v₁ i)) (hp₁ i))
      have s₅ i := (hc₅ i).mul (direction_smooth (v := (0, v₂ i)) (hp₂ i))
      have hsum₁ := (hFB k N hkm le_rfl bu').add h₁ hF s₁
      have hsum₂ := hsum₁.add h₂ (fun i => (hF i).add (s₁ i)) s₂
      have hsum₃ := hsum₂.add h₃ (fun i => ((hF i).add (s₁ i)).add (s₂ i)) s₃
      have hsum₄ := hsum₃.add h₄ (fun i => (((hF i).add (s₁ i)).add (s₂ i)).add (s₃ i)) s₄
      have hsum₅ := hsum₄.add h₅
        (fun i => ((((hF i).add (s₁ i)).add (s₂ i)).add (s₃ i)).add (s₄ i)) s₅
      have hsum₆ := hsum₅.add h₆
        (fun i => (((((hF i).add (s₁ i)).add (s₂ i)).add (s₃ i)).add (s₄ i)).add (s₅ i))
        (fun i => (hc₆ i).mul (hu i))
      have hUsmooth i := direction_smooth (v := (δ i, 0)) (hu i)
      have hsumSmooth i := ((((((hF i).add (s₁ i)).add (s₂ i)).add (s₃ i)).add (s₄ i)).add
        (s₅ i)).add ((hc₆ i).mul (hu i))
      have hproduct := hsum₆.congr_right hsumSmooth (fun i => (ha i).mul (hUsmooth i)) hvel
      have hU := (haB k N hkm le_rfl bu').of_mul hproduct ha hUsmooth hb hlo
      rw [← hN]
      exact ⟨OutgoingJetBound.of_normal hu hz hU, OutgoingJetBound.of_normal hp₁ hz₁ hP₁,
        OutgoingJetBound.of_normal hp₂ hz₂ hP₂⟩
  exact step m le_rfl

/-- Graph, exact fields, and comparison fields for the outgoing Cauchy calculation. -/
structure OutgoingInitialGraph (E : Type*) where
  graph : ℝ × E → ℝ
  potential : ℝ × E → ℝ
  velocity : ℝ × E → ℝ
  layerPotential : ℝ × E → ℝ
  layerVelocity : ℝ × E → ℝ
  lowerOrder : ℝ × E → ℝ
  fast : E
  angular₁ : E
  angular₂ : E

namespace OutgoingInitialGraph

variable (g : OutgoingInitialGraph E)

/-- The layer velocity pulled back to the moving graph. -/
@[expose] def layerTrace (q : ℝ × E) : ℝ := g.layerVelocity (g.graph q, q.2)

/-- The vertical derivative of the layer velocity pulled back to the moving graph. -/
@[expose] def layerRadial (q : ℝ × E) : ℝ :=
  inwardTraceDirectional (1, 0) g.layerVelocity (g.graph q, q.2)

/-- The negative graph time derivative. -/
@[expose] def speed (q : ℝ × E) : ℝ := -inwardTraceDirectional (1, 0) g.graph q

/-- The graph slope in a tangential direction, divided by `ε²`. -/
@[expose] def slope (ε : ℝ) (v : E) (q : ℝ × E) : ℝ :=
  inwardTraceDirectional (0, v) g.graph q / ε ^ 2

/-- The graph angular Laplacian divided by `ε²`. -/
@[expose] def curvature (ε : ℝ) (q : ℝ × E) : ℝ :=
  (inwardTraceDirectional (0, g.angular₁)
    (inwardTraceDirectional (0, g.angular₁) g.graph) q +
  inwardTraceDirectional (0, g.angular₂)
    (inwardTraceDirectional (0, g.angular₂) g.graph) q) / ε ^ 2

/-- The normalized layer time coefficient multiplied by the layer velocity.
This polynomial expression in the trace avoids dividing by the layer velocity. -/
@[expose] def layerTimeMass (ε : ℝ) (q : ℝ × E) : ℝ :=
  (1 - g.layerTrace q * (g.graph q - inwardTraceDirectional (0, g.fast) g.graph q / ε +
    planarNormSq (inwardTraceDirectional (0, g.angular₁) g.graph q,
      inwardTraceDirectional (0, g.angular₂) g.graph q) / (4 * ε ^ 2))) / ε ^ 2

/-- The true time coefficient of the velocity equation before rescaling time. -/
@[expose] def timeCoeff (ε : ℝ) (q : ℝ × E) : ℝ :=
  outgoingTimeCoeff ε (g.graph q) (g.velocity (g.graph q, q.2))
    (inwardTraceDirectional (0, g.fast) g.graph q)
    (inwardTraceDirectional (0, g.angular₁) g.graph q,
      inwardTraceDirectional (0, g.angular₂) g.graph q)

/-- The layer residual of the flat equation, pulled back to the graph. -/
@[expose] def layerResidual (ε : ℝ) (q : ℝ × E) : ℝ :=
  flatGraphResidual ε (g.graph q) (g.layerTrace q) (g.layerRadial q) (g.lowerOrder q)
    (inwardTraceDirectional (0, g.fast) g.layerVelocity (g.graph q, q.2))
    (graphSecond g.layerPotential (g.graph q, q.2) (0, g.angular₁) +
      graphSecond g.layerPotential (g.graph q, q.2) (0, g.angular₂))

/-- The exact flat residual on the same graph. -/
@[expose] def residual (ε : ℝ) (q : ℝ × E) : ℝ :=
  flatGraphResidual ε (g.graph q) (g.velocity (g.graph q, q.2))
    (inwardTraceDirectional (1, 0) g.velocity (g.graph q, q.2)) (g.lowerOrder q)
    (inwardTraceDirectional (0, g.fast) g.velocity (g.graph q, q.2))
    (graphSecond g.potential (g.graph q, q.2) (0, g.angular₁) +
      graphSecond g.potential (g.graph q, q.2) (0, g.angular₂))

/-- The exact minus layer velocity on the graph. -/
@[expose] def velocityDifference : ℝ × E → ℝ :=
  outgoingGraphDifference g.graph g.velocity g.layerVelocity

/-- A component of the scaled angular gradient of the exact minus layer potential. -/
@[expose] def gradientDifference (ε : ℝ) (v : E) (q : ℝ × E) : ℝ :=
  outgoingGradient ε (outgoingGraphDifference g.graph g.potential g.layerPotential) q.1 q.2 v

private theorem space_slice {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) (x v : E) :
    fderiv ℝ (fun y => f (s, y)) x v = D (0, v) f (s, x) := by
  have h := ((hf.differentiable (by simp) (s, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) h

private theorem time_slice {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) (x : E) :
    HasDerivAt (fun t => f (t, x)) (D (1, 0) f (s, x)) s :=
  (hf.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))

private theorem space_second_slice {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) (x v : E) :
    graphSecond (fun y => f (s, y)) x v = D (0, v) (D (0, v) f) (s, x) := by
  unfold graphSecond
  rw [show (fun y => fderiv ℝ (fun z => f (s, z)) y v) =
    (fun y => D (0, v) f (s, y)) from funext fun y => space_slice hf s y v]
  exact space_slice (direction_smooth hf) s x v

private theorem direction_scale (δ : ℝ) (f : ℝ × E → ℝ) (q : ℝ × E) :
    D (δ, 0) f q = δ * D (1, 0) f q := by
  unfold D inwardTraceDirectional
  rw [show ((δ, 0) : ℝ × E) = δ • ((1, 0) : ℝ × E) by simp, map_smul, smul_eq_mul]

private theorem smooth_trace {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g.graph) : ContDiff ℝ ∞ (fun q => f (g.graph q, q.2)) :=
  hf.comp (hg.prodMk contDiff_snd)

private theorem smooth_difference (hg : ContDiff ℝ ∞ g.graph)
    {f f' : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') :
    ContDiff ℝ ∞ (outgoingGraphDifference g.graph f f') :=
  (g.smooth_trace hf hg).sub (g.smooth_trace hf' hg)

private theorem gradient_eq_direction (hg : ContDiff ℝ ∞ g.graph)
    (hG : ContDiff ℝ ∞ g.potential) (hL : ContDiff ℝ ∞ g.layerPotential)
    (ε : ℝ) (v : E) :
    g.gradientDifference ε v = fun q =>
      D (0, v) (outgoingGraphDifference g.graph g.potential g.layerPotential) q / ε := by
  funext q
  exact congrArg (fun z : ℝ => z / ε) (space_slice (g.smooth_difference hg hG hL) q.1 q.2 v)

private theorem smooth_gradient (hg : ContDiff ℝ ∞ g.graph)
    (hG : ContDiff ℝ ∞ g.potential) (hL : ContDiff ℝ ∞ g.layerPotential)
    (ε : ℝ) (v : E) : ContDiff ℝ ∞ (g.gradientDifference ε v) := by
  rw [g.gradient_eq_direction hg hG hL]
  exact (direction_smooth (g.smooth_difference hg hG hL)).div_const ε

private theorem time_mass_eq (ε : ℝ) (q : ℝ × E)
    (hε : ε ≠ 0) (hL : g.layerTrace q ≠ 0) (hR : g.velocity (g.graph q, q.2) ≠ 0) :
    g.layerTimeMass ε q * g.velocity (g.graph q, q.2) - g.velocityDifference q / ε ^ 2 =
      g.timeCoeff ε q / ε ^ 2 * (g.layerTrace q * g.velocity (g.graph q, q.2)) := by
  let R := g.velocity (g.graph q, q.2)
  let L := g.layerTrace q
  let U := g.velocityDifference q
  let yB : ℝ × ℝ := (D (0, g.angular₁) g.graph q, D (0, g.angular₂) g.graph q)
  have he : R = L + U := by
    change R = L + (R - L)
    ring
  have hsub := outgoing_time_coeff_sub (ε := ε) (B := g.graph q)
    (d0B := D (0, g.fast) g.graph q) (w := U) yB hL (he ▸ hR)
  rw [← he] at hsub
  change L ≠ 0 at hL
  change R ≠ 0 at hR
  change outgoingTimeCoeff ε (g.graph q) R (D (0, g.fast) g.graph q) yB =
    outgoingTimeCoeff ε (g.graph q) L (D (0, g.fast) g.graph q) yB - U / (L * R) at hsub
  have hb : g.layerTimeMass ε q =
      outgoingTimeCoeff ε (g.graph q) L (D (0, g.fast) g.graph q) yB / ε ^ 2 * L := by
    unfold layerTimeMass outgoingTimeCoeff graphTilt
    change (1 - L * (g.graph q - D (0, g.fast) g.graph q / ε +
      planarNormSq yB / (4 * ε ^ 2))) / ε ^ 2 = _ * L
    field_simp
    ring
  change g.layerTimeMass ε q * R - U / ε ^ 2 =
    outgoingTimeCoeff ε (g.graph q) R (D (0, g.fast) g.graph q) yB / ε ^ 2 * (L * R)
  rw [hb, hsub]
  field_simp

private theorem direction_div_apply (v : ℝ × E) (c : ℝ)
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ × E) :
    D v (fun q => f q / c) q = D v f q / c := by
  change fderiv ℝ (fun q => f q / c) q v = _
  rw [show (fun q => f q / c) = (fun q => c⁻¹ * f q) by simp only [div_eq_inv_mul],
    fderiv_const_mul (hf.differentiable (by simp) q), smul_apply, smul_eq_mul]
  exact (div_eq_inv_mul _ _).symm

private theorem velocity_equation (ε : ℝ)
    (hB : ContDiff ℝ ∞ g.graph) (hG : ContDiff ℝ ∞ g.potential)
    (hGL : ContDiff ℝ ∞ g.layerPotential) (hR : ContDiff ℝ ∞ g.velocity)
    (hRL : ContDiff ℝ ∞ g.layerVelocity)
    (hv : ∀ p, g.velocity p = 2 * D (1, 0) g.potential p)
    (hvL : ∀ p, g.layerVelocity p = 2 * D (1, 0) g.layerPotential p)
    {q : ℝ × E} (hε : ε ≠ 0) (hL : g.layerTrace q ≠ 0)
    (hV : g.velocity (g.graph q, q.2) ≠ 0) (hflat : g.residual ε q = 0) :
    g.timeCoeff ε q * D (1, 0) g.velocityDifference q +
      g.speed q * (D (0, g.fast) g.velocityDifference q / ε -
        (g.slope ε g.angular₁ q * D (0, g.angular₁) g.velocityDifference q +
          g.slope ε g.angular₂ q * D (0, g.angular₂) g.velocityDifference q) / 2) +
      g.speed q / (2 * ε) * (D (0, g.angular₁) (g.gradientDifference ε g.angular₁) q +
        D (0, g.angular₂) (g.gradientDifference ε g.angular₂) q) +
      outgoingReaction ε (g.speed q) (g.curvature ε q * ε ^ 2) (g.layerTrace q)
        (g.velocity (g.graph q, q.2)) (g.layerRadial q) * g.velocityDifference q =
      -g.speed q * g.layerResidual ε q := by
  rcases q with ⟨s, x⟩
  have hUT := g.smooth_difference hB hR hRL
  have hBS : ContDiff ℝ ∞ (fun y => g.graph (s, y)) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  have hh := flat_graph_outgoing_difference (hG.of_le (by simp)) (hGL.of_le (by simp))
    (hR.of_le (by simp)) (hRL.of_le (by simp)) hv hvL
    (g.lowerOrder (s, x)) x g.fast g.angular₁ g.angular₂ (dB := g.speed (s, x)) (hBS.of_le (by simp))
    (by simpa only [speed, neg_neg] using time_slice hB s x)
    hε hV hL hflat
  dsimp only at hh
  rw [(time_slice hUT s x).deriv] at hh
  simp only [space_slice hB, space_slice hUT, space_second_slice hB] at hh
  have hP (v w : E) :
      fderiv ℝ (fun y => outgoingGradient ε
        (outgoingGraphDifference g.graph g.potential g.layerPotential) s y v) x w =
        D (0, w) (g.gradientDifference ε v) (s, x) :=
    space_slice (g.smooth_gradient hB hG hGL ε v) s x w
  rw [hP, hP] at hh
  unfold slope curvature
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hε)]
  convert hh using 1
  · simp only [timeCoeff, velocityDifference, layerTrace, layerRadial, planarDot, D,
      inwardTraceDirectional]
    field_simp
  · rfl

private theorem gradient_equation (ε : ℝ)
    (hB : ContDiff ℝ ∞ g.graph) (hG : ContDiff ℝ ∞ g.potential)
    (hGL : ContDiff ℝ ∞ g.layerPotential) (hR : ContDiff ℝ ∞ g.velocity)
    (hRL : ContDiff ℝ ∞ g.layerVelocity)
    (hv : ∀ p, g.velocity p = 2 * D (1, 0) g.potential p)
    (hvL : ∀ p, g.layerVelocity p = 2 * D (1, 0) g.layerPotential p)
    (q : ℝ × E) (v : E) :
    D (1, 0) (g.gradientDifference ε v) q =
      -D (0, v) (fun q => g.speed q * g.velocityDifference q) q / (2 * ε) := by
  rcases q with ⟨s, x⟩
  have hp := hasDerivAt_outgoing_graph_gradient (ε := ε) (hB.of_le (by simp)) (hG.of_le (by simp))
    (hGL.of_le (by simp)) (dB := fun y => g.speed (s, y))
    (fun y => by simpa only [speed, neg_neg] using time_slice hB s y) hv hvL x v
  have hds : ContDiff ℝ ∞ g.speed := (direction_smooth hB).neg
  exact ((time_slice (g.smooth_gradient hB hG hGL ε v) s x).unique hp).trans
    (congrArg (fun z : ℝ => -z / (2 * ε))
      (space_slice (hds.mul (g.smooth_difference hB hR hRL)) s x v))

/-- Identical velocity traces force the first normal derivative of each scaled
gradient difference to vanish on the initial section. -/
theorem gradient_normal_zero_of_trace (ε : ℝ) (hε : ε ≠ 0)
    (hB : ContDiff ℝ ∞ g.graph) (hG : ContDiff ℝ ∞ g.potential)
    (hGL : ContDiff ℝ ∞ g.layerPotential) (hR : ContDiff ℝ ∞ g.velocity)
    (hRL : ContDiff ℝ ∞ g.layerVelocity)
    (hv : ∀ p, g.velocity p = 2 * inwardTraceDirectional (1, 0) g.potential p)
    (hvL : ∀ p, g.layerVelocity p = 2 * inwardTraceDirectional (1, 0) g.layerPotential p)
    {s₀ : ℝ} {x : E} (v : E)
    (htrace : (fun y => g.velocityDifference (s₀, y)) =ᶠ[nhds x] fun _ => 0) :
    HasDerivAt (fun r => g.gradientDifference ε v (ε ^ 2 * r, x)) 0 (s₀ / ε ^ 2) := by
  have hprod : ContDiff ℝ ∞ (fun q => g.speed q * g.velocityDifference q) :=
    (direction_smooth hB).neg.mul (g.smooth_difference hB hR hRL)
  have hz : D (0, v) (fun q => g.speed q * g.velocityDifference q) (s₀, x) = 0 := by
    rw [← space_slice hprod s₀ x v]
    have heq : (fun y => g.speed (s₀, y) * g.velocityDifference (s₀, y)) =ᶠ[nhds x]
        fun _ => 0 :=
      htrace.mono (fun y hy => by simp only [hy, mul_zero])
    rw [heq.fderiv_eq, fderiv_const_apply, zero_apply]
  have h := g.gradient_equation ε hB hG hGL hR hRL hv hvL (s₀, x) v
  rw [hz, neg_zero, zero_div] at h
  have ht := time_slice (g.smooth_gradient hB hG hGL ε v) s₀ x
  rw [h] at ht
  have hx : ε ^ 2 * (s₀ / ε ^ 2) = s₀ := mul_div_cancel₀ _ (pow_ne_zero _ hε)
  have hc : HasDerivAt (fun r : ℝ => ε ^ 2 * r) (ε ^ 2) (s₀ / ε ^ 2) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (s₀ / ε ^ 2)).const_mul (ε ^ 2)
  have hres := (show HasDerivAt (fun t => g.gradientDifference ε v (t, x)) 0
    (ε ^ 2 * (s₀ / ε ^ 2)) by rwa [hx]).comp (s₀ / ε ^ 2) hc
  simpa only [Function.comp_def, zero_mul] using hres

private theorem normalized_velocity_equation (ε : ℝ) (j : ℕ)
    (hB : ContDiff ℝ ∞ g.graph) (hG : ContDiff ℝ ∞ g.potential)
    (hGL : ContDiff ℝ ∞ g.layerPotential) (hR : ContDiff ℝ ∞ g.velocity)
    (hRL : ContDiff ℝ ∞ g.layerVelocity)
    (hv : ∀ p, g.velocity p = 2 * D (1, 0) g.potential p)
    (hvL : ∀ p, g.layerVelocity p = 2 * D (1, 0) g.layerPotential p)
    {q : ℝ × E} (hε : ε ≠ 0) (hL : g.layerTrace q ≠ 0)
    (hV : g.velocity (g.graph q, q.2) ≠ 0) (hflat : g.residual ε q = 0) :
    let σ := ε ^ (j + 1)
    let u := fun q => g.velocityDifference q / σ
    let p := fun v q => g.gradientDifference ε v q / (ε ^ 2 * σ)
    let R := g.velocity (g.graph q, q.2)
    let M := g.layerTrace q * R * g.speed q
    let a := g.layerTimeMass ε q * R - (σ / ε ^ 2) * u q
    (-M * (g.layerResidual ε q / ε ^ j) + (-M) * D (0, g.fast) u q +
        (M * (ε / 2) * g.slope ε g.angular₁ q) * D (0, g.angular₁) u q +
        (M * (ε / 2) * g.slope ε g.angular₂ q) * D (0, g.angular₂) u q +
        (M * (-(ε ^ 2 / 2))) * D (0, g.angular₁) (p g.angular₁) q +
        (M * (-(ε ^ 2 / 2))) * D (0, g.angular₂) (p g.angular₂) q +
        (M * (ε / 4) * g.curvature ε q + (-ε) * g.speed q * g.layerRadial q) * u q =
      a * D (ε ^ 3, 0) u q) := by
  intro σ u p R M a
  have hσ : σ ≠ 0 := pow_ne_zero _ hε
  have hu : ContDiff ℝ ∞ g.velocityDifference := g.smooth_difference hB hR hRL
  have hP v := g.smooth_gradient hB hG hGL ε v
  have hm := g.time_mass_eq ε q hε hL hV
  have ha : a = g.timeCoeff ε q / ε ^ 2 * (g.layerTrace q * R) := by
    rw [← hm]
    dsimp only [a, u]
    congr 1
    field_simp
  have hcore := g.velocity_equation ε hB hG hGL hR hRL hv hvL hε hL hV hflat
  rw [ha, direction_scale]
  dsimp only [u, p]
  simp only [direction_div_apply _ _ hu, direction_div_apply _ _ (hP _)]
  apply sub_eq_zero.mp
  calc
    _ = -(ε / σ) * (g.layerTrace q * R) *
        ((g.timeCoeff ε q * D (1, 0) g.velocityDifference q +
          g.speed q * (D (0, g.fast) g.velocityDifference q / ε -
            (g.slope ε g.angular₁ q * D (0, g.angular₁) g.velocityDifference q +
              g.slope ε g.angular₂ q * D (0, g.angular₂) g.velocityDifference q) / 2) +
          g.speed q / (2 * ε) *
            (D (0, g.angular₁) (g.gradientDifference ε g.angular₁) q +
              D (0, g.angular₂) (g.gradientDifference ε g.angular₂) q) +
          outgoingReaction ε (g.speed q) (g.curvature ε q * ε ^ 2) (g.layerTrace q)
            R (g.layerRadial q) * g.velocityDifference q) -
          (-g.speed q * g.layerResidual ε q)) := by
      unfold outgoingReaction
      dsimp only [M]
      rw [show σ = ε ^ j * ε from pow_succ _ _]
      change R ≠ 0 at hV
      field_simp [hε, hL, hV]
      ring
    _ = 0 := by
      rw [show R = g.velocity (g.graph q, q.2) from rfl, hcore, sub_self, mul_zero]

end OutgoingInitialGraph

private theorem word_scale_normal (δ c : ℝ) (w : List (Option E))
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) :
    outgoingJetWord (c * δ) w f = fun q => c ^ w.countP Option.isNone * outgoingJetWord δ w f q := by
  induction w with
  | nil => funext q; simp [outgoingJetWord, inwardTraceWord]
  | cons o w ih =>
    rw [word_cons, word_cons, ih]
    have hmul (v : ℝ × E) :
        D v (fun q => c ^ w.countP Option.isNone * outgoingJetWord δ w f q) =
          fun q => c ^ w.countP Option.isNone * D v (outgoingJetWord δ w f) q := by
      funext q
      unfold D inwardTraceDirectional
      rw [fderiv_const_mul ((word_smooth hf δ w).differentiable (by simp) q),
        smul_apply, smul_eq_mul]
    rw [hmul]
    funext q
    cases o with
    | some v => simp
    | none =>
      simp only [Option.elim_none, List.countP_cons, Option.isNone_none, ite_true]
      rw [OutgoingInitialGraph.direction_scale (c * δ) _ q,
        OutgoingInitialGraph.direction_scale δ _ q, pow_succ]
      ring

private theorem word_rescale_graph (ε : ℝ) (w : List (Option E))
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : E) :
    outgoingJetWord 1 w (fun q => f (ε ^ 2 * q.1, q.2)) (r, x) =
      outgoingJetWord (ε ^ 2) w f (ε ^ 2 * r, x) := by
  let A := ((ε ^ 2) • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)
  have hA (q : ℝ × E) : A q = (ε ^ 2 * q.1, q.2) := rfl
  have he (o : Option E) : A (o.elim (1, 0) (fun v => (0, v))) =
      o.elim (ε ^ 2, 0) (fun v => (0, v)) := by cases o <;> simp [hA]
  unfold outgoingJetWord
  change inwardTraceWord _ (f ∘ A) _ = _
  rw [inwardTraceWord_comp _ (fun _ => A.hasFDerivAt) hf, List.map_map]
  simp only [Function.comp_apply, hA]
  congr 1
  exact List.map_congr_left (fun o _ => he o)

private theorem mixed_bound_of_normalized
    {ε : I → ℝ} {r₀ : ℝ} {f : I → ℝ × E → ℝ} {j m l : ℕ}
    (hε : ∀ i, 0 < ε i) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h : OutgoingJetBound (fun i => ε i ^ 3) (fun i => ε i ^ 2 * r₀) S V m (m + l)
      (fun i q => f i q / ε i ^ j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ S i → ∀ w : List (Option E),
      w.length ≤ m + l → w.countP Option.isNone ≤ min m j →
      (∀ v, some v ∈ w → v ∈ V i) →
      |outgoingJetWord 1 w (fun q => f i (ε i ^ 2 * q.1, q.2)) (r₀, x)| ≤
        C * ε i ^ (j - w.countP Option.isNone) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun i x hx w hw hn hv => ?_⟩
  have hh := h i x hx w hw (hn.trans (min_le_left ..)) hv
  let k := w.countP Option.isNone
  let z := outgoingJetWord (ε i ^ 2) w (f i) (ε i ^ 2 * r₀, x)
  have hs : ε i ^ 3 = ε i * ε i ^ 2 := by ring
  have hk : k ≤ j := hn.trans (min_le_right ..)
  rw [word_rescale_graph _ _ (hf i)]
  change |z| ≤ C * ε i ^ (j - k)
  change |outgoingJetWord (ε i ^ 3) w (fun q => f i q / ε i ^ j)
    (ε i ^ 2 * r₀, x)| ≤ C at hh
  simp only [div_eq_inv_mul] at hh
  rw [word_const_mul _ _ _ (hf i), hs, word_scale_normal _ _ _ (hf i)] at hh
  change |(ε i ^ j)⁻¹ * (ε i ^ k * z)| ≤ C at hh
  rw [abs_mul, abs_inv, abs_of_pos (pow_pos (hε i) _), abs_mul,
    abs_of_pos (pow_pos (hε i) _)] at hh
  have hj : ε i ^ j = ε i ^ k * ε i ^ (j - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hj, mul_inv, mul_assoc, mul_left_comm (ε i ^ k)⁻¹,
    ← mul_assoc (ε i ^ k)⁻¹ (ε i ^ k), inv_mul_cancel₀
    (pow_ne_zero _ (hε i).ne'), one_mul] at hh
  rwa [← div_eq_inv_mul, div_le_iff₀ (pow_pos (hε i) _)] at hh

namespace OutgoingInitialGraph

/-- The initial Cauchy jet estimates with one spare tangential order per normal
step. The layer coefficient bounds concern only the graph and comparison
fields. The exact equation is used on the right of the initial slice. The
scaled layer residual is given by a smooth representative
of its germ along the initial section. -/
theorem outgoing_initial_mixed_jets
    (g : I → OutgoingInitialGraph E) (ε : I → ℝ) (R₀ : ℝ) (S V : I → Set E)
    (m l j : ℕ) (hj : m + 2 < j)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hB : ∀ i, ContDiff ℝ ∞ (g i).graph) (hG : ∀ i, ContDiff ℝ ∞ (g i).potential)
    (hGL : ∀ i, ContDiff ℝ ∞ (g i).layerPotential)
    (hR : ∀ i, ContDiff ℝ ∞ (g i).velocity) (hRL : ∀ i, ContDiff ℝ ∞ (g i).layerVelocity)
    (hv : ∀ i p, (g i).velocity p = 2 * inwardTraceDirectional (1, 0) (g i).potential p)
    (hvL : ∀ i p, (g i).layerVelocity p = 2 * inwardTraceDirectional (1, 0) (g i).layerPotential p)
    (hv₀ : ∀ i, (g i).fast ∈ V i) (hv₁ : ∀ i, (g i).angular₁ ∈ V i)
    (hv₂ : ∀ i, (g i).angular₂ ∈ V i)
    {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hF₀ : ∀ i x, x ∈ S i → (g i).residual (ε i)
      =ᶠ[nhdsWithin (ε i ^ 2 * R₀, x) (Set.Ici (ε i ^ 2 * R₀) ×ˢ Set.univ)] fun _ => 0)
    (hL₀ : ∀ i x, x ∈ S i → b₀ ≤ (g i).layerTrace (ε i ^ 2 * R₀, x))
    (hA₀ : ∀ i x, x ∈ S i → a₀ ≤ (g i).timeCoeff (ε i) (ε i ^ 2 * R₀, x) / ε i ^ 2)
    (hU₀ : ∀ i x, x ∈ S i →
      (fun y => (g i).velocityDifference (ε i ^ 2 * R₀, y)) =ᶠ[nhds x] fun _ => 0)
    (hP₀₁ : ∀ i x, x ∈ S i →
      (fun y => (g i).gradientDifference (ε i) (g i).angular₁ (ε i ^ 2 * R₀, y))
        =ᶠ[nhds x] fun _ => 0)
    (hP₀₂ : ∀ i x, x ∈ S i →
      (fun y => (g i).gradientDifference (ε i) (g i).angular₂ (ε i ^ 2 * R₀, y))
        =ᶠ[nhds x] fun _ => 0)
    (F₀ : I → ℝ × E → ℝ) (hF : ∀ i, ContDiff ℝ ∞ (F₀ i))
    (hFL : ∀ i x, x ∈ S i → F₀ i =ᶠ[nhds (ε i ^ 2 * R₀, x)]
      fun q => (g i).layerResidual (ε i) q / ε i ^ j)
    (hcoeff :
      let J := OutgoingJetBound (fun i => ε i ^ 3) (fun i => ε i ^ 2 * R₀) S V m (m + l)
      J (fun i => (g i).layerTrace) ∧ J (fun i => (g i).layerTimeMass (ε i)) ∧
      J (fun i => (g i).speed) ∧ J (fun i => (g i).slope (ε i) (g i).angular₁) ∧
      J (fun i => (g i).slope (ε i) (g i).angular₂) ∧ J (fun i => (g i).curvature (ε i)) ∧
      J (fun i => (g i).layerRadial) ∧ J F₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ S i → ∀ w : List (Option E),
      w.length ≤ m + l → w.countP Option.isNone ≤ m →
      (∀ v, some v ∈ w → v ∈ V i) →
      |outgoingJetWord 1 w (fun q => (g i).velocityDifference (ε i ^ 2 * q.1, q.2)) (R₀, x)| ≤
        C * ε i ^ (j + 1 - w.countP Option.isNone) ∧
      (∀ v ∈ ({(g i).angular₁, (g i).angular₂} : Set E),
        |outgoingJetWord 1 w (fun q => (g i).gradientDifference (ε i) v (ε i ^ 2 * q.1, q.2))
          (R₀, x)| ≤ C * ε i ^ (j + 3 - w.countP Option.isNone)) := by
  let δ := fun i => ε i ^ 3
  let t := fun i => ε i ^ 2 * R₀
  let J := OutgoingJetBound δ t S V
  let σ := fun i => ε i ^ (j + 1)
  let L := fun i => (g i).layerTrace
  let b := fun i => (g i).layerTimeMass (ε i)
  let d := fun i => (g i).speed
  let β₁ := fun i => (g i).slope (ε i) (g i).angular₁
  let β₂ := fun i => (g i).slope (ε i) (g i).angular₂
  let η := fun i => (g i).curvature (ε i)
  let K := fun i => (g i).layerRadial
  let u := fun i q => (g i).velocityDifference q / σ i
  let p := fun i v q => (g i).gradientDifference (ε i) v q / (ε i ^ 2 * σ i)
  let ρ := fun i q => L i q + σ i * u i q
  let M := fun i q => L i q * ρ i q * d i q
  let a := fun i q => b i q * ρ i q + (-(σ i / ε i ^ 2)) * u i q
  let c₁ := fun i q => (-1) * M i q
  let c₂ := fun i q => M i q * (ε i / 2) * β₁ i q
  let c₃ := fun i q => M i q * (ε i / 2) * β₂ i q
  let c₄ := fun i q => M i q * (-(ε i ^ 2 / 2))
  let c₆ := fun i q => M i q * (ε i / 4) * η i q + (-ε i) * d i q * K i q
  let F := fun i q => c₁ i q * F₀ i q
  let speed := fun i q => (-1 / 2) * d i q
  have hσ i : σ i ≠ 0 := pow_ne_zero _ (hε i).ne'
  have hρ (i : I) (q : ℝ × E) : ρ i q = (g i).velocity ((g i).graph q, q.2) := by
    dsimp only [ρ, u, L, layerTrace, velocityDifference, outgoingGraphDifference]
    rw [mul_div_cancel₀ _ (hσ i)]
    ring
  have su i := ((g i).smooth_difference (hB i) (hR i) (hRL i)).div_const (σ i)
  have sp (i : I) (v : E) := ((g i).smooth_gradient (hB i) (hG i) (hGL i) (ε i) v).div_const
    (ε i ^ 2 * σ i)
  have sL i : ContDiff ℝ ∞ (L i) := (g i).smooth_trace (hRL i) (hB i)
  have sb i : ContDiff ℝ ∞ (b i) := by
    change ContDiff ℝ ∞ ((g i).layerTimeMass (ε i))
    unfold layerTimeMass planarNormSq
    exact (contDiff_const.sub ((sL i).mul (((hB i).sub
      ((direction_smooth (hB i)).div_const _)).add
        ((((direction_smooth (hB i)).pow 2).add ((direction_smooth (hB i)).pow 2)).div_const _)))).div_const _
  have sd i : ContDiff ℝ ∞ (d i) := (direction_smooth (hB i)).neg
  have sβ₁ i : ContDiff ℝ ∞ (β₁ i) := (direction_smooth (hB i)).div_const _
  have sβ₂ i : ContDiff ℝ ∞ (β₂ i) := (direction_smooth (hB i)).div_const _
  have sη i : ContDiff ℝ ∞ (η i) :=
    ((direction_smooth (direction_smooth (hB i))).add
      (direction_smooth (direction_smooth (hB i)))).div_const _
  have sK i : ContDiff ℝ ∞ (K i) := (g i).smooth_trace (direction_smooth (hRL i)) (hB i)
  have sρ i : ContDiff ℝ ∞ (ρ i) := (sL i).add (contDiff_const.mul (su i))
  have sM i : ContDiff ℝ ∞ (M i) := ((sL i).mul (sρ i)).mul (sd i)
  have sa i : ContDiff ℝ ∞ (a i) := ((sb i).mul (sρ i)).add (contDiff_const.mul (su i))
  have sc₁ i : ContDiff ℝ ∞ (c₁ i) := contDiff_const.mul (sM i)
  have sc₂ i : ContDiff ℝ ∞ (c₂ i) := ((sM i).mul contDiff_const).mul (sβ₁ i)
  have sc₃ i : ContDiff ℝ ∞ (c₃ i) := ((sM i).mul contDiff_const).mul (sβ₂ i)
  have sc₄ i : ContDiff ℝ ∞ (c₄ i) := (sM i).mul contDiff_const
  have sc₆ i : ContDiff ℝ ∞ (c₆ i) :=
    (((sM i).mul contDiff_const).mul (sη i)).add ((contDiff_const.mul (sd i)).mul (sK i))
  have sF i : ContDiff ℝ ∞ (F i) := (sc₁ i).mul (hF i)
  have sspeed i : ContDiff ℝ ∞ (speed i) := contDiff_const.mul (sd i)
  obtain ⟨bL, bb, bd, bβ₁, bβ₂, bη, bK, bF₀⟩ := hcoeff
  have bconst {c : I → ℝ} (hc : ∀ i, |c i| ≤ 1) (k N : ℕ) :
      J k N (fun i _ => c i) :=
    OutgoingJetBound.const (by norm_num) hc
  have bpw (n : ℕ) (i : I) : ε i ^ n ≤ 1 := pow_le_one₀ (hε i).le (hε₁ i)
  have bσ i : |σ i| ≤ 1 := by rw [abs_of_pos (pow_pos (hε i) _)]; exact bpw _ _
  have bσdiv i : |-(σ i / ε i ^ 2)| ≤ 1 := by
    rw [abs_neg, abs_of_pos (div_pos (pow_pos (hε i) _) (pow_pos (hε i) _)),
      div_le_iff₀ (pow_pos (hε i) _), one_mul]
    exact pow_le_pow_of_le_one (hε i).le (hε₁ i) (by omega)
  have bpoly (k N : ℕ) (hk : k < m) (hN : N ≤ m + l - 1)
      (bu : J k (N + 1) u) :
      J k N a ∧ J k N c₁ ∧ J k N c₂ ∧ J k N c₃ ∧ J k N c₄ ∧ J k N c₆ ∧ J k N F := by
    have hkm : k ≤ m := hk.le
    have hNl : N ≤ m + l := by omega
    have bu' := bu.mono le_rfl (Nat.le_succ _)
    have bL' := bL.mono hkm hNl
    have bd' := bd.mono hkm hNl
    have bρ := bL'.add ((bconst bσ k N).mul bu' (fun _ => contDiff_const) su) sL
      (fun i => contDiff_const.mul (su i))
    have bM := (bL'.mul bρ sL sρ).mul bd' (fun i => (sL i).mul (sρ i)) sd
    have b₁ := (bconst (fun _ => by norm_num : ∀ i : I, |(-1 : ℝ)| ≤ 1) k N).mul bM
      (fun _ => contDiff_const) sM
    have bhalf (i : I) : |ε i / 2| ≤ 1 := by
      rw [abs_of_pos (div_pos (hε i) (by norm_num))]
      linarith only [hε₁ i]
    have bquarter (i : I) : |ε i / 4| ≤ 1 := by
      rw [abs_of_pos (div_pos (hε i) (by norm_num))]
      linarith only [hε₁ i]
    have bsquare (i : I) : |-(ε i ^ 2 / 2)| ≤ 1 := by
      rw [abs_neg, abs_of_pos (div_pos (pow_pos (hε i) _) (by norm_num))]
      linarith only [bpw 2 i]
    have bεneg (i : I) : |-ε i| ≤ 1 := by rw [abs_neg, abs_of_pos (hε i)]; exact hε₁ i
    exact ⟨((bb.mono hkm hNl).mul bρ sb sρ).add
        ((bconst bσdiv k N).mul bu' (fun _ => contDiff_const) su)
        (fun i => (sb i).mul (sρ i)) (fun i => contDiff_const.mul (su i)),
      b₁,
      (bM.mul (bconst bhalf k N) sM (fun _ => contDiff_const)).mul (bβ₁.mono hkm hNl)
        (fun i => (sM i).mul contDiff_const) sβ₁,
      (bM.mul (bconst bhalf k N) sM (fun _ => contDiff_const)).mul (bβ₂.mono hkm hNl)
        (fun i => (sM i).mul contDiff_const) sβ₂,
      bM.mul (bconst bsquare k N) sM (fun _ => contDiff_const),
      ((bM.mul (bconst bquarter k N) sM (fun _ => contDiff_const)).mul (bη.mono hkm hNl)
        (fun i => (sM i).mul contDiff_const) sη).add
          (((bconst bεneg k N).mul bd' (fun _ => contDiff_const) sd).mul (bK.mono hkm hNl)
            (fun i => contDiff_const.mul (sd i)) sK)
          (fun i => ((sM i).mul contDiff_const).mul (sη i)) (fun i => (contDiff_const.mul (sd i)).mul (sK i)),
      b₁.mul (bF₀.mono hkm hNl) sc₁ hF⟩
  have hz i x hx : (fun y => u i (t i, y)) =ᶠ[nhds x] fun _ => 0 :=
    (hU₀ i x hx).mono (fun y hy => div_eq_zero_iff.mpr (Or.inl hy))
  have hz₁ i x hx : (fun y => p i (g i).angular₁ (t i, y)) =ᶠ[nhds x] fun _ => 0 :=
    (hP₀₁ i x hx).mono (fun y hy => div_eq_zero_iff.mpr (Or.inl hy))
  have hz₂ i x hx : (fun y => p i (g i).angular₂ (t i, y)) =ᶠ[nhds x] fun _ => 0 :=
    (hP₀₂ i x hx).mono (fun y hy => div_eq_zero_iff.mpr (Or.inl hy))
  have hLpos i x hx : 0 < L i (t i, x) := hb₀.trans_le (hL₀ i x hx)
  have hRpos i x (hx : x ∈ S i) : 0 < ρ i (t i, x) := by
    change 0 < L i (t i, x) + σ i * u i (t i, x)
    have hzq : u i (t i, x) = 0 := (hz i x hx).eq_of_nhds
    rw [hzq, mul_zero, add_zero]
    exact hLpos i x hx
  have haLower i x (hx : x ∈ S i) : a₀ * (b₀ * b₀) ≤ |a i (t i, x)| := by
    have he := (g i).time_mass_eq (ε i) (t i, x) (hε i).ne'
      (hLpos i x hx).ne' (by rw [← hρ]; exact (hRpos i x hx).ne')
    have huu : (g i).velocityDifference (t i, x) = 0 := (hU₀ i x hx).eq_of_nhds
    have hzq : u i (t i, x) = 0 := (hz i x hx).eq_of_nhds
    rw [huu, zero_div, sub_zero, ← hρ] at he
    have hr : ρ i (t i, x) = L i (t i, x) := by
      dsimp only [ρ]
      rw [hzq, mul_zero, add_zero]
    change _ ≤ |b i (t i, x) * ρ i (t i, x) + _|
    rw [hzq, mul_zero, add_zero]
    change _ ≤ |(g i).layerTimeMass (ε i) (t i, x) * ρ i (t i, x)|
    rw [he, hr, abs_of_pos (mul_pos (ha₀.trans_le (hA₀ i x hx))
      (mul_pos (hLpos i x hx) (hLpos i x hx)))]
    exact mul_le_mul (hA₀ i x hx) (mul_le_mul (hL₀ i x hx) (hL₀ i x hx)
      hb₀.le (hLpos i x hx).le) (mul_nonneg hb₀.le hb₀.le)
      (ha₀.trans_le (hA₀ i x hx)).le
  have hVel i x (hx : x ∈ S i) :
      (fun q => F i q + c₁ i q * D (0, (g i).fast) (u i) q +
        c₂ i q * D (0, (g i).angular₁) (u i) q + c₃ i q * D (0, (g i).angular₂) (u i) q +
        c₄ i q * D (0, (g i).angular₁) (p i (g i).angular₁) q +
        c₄ i q * D (0, (g i).angular₂) (p i (g i).angular₂) q + c₆ i q * u i q)
        =ᶠ[nhdsWithin (t i, x) (Set.Ici (t i) ×ˢ Set.univ)]
          fun q => a i q * D (δ i, 0) (u i) q := by
    have eL := (sL i).continuous.continuousAt.eventually_ne (hLpos i x hx).ne'
    have eR := (sρ i).continuous.continuousAt.eventually_ne (hRpos i x hx).ne'
    filter_upwards [eL.filter_mono nhdsWithin_le_nhds, eR.filter_mono nhdsWithin_le_nhds,
      hF₀ i x hx, (hFL i x hx).filter_mono nhdsWithin_le_nhds] with q hl hr hf hfl
    have he := (g i).normalized_velocity_equation (ε i) j (hB i) (hG i) (hGL i) (hR i) (hRL i)
      (hv i) (hvL i) (hε i).ne' hl (by rwa [← hρ]) hf
    dsimp only [F, c₁, c₂, c₃, c₄, c₆]
    rw [hfl, neg_one_mul]
    simpa only [M, hρ, d, β₁, β₂, η, K, L, δ, a, b, sub_eq_add_neg, neg_mul] using he
  have hGrad i (v : E) :
      D (0, v) (fun q => speed i q * u i q) = D (δ i, 0) (p i v) := by
    funext q
    have he : (fun q => speed i q * u i q) =
        fun q => (d i q * (g i).velocityDifference q) / (-2 * σ i) := by
      funext z
      dsimp only [speed, u]
      field_simp [hσ i]
    have hdU : ContDiff ℝ ∞ (fun q => d i q * (g i).velocityDifference q) :=
      (sd i).mul ((g i).smooth_difference (hB i) (hR i) (hRL i))
    rw [he, direction_div_apply _ _ hdU,
      direction_scale]
    change _ = δ i * D (1, 0)
      (fun q => (g i).gradientDifference (ε i) v q / (ε i ^ 2 * σ i)) q
    rw [direction_div_apply _ _ ((g i).smooth_gradient (hB i) (hG i) (hGL i) _ _),
      (g i).gradient_equation (ε i) (hB i) (hG i) (hGL i) (hR i) (hRL i) (hv i) (hvL i)]
    dsimp only [δ, d]
    field_simp [(hε i).ne', hσ i]
  have hbSpeed : J m (m + l) speed :=
    (bconst (fun _ => by norm_num : ∀ i : I, |(-1 / 2 : ℝ)| ≤ 1) m (m + l)).mul bd
      (fun _ => contDiff_const) sd
  obtain ⟨BU, BP₁, BP₂⟩ := normalized_cauchy_jets (δ := δ) (t := t) (m := m) (l := l)
    su (fun i => sp i (g i).angular₁) (fun i => sp i (g i).angular₂)
    sa sc₁ sc₂ sc₃ sc₄ sc₄ sc₆ sF sspeed hz hz₁ hz₂ hv₀ hv₁ hv₂
    (mul_pos ha₀ (mul_pos hb₀ hb₀)) haLower
    (fun k N hk hN hu => (bpoly k N hk hN hu).1)
    (fun k N hk hN hu => (bpoly k N hk hN hu).2.1)
    (fun k N hk hN hu => (bpoly k N hk hN hu).2.2.1)
    (fun k N hk hN hu => (bpoly k N hk hN hu).2.2.2.1)
    (fun k N hk hN hu => (bpoly k N hk hN hu).2.2.2.2.1)
    (fun k N hk hN hu => (bpoly k N hk hN hu).2.2.2.2.1)
    (fun k N hk hN hu => (bpoly k N hk hN hu).2.2.2.2.2.1)
    (fun k N hk hN hu => (bpoly k N hk hN hu).2.2.2.2.2.2)
    hbSpeed hVel (fun i _ _ => Filter.EventuallyEq.of_eq (hGrad i (g i).angular₁))
    (fun i _ _ => Filter.EventuallyEq.of_eq (hGrad i (g i).angular₂))
  have hscale (i : I) : ε i ^ 2 * σ i = ε i ^ (j + 3) := by
    dsimp only [σ]
    rw [← pow_add]
    congr 1
    omega
  have BP₁' : J m (m + l)
      (fun i q => (g i).gradientDifference (ε i) (g i).angular₁ q / ε i ^ (j + 3)) :=
    BP₁.congr (fun i _ _ => Filter.EventuallyEq.of_eq (by simp only [hscale]))
  have BP₂' : J m (m + l)
      (fun i q => (g i).gradientDifference (ε i) (g i).angular₂ q / ε i ^ (j + 3)) :=
    BP₂.congr (fun i _ _ => Filter.EventuallyEq.of_eq (by simp only [hscale]))
  obtain ⟨CU, hCU, hBU⟩ := mixed_bound_of_normalized hε
    (fun i => (g i).smooth_difference (hB i) (hR i) (hRL i)) BU
  obtain ⟨C₁, hC₁, hBP₁⟩ := mixed_bound_of_normalized hε
    (fun i => (g i).smooth_gradient (hB i) (hG i) (hGL i) _ _) BP₁'
  obtain ⟨C₂, hC₂, hBP₂⟩ := mixed_bound_of_normalized hε
    (fun i => (g i).smooth_gradient (hB i) (hG i) (hGL i) _ _) BP₂'
  refine ⟨max CU (max C₁ C₂), hCU.trans (le_max_left ..), fun i x hx w hw hn hvw => ?_⟩
  constructor
  · exact (hBU i x hx w hw (le_min hn (by omega)) hvw).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (hε i).le _))
  · intro v hv
    rcases (Set.mem_insert_iff.mp hv) with rfl | hv
    · exact (hBP₁ i x hx w hw (le_min hn (by omega)) hvw).trans
        (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_right ..)) (pow_nonneg (hε i).le _))
    · obtain rfl := Set.mem_singleton_iff.mp hv
      exact (hBP₂ i x hx w hw (le_min hn (by omega)) hvw).trans
        (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_right ..)) (pow_nonneg (hε i).le _))

end OutgoingInitialGraph

private theorem word_normal_eq_iteratedDeriv (k : ℕ) {f : ℝ × E → ℝ}
    (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : E) :
    outgoingJetWord 1 (List.replicate k none) f (r, x) =
      iteratedDeriv k (fun t => f (t, x)) r := by
  induction k generalizing r with
  | zero => simp [outgoingJetWord, inwardTraceWord]
  | succ k ih =>
    rw [List.replicate_succ, word_cons, iteratedDeriv_succ]
    rw [← show (fun t => outgoingJetWord 1 (List.replicate k none) f (t, x)) =
        iteratedDeriv k (fun t => f (t, x)) from funext ih]
    exact (OutgoingInitialGraph.time_slice (word_smooth hf 1 _) r x).deriv.symm

/-- A word with its tangential directions first represents the corresponding
tangential derivatives of the ordinary iterated normal derivative. -/
theorem outgoingJetWord_mixed_eq (w : List E) (k : ℕ) {f : ℝ × E → ℝ}
    (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : E) :
    outgoingJetWord 1 (w.map some ++ List.replicate k none) f (r, x) =
      inwardTraceWord w (fun y => iteratedDeriv k (fun t => f (t, y)) r) x := by
  let g := outgoingJetWord 1 (List.replicate k none) f
  have h (w : List E) :
      outgoingJetWord 1 (w.map some ++ List.replicate k none) f =
        inwardTraceWord (w.map fun v => (0, v)) g := by
    induction w with
    | nil => rfl
    | cons v w ih => simp only [List.map_cons, List.cons_append, word_cons, inwardTraceWord, ih,
        Option.elim_some]
  have hslice (y : E) : HasFDerivAt (fun y : E => (r, y))
      (ContinuousLinearMap.inr ℝ ℝ E) y :=
    (hasFDerivAt_const r y).prodMk (hasFDerivAt_id y)
  have hc := congrFun (inwardTraceWord_comp w hslice (word_smooth hf 1 (List.replicate k none))) x
  change inwardTraceWord w (fun y => g (r, y)) x =
      inwardTraceWord (w.map fun v => (0, v)) g (r, x) at hc
  rw [h, ← hc]
  exact congrArg (fun F => inwardTraceWord w F x)
    (funext fun y => word_normal_eq_iteratedDeriv k hf r y)

end

end NLW
