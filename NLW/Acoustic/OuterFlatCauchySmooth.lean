module

public import NLW.Acoustic.OuterFlatCauchySolution

import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint smoothness of solutions on the flat torus

Appendix B.2: a solution with continuous spatial derivatives of all orders is smooth jointly in time
and space, because the equation expresses the time derivative as a smooth function of the solution
and its first spatial derivatives.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- A function with partial derivatives of class `C^k` is of class `C^(k+1)`. -/
theorem contDiffOn_succ_of_partials {I : Set ℝ} (hI : IsOpen I) {k : ℕ} {f f' : ℝ → FlatPoint → ℝ}
    {g : BootLetter → ℝ → FlatPoint → ℝ} (ht : ∀ t ∈ I, ∀ x, HasDerivAt (fun s ↦ f s x) (f' t x) t)
    (hx : ∀ t ∈ I, ∀ x, HasFDerivAt (f t) (∑ l, g l t x • flatCoordL l) x)
    (hf' : ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦ f' p.1 p.2) (I ×ˢ univ))
    (hg : ∀ l, ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦ g l p.1 p.2) (I ×ˢ univ)) :
    ContDiffOn ℝ (k + 1) (fun p : ℝ × FlatPoint ↦ f p.1 p.2) (I ×ˢ univ) := by
  have hopen : IsOpen (I ×ˢ (univ : Set FlatPoint)) := hI.prod isOpen_univ
  let L : ℝ × FlatPoint → ℝ × FlatPoint →L[ℝ] ℝ := fun p ↦
    f' p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ FlatPoint +
      ∑ l, g l p.1 p.2 • (flatCoordL l).comp (ContinuousLinearMap.snd ℝ ℝ FlatPoint)
  have hL : ContDiffOn ℝ k L (I ×ˢ univ) :=
    (hf'.smul contDiffOn_const).add (ContDiffOn.sum fun l _ ↦ (hg l).smul contDiffOn_const)
  have hd : ∀ p ∈ I ×ˢ (univ : Set FlatPoint), HasFDerivAt (fun p : ℝ × FlatPoint ↦ f p.1 p.2)
      (L p) p := by
    intro p hp
    let f₁ : ℝ → FlatPoint → ℝ →L[ℝ] ℝ := fun t x ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' t x)
    let f₂ : ℝ → FlatPoint → FlatPoint →L[ℝ] ℝ := fun t x ↦ ∑ l, g l t x • flatCoordL l
    have hnear : ∀ᶠ v in 𝓝 p, v ∈ I ×ˢ (univ : Set FlatPoint) := hopen.mem_nhds hp
    have c₁ : ContinuousAt (fun v : ℝ × FlatPoint ↦ f₁ v.1 v.2) p := by
      have h₁ : ContinuousAt (fun v : ℝ × FlatPoint ↦ f' v.1 v.2) p :=
        hf'.continuousOn.continuousAt (hopen.mem_nhds hp)
      have e : (fun v : ℝ × FlatPoint ↦ f₁ v.1 v.2) =
          fun v ↦ f' v.1 v.2 • ContinuousLinearMap.id ℝ ℝ := by
        funext v
        refine ContinuousLinearMap.ext fun r ↦ ?_
        rw [smul_apply]
        simp [f₁, mul_comm]
      rw [e]
      exact h₁.smul continuousAt_const
    have c₂ : ContinuousAt (fun v : ℝ × FlatPoint ↦ f₂ v.1 v.2) p :=
      tendsto_finsetSum _ fun l _ ↦
        ((hg l).continuousOn.continuousAt (hopen.mem_nhds hp)).smul continuousAt_const
    have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p) (f := f) (f₁ := f₁) (f₂ := f₂)
      (hnear.mono fun v hv ↦ (ht v.1 hv.1 v.2).hasFDerivAt) (hnear.mono fun v hv ↦ hx v.1 hv.1 v.2)
      c₁ c₂
    refine h.hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [L, f₁, f₂, Function.HasUncurry.uncurry, id, ContinuousLinearMap.coprod_apply,
      add_apply, smul_apply, sum_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  refine (contDiffOn_succ_iff_fderiv_of_isOpen hopen).mpr
    ⟨fun p hp ↦ (hd p hp).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  exact hL.congr fun p hp ↦ (hd p hp).fderiv

section Joint

variable {I : Set ℝ} {k n : ℕ}

private theorem contDiffOn_list_sum {κ : Type*} (l : List κ) {F : κ → ℝ × FlatPoint → ℝ}
    {s : Set (ℝ × FlatPoint)} (hF : ∀ i ∈ l, ContDiffOn ℝ k (F i) s) :
    ContDiffOn ℝ k (fun p ↦ (l.map fun i ↦ F i p).sum) s := by
  induction l with
  | nil => simpa using contDiffOn_const
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF i List.mem_cons_self).add (ih fun j hj ↦ hF j (List.mem_cons_of_mem i hj))

/-- Words of a product. -/
private theorem contDiffOn_word_mul {f g : ℝ → FlatPoint → ℝ} (hf : ∀ t ∈ I, IsFlat (f t))
    (hg : ∀ t ∈ I, IsFlat (g t))
    (cf : ∀ w : List BootLetter, w.length ≤ n →
      ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦ flatWord w (f p.1) p.2) (I ×ˢ univ))
    (cg : ∀ w : List BootLetter, w.length ≤ n →
      ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦ flatWord w (g p.1) p.2) (I ×ˢ univ))
    {w : List BootLetter} (hw : w.length ≤ n) :
    ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦ flatWord w (fun x ↦ f p.1 x * g p.1 x) p.2)
      (I ×ˢ univ) := by
  have h : ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦ flatWord [] (f p.1) p.2 * flatWord w (g p.1) p.2 +
      ((outerChartSplits w).map fun q ↦ flatWord q.1 (f p.1) p.2 * flatWord q.2 (g p.1) p.2).sum)
        (I ×ˢ univ) := by
    refine ((cf [] (Nat.zero_le n)).mul (cg w hw)).add (contDiffOn_list_sum _ fun q hq ↦ ?_)
    have hl := (outerChartSplits_perm hq).1.length_eq
    rw [List.length_append] at hl
    exact (cf q.1 (by omega)).mul (cg q.2 (by omega))
  refine h.congr fun p hp ↦ ?_
  rw [flatWord_mul (hf p.1 hp.1) (hg p.1 hp.1)]
  rfl

/-- Words of a smooth function of given functions. -/
theorem contDiffOn_word_subst {B : Type*} [Fintype B] {g : B → ℝ → FlatPoint → ℝ}
    (hg : ∀ b, ∀ t ∈ I, IsFlat (g b t)) (cg : ∀ b (w : List BootLetter),
      ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦ flatWord w (g b p.1) p.2) (I ×ˢ univ))
    {Φ : ℝ × FlatPoint × (B → ℝ) → ℝ} (hΦ : IsFlatCoefficient Φ) (w : List BootLetter) :
    ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦ flatWord w (flatSubst Φ p.1 fun b ↦ g b p.1) p.2)
      (I ×ˢ univ) := by
  classical
  suffices main : ∀ n : ℕ, ∀ Φ : ℝ × FlatPoint × (B → ℝ) → ℝ, IsFlatCoefficient Φ →
      ∀ w : List BootLetter, w.length ≤ n → ContDiffOn ℝ k
        (fun p : ℝ × FlatPoint ↦ flatWord w (flatSubst Φ p.1 fun b ↦ g b p.1) p.2) (I ×ˢ univ) from
    main w.length Φ hΦ w le_rfl
  intro n
  induction n with
  | zero =>
    intro Φ hΦ w hw
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    exact (hΦ.smooth.of_le (by exact_mod_cast le_top)).comp_contDiffOn
      (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk (contDiffOn_pi.mpr fun b ↦ cg b [])))
  | succ n ih =>
    intro Φ hΦ w hw
    rcases List.eq_nil_or_concat w with rfl | ⟨v, l, rfl⟩
    · exact ih Φ hΦ [] (Nat.zero_le n)
    have hv : v.length ≤ n := by simpa using hw
    have hs {Ψ : ℝ × FlatPoint × (B → ℝ) → ℝ} (hΨ : IsFlatCoefficient Ψ) (t : ℝ) (ht : t ∈ I) :
        IsFlat (flatSubst Ψ t fun b ↦ g b t) := hΨ.isFlat_subst (fun b ↦ hg b t ht) t
    have h : ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦
        flatWord v (flatSubst (inwardTraceDirectional (0, flatDir l, 0) Φ) p.1 fun b ↦ g b p.1) p.2 +
          ∑ b, flatWord v (fun x ↦ flatSubst (inwardTraceDirectional (0, 0, Pi.single b 1) Φ) p.1
            (fun b ↦ g b p.1) x * flatWord [l] (g b p.1) x) p.2) (I ×ˢ univ) := by
      refine (ih _ (hΦ.directional _) v hv).add (ContDiffOn.sum fun b _ ↦ ?_)
      refine contDiffOn_word_mul (fun t ht ↦ hs (hΦ.directional _) t ht)
        (fun t ht ↦ (hg b t ht).word [l]) (ih _ (hΦ.directional _)) (fun v' _ ↦ ?_) hv
      simp only [← flatWord_append]
      exact cg b _
    refine h.congr fun p hp ↦ ?_
    have hf (b : B) := (hs (hΦ.directional (0, 0, Pi.single b 1)) p.1 hp.1).mul
      ((hg b p.1 hp.1).word [l])
    change flatWord (v.concat l) _ p.2 = _
    rw [List.concat_eq_append, flatWord_append, hΦ.flatWord_subst fun b ↦ hg b p.1 hp.1,
      flatWord_add (hs (hΦ.directional _) p.1 hp.1) (IsFlat.sum _ hf), flatWord_sum _ hf]

end Joint

variable {A : Type*} [Fintype A] {S : FlatSystem A} {c : ℝ}

/-- The time derivative as a function of the solution and its gradient. -/
private noncomputable def solvedRate (S : FlatSystem A) (a : A)
    (p : ℝ × FlatPoint × (A ⊕ (BootLetter × A) → ℝ)) : ℝ :=
  (S.source a (p.1, p.2.1, fun b ↦ p.2.2 (Sum.inl b)) - ∑ i, ∑ b,
    S.flux i a b (p.1, p.2.1, fun b ↦ p.2.2 (Sum.inl b)) * p.2.2 (Sum.inr (i, b))) *
      (S.mass a (p.1, p.2.1, fun b ↦ p.2.2 (Sum.inl b)))⁻¹

private theorem isFlatCoefficient_solvedRate (hS : S.IsRegular c) (a : A) :
    IsFlatCoefficient (solvedRate S a) := by
  have hproj : ContDiff ℝ ∞ fun p : ℝ × FlatPoint × (A ⊕ (BootLetter × A) → ℝ) ↦
      ((p.1, p.2.1, fun b ↦ p.2.2 (Sum.inl b)) : ℝ × FlatPoint × (A → ℝ)) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_pi.mpr fun b ↦
      contDiff_pi.mp (contDiff_snd.comp contDiff_snd :
        ContDiff ℝ ∞ fun p : ℝ × FlatPoint × (A ⊕ (BootLetter × A) → ℝ) ↦ p.2.2) _))
  constructor
  · refine ContDiff.mul (((hS.source a).smooth.comp hproj).sub (ContDiff.sum fun i _ ↦
      ContDiff.sum fun b _ ↦ ((hS.flux i a b).smooth.comp hproj).mul ?_))
        (((hS.mass a).smooth.comp hproj).inv fun p ↦ (hS.pos.trans_le (hS.le_mass a _)).ne')
    exact contDiff_pi.mp (contDiff_snd.comp contDiff_snd :
      ContDiff ℝ ∞ fun p : ℝ × FlatPoint × (A ⊕ (BootLetter × A) → ℝ) ↦ p.2.2) _
  · intro t l x z
    simp only [solvedRate, (hS.source a).periodic, (hS.flux _ _ _).periodic, (hS.mass a).periodic]

/-- Appendix B.2: solutions are smooth jointly in time and space. -/
theorem IsFlatSolution.contDiffOn (hS : S.IsRegular c) {I : Set ℝ} (hI : IsOpen I)
    {u q : ℝ → A → FlatPoint → ℝ} (h : IsFlatSolution S I u q) (a : A) :
    ContDiffOn ℝ ∞ (fun p : ℝ × FlatPoint ↦ u p.1 a p.2) (I ×ˢ univ) := by
  have main (k : ℕ) : ∀ a (w : List BootLetter),
      ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦ flatWord w (u p.1 a) p.2) (I ×ˢ univ) := by
    induction k with
    | zero => exact fun a w ↦ contDiffOn_zero.mpr (h.cont_u w a)
    | succ k ih =>
      -- The time derivative.
      let g : A ⊕ (BootLetter × A) → ℝ → FlatPoint → ℝ :=
        Sum.elim (fun b t ↦ u t b) fun r t ↦ flatWord [r.1] (u t r.2)
      have hg : ∀ b, ∀ t ∈ I, IsFlat (g b t) := by
        rintro (b | r) t ht
        · exact h.flat_u t ht b
        · exact (h.flat_u t ht r.2).word [r.1]
      have cg : ∀ b (w : List BootLetter),
          ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦ flatWord w (g b p.1) p.2) (I ×ˢ univ) := by
        rintro (b | r) w
        · exact ih b w
        · refine (ih r.2 (w ++ [r.1])).congr fun p _ ↦ ?_
          rw [flatWord_append]
          rfl
      have hq (a : A) (w : List BootLetter) :
          ContDiffOn ℝ k (fun p : ℝ × FlatPoint ↦ flatWord w (q p.1 a) p.2) (I ×ˢ univ) := by
        refine (contDiffOn_word_subst hg cg (isFlatCoefficient_solvedRate hS a) w).congr
          fun p hp ↦ ?_
        have e : q p.1 a = flatSubst (solvedRate S a) p.1 fun b ↦ g b p.1 := by
          funext x
          have h₁ := h.eq p.1 hp.1 a x
          have hm : flatSubst (S.mass a) p.1 (u p.1) x ≠ 0 :=
            (hS.pos.trans_le (hS.le_mass a _)).ne'
          have h₂ : flatSubst (S.mass a) p.1 (u p.1) x * q p.1 a x = S.force p.1 (u p.1) a x :=
            sub_eq_zero.mp h₁
          change q p.1 a x = S.force p.1 (u p.1) a x * (flatSubst (S.mass a) p.1 (u p.1) x)⁻¹
          rw [← h₂, mul_comm (flatSubst (S.mass a) p.1 (u p.1) x), mul_assoc, mul_inv_cancel₀ hm,
            mul_one]
        rw [e]
      intro a w
      push_cast
      refine contDiffOn_succ_of_partials hI (f := fun t ↦ flatWord w (u t a))
        (f' := fun t ↦ flatWord w (q t a)) (g := fun l t ↦ flatWord (l :: w) (u t a))
        (fun t ht x ↦ h.deriv t ht w a x) (fun t ht x ↦ ?_) (hq a w) fun l ↦ ih a (l :: w)
      have h₁ := (((h.flat_u t ht a).word w).smooth.differentiable (by simp) x).hasFDerivAt
      rw [fderiv_flat_eq] at h₁
      exact h₁
  exact contDiffOn_infty.mpr fun k ↦ main k a []

end NLW
