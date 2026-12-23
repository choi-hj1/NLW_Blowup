module

public import NLW.Acoustic.OuterFlatCauchySolution

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniqueness with a weight

Lemma B.4(iii), shrinking domains: two solutions of a symmetric system which agree at the initial
time where a weight is positive agree at later times where it is positive, if the flux through the
levels of the weight is outward. The equations are used only where the weight is positive.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

variable {A : Type*} [Fintype A]

/-- Families of smooth periodic functions with time derivative `q`. -/
structure IsFlatPath (J : Set ℝ) (u q : ℝ → A → FlatPoint → ℝ) : Prop where
  flat_u : ∀ t ∈ J, ∀ a, IsFlat (u t a)
  flat_q : ∀ t ∈ J, ∀ a, IsFlat (q t a)
  cont_u : ∀ (w : List BootLetter) a,
    ContinuousOn (fun p : ℝ × FlatPoint ↦ flatWord w (u p.1 a) p.2) (J ×ˢ univ)
  cont_q : ∀ a, ContinuousOn (fun p : ℝ × FlatPoint ↦ q p.1 a p.2) (J ×ˢ univ)
  deriv : ∀ t ∈ J, ∀ a x, HasDerivAt (fun s ↦ u s a x) (q t a x) t

theorem IsFlatSolution.path {S : FlatSystem A} {J : Set ℝ} {u q : ℝ → A → FlatPoint → ℝ}
    (h : IsFlatSolution S J u q) : IsFlatPath J u q :=
  ⟨h.flat_u, h.flat_q, h.cont_u, h.cont_q [], fun t ht a x ↦ h.deriv t ht [] a x⟩

/-- A weight with its time derivative. -/
structure IsFlatWeight (J : Set ℝ) (W W' : ℝ → FlatPoint → ℝ) : Prop where
  flat : ∀ t ∈ J, IsFlat (W t)
  cont : ContinuousOn (fun p : ℝ × FlatPoint ↦ W p.1 p.2) (J ×ˢ univ)
  cont' : ContinuousOn (fun p : ℝ × FlatPoint ↦ W' p.1 p.2) (J ×ˢ univ)
  deriv : ∀ t ∈ J, ∀ x, HasDerivAt (fun s ↦ W s x) (W' t x) t
  nonneg : ∀ t ∈ J, ∀ x, 0 ≤ W t x

private theorem cont_slice {J : Set ℝ} {f : ℝ → FlatPoint → ℝ}
    (h : ContinuousOn (fun p : ℝ × FlatPoint ↦ f p.1 p.2) (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J) :
    Continuous (f t) :=
  continuousOn_univ.mp (h.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ _ ↦ ⟨ht, mem_univ _⟩)

omit [Fintype A] in
/-- Continuous families are bounded on compact intervals of times. -/
private theorem exists_path_bound [Finite A] {J : Set ℝ} {σ τ : ℝ} (hJ : Icc σ τ ⊆ J)
    {f : ℝ → A → FlatPoint → ℝ} (hf : ∀ t ∈ J, ∀ a l x, f t a (x + flatDir l) = f t a x)
    (hc : ∀ a, ContinuousOn (fun p : ℝ × FlatPoint ↦ f p.1 a p.2) (J ×ˢ univ)) :
    ∃ M, 0 ≤ M ∧ ∀ a, ∀ t ∈ Icc σ τ, ∀ x, |f t a x| ≤ M := by
  refine exists_common_constant (P := fun a M ↦ ∀ t ∈ Icc σ τ, ∀ x, |f t a x| ≤ M)
    (fun a _ _ hC h t ht x ↦ (h t ht x).trans hC) fun a ↦ ?_
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_flatCube).exists_bound_of_continuousOn
    ((hc a).mono (prod_mono hJ (subset_univ _)))
  refine ⟨M, fun t ht x ↦ ?_⟩
  obtain ⟨y, hy, h⟩ := exists_flat_cell x
  rw [h (f t a) (hf t (hJ ht) a)]
  exact hM (t, y) ⟨ht, hy⟩

/-- A nonnegative function with zero initial value and a linear differential
inequality vanishes. -/
private theorem eq_zero_of_deriv_le {H H' : ℝ → ℝ} {σ τ C : ℝ}
    (hd : ∀ t ∈ Icc σ τ, HasDerivAt H (H' t) t) (hb : ∀ t ∈ Icc σ τ, H' t ≤ C * H t)
    (h₀ : H σ = 0) (hn : ∀ t ∈ Icc σ τ, 0 ≤ H t) : ∀ t ∈ Icc σ τ, H t = 0 := by
  let g : ℝ → ℝ := fun t ↦ H t * Real.exp (-C * t)
  have hg (t : ℝ) (ht : t ∈ Icc σ τ) :
      HasDerivAt g (H' t * Real.exp (-C * t) + H t * (Real.exp (-C * t) * -C)) t := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ -C * t) (-C) t := by
      simpa using (hasDerivAt_id t).const_mul (-C)
    exact (hd t ht).mul h₁.exp
  have hanti : AntitoneOn g (Icc σ τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc σ τ)
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [(hg t ht').deriv]
    have := mul_le_mul_of_nonneg_right (hb t ht') (Real.exp_pos (-C * t)).le
    linarith only [this]
  intro t ht
  have h₁ := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [g, h₀, zero_mul] at h₁
  have h₂ : H t ≤ 0 := by
    by_contra h
    exact absurd h₁ (not_le.mpr (mul_pos (not_le.mp h) (Real.exp_pos _)))
  exact le_antisymm h₂ (hn t ht)

variable {S : FlatSystem A} {c : ℝ}

/-- Appendix B.2, uniqueness on domains of propagation, with a weight `W`. -/
theorem eq_of_weight [DecidableEq A] (hS : S.IsRegular c) {σ τ : ℝ} {J : Set ℝ} (hJo : IsOpen J)
    (hJ : Icc σ τ ⊆ J) {u q v p : ℝ → A → FlatPoint → ℝ} (hu : IsFlatPath J u q)
    (hv : IsFlatPath J v p) {W W' : ℝ → FlatPoint → ℝ} (hW : IsFlatWeight J W W')
    (hflux : ∀ t ∈ Icc σ τ, ∀ x (ξ : A → ℝ), W' t x * ∑ a, flatSubst (S.mass a) t (v t) x * ξ a ^ 2 +
      ∑ i, flatWord [i] (W t) x * ∑ a, ∑ b, flatSubst (S.flux i a b) t (v t) x * (ξ b * ξ a) ≤ 0)
    (heq : ∀ t ∈ Icc σ τ, ∀ x, W t x ≠ 0 → ∀ a, S.defect t (u t) (q t) a x = 0 ∧
      S.defect t (v t) (p t) a x = 0)
    (h₀ : ∀ x, W σ x ≠ 0 → ∀ a, u σ a x = v σ a x) :
    ∀ t ∈ Icc σ τ, ∀ x, W t x ≠ 0 → ∀ a, u t a x = v t a x := by
  have hc := hS.pos
  -- Bounds on the closed interval.
  obtain ⟨M₁, hM₁, hu₁⟩ := exists_path_bound hJ (fun t ht a ↦ (hu.flat_u t ht a).periodic)
    fun a ↦ hu.cont_u [] a
  obtain ⟨M₂, hM₂, hq₁⟩ := exists_path_bound hJ (fun t ht a ↦ (hu.flat_q t ht a).periodic) hu.cont_q
  obtain ⟨M₃, hM₃, hv₁⟩ := exists_path_bound hJ (fun t ht a ↦ (hv.flat_u t ht a).periodic)
    fun a ↦ hv.cont_u [] a
  obtain ⟨M₄, hM₄, hp₁⟩ := exists_path_bound hJ (fun t ht a ↦ (hv.flat_q t ht a).periodic) hv.cont_q
  set M := M₁ + M₂ + M₃ + M₄ with hMdef
  have hM₀ : 0 ≤ M := by positivity
  have hu₀ {t : ℝ} (ht : t ∈ Icc σ τ) (a : A) (x : FlatPoint) : |u t a x| ≤ M :=
    (hu₁ a t ht x).trans (by linarith only [hMdef, hM₂, hM₃, hM₄])
  have hq₀ {t : ℝ} (ht : t ∈ Icc σ τ) (a : A) (x : FlatPoint) : |q t a x| ≤ M :=
    (hq₁ a t ht x).trans (by linarith only [hMdef, hM₁, hM₃, hM₄])
  have hv₀ {t : ℝ} (ht : t ∈ Icc σ τ) (a : A) (x : FlatPoint) : |v t a x| ≤ M :=
    (hv₁ a t ht x).trans (by linarith only [hMdef, hM₁, hM₂, hM₄])
  have hp₀ {t : ℝ} (ht : t ∈ Icc σ τ) (a : A) (x : FlatPoint) : |p t a x| ≤ M :=
    (hp₁ a t ht x).trans (by linarith only [hMdef, hM₁, hM₂, hM₃])
  -- Bounds of the coefficients.
  obtain ⟨C₁, hC₁, h₁⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc σ τ, ∀ x, ∀ z z' : A → ℝ, (∀ a, |z a| ≤ M) → (∀ a, |z' a| ≤ M) →
      |S.source a (t, x, z') - S.source a (t, x, z)| ≤ C * ∑ a, |z' a - z a|)
    (fun a _ _ hC h t ht x z z' hz hz' ↦ (h t ht x z z' hz hz').trans
      (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    fun a ↦ ((hS.source a).exists_lipschitz σ τ M).imp fun _ h ↦ h.2
  obtain ⟨C₂, hC₂, h₂⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc σ τ, ∀ x, ∀ z z' : A → ℝ, (∀ a, |z a| ≤ M) → (∀ a, |z' a| ≤ M) →
      |S.mass a (t, x, z') - S.mass a (t, x, z)| ≤ C * ∑ a, |z' a - z a|)
    (fun a _ _ hC h t ht x z z' hz hz' ↦ (h t ht x z z' hz hz').trans
      (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    fun a ↦ ((hS.mass a).exists_lipschitz σ τ M).imp fun _ h ↦ h.2
  obtain ⟨C₃, hC₃, h₃⟩ := hS.exists_flux_sup σ τ 1
  obtain ⟨C₄, hC₄, h₄⟩ := exists_common_constant (ι := A × Option A)
    (P := fun p C ↦ ∀ t ∈ Icc σ τ, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup 0 (u a) M) → FlatSup 0 (flatSubst (inwardTraceDirectional
        (p.2.elim (1, 0, 0) fun b ↦ (0, 0, Pi.single b 1)) (S.mass p.1)) t u) C)
    (fun p _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
    fun p ↦ (((hS.mass p.1).directional _).exists_sup σ τ 0 M).imp fun _ h ↦ h.2
  set NA : ℝ := ((Finset.univ : Finset A).card : ℝ) with hNAdef
  set NB : ℝ := ((Finset.univ : Finset BootLetter).card : ℝ) with hNBdef
  have hNA : 0 ≤ NA := Nat.cast_nonneg _
  have hNB : 0 ≤ NB := Nat.cast_nonneg _
  let K := C₄ + NA * (C₄ * M) + 2 * (C₁ + C₂ * M) * NA + NB * (NA * C₃)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  -- The difference and its energy.
  let D : ℝ → A → FlatPoint → ℝ := fun t a x ↦ v t a x - u t a x
  let H : ℝ → ℝ := fun t ↦ ∑ a, ∫ x, W t x * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2)
    ∂flatMeasure
  let r : ℝ → A → FlatPoint → ℝ := fun t a x ↦ W' t x * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2) +
    W t x * (S.massRate t (v t) (p t) a x * D t a x ^ 2 +
      flatSubst (S.mass a) t (v t) x * (2 * D t a x * (p t a x - q t a x)))
  have cs {w : ℝ → A → FlatPoint → ℝ}
      (hw : ∀ a, ContinuousOn (fun p : ℝ × FlatPoint ↦ w p.1 a p.2) (J ×ˢ univ))
      {Φ : ℝ × FlatPoint × (A → ℝ) → ℝ} (hΦ : IsFlatCoefficient Φ) :
      ContinuousOn (fun p : ℝ × FlatPoint ↦ flatSubst Φ p.1 (w p.1) p.2) (J ×ˢ univ) :=
    hΦ.smooth.continuous.comp_continuousOn (continuousOn_fst.prodMk
      (continuousOn_snd.prodMk (continuousOn_pi.mpr hw)))
  have cv (a : A) : ContinuousOn (fun p : ℝ × FlatPoint ↦ v p.1 a p.2) (J ×ˢ univ) := hv.cont_u [] a
  have cu (a : A) : ContinuousOn (fun p : ℝ × FlatPoint ↦ u p.1 a p.2) (J ×ˢ univ) := hu.cont_u [] a
  have cD (a : A) : ContinuousOn (fun p : ℝ × FlatPoint ↦ D p.1 a p.2) (J ×ˢ univ) :=
    (cv a).sub (cu a)
  have cr (a : A) : ContinuousOn (fun p : ℝ × FlatPoint ↦ r p.1 a p.2) (J ×ˢ univ) := by
    refine (hW.cont'.mul ((cs cv (hS.mass a)).mul ((cD a).pow 2))).add (hW.cont.mul
      (((ContinuousOn.add (cs cv ((hS.mass a).directional _)) (continuousOn_finsetSum _ fun b _ ↦
        (cs cv ((hS.mass a).directional _)).mul (hv.cont_q b))).mul ((cD a).pow 2)).add
          ((cs cv (hS.mass a)).mul ((continuousOn_const.mul (cD a)).mul
            ((hv.cont_q a).sub (hu.cont_q a))))))
  have hd (t : ℝ) (ht : t ∈ Icc σ τ) : HasDerivAt H (∑ a, ∫ x, r t a x ∂flatMeasure) t := by
    refine HasDerivAt.fun_sum fun a _ ↦ ?_
    refine hasDerivAt_flat_integral (g := fun t x ↦ W t x *
      (flatSubst (S.mass a) t (v t) x * D t a x ^ 2)) (g' := fun t x ↦ r t a x)
      (hJo.mem_nhds (hJ ht)) (fun s hs ↦ cont_slice
        (f := fun s x ↦ W s x * (flatSubst (S.mass a) s (v s) x * D s a x ^ 2))
        (hW.cont.mul ((cs cv (hS.mass a)).mul ((cD a).pow 2))) hs) (fun s hs x ↦ ?_) (cr a)
    have k₁ := (hS.mass a).hasDerivAt_subst (t := s) (z := fun s b ↦ v s b x)
      (z' := fun b ↦ p s b x) x fun b ↦ hv.deriv s hs b x
    have k₂ := (hv.deriv s hs a x).sub (hu.deriv s hs a x)
    refine ((hW.deriv s hs x).mul (k₁.mul (k₂.pow 2))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply,
      r, D]
    unfold FlatSystem.massRate flatSubst
    ring
  have hDf {t : ℝ} (ht : t ∈ J) (a : A) : IsFlat (D t a) := (hv.flat_u t ht a).sub (hu.flat_u t ht a)
  have hmf {t : ℝ} (ht : t ∈ J) (a : A) := (hS.mass a).isFlat_subst (hv.flat_u t ht) t
  have hHn (t : ℝ) (ht : t ∈ Icc σ τ) : 0 ≤ H t := Finset.sum_nonneg fun a _ ↦
    integral_nonneg fun x ↦ mul_nonneg (hW.nonneg t (hJ ht) x)
      (mul_nonneg (hc.le.trans (hS.le_mass _ _)) (sq_nonneg _))
  have hstart : H σ = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have e : (fun x ↦ W σ x * (flatSubst (S.mass a) σ (v σ) x * D σ a x ^ 2)) = fun _ ↦ 0 := by
      funext x
      by_cases hx : W σ x = 0
      · rw [hx, zero_mul]
      · have : D σ a x = 0 := by
          change v σ a x - u σ a x = 0
          rw [h₀ x hx a, sub_self]
        rw [this]
        ring
    rw [e, integral_zero]
  -- The differential inequality.
  have hbound (t : ℝ) (ht : t ∈ Icc σ τ) : ∑ a, ∫ x, r t a x ∂flatMeasure ≤ K / c * H t := by
    have htJ := hJ ht
    have hWf := hW.flat t htJ
    have hfx (i : BootLetter) (a b : A) := (hS.flux i a b).isFlat_subst (hv.flat_u t htJ) t
    have hG (i : BootLetter) (a b : A) : IsFlat fun x ↦ W t x * flatSubst (S.flux i a b) t (v t) x :=
      hWf.mul (hfx i a b)
    -- The part without derivatives of the difference.
    let Θ : A → FlatPoint → ℝ := fun a x ↦
      W' t x * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2) +
        W t x * (S.massRate t (v t) (p t) a x * D t a x ^ 2 + 2 * D t a x *
          ((flatSubst (S.source a) t (v t) x - flatSubst (S.source a) t (u t) x) -
            (flatSubst (S.mass a) t (v t) x - flatSubst (S.mass a) t (u t) x) * q t a x))
    let I : BootLetter → A → A → ℝ := fun i a b ↦ ∫ x, (W t x * flatSubst (S.flux i a b) t (v t) x) *
      flatWord [i] (D t b) x * D t a x ∂flatMeasure
    let L : BootLetter → A → A → FlatPoint → ℝ := fun i a b x ↦
      flatWord [i] (fun x ↦ W t x * flatSubst (S.flux i a b) t (v t) x) x * (D t b x * D t a x)
    have hrc (a : A) : Continuous (r t a) :=
      cont_slice (f := fun t ↦ r t a) (cr a) htJ
    have hIc (i : BootLetter) (a b : A) : Integrable (fun x ↦ (W t x *
        flatSubst (S.flux i a b) t (v t) x) * flatWord [i] (D t b) x * D t a x) flatMeasure :=
      integrable_flat (((hG i a b).mul ((hDf htJ b).word [i])).mul (hDf htJ a)).continuous
    have hLc (i : BootLetter) (a b : A) : Continuous (L i a b) :=
      (((hG i a b).word [i]).mul ((hDf htJ b).mul (hDf htJ a))).continuous
    have hpoint (a : A) (x : FlatPoint) : r t a x = Θ a x - 2 * ∑ i, ∑ b,
        (W t x * flatSubst (S.flux i a b) t (v t) x) * flatWord [i] (D t b) x * D t a x := by
      by_cases hx : W t x = 0
      · simp only [r, Θ, hx, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
      · obtain ⟨e₁, e₂⟩ := heq t ht x hx a
        have e₃ := S.mass_mul_difference (t := t) (q := q t) (p := p t) hS (hu.flat_u t htJ)
          (hv.flat_u t htJ) a x
        rw [e₁, e₂] at e₃
        have e₄ : ∑ i, ∑ b, (W t x * flatSubst (S.flux i a b) t (v t) x) * flatWord [i] (D t b) x *
            D t a x = W t x * D t a x * ∑ i, ∑ b, flatSubst (S.flux i a b) t (v t) x *
              flatWord [i] (fun x ↦ v t b x - u t b x) x := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        rw [e₄]
        dsimp only [r, Θ]
        linear_combination (2 * W t x * D t a x) * e₃
    have hΘc (a : A) : Integrable (Θ a) flatMeasure := by
      have e : Θ a = fun x ↦ r t a x + 2 * ∑ i, ∑ b,
          (W t x * flatSubst (S.flux i a b) t (v t) x) * flatWord [i] (D t b) x * D t a x := by
        funext x
        rw [hpoint a x]
        ring
      rw [e]
      exact (integrable_flat (hrc a)).add ((integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun b _ ↦ hIc i a b).const_mul 2)
    have hint : ∑ a, ∫ x, r t a x ∂flatMeasure =
        ∫ x, (∑ a, Θ a x + ∑ i, ∑ a, ∑ b, L i a b x) ∂flatMeasure := by
      have k₁ (a : A) : ∫ x, r t a x ∂flatMeasure =
          ∫ x, Θ a x ∂flatMeasure - 2 * ∑ i, ∑ b, I i a b := by
        have k₂ : ∫ x, (Θ a x - 2 * ∑ i, ∑ b, (W t x * flatSubst (S.flux i a b) t (v t) x) *
            flatWord [i] (D t b) x * D t a x) ∂flatMeasure = _ :=
          integral_sub (hΘc a) ((integrable_finsetSum _ fun i _ ↦
            integrable_finsetSum _ fun b _ ↦ hIc i a b).const_mul 2)
        rw [integral_congr_ae (Filter.Eventually.of_forall (hpoint a)), k₂, integral_const_mul,
          integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun b _ ↦ hIc i a b]
        congr 2
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun b _ ↦ hIc i a b
      have k₃ (i : BootLetter) : 2 * ∑ a, ∑ b, I i a b =
          -∑ a, ∑ b, ∫ x, L i a b x ∂flatMeasure :=
        symmetric_flux_eq i (hG i) (fun a b x ↦ by
          have := hS.flux_symm i a b (t, x, fun a ↦ v t a x)
          simp only [flatSubst, this]) (hDf htJ)
      have k₄ : ∫ x, (∑ a, Θ a x + ∑ i, ∑ a, ∑ b, L i a b x) ∂flatMeasure =
          ∑ a, ∫ x, Θ a x ∂flatMeasure + ∑ i, ∑ a, ∑ b, ∫ x, L i a b x ∂flatMeasure := by
        have k₅ := integral_add (integrable_finsetSum Finset.univ fun a _ ↦ hΘc a)
          (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun b _ ↦ integrable_flat (hLc i a b))
        rw [k₅, integral_finsetSum _ fun a _ ↦ hΘc a, integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            integrable_flat (hLc i a b)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_flat (hLc i a b)]
        exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦
          integrable_flat (hLc i a b)
      rw [k₄, Finset.sum_congr rfl fun a _ ↦ k₁ a, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_comm (f := fun a i ↦ ∑ b, I i a b), Finset.mul_sum,
        Finset.sum_congr rfl fun i _ ↦ k₃ i, Finset.sum_neg_distrib]
      ring
    have hle (x : FlatPoint) : ∑ a, Θ a x + ∑ i, ∑ a, ∑ b, L i a b x ≤
        K / c * ∑ a, W t x * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2) := by
      have hw := hW.nonneg t htJ x
      set w := W t x with hwdef
      set n := ∑ a, D t a x ^ 2 with hn
      set y := ∑ a, |D t a x| with hy
      have hy₀ : 0 ≤ y := Finset.sum_nonneg fun a _ ↦ abs_nonneg _
      have hyn : y * y ≤ NA * n := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : A ↦ (1 : ℝ)) fun a ↦ |D t a x|
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
        rw [← pow_two]
        exact h
      have b₁ (a : A) : |flatSubst (S.source a) t (v t) x - flatSubst (S.source a) t (u t) x| ≤
          C₁ * y := h₁ a t ht x _ _ (fun b ↦ hu₀ ht b x) fun b ↦ hv₀ ht b x
      have b₂ (a : A) : |flatSubst (S.mass a) t (v t) x - flatSubst (S.mass a) t (u t) x| ≤
          C₂ * y := h₂ a t ht x _ _ (fun b ↦ hu₀ ht b x) fun b ↦ hv₀ ht b x
      have b₃ (a : A) : |S.massRate t (v t) (p t) a x| ≤ C₄ + NA * (C₄ * M) := by
        have hv' (a : A) : FlatSup 0 (v t a) M := fun w hw x ↦ by
          obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
          exact hv₀ ht a x
        refine (abs_add_le _ _).trans (add_le_add
          (h₄ (a, none) t ht (v t) (hv.flat_u t htJ) hv' [] le_rfl x) ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
        rw [abs_mul]
        exact mul_le_mul (h₄ (a, some b) t ht (v t) (hv.flat_u t htJ) hv' [] le_rfl x) (hp₀ ht b x)
          (abs_nonneg _) hC₄
      have eL (i : BootLetter) (a b : A) : L i a b x =
          w * (flatWord [i] (flatSubst (S.flux i a b) t (v t)) x * (D t b x * D t a x)) +
            flatWord [i] (W t) x * (flatSubst (S.flux i a b) t (v t) x * (D t b x * D t a x)) := by
        dsimp only [L]
        rw [flatWord_mul hWf (hfx i a b)]
        simp only [outerChartSplits, List.map_nil, List.append_nil, List.map_cons, List.sum_cons,
          List.sum_nil, flatWord_nil, add_zero]
        ring
      have sL : ∑ i, ∑ a, ∑ b, L i a b x = w * (∑ i, ∑ a, ∑ b,
          flatWord [i] (flatSubst (S.flux i a b) t (v t)) x * (D t b x * D t a x)) +
            ∑ i, flatWord [i] (W t) x * ∑ a, ∑ b, flatSubst (S.flux i a b) t (v t) x *
              (D t b x * D t a x) := by
        simp only [eL, Finset.sum_add_distrib, Finset.mul_sum]
      have b₄ : ∑ i, ∑ a, ∑ b, flatWord [i] (flatSubst (S.flux i a b) t (v t)) x *
          (D t b x * D t a x) ≤ NB * (C₃ * (y * y)) := by
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        have e : C₃ * (y * y) = ∑ a, ∑ b, C₃ * (|D t b x| * |D t a x|) := by
          rw [hy, Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
        rw [e]
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (h₃ i a b t ht (v t) [i] le_rfl x)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have b₅ : ∑ a, (S.massRate t (v t) (p t) a x * D t a x ^ 2 + 2 * D t a x *
          ((flatSubst (S.source a) t (v t) x - flatSubst (S.source a) t (u t) x) -
            (flatSubst (S.mass a) t (v t) x - flatSubst (S.mass a) t (u t) x) * q t a x)) ≤
          (C₄ + NA * (C₄ * M)) * n + 2 * (C₁ + C₂ * M) * (y * y) := by
        have e : (C₄ + NA * (C₄ * M)) * n + 2 * (C₁ + C₂ * M) * (y * y) =
            ∑ a, ((C₄ + NA * (C₄ * M)) * D t a x ^ 2 + 2 * |D t a x| * ((C₁ + C₂ * M) * y)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [e]
        refine Finset.sum_le_sum fun a _ ↦ add_le_add
          (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (b₃ a)) (sq_nonneg _)) ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_two]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        have k₁ := mul_le_mul (b₂ a) (hq₀ ht a x) (abs_nonneg _) (mul_nonneg hC₂ hy₀)
        have k₂ := b₁ a
        linarith only [k₁, k₂]
      have b₆ : c * n ≤ ∑ a, flatSubst (S.mass a) t (v t) x * D t a x ^ 2 := by
        rw [hn, Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hS.le_mass a _) (sq_nonneg _)
      have hfl := hflux t ht x fun a ↦ D t a x
      have sΘ : ∑ a, Θ a x = W' t x * ∑ a, flatSubst (S.mass a) t (v t) x * D t a x ^ 2 +
          w * ∑ a, (S.massRate t (v t) (p t) a x * D t a x ^ 2 + 2 * D t a x *
            ((flatSubst (S.source a) t (v t) x - flatSubst (S.source a) t (u t) x) -
              (flatSubst (S.mass a) t (v t) x - flatSubst (S.mass a) t (u t) x) * q t a x)) := by
        simp only [Θ]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have b₇ : (C₄ + NA * (C₄ * M)) * n + 2 * (C₁ + C₂ * M) * (y * y) + NB * (C₃ * (y * y)) ≤
          K * n := by
        have k₁ := mul_le_mul_of_nonneg_left hyn (by positivity : 0 ≤ 2 * (C₁ + C₂ * M) + NB * C₃)
        dsimp only [K]
        linarith only [k₁]
      have b₈ := mul_le_mul_of_nonneg_left ((add_le_add b₅ b₄).trans b₇) hw
      have b₉ : w * (K * n) ≤ K / c * ∑ a, w * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2) := by
        rw [← Finset.mul_sum]
        have k₁ := mul_le_mul_of_nonneg_left b₆ (mul_nonneg hw (div_nonneg hK hc.le))
        have e : w * (K / c) * (c * n) = w * (K * n) := by field_simp
        rw [e] at k₁
        exact k₁.trans_eq (by ring)
      rw [sΘ, sL]
      linarith only [hfl, b₈, b₉]
    have hterm (a : A) : Integrable (fun x ↦ W t x * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2))
        flatMeasure :=
      integrable_flat (hWf.continuous.mul ((hmf htJ a).continuous.mul ((hDf htJ a).continuous.pow 2)))
    have hHt : K / c * H t = ∫ x, K / c * ∑ a, W t x * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2)
        ∂flatMeasure := by
      rw [integral_const_mul, integral_finsetSum _ fun a _ ↦ hterm a]
    rw [hint, hHt]
    refine integral_mono ((integrable_finsetSum _ fun a _ ↦ hΘc a).add (integrable_finsetSum _
      fun i _ ↦ integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        integrable_flat (hLc i a b))) ((integrable_finsetSum _ fun a _ ↦ hterm a).const_mul _) hle
  have hzero := eq_zero_of_deriv_le hd hbound hstart hHn
  -- The integrand vanishes.
  intro t ht x hx a
  have htJ := hJ ht
  have hnn (a : A) (x : FlatPoint) : 0 ≤ W t x * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2) :=
    mul_nonneg (hW.nonneg t htJ x) (mul_nonneg (hc.le.trans (hS.le_mass _ _)) (sq_nonneg _))
  have hf : IsFlat fun x ↦ W t x * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2) := by
    have := (hW.flat t htJ).mul ((hmf htJ a).mul ((hDf htJ a).mul (hDf htJ a)))
    simpa only [pow_two] using this
  have hI : ∫ x, W t x * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2) ∂flatMeasure = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ integral_nonneg (hnn a)).mp (hzero t ht) a
      (Finset.mem_univ a)
  obtain ⟨B, hB⟩ := hf.exists_sup 0
  have hnorm : flatNorm (fun x ↦ W t x * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2)) = 0 := by
    have h₅ : flatNorm (fun x ↦ W t x * (flatSubst (S.mass a) t (v t) x * D t a x ^ 2)) ^ 2 ≤
        B * 0 := by
      rw [sq_flatNorm, ← hI, ← integral_const_mul]
      refine integral_mono (integrable_flat (hf.continuous.pow 2))
        (integrable_flat (continuous_const.mul hf.continuous)) fun x ↦ ?_
      have k₁ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hB [] le_rfl x)) (hnn a x)
      exact (pow_two _).trans_le k₁
    rw [mul_zero] at h₅
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h₅ (sq_nonneg _))
  have h₆ := hf.eq_zero hnorm x
  have h₇ : D t a x ^ 2 = 0 := by
    rcases mul_eq_zero.mp h₆ with h | h
    · exact absurd h hx
    · exact (mul_eq_zero.mp h).resolve_left (hc.trans_le (hS.le_mass _ _)).ne'
  have h₈ : v t a x - u t a x = 0 := (pow_eq_zero_iff two_ne_zero).mp h₇
  linarith only [h₈]

end NLW
