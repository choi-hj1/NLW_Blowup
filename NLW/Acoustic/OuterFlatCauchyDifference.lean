module

public import NLW.Acoustic.OuterFlatCauchyEnergy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy of the difference of two solutions

Appendix B.2: the energy at order zero of the difference of two solutions, one of which satisfies
its equation only up to a small defect and the other one in the weak sense against the difference.
The coefficient differences are bounded by the difference of the solutions.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

variable {A : Type*} [Fintype A]

/-- A smooth function of the unknowns is Lipschitz on bounded sets. -/
theorem IsFlatCoefficient.exists_lipschitz {Φ : ℝ × FlatPoint × (A → ℝ) → ℝ}
    (hΦ : IsFlatCoefficient Φ) (α β M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc α β, ∀ x, ∀ z z' : A → ℝ, (∀ a, |z a| ≤ M) → (∀ a, |z' a| ≤ M) →
      |Φ (t, x, z') - Φ (t, x, z)| ≤ C * ∑ a, |z' a - z a| := by
  classical
  obtain ⟨C, hC, h⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup 0 (u a) M) →
        FlatSup 0 (flatSubst (inwardTraceDirectional (0, 0, Pi.single a 1) Φ) t u) C)
    (fun a _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
    fun a ↦ ((hΦ.directional _).exists_sup α β 0 M).imp fun _ h ↦ h.2
  refine ⟨C, hC, fun t ht x z z' hz hz' ↦ ?_⟩
  let γ : ℝ → A → ℝ := fun s a ↦ z a + s * (z' a - z a)
  have hd (s : ℝ) : HasDerivAt (fun s ↦ Φ (t, x, γ s)) (∑ a, inwardTraceDirectional
      (0, 0, Pi.single a 1) Φ (t, x, γ s) * (z' a - z a)) s := by
    have h₁ := (hΦ.smooth.differentiable (by simp) (t, x, γ s)).hasFDerivAt
    have h₂ : HasDerivAt (fun s ↦ ((t, x, γ s) : ℝ × FlatPoint × (A → ℝ)))
        (0, 0, fun a ↦ z' a - z a) s :=
      (hasDerivAt_const s t).prodMk ((hasDerivAt_const s x).prodMk (hasDerivAt_pi.mpr fun a ↦
        (((hasDerivAt_id s).mul_const (z' a - z a)).const_add (z a)).congr_deriv (one_mul _)))
    refine (h₁.comp_hasDerivAt s h₂).congr_deriv ?_
    have e : ((0, 0, fun a ↦ z' a - z a) : ℝ × FlatPoint × (A → ℝ)) =
        ∑ a, (z' a - z a) • ((0, 0, Pi.single a 1) : ℝ × FlatPoint × (A → ℝ)) := by
      refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.snd_sum, Prod.fst_sum]) ?_)
      funext b
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
  have hγ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a : A) : |γ s a| ≤ M := by
    have e : γ s a = (1 - s) * z a + s * z' a := by dsimp only [γ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have h₁ := mul_le_mul_of_nonneg_left (hz a) (sub_nonneg.mpr hs.2)
    have h₂ := mul_le_mul_of_nonneg_left (hz' a) hs.1
    linarith only [h₁, h₂]
  have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖∑ a, inwardTraceDirectional (0, 0, Pi.single a 1) Φ
      (t, x, γ s) * (z' a - z a)‖ ≤ C * ∑ a, |z' a - z a| := by
    rw [Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact h a t ht (fun a _ ↦ γ s a) (fun a ↦ IsFlat.const _) (fun a w hw x' ↦ by
      obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
      exact hγ s hs a) [] le_rfl x
  have h₃ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (0 : ℝ) 1) (x := 0)
    (y := 1) (fun s _ ↦ (hd s).hasDerivWithinAt) hb (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
  have e₀ : γ 0 = z := by funext a; dsimp only [γ]; ring
  have e₁ : γ 1 = z' := by funext a; dsimp only [γ]; ring
  rw [e₀, e₁] at h₃
  simpa using h₃

namespace FlatSystem

variable {S : FlatSystem A} {c t : ℝ} {u q v p : A → FlatPoint → ℝ}

/-- The defect of a pair in the system. -/
@[expose] noncomputable def defect (S : FlatSystem A) (t : ℝ) (u q : A → FlatPoint → ℝ) (a : A) :
    FlatPoint → ℝ := fun x ↦ flatSubst (S.mass a) t u x * q a x - S.force t u a x

/-- The energy of the difference with the matrix of the second solution. -/
@[expose] noncomputable def differenceEnergy (S : FlatSystem A) (t : ℝ) (u v : A → FlatPoint → ℝ) :
    ℝ := ∑ a, ∫ x, flatSubst (S.mass a) t v x * (v a x - u a x) ^ 2 ∂flatMeasure

/-- The rate of change of the energy of the difference. -/
@[expose] noncomputable def differenceRate [DecidableEq A] (S : FlatSystem A) (t : ℝ)
    (u q v p : A → FlatPoint → ℝ) : ℝ :=
  ∑ a, ∫ x, (S.massRate t v p a x * (v a x - u a x) ^ 2 +
    2 * (flatSubst (S.mass a) t v x * (p a x - q a x) * (v a x - u a x))) ∂flatMeasure

private theorem difference_term_nonneg (hS : S.IsRegular c) (a : A) :
    0 ≤ ∫ x, flatSubst (S.mass a) t v x * (v a x - u a x) ^ 2 ∂flatMeasure :=
  integral_nonneg fun _ ↦ mul_nonneg (hS.pos.le.trans (hS.le_mass _ _)) (sq_nonneg _)

theorem differenceEnergy_nonneg (hS : S.IsRegular c) : 0 ≤ S.differenceEnergy t u v :=
  Finset.sum_nonneg fun a _ ↦ difference_term_nonneg hS a

theorem sq_difference_le (hS : S.IsRegular c) (hu : ∀ a, IsFlat (u a)) (hv : ∀ a, IsFlat (v a))
    (a : A) : flatNorm (fun x ↦ v a x - u a x) ^ 2 ≤ S.differenceEnergy t u v / c := by
  refine (le_div_iff₀' hS.pos).mpr ?_
  have h₁ : c * flatNorm (fun x ↦ v a x - u a x) ^ 2 ≤
      ∫ x, flatSubst (S.mass a) t v x * (v a x - u a x) ^ 2 ∂flatMeasure := by
    rw [sq_flatNorm, ← integral_const_mul]
    exact integral_mono (integrable_flat ((((hv a).sub (hu a)).continuous.pow 2).const_mul c))
      (integrable_flat (((hS.mass a).isFlat_subst hv t).continuous.mul
        (((hv a).sub (hu a)).continuous.pow 2)))
      fun x ↦ mul_le_mul_of_nonneg_right (hS.le_mass a _) (sq_nonneg _)
  exact h₁.trans (Finset.single_le_sum (f := fun a ↦ ∫ x, flatSubst (S.mass a) t v x *
    (v a x - u a x) ^ 2 ∂flatMeasure) (fun a _ ↦ difference_term_nonneg hS a) (Finset.mem_univ a))

/-- The equation for the difference at a point. -/
theorem mass_mul_difference (hS : S.IsRegular c) (hu : ∀ a, IsFlat (u a))
    (hv : ∀ a, IsFlat (v a)) (a : A) (x : FlatPoint) :
    flatSubst (S.mass a) t v x * (p a x - q a x) =
      S.defect t v p a x - S.defect t u q a x +
        (flatSubst (S.source a) t v x - flatSubst (S.source a) t u x) -
        ∑ i, ∑ b, flatSubst (S.flux i a b) t v x * flatWord [i] (fun x ↦ v b x - u b x) x -
        (flatSubst (S.mass a) t v x - flatSubst (S.mass a) t u x) * q a x := by
  have h₁ : ∑ i, ∑ b, flatSubst (S.flux i a b) t v x * flatWord [i] (fun x ↦ v b x - u b x) x =
      ∑ i, ∑ b, flatSubst (S.flux i a b) t v x * flatWord [i] (v b) x -
        ∑ i, ∑ b, flatSubst (S.flux i a b) t u x * flatWord [i] (u b) x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [flatWord_sub (hv b) (hu b)]
    have : flatSubst (S.flux i a b) t u x = flatSubst (S.flux i a b) t v x :=
      hS.flux_free _ _ _ _ _ _ _
    rw [this]
    ring
  rw [h₁]
  unfold defect force
  ring

/-- Appendix B.2, uniqueness and convergence: the rate of change of the energy of the difference of
two solutions. The constant depends on the system, on the range of times and on the supremum bound
`M` of the two solutions and their time derivatives; the defect of the first solution enters with
its square. -/
theorem IsRegular.exists_difference_rate_le [DecidableEq A] (hS : S.IsRegular c) (α β M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc α β, ∀ {u q v p : A → FlatPoint → ℝ}, (∀ a, IsFlat (u a)) →
      (∀ a, IsFlat (q a)) → (∀ a, IsFlat (v a)) → (∀ a, IsFlat (p a)) → (∀ a x, |u a x| ≤ M) →
      (∀ a x, |q a x| ≤ M) → (∀ a x, |v a x| ≤ M) → (∀ a x, |p a x| ≤ M) →
      (∀ a, ∫ x, S.defect t v p a x * (v a x - u a x) ∂flatMeasure = 0) → ∀ ϱ, 0 ≤ ϱ →
      (∀ a, flatNorm (S.defect t u q a) ≤ ϱ) →
        |S.differenceRate t u q v p| ≤ C * (ϱ ^ 2 + S.differenceEnergy t u v) := by
  have hc := hS.pos
  obtain ⟨C₁, hC₁, h₁⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ x, ∀ z z' : A → ℝ, (∀ a, |z a| ≤ M) → (∀ a, |z' a| ≤ M) →
      |S.source a (t, x, z') - S.source a (t, x, z)| ≤ C * ∑ a, |z' a - z a|)
    (fun a _ _ hC h t ht x z z' hz hz' ↦ (h t ht x z z' hz hz').trans
      (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    fun a ↦ ((hS.source a).exists_lipschitz α β M).imp fun _ h ↦ h.2
  obtain ⟨C₂, hC₂, h₂⟩ := exists_common_constant (ι := A)
    (P := fun a C ↦ ∀ t ∈ Icc α β, ∀ x, ∀ z z' : A → ℝ, (∀ a, |z a| ≤ M) → (∀ a, |z' a| ≤ M) →
      |S.mass a (t, x, z') - S.mass a (t, x, z)| ≤ C * ∑ a, |z' a - z a|)
    (fun a _ _ hC h t ht x z z' hz hz' ↦ (h t ht x z z' hz hz').trans
      (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    fun a ↦ ((hS.mass a).exists_lipschitz α β M).imp fun _ h ↦ h.2
  obtain ⟨C₃, hC₃, h₃⟩ := hS.exists_flux_sup α β 1
  obtain ⟨C₄, hC₄, h₄⟩ := exists_common_constant (ι := A × Option A)
    (P := fun p C ↦ ∀ t ∈ Icc α β, ∀ u : A → FlatPoint → ℝ, (∀ a, IsFlat (u a)) →
      (∀ a, FlatSup 0 (u a) M) → FlatSup 0 (flatSubst (inwardTraceDirectional
        (p.2.elim (1, 0, 0) fun b ↦ (0, 0, Pi.single b 1)) (S.mass p.1)) t u) C)
    (fun p _ _ hC h t ht u hu hM ↦ (h t ht u hu hM).mono hC)
    fun p ↦ (((hS.mass p.1).directional _).exists_sup α β 0 M).imp fun _ h ↦ h.2
  set NA : ℝ := ((Finset.univ : Finset A).card : ℝ)
  set NB : ℝ := ((Finset.univ : Finset BootLetter).card : ℝ)
  have hNA : 0 ≤ NA := Nat.cast_nonneg _
  have hNB : 0 ≤ NB := Nat.cast_nonneg _
  set Mp := max M 0
  have hMp : 0 ≤ Mp := le_max_right _ _
  -- The constant in terms of the sum of the squares of the norms.
  let K := NA * (C₄ + NA * (C₄ * Mp)) + 2 * (NA * (1 + C₁ * NA + C₂ * NA * Mp) +
    NB * (NA * (NA * C₃)))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨2 * NA + K / c, by positivity, ?_⟩
  intro t ht u q v p hu hq hv hp hu₀ hq₀ hv₀ hp₀ horth ϱ hϱ hdef
  set H := S.differenceEnergy t u v with hH
  have hH₀ : 0 ≤ H := differenceEnergy_nonneg hS
  set D : A → FlatPoint → ℝ := fun a x ↦ v a x - u a x with hD
  have hDf (a : A) : IsFlat (D a) := (hv a).sub (hu a)
  set y := √(H / c) with hy
  have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
  have hysq : y ^ 2 = H / c := Real.sq_sqrt (div_nonneg hH₀ hc.le)
  have hDn (a : A) : flatNorm (D a) ≤ y :=
    Real.le_sqrt_of_sq_le (sq_difference_le hS hu hv a)
  have hmf (a : A) := (hS.mass a).isFlat_subst hv t
  have hmu (a : A) := (hS.mass a).isFlat_subst hu t
  have hsv (a : A) := (hS.source a).isFlat_subst hv t
  have hsu (a : A) := (hS.source a).isFlat_subst hu t
  have hdu (a : A) : IsFlat (S.defect t u q a) := isFlat_defect hS hu hq t a
  have hdv (a : A) : IsFlat (S.defect t v p a) := isFlat_defect hS hv hp t a
  -- A bound by the sum of the differences.
  have hlip {g : FlatPoint → ℝ} (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ x, |g x| ≤ C * ∑ a, |D a x|) : flatNorm g ≤ C * NA * y := by
    have hs : Continuous fun x ↦ ∑ a, |D a x| :=
      continuous_finsetSum _ fun a _ ↦ (hDf a).continuous.abs
    have k₁ : flatNorm g ≤ C * flatNorm fun x ↦ ∑ a, |D a x| :=
      flatNorm_le_mul hg hs hC fun x ↦ (h x).trans_eq (by
        rw [abs_of_nonneg (Finset.sum_nonneg fun a _ ↦ abs_nonneg _)])
    have k₂ : flatNorm (fun x ↦ ∑ a, |D a x|) ≤ NA * y := by
      refine (flatNorm_sum_le _ fun a _ ↦ (hDf a).continuous.abs).trans
        ((Finset.sum_le_sum fun a _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
      have e : flatNorm (fun x ↦ |D a x|) = flatNorm (D a) := by
        unfold flatNorm
        simp only [sq_abs]
      rw [e]
      exact hDn a
    exact (k₁.trans (mul_le_mul_of_nonneg_left k₂ hC)).trans_eq (by ring)
  have n₁ (a : A) : flatNorm (fun x ↦ flatSubst (S.source a) t v x - flatSubst (S.source a) t u x) ≤
      C₁ * NA * y := hlip ((hsv a).sub (hsu a)).continuous hC₁ fun x ↦
    h₁ a t ht x _ _ (fun b ↦ hu₀ b x) fun b ↦ hv₀ b x
  have n₂ (a : A) : flatNorm (fun x ↦ (flatSubst (S.mass a) t v x - flatSubst (S.mass a) t u x) *
      q a x) ≤ C₂ * Mp * NA * y := by
    refine hlip (((hmf a).sub (hmu a)).mul (hq a)).continuous (by positivity) fun x ↦ ?_
    rw [abs_mul]
    have k₁ := h₂ a t ht x (fun b ↦ u b x) (fun b ↦ v b x) (fun b ↦ hu₀ b x) fun b ↦ hv₀ b x
    have k₂ : |q a x| ≤ Mp := (hq₀ a x).trans (le_max_left _ _)
    have k₃ : 0 ≤ C₂ * ∑ b, |D b x| :=
      mul_nonneg hC₂ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact (mul_le_mul k₁ k₂ (abs_nonneg _) k₃).trans_eq (by ring)
  -- The principal terms.
  have hfx (i : BootLetter) (a b : A) := (hS.flux i a b).isFlat_subst hv t
  let J (a : A) : ℝ := ∫ x, flatSubst (S.mass a) t v x * (p a x - q a x) * D a x ∂flatMeasure
  let Jf (i : BootLetter) (a b : A) : ℝ :=
    ∫ x, flatSubst (S.flux i a b) t v x * flatWord [i] (D b) x * D a x ∂flatMeasure
  have hJ (a : A) : J a = ∫ x, (S.defect t v p a x * D a x - S.defect t u q a x * D a x +
      ((flatSubst (S.source a) t v x - flatSubst (S.source a) t u x) * D a x) -
      ∑ i, ∑ b, flatSubst (S.flux i a b) t v x * flatWord [i] (D b) x * D a x -
      (flatSubst (S.mass a) t v x - flatSubst (S.mass a) t u x) * q a x * D a x) ∂flatMeasure := by
    dsimp only [J]
    congr 1
    funext x
    rw [mass_mul_difference hS hu hv a x]
    simp only [← Finset.sum_mul]
    ring
  have hJ' (a : A) : |J a + ∑ i, ∑ b, Jf i a b| ≤
      ϱ * y + C₁ * NA * y * y + C₂ * Mp * NA * y * y := by
    have i₁ := integrable_flat ((hdv a).mul (hDf a)).continuous
    have i₂ := integrable_flat ((hdu a).mul (hDf a)).continuous
    have i₃ := integrable_flat (((hsv a).sub (hsu a)).mul (hDf a)).continuous
    have i₄ (i : BootLetter) (b : A) :=
      integrable_flat (((hfx i a b).mul ((hDf b).word [i])).mul (hDf a)).continuous
    have i₅ := integrable_flat ((((hmf a).sub (hmu a)).mul (hq a)).mul (hDf a)).continuous
    have i₄' := integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ i₄ i b
    have k₁ := integral_sub (((i₁.sub i₂).add i₃).sub i₄') i₅
    have k₂ := integral_sub ((i₁.sub i₂).add i₃) i₄'
    have k₃ := integral_add (i₁.sub i₂) i₃
    have k₄ := integral_sub i₁ i₂
    have k₅ : ∫ x, ∑ i, ∑ b, flatSubst (S.flux i a b) t v x * flatWord [i] (D b) x * D a x
        ∂flatMeasure = ∑ i, ∑ b, Jf i a b := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun b _ ↦ i₄ i b]
      exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun b _ ↦ i₄ i b
    have k₆ : J a = _ := (hJ a).trans k₁
    have b₁ := abs_integral_mul_le_flatNorm (hdu a).continuous (hDf a).continuous
    have b₂ := abs_integral_mul_le_flatNorm ((hsv a).sub (hsu a)).continuous (hDf a).continuous
    have b₃ := abs_integral_mul_le_flatNorm (((hmf a).sub (hmu a)).mul (hq a)).continuous
      (hDf a).continuous
    have c₁ := b₁.trans (mul_le_mul (hdef a) (hDn a) (flatNorm_nonneg _) hϱ)
    have c₂ := b₂.trans (mul_le_mul (n₁ a) (hDn a) (flatNorm_nonneg _) (by positivity))
    have c₃ := b₃.trans (mul_le_mul (n₂ a) (hDn a) (flatNorm_nonneg _) (by positivity))
    simp only [Pi.sub_apply, Pi.add_apply] at k₂ k₃ k₄ k₆
    rw [k₂, k₃, k₄, k₅, horth a] at k₆
    rw [k₆, abs_le]
    rw [abs_le] at c₁ c₂ c₃
    constructor <;> linarith only [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2]
  have hsym : |∑ i, ∑ a, ∑ b, Jf i a b| ≤ NB * (NA * (NA * (C₃ * (y * y)))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    exact abs_symmetric_flux_le i (hfx i) (fun a b x ↦ hS.flux_symm i a b _) hDf
      (fun a b ↦ h₃ i a b t ht v) hDn
  have hJs : |∑ a, J a| ≤ NA * (ϱ * y + C₁ * NA * y * y + C₂ * Mp * NA * y * y) +
      NB * (NA * (NA * (C₃ * (y * y)))) := by
    have e : ∑ a, J a = ∑ a, (J a + ∑ i, ∑ b, Jf i a b) - ∑ i, ∑ a, ∑ b, Jf i a b := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i a ↦ ∑ b, Jf i a b),
        add_sub_cancel_right]
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ hsym)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ hJ' a).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  -- The time derivative of the time matrix.
  have hrate (a : A) (x : FlatPoint) : |S.massRate t v p a x| ≤ C₄ + NA * (C₄ * Mp) := by
    have hv₀' (a : A) : FlatSup 0 (v a) M := fun w hw x ↦ by
      obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
      exact hv₀ a x
    refine (abs_add_le _ _).trans (add_le_add (h₄ (a, none) t ht v hv hv₀' [] le_rfl x) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [abs_mul]
    exact mul_le_mul (h₄ (a, some b) t ht v hv hv₀' [] le_rfl x)
      ((hp₀ b x).trans (le_max_left _ _)) (abs_nonneg _) hC₄
  have hrf (a : A) : IsFlat (S.massRate t v p a) :=
    (((hS.mass a).directional _).isFlat_subst hv t).add (IsFlat.sum _ fun b ↦
      (((hS.mass a).directional _).isFlat_subst hv t).mul (hp b))
  have t₁ (a : A) : |∫ x, S.massRate t v p a x * D a x ^ 2 ∂flatMeasure| ≤
      (C₄ + NA * (C₄ * Mp)) * y ^ 2 := by
    have e : ∫ x, S.massRate t v p a x * D a x ^ 2 ∂flatMeasure =
        ∫ x, S.massRate t v p a x * D a x * D a x ∂flatMeasure := by
      congr 1
      funext x
      ring
    rw [e]
    have k₁ : 0 ≤ C₄ + NA * (C₄ * Mp) := by positivity
    have k₂ := (flatNorm_mul_le (hrf a).continuous (hDf a).continuous (hrate a)).trans
      (mul_le_mul_of_nonneg_left (hDn a) k₁)
    refine (abs_integral_mul_le_flatNorm ((hrf a).mul (hDf a)).continuous (hDf a).continuous).trans ?_
    exact (mul_le_mul k₂ (hDn a) (flatNorm_nonneg _) (mul_nonneg k₁ hy₀)).trans_eq (by ring)
  have hE : S.differenceRate t u q v p =
      ∑ a, ∫ x, S.massRate t v p a x * D a x ^ 2 ∂flatMeasure + 2 * ∑ a, J a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h₇ := integral_add (integrable_flat ((hrf a).continuous.mul ((hDf a).continuous.pow 2)))
      (integrable_flat ((((hmf a).mul ((hp a).sub (hq a))).mul (hDf a)).continuous.const_mul 2))
    rw [integral_const_mul] at h₇
    exact h₇
  rw [hE]
  have b₄ : |∑ a, ∫ x, S.massRate t v p a x * D a x ^ 2 ∂flatMeasure| ≤
      NA * ((C₄ + NA * (C₄ * Mp)) * y ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ t₁ a).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  have b₅ : |2 * ∑ a, J a| ≤ 2 * (NA * (ϱ * y + C₁ * NA * y * y + C₂ * Mp * NA * y * y) +
      NB * (NA * (NA * (C₃ * (y * y))))) := by
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left hJs zero_le_two
  refine (abs_add_le _ _).trans ((add_le_add b₄ b₅).trans ?_)
  have b₆ : 2 * (NA * (ϱ * y)) ≤ NA * (ϱ ^ 2 + y ^ 2) := by
    have := mul_nonneg hNA (sq_nonneg (ϱ - y))
    linarith only [this]
  have b₇ : (2 * NA + K / c) * (ϱ ^ 2 + H) = 2 * NA * ϱ ^ 2 + 2 * NA * H + K / c * ϱ ^ 2 + K * y ^ 2 := by
    rw [hysq]
    ring
  rw [b₇]
  have b₈ : 0 ≤ K / c * ϱ ^ 2 := by positivity
  have b₉ : 0 ≤ NA * ϱ ^ 2 := by positivity
  have b₁₀ : 0 ≤ NA * H := by positivity
  have b₁₁ : 0 ≤ NA * y ^ 2 := by positivity
  dsimp only [K]
  linarith only [b₆, b₈, b₉, b₁₀, b₁₁]

end FlatSystem

end NLW
