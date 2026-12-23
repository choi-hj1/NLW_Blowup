module

public import NLW.Acoustic.OuterExactModel
public import NLW.Acoustic.OuterExactUnlift
public import NLW.Acoustic.OuterExactModelWords
public import NLW.Acoustic.OuterSlowBackground
public import NLW.Acoustic.OuterSlowCoefEntry
import all NLW.Acoustic.OuterExactModel
import all NLW.Acoustic.OuterExactUnlift
import all NLW.Acoustic.OuterExactModelWords
import all NLW.Acoustic.OuterExactSlowRead
import all NLW.Acoustic.OuterSlowBackground
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalMixedTame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading residual of a function close to a solution

Section 6.3, the residual of the comparison functions. If the words of a function are close at a
point to those of a solution of the leading equation of finite regularity, the words of its leading
residual are small there. The residual is multiplied by the velocity, so that it is a polynomial in
the derivatives.

The results summarized here hold under the hypotheses of `exists_outerExactModelPoly_close`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The linear part of the residual of the leading equation, without the term with `1 / R`. -/
@[expose] noncomputable def outerExactModelLinear (Q : ℝ) (ν : Angles) (G : Phys → ℝ) (q : Phys) : ℝ :=
  2 * (ν.1 * dampingAmbientWord Q G [some (.inl 0), none] q +
    ν.2 * dampingAmbientWord Q G [some (.inl 1), none] q) +
  q.1 * (2 * dampingAmbientWord Q G [none, none] q) +
  (∑ i : Fin 3, dampingAmbientWord Q G [some (.inr i), some (.inr i)] q) / 2

/-- The residual of the leading equation multiplied by the velocity `R = 2 G_κ`. -/
@[expose] noncomputable def outerExactModelPoly (Q L : ℝ) (ν : Angles) (G : Phys → ℝ) (q : Phys) : ℝ :=
  (2 * dampingAmbientWord Q G [none] q) * (outerExactModelLinear Q ν G q + 2 * L) -
    2 * dampingAmbientWord Q G [none, none] q

theorem outerExactModelPoly_eq {Q L : ℝ} {ν : Angles} {G : Phys → ℝ} {q : Phys}
    (hR : 2 * dampingAmbientWord Q G [none] q ≠ 0) :
    outerExactModelPoly Q L ν G q = (2 * dampingAmbientWord Q G [none] q) * outerExactModel Q L ν G q := by
  have h : (2 * dampingAmbientWord Q G [none] q) * (1 / (2 * dampingAmbientWord Q G [none] q)) = 1 :=
    mul_one_div_cancel hR
  rw [outerExactModelPoly, outerExactModelLinear, outerExactModel]
  linear_combination (2 * dampingAmbientWord Q G [none, none] q) * h

private theorem contDiff_congr_fun {n : ℕ} {u v : Phys → ℝ} (h : ContDiff ℝ n u) (huv : ∀ z, v z = u z) :
    ContDiff ℝ n v := by
  rw [show v = u from funext huv]
  exact h

/-- A function of class `C^n` with its words through order `n` at the point `q` at most `B`. -/
private def Bd (J : ℝ) (n : ℕ) (q : Phys) (u : Phys → ℝ) (B : ℝ) : Prop :=
  ContDiff ℝ n u ∧ ∀ w : List MixedLetter, w.length ≤ n → ‖dampingAmbientWord J u w q‖ ≤ B

variable {J : ℝ} {n : ℕ} {q : Phys} {u v : Phys → ℝ} {B B' : ℝ}

private theorem Bd.nonneg (h : Bd J n q u B) : 0 ≤ B := (norm_nonneg _).trans (h.2 [] (Nat.zero_le _))

private theorem Bd.add (h : Bd J n q u B) (h' : Bd J n q v B') : Bd J n q (fun z ↦ u z + v z) (B + B') := by
  refine ⟨h.1.add h'.1, fun w hw ↦ ?_⟩
  have := (outerExactWord_add_germ (J := J) (q := q) h.1.contDiffAt h'.1.contDiffAt w hw).self_of_nhds
  exact (congrArg norm this).trans_le ((norm_add_le _ _).trans (add_le_add (h.2 w hw) (h'.2 w hw)))

private theorem Bd.const_mul (h : Bd J n q u B) (c : ℝ) : Bd J n q (fun z ↦ c * u z) (|c| * B) := by
  refine ⟨contDiff_const.mul h.1, fun w hw ↦ ?_⟩
  rw [word_const_mul_finite h.1 c w hw, norm_mul, Real.norm_eq_abs c]
  exact mul_le_mul_of_nonneg_left (h.2 w hw) (abs_nonneg c)

private theorem Bd.mul (h : Bd J n q u B) (h' : Bd J n q v B') :
    Bd J n q (fun z ↦ u z * v z) (2 ^ n * (B * B')) :=
  ⟨h.1.mul h'.1, norm_word_mul_germ_le h.1.contDiffAt h'.1.contDiffAt h.nonneg h'.nonneg h.2 h'.2⟩

private theorem Bd.mono (h : Bd J n q u B) (hB : B ≤ B') : Bd J n q u B' :=
  ⟨h.1, fun w hw ↦ (h.2 w hw).trans hB⟩

private theorem Bd.word {N : ℕ} (h : Bd J N q u B) (w : List MixedLetter) (hw : n + w.length ≤ N) :
    Bd J n q (dampingAmbientWord J u w) B :=
  ⟨contDiff_dampingAmbientWord J h.1 w (by omega), fun v hv ↦ by
    rw [← outerExactWord_append]
    exact h.2 _ (by simp; omega)⟩

private theorem word_constant (J c : ℝ) (w : List MixedLetter) (q : Phys) :
    ‖dampingAmbientWord J (fun _ : Phys ↦ c) w q‖ ≤ |c| := by
  cases w with
  | nil => exact le_rfl
  | cons j w =>
    have h (w : List MixedLetter) : dampingAmbientWord J (fun _ : Phys ↦ c) w = (fun _ ↦ c) ∨
        dampingAmbientWord J (fun _ : Phys ↦ c) w = fun _ ↦ 0 := by
      induction w with
      | nil => exact Or.inl rfl
      | cons j w ih =>
        refine Or.inr (funext fun z ↦ ?_)
        rcases ih with ih | ih <;> simp [dampingAmbientWord, ih]
    rcases h (j :: w) with h | h
    · rw [h, Real.norm_eq_abs]
    · rw [h, norm_zero]
      exact abs_nonneg c

private theorem bd_const (J : ℝ) (n : ℕ) (q : Phys) (c : ℝ) : Bd J n q (fun _ ↦ c) |c| :=
  ⟨contDiff_const, fun w _ ↦ word_constant J c w q⟩

private theorem bd_height (J : ℝ) (n : ℕ) (q : Phys) : Bd J n q (fun z ↦ z.1) (|q.1| + 1) := by
  refine ⟨contDiff_fst, fun w _ ↦ ?_⟩
  rcases w.eq_nil_or_concat with rfl | ⟨w, j, rfl⟩
  · exact le_add_of_nonneg_right zero_le_one
  · rw [List.concat_eq_append, outerExactWord_append]
    have h : dampingAmbientWord J (fun z : Phys ↦ z.1) [j] = fun _ ↦ if j = none then (1 : ℝ) else 0 := by
      funext z
      change fderiv ℝ (fun z : Phys ↦ z.1) z (dampingVelocity J j z) = _
      rw [fderiv_fst]
      cases j with
      | none => exact (ite_eq_left rfl).symm
      | some l => exact (ite_eq_right (by simp)).symm
    rw [h]
    refine (word_constant J _ w q).trans ?_
    split_ifs
    · rw [abs_one]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [abs_zero]
      positivity

private theorem slow_pair {ε : ℝ} (hu : ContDiff ℝ 2 u) (i : Fin 3) :
    dampingAmbientWord (ε * J) u [some (.inr i), some (.inr i)] =
      fun z ↦ (ε⁻¹ * ε⁻¹) * dampingAmbientWord J u [some (.inr i), some (.inr i)] z := by
  funext z
  change dampingAmbientWord (ε * J) (dampingAmbientWord (ε * J) u [some (.inr i)]) [some (.inr i)] z = _
  rw [show dampingAmbientWord (ε * J) u [some (.inr i)] = fun z ↦ ε⁻¹ * dampingAmbientWord J u [some (.inr i)] z
    from funext (slow_letter_eq u i), slow_letter_eq]
  have hc : ContDiff ℝ (1 : ℕ) (dampingAmbientWord J u [some (.inr i)]) :=
    contDiff_dampingAmbientWord J (k := 2) (by exact_mod_cast hu) _ (by simp)
  rw [word_const_mul_finite hc ε⁻¹ [some (.inr i)] le_rfl]
  exact (mul_assoc _ _ _).symm

/-- The linear part of the residual. -/
private theorem bd_linear {ε : ℝ} {ν : Angles} (h : Bd J (n + 2) q u B) :
    Bd J n q (outerExactModelLinear (ε * J) ν u)
      ((2 * (|ν.1| + |ν.2|) + 2 ^ (n + 1) * (|q.1| + 1) + 3 / 2 * (ε⁻¹ * ε⁻¹)) * B) := by
  have hu : ContDiff ℝ 2 u := h.1.of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))
  have w₂ (j l : MixedLetter) : Bd J n q (dampingAmbientWord J u [j, l]) B := h.word [j, l] (by simp)
  have e₁ := ((w₂ (some (.inl 0)) none).const_mul ν.1).add ((w₂ (some (.inl 1)) none).const_mul ν.2)
  have e₂ := (bd_height J n q).mul ((w₂ none none).const_mul 2)
  have e₃ (i : Fin 3) := (w₂ (some (.inr i)) (some (.inr i))).const_mul (ε⁻¹ * ε⁻¹)
  have e₄ := (((e₃ 0).add (e₃ 1)).add (e₃ 2)).const_mul (1 / 2)
  have hall := ((e₁.const_mul 2).add e₂).add e₄
  have hfun : outerExactModelLinear (ε * J) ν u = fun z ↦
      2 * (ν.1 * dampingAmbientWord J u [some (.inl 0), none] z +
        ν.2 * dampingAmbientWord J u [some (.inl 1), none] z) +
      z.1 * (2 * dampingAmbientWord J u [none, none] z) +
      1 / 2 * (((ε⁻¹ * ε⁻¹) * dampingAmbientWord J u [some (.inr 0), some (.inr 0)] z +
        (ε⁻¹ * ε⁻¹) * dampingAmbientWord J u [some (.inr 1), some (.inr 1)] z) +
          (ε⁻¹ * ε⁻¹) * dampingAmbientWord J u [some (.inr 2), some (.inr 2)] z) := by
    funext z
    simp only [outerExactModelLinear, Fin.sum_univ_three, slow_pair hu]
    have e₁ : dampingAmbientWord (ε * J) u [some (.inl 0), none] z =
      dampingAmbientWord J u [some (.inl 0), none] z := rfl
    have e₂ : dampingAmbientWord (ε * J) u [some (.inl 1), none] z =
      dampingAmbientWord J u [some (.inl 1), none] z := rfl
    have e₃ : dampingAmbientWord (ε * J) u [none, none] z = dampingAmbientWord J u [none, none] z := rfl
    rw [e₁, e₂, e₃]
    ring
  rw [hfun]
  refine hall.mono (le_of_eq ?_)
  have hi : |ε⁻¹ * ε⁻¹| = ε⁻¹ * ε⁻¹ := abs_mul_self _
  rw [hi, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ]
  ring

/-- Section 6.3: the leading residual of a function close to a solution. For fixed parameters there
is a constant `K` as follows. Let `G`, `f` be of class `C ^ (n + 2)`, let their words through this
order at the point `q` be at most `B` and those of `f - G` at most `η`, and let `|q.1| ≤ κ₀`. If the
words through order `n` at `q` of the residual of `G` multiplied by its velocity vanish, those of
the same quantity for `f` are at most `K η` at `q`. -/
theorem exists_outerExactModelPoly_close (n : ℕ) (ε J L B κ₀ : ℝ) (ν : Angles) : ∃ K ≥ (0 : ℝ),
    ∀ {G f : Phys → ℝ} {q : Phys} {η : ℝ}, |q.1| ≤ κ₀ →
      ContDiff ℝ (n + 2 : ℕ) G → ContDiff ℝ (n + 2 : ℕ) f →
      (∀ w : List MixedLetter, w.length ≤ n + 2 → ‖dampingAmbientWord J G w q‖ ≤ B) →
      (∀ w : List MixedLetter, w.length ≤ n + 2 → ‖dampingAmbientWord J f w q‖ ≤ B) →
      (∀ w : List MixedLetter, w.length ≤ n + 2 → ‖dampingAmbientWord J (fun x ↦ f x - G x) w q‖ ≤ η) →
      (∀ w : List MixedLetter, w.length ≤ n →
        dampingAmbientWord J (outerExactModelPoly (ε * J) L ν G) w q = 0) →
      ∀ w : List MixedLetter, w.length ≤ n →
        ‖dampingAmbientWord J (outerExactModelPoly (ε * J) L ν f) w q‖ ≤ K * η := by
  let S := 2 * (|ν.1| + |ν.2|) + 2 ^ (n + 1) * (|κ₀| + 1) + 3 / 2 * (ε⁻¹ * ε⁻¹)
  have hS : 0 ≤ S := by
    have := mul_self_nonneg ε⁻¹
    positivity
  refine ⟨2 ^ n * (2 * (S * |B| + |2 * L|)) + 2 ^ n * (2 * |B| * S) + 2, by positivity, ?_⟩
  intro G f q η hκ hG hf hGB hfB hη hsol w hw
  have hκ' : |q.1| ≤ |κ₀| := hκ.trans (le_abs_self _)
  let d : Phys → ℝ := fun x ↦ f x - G x
  have bG : Bd J (n + 2) q G |B| := ⟨hG, fun w hw ↦ (hGB w hw).trans (le_abs_self _)⟩
  have bf : Bd J (n + 2) q f |B| := ⟨hf, fun w hw ↦ (hfB w hw).trans (le_abs_self _)⟩
  have bd : Bd J (n + 2) q d η := ⟨hf.sub hG, hη⟩
  have hη₀ := bd.nonneg
  have hSle {x : ℝ} (hx : 0 ≤ x) :
      (2 * (|ν.1| + |ν.2|) + 2 ^ (n + 1) * (|q.1| + 1) + 3 / 2 * (ε⁻¹ * ε⁻¹)) * x ≤ S * x := by
    refine mul_le_mul_of_nonneg_right ?_ hx
    simp only [S]
    gcongr
  have wsub (v : List MixedLetter) (hv : v.length ≤ n + 2) (z : Phys) :
      dampingAmbientWord J d v z = dampingAmbientWord J f v z - dampingAmbientWord J G v z :=
    congrFun (dampingAmbientWord_sub J hf hG v hv) z
  -- The polynomial of the difference.
  have hd₂ : ContDiff ℝ 2 d := bd.1.of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))
  have hG₂ : ContDiff ℝ 2 G := hG.of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))
  have wsub' (v : List MixedLetter) (hv : v.length ≤ 2) (z : Phys) :
      dampingAmbientWord (ε * J) d v z = dampingAmbientWord (ε * J) f v z - dampingAmbientWord (ε * J) G v z :=
    congrFun (dampingAmbientWord_sub (ε * J) (k := 2) (by exact_mod_cast hf₂) (by exact_mod_cast hG₂) v hv) z
  have hlin (z : Phys) : outerExactModelLinear (ε * J) ν d z =
      outerExactModelLinear (ε * J) ν f z - outerExactModelLinear (ε * J) ν G z := by
    simp only [outerExactModelLinear, Fin.sum_univ_three]
    rw [wsub' _ (by simp), wsub' _ (by simp), wsub' _ (by simp), wsub' _ (by simp), wsub' _ (by simp),
      wsub' _ (by simp)]
    ring
  let T : Phys → ℝ := fun z ↦ ((2 * dampingAmbientWord J d [none] z) *
    (outerExactModelLinear (ε * J) ν f z + 2 * L) +
      (2 * dampingAmbientWord J G [none] z) * outerExactModelLinear (ε * J) ν d z) +
        (-2) * dampingAmbientWord J d [none, none] z
  have hpoly (z : Phys) : outerExactModelPoly (ε * J) L ν f z = T z + outerExactModelPoly (ε * J) L ν G z := by
    simp only [T, outerExactModelPoly, hlin, wsub [none] (by simp), wsub [none, none] (by simp)]
    have e₁ (g : Phys → ℝ) : dampingAmbientWord (ε * J) g [none] z = dampingAmbientWord J g [none] z := rfl
    have e₂ (g : Phys → ℝ) : dampingAmbientWord (ε * J) g [none, none] z = dampingAmbientWord J g [none, none] z := rfl
    rw [e₁, e₁, e₂, e₂]
    ring
  have b₁ := ((bd.word (n := n) [none] (by simp)).const_mul 2).mul
    ((bd_linear (ε := ε) (ν := ν) bf).add (bd_const J n q (2 * L)))
  have b₂ := ((bG.word (n := n) [none] (by simp)).const_mul 2).mul (bd_linear (ε := ε) (ν := ν) bd)
  have b₃ := (bd.word (n := n) [none, none] (by simp)).const_mul (-2)
  have bT := (b₁.add b₂).add b₃
  have bP : ContDiff ℝ n (outerExactModelPoly (ε * J) L ν G) := by
    have e₁ := (((bG.word (n := n) [none] (by simp)).const_mul 2).mul
      ((bd_linear (ε := ε) (ν := ν) bG).add (bd_const J n q (2 * L)))).add
        ((bG.word (n := n) [none, none] (by simp)).const_mul (-2))
    refine contDiff_congr_fun e₁.1 fun z ↦ ?_
    have e₂ : dampingAmbientWord (ε * J) G [none] z = dampingAmbientWord J G [none] z := rfl
    have e₃ : dampingAmbientWord (ε * J) G [none, none] z = dampingAmbientWord J G [none, none] z := rfl
    simp only [outerExactModelPoly]
    rw [e₂, e₃]
    ring
  have hsum := (outerExactWord_add_germ (J := J) (q := q) bT.1.contDiffAt bP.contDiffAt w hw).self_of_nhds
  rw [show outerExactModelPoly (ε * J) L ν f = fun z ↦ T z + outerExactModelPoly (ε * J) L ν G z from funext hpoly]
  refine (congrArg norm hsum).trans_le ?_
  simp only [hsol w hw, add_zero]
  refine (bT.2 w hw).trans ?_
  rw [abs_two, abs_neg, abs_two]
  have s₁ := hSle (abs_nonneg B)
  have s₂ := hSle hη₀
  calc _ ≤ 2 ^ n * (2 * η * (S * |B| + |2 * L|)) + 2 ^ n * (2 * |B| * (S * η)) + 2 * η := by gcongr
    _ = _ := by ring

/-- A periodic function of class `C^n` which vanishes on the sphere near a point, for all angles, has
vanishing words through order `n` there, since all letters are tangent to the sphere. -/
theorem outerExactWord_eq_zero_of_sphere {J : ℝ} {n : ℕ} {u : Phys → ℝ} (hu : ContDiff ℝ n u)
    (hup : DampingPeriodic u) {κ : ℝ} {y : UnitSphere}
    (h : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (κ, y), ∀ θ : Angles, u (p.1, (θ, (p.2 : Space))) = 0)
    (w : List MixedLetter) (hw : w.length ≤ n) :
    ∀ᶠ p : ℝ × UnitSphere in 𝓝 (κ, y), ∀ θ : Angles,
      dampingAmbientWord J u w (p.1, (θ, (p.2 : Space))) = 0 := by
  induction w with
  | nil => exact h
  | cons j w ih =>
    simp only [List.length_cons] at hw
    filter_upwards [(ih (by omega)).eventually_nhds] with p hp θ
    let x : OuterTorus × UnitSphere := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), p.2)
    have hd := hasMixedJets_dampingDescend J (p.1 - 1) (p.1 + 1) hu hup w (by omega) j p.1
      ⟨by linarith, by linarith⟩ x
    have hv : dampingDescend (dampingAmbientWord J u (j :: w)) p.1 x =
        dampingAmbientWord J u (j :: w) (p.1, (θ, (p.2 : Space))) := (hup.word _).descend_eq p.1 θ p.2
    have hc : ContinuousAt (fun r : ℝ ↦ (((mixedCurve 1 J j p.1 x r).1,
        ((mixedCurve 1 J j p.1 x r).2).2) : ℝ × UnitSphere)) 0 := by
      cases j with
      | none =>
        change ContinuousAt (fun r : ℝ ↦ ((p.1 + 1 * r, p.2) : ℝ × UnitSphere)) 0
        fun_prop
      | some l =>
        change ContinuousAt (fun r : ℝ ↦ ((p.1, (finiteAcousticTangentialFlow J l r x).2) : ℝ × UnitSphere)) 0
        exact (continuous_const.prodMk (continuous_snd.comp ((continuous_finiteAcousticTangentialFlow J l).comp
          (continuous_id.prodMk continuous_const)))).continuousAt
    have h₀ : (((mixedCurve 1 J j p.1 x 0).1, ((mixedCurve 1 J j p.1 x 0).2).2) : ℝ × UnitSphere) = p := by
      rw [mixedCurve_zero]
    have hev : (fun r ↦ dampingDescend (dampingAmbientWord J u w) (mixedCurve 1 J j p.1 x r).1
        (mixedCurve 1 J j p.1 x r).2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 := by
      have h₁ := (hc.tendsto).eventually (h₀.symm ▸ hp)
      filter_upwards [h₁] with r hr
      generalize (mixedCurve 1 J j p.1 x r) = c at hr ⊢
      obtain ⟨t, ⟨⟨x₁, x₂⟩, z⟩⟩ := c
      obtain ⟨r₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
      obtain ⟨r₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
      exact ((hup.word w).descend_eq t (r₁, r₂) z).trans (hr (r₁, r₂))
    rw [← hv]
    exact hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hev)

/-- The residual entry of the background of a function in a cap is the residual of the leading
equation in words at fixed height. -/
theorem outerSlowModelEntry_eq_outerExactModel {ε J : ℝ} (L : ℝ) (Ω θ : Angles) (y pole : UnitSphere) {r : ℝ}
    (hcap : (y : Space) ∈ acousticSphericalCap pole r) (mode : FiniteGraphNormalization)
    {height G : Phys → ℝ} {t : ℝ} (hG : ContDiffAt ℝ 2 G (height (t, (θ, (y : Space))), (θ, (y : Space)))) :
    outerSlowModelEntry L (acousticCapBackground pole y
      (acousticPhysicalTensorBackground mode ε J Ω height G (t, (θ, (y : Space))))) =
        outerExactModel (ε * J) L (ε⁻¹ • Ω) G (height (t, (θ, (y : Space))), (θ, (y : Space))) := by
  set κ := height (t, (θ, (y : Space))) with hκ
  let B := acousticCapBackground pole y
    (acousticPhysicalTensorBackground mode ε J Ω height G (t, (θ, (y : Space))))
  let e := acousticCapBasis pole y hcap
  have he₀ : e 0 = (y : Space) := acousticCapBasis_apply pole y hcap 0
  let g : ℝ × ℝ × Space → ℝ := fun q ↦ G (dampingOrbit ε Ω θ q)
  have hor : dampingOrbit ε Ω θ (0, κ, (y : Space)) = (κ, θ, (y : Space)) := by simp [dampingOrbit]
  have hg : ContDiffAt ℝ 2 g (0, κ, (y : Space)) := by
    have hG' : ContDiffAt ℝ 2 G (dampingOrbit ε Ω θ (0, κ, (y : Space))) := by rw [hor]; exact hG
    exact hG'.comp _ (contDiff_dampingOrbit ε Ω θ).contDiffAt
  have h₁ : B.2.1.1 = acousticOuterFirst (scaledAcousticGraphJet (ε * J) g 0 κ y e) :=
    acousticCapComparisonFirst_eq_scaledAcousticGraphJet rfl Ω θ y pole hcap G
      (hG.differentiableAt (by simp))
  have h₂ : B.2.1.2 = acousticOuterSecond (scaledAcousticGraphJet (ε * J) g 0 κ y e) :=
    acousticCapComparisonSecond_eq_scaledAcousticGraphJet rfl Ω θ y pole hcap G hG
  have h₃ : (acousticOuterJet B.2.1.1 B.2.1.2).modelRhs L κ 0 = acousticModelGraphRhs (ε * J) L 0 g 0 κ y := by
    rw [h₁, h₂, acousticOuterJet_split]
    exact scaledAcousticGraphJet_modelRhs_eq he₀ hg
  rw [acousticModelGraphRhs_eq_outerExactModel (ε * J) L ε Ω θ κ y hG] at h₃
  rw [← h₃, ScaledAcousticJet.modelRhs, outerSlowModelEntry, outerSlowTimeEntry]
  simp only [acousticOuterJet, ScaledAcousticJet.lapG, zero_mul, add_zero]
  change _ = B.2.1.2 1 + (κ - 1 / B.2.1.1.1) * B.2.1.2 0 + (B.2.1.2 7 + B.2.1.2 9) / 2 + 2 * L
  change B.2.1.2 1 - (1 / B.2.1.1.1 - κ) * B.2.1.2 0 + (B.2.1.2 7 + B.2.1.2 9) / 2 + 2 * L = _
  ring

end NLW
