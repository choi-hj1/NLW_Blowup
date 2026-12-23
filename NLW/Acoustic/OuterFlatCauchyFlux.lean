module

public import NLW.Acoustic.OuterFlatCauchyCone

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The flux through the cones and uniqueness

Lemma B.4(iii), shrinking domains: the flux through the levels of a cone is outward if `A ≥ 49 t /
100`, `|d_B| ≤ 21 / 10` and the slow transport coefficients are at most `(κ / 2 + C / 200) ε` with
`C ≥ 4` and `3 κ ≤ C`. The constants leave room for times slightly after `3 / 2`. So two solutions
of the extended system which agree on the base of a cone agree on the cone, under these bounds for
one of them.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {o : ℝ × ℝ} {L : ℝ} {y₀ : ℝ × ℝ} {B θ β C κ ε R₀ : ℝ}

/-- The quadratic inequality for the flux. -/
private theorem flux_quadratic {t A d a b x y₁ y₂ n₁ n₂ : ℝ} (hε : 0 < ε) (ht : 0 < t) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) (hA : 49 / 100 * t ≤ A) (hd : |d| ≤ 21 / 10)
    (ha : |a| ≤ (κ / 2 + C / 200) * ε) (hb : |b| ≤ (κ / 2 + C / 200) * ε)
    (hn : n₁ ^ 2 + n₂ ^ 2 ≤ 1) :
    -(n₁ * (a * x ^ 2 + d * (x * y₁)) + n₂ * (b * x ^ 2 + d * (x * y₂))) ≤
      3 / 4 * outgoingReachSpeed C ε t * (A * x ^ 2 + (y₁ ^ 2 + y₂ ^ 2)) := by
  have hst := Real.sqrt_pos.mpr ht
  have hsq := Real.mul_self_sqrt ht.le
  set s := √t
  have hn₁ : |n₁| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    linarith only [hn, sq_nonneg n₂]
  have hn₂ : |n₂| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    linarith only [hn, sq_nonneg n₁]
  -- The transport.
  have h₁ : |(n₁ * a + n₂ * b) * x ^ 2| ≤ (κ + C / 100) * ε * x ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have k₁ := mul_le_mul hn₁ ha (abs_nonneg _) zero_le_one
    have k₂ := mul_le_mul hn₂ hb (abs_nonneg _) zero_le_one
    linarith only [k₁, k₂]
  -- The coupling.
  have h₂ : |d * (x * (n₁ * y₁ + n₂ * y₂))| ≤
      2 / s * (49 / 100 * t * x ^ 2 + (y₁ ^ 2 + y₂ ^ 2)) * (3 / 4) := by
    have k₁ : (n₁ * y₁ + n₂ * y₂) ^ 2 ≤ y₁ ^ 2 + y₂ ^ 2 := by
      have k₂ := sq_nonneg (n₁ * y₂ - n₂ * y₁)
      have k₃ := mul_le_mul_of_nonneg_right hn (add_nonneg (sq_nonneg y₁) (sq_nonneg y₂))
      linarith only [k₂, k₃]
    set m := n₁ * y₁ + n₂ * y₂
    have k₄ : 21 / 10 * |x * m| ≤ 3 / 2 * (49 / 100 * t * x ^ 2 + m ^ 2) / s := by
      rw [le_div_iff₀ hst, abs_mul]
      have k₅ := sq_nonneg (7 / 10 * s * |x| - |m|)
      have k₆ : (s * |x|) ^ 2 = t * x ^ 2 := by rw [mul_pow, sq_abs, pow_two, hsq]
      have k₇ : |m| ^ 2 = m ^ 2 := sq_abs m
      linarith only [k₅, k₆, k₇]
    rw [abs_mul]
    refine ((mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans k₄).trans ?_
    have k₈ : 3 / 2 * (49 / 100 * t * x ^ 2 + m ^ 2) / s ≤
        3 / 2 * (49 / 100 * t * x ^ 2 + (y₁ ^ 2 + y₂ ^ 2)) / s :=
      div_le_div_of_nonneg_right (by linarith only [k₁]) hst.le
    refine k₈.trans_eq ?_
    ring
  -- The speed.
  have hspeed : outgoingReachSpeed C ε t = C / 2 / s + C * ε / t := by
    unfold outgoingReachSpeed
    ring
  have h₃ : (κ + C / 100) * ε * x ^ 2 ≤ 3 / 4 * (C * ε / t) * (A * x ^ 2) := by
    have k₁ : (κ + C / 100) * ε ≤ 3 / 4 * (C * ε / t) * (49 / 100 * t) := by
      have e : 3 / 4 * (C * ε / t) * (49 / 100 * t) = 147 / 400 * C * ε := by
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith only [hCκ, hC]) hε.le
    have k₂ : 0 ≤ 3 / 4 * (C * ε / t) := by positivity
    have k₃ := mul_le_mul_of_nonneg_left hA k₂
    have k₄ := mul_le_mul_of_nonneg_right (k₁.trans k₃) (sq_nonneg x)
    exact k₄.trans_eq (by ring)
  have h₄ : 2 / s * (49 / 100 * t * x ^ 2 + (y₁ ^ 2 + y₂ ^ 2)) * (3 / 4) ≤
      3 / 4 * (C / 2 / s) * (A * x ^ 2 + (y₁ ^ 2 + y₂ ^ 2)) := by
    have k₁ : 2 / s ≤ C / 2 / s := div_le_div_of_nonneg_right (by linarith only [hC]) hst.le
    have k₂ : 49 / 100 * t * x ^ 2 + (y₁ ^ 2 + y₂ ^ 2) ≤ A * x ^ 2 + (y₁ ^ 2 + y₂ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hA (sq_nonneg x)) le_rfl
    have k₃ := mul_le_mul k₁ k₂ (by positivity) (by positivity)
    linarith only [k₃]
  have h₅ : 0 ≤ 3 / 4 * (C * ε / t) * (y₁ ^ 2 + y₂ ^ 2) := by positivity
  rw [hspeed]
  have h₆ := (abs_le.mp h₁).1
  have h₇ := (abs_le.mp h₂).1
  linarith only [h₃, h₄, h₅, h₆, h₇]

/-- The spatial derivatives of the weight where its level is positive. -/
private theorem flatWord_weight (hθ : 0 < θ) (hε : 0 < ε) (hR : 0 < R₀) (hL : 0 < L) (hB : 0 ≤ B)
    (h₁ : |y₀.1 - o.1| + B ≤ L / 16) (h₂ : |y₀.2 - o.2| + B ≤ L / 16) {t : ℝ} (ht : 0 < t)
    (hβ : β - 3 / 4 * outgoingReach C ε R₀ t ≤ B) {x : FlatPoint} (hx : x ∈ flatCube)
    (hpos : 0 < coneLevel o L y₀ B θ β C ε R₀ t x) (l : BootLetter) :
    flatWord [l] (fun x ↦ Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t x)) x =
      deriv Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t x) *
        -(L * (match l with
          | Sum.inl _ => 0
          | Sum.inr i => (if i = 0 then ((flatChart o L x).1 - y₀).1 else ((flatChart o L x).1 - y₀).2) /
              coneRadius θ y₀ (flatChart o L x).1)) := by
  have hflat := (isFlatWeight_cone (o := o) (L := L) (y₀ := y₀) (B := B) (β := β) (C := C) hε hR hθ
    (J := {t}) (fun s hs ↦ by rw [mem_singleton_iff.mp hs]; exact ht)).flat t (mem_singleton t)
  refine flatWord_single_eq hflat l x ?_
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  -- The level along the line, near the point.
  obtain ⟨hin, -, -⟩ := inner_of_level_pos hL hB h₁ h₂ hβ hx hpos
  have hline : Continuous fun s : ℝ ↦ x + s • flatDir l := by fun_prop
  have hlevc : Continuous fun x ↦ coneLevel o L y₀ B θ β C ε R₀ t x := by
    unfold coneLevel
    exact continuous_const.sub (Real.continuous_sqrt.comp
      (continuous_const.add (isFlat_distance o L y₀ B).continuous))
  have hcube : ∀ᶠ s : ℝ in 𝓝 0, x + s • flatDir l ∈ flatInner ∩
      {x | 0 < coneLevel o L y₀ B θ β C ε R₀ t x} := by
    refine hline.continuousAt.eventually_mem ((isOpen_flatInner.inter
      (isOpen_lt continuous_const hlevc)).mem_nhds ?_)
    rw [zero_smul, add_zero]
    exact ⟨hin, hpos⟩
  -- Points near the center with positive level have the unmodified distance.
  have hdist {z : FlatPoint} (hz : z ∈ flatInner) (hzp : 0 < coneLevel o L y₀ B θ β C ε R₀ t z) :
      flatDistance o L y₀ B z = planarNormSq ((flatChart o L z).1 - y₀) := by
    obtain ⟨z', hz', hzz⟩ := exists_flat_cell z
    have hz₁ : z.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      have k₁ := abs_lt.mp hz.1
      have k₂ := abs_lt.mp hz.2
      exact ⟨⟨by linarith only [k₁.1], by linarith only [k₁.2]⟩,
        ⟨by linarith only [k₂.1], by linarith only [k₂.2]⟩⟩
    -- The level does not depend on the angles.
    have hz₀ : ((z.1, (0, 0)) : FlatPoint) ∈ flatCube :=
      ⟨hz₁, ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
    have hpos₀ : 0 < coneLevel o L y₀ B θ β C ε R₀ t (z.1, (0, 0)) := hzp
    obtain ⟨-, hone, -⟩ := inner_of_level_pos hL hB h₁ h₂ hβ hz₀ hpos₀
    have hone' : flatNearSlow z = 1 := hone
    unfold flatDistance
    rw [hone', one_mul, sub_self, zero_mul, add_zero]
  have hr : 0 < coneRadius θ y₀ (flatChart o L x).1 := Real.sqrt_pos.mpr (by
    have := planarNormSq_nonneg' ((flatChart o L x).1 - y₀)
    positivity)
  have hc := flatChart_inner (o := o) (L := L) hin
  -- The squared distance along the line.
  let D : ℝ := match l with
    | Sum.inl _ => 0
    | Sum.inr i => 2 * L * (if i = 0 then ((flatChart o L x).1 - y₀).1 else ((flatChart o L x).1 - y₀).2)
  have hsqd : HasDerivAt (fun s : ℝ ↦ planarNormSq ((flatChart o L (x + s • flatDir l)).1 - y₀)) D 0 := by
    have hev : (fun s : ℝ ↦ planarNormSq ((flatChart o L (x + s • flatDir l)).1 - y₀)) =ᶠ[𝓝 0]
        fun s ↦ (o.1 + L * (x.1.1 + s * (flatDir l).1.1 - 1 / 2) - y₀.1) ^ 2 +
          (o.2 + L * (x.1.2 + s * (flatDir l).1.2 - 1 / 2) - y₀.2) ^ 2 := by
      filter_upwards [hcube] with s hs
      rw [flatChart_inner hs.1]
      rfl
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hlin (a b r y : ℝ) : HasDerivAt (fun s : ℝ ↦ (a + L * (b + s * r - 1 / 2) - y) ^ 2)
        (2 * (a + L * (b - 1 / 2) - y) * (L * r)) 0 := by
      have k : HasDerivAt (fun s : ℝ ↦ a + L * (b + s * r - 1 / 2) - y) (L * r) 0 := by
        have := ((((((hasDerivAt_id (0 : ℝ)).mul_const r).const_add b).sub_const (1 / 2)).const_mul
          L).const_add a).sub_const y
        simpa using this
      refine (k.fun_pow 2).congr_deriv ?_
      simp
    refine ((hlin o.1 x.1.1 (flatDir l).1.1 y₀.1).add
      (hlin o.2 x.1.2 (flatDir l).1.2 y₀.2)).congr_deriv ?_
    dsimp only [D]
    rw [hc]
    rcases l with i | i <;> fin_cases i <;> simp [flatDir] <;> ring
  have hroot : HasDerivAt (fun s : ℝ ↦ √(θ ^ 2 + planarNormSq ((flatChart o L
      (x + s • flatDir l)).1 - y₀))) (D / (2 * coneRadius θ y₀ (flatChart o L x).1)) 0 := by
    have k := (hsqd.const_add (θ ^ 2)).sqrt (by
      rw [zero_smul, add_zero]
      have := planarNormSq_nonneg' ((flatChart o L x).1 - y₀)
      positivity)
    rw [zero_smul, add_zero] at k
    exact k
  have hlevel : HasDerivAt (fun s : ℝ ↦ coneLevel o L y₀ B θ β C ε R₀ t (x + s • flatDir l))
      (-(D / (2 * coneRadius θ y₀ (flatChart o L x).1))) 0 := by
    refine (hroot.const_sub (β - 3 / 4 * outgoingReach C ε R₀ t)).congr_of_eventuallyEq ?_
    filter_upwards [hcube] with s hs
    unfold coneLevel
    rw [hdist hs.1 hs.2]
  have hfin := ((hsm.differentiable (by simp)
    (coneLevel o L y₀ B θ β C ε R₀ t (x + (0 : ℝ) • flatDir l))).hasDerivAt).comp (0 : ℝ) hlevel
  rw [zero_smul, add_zero] at hfin
  refine hfin.congr_deriv ?_
  congr 1
  dsimp only [D]
  rcases l with i | i
  · simp
  · field_simp

namespace OuterProfile

variable {O : OuterProfile} {F : OuterFrame}

/-- Appendix B.2, the flux condition on the cones for the extended system. -/
theorem weight_flux_le (hO : O.Smooth) (hp : O.Periodic) (hU : ∀ z, O.speed F ε z ≠ 0) {c : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) (hε : 0 < ε) (hR : 0 < R₀) (hL : 0 < L) (hB : 0 ≤ B) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) (h₁ : |y₀.1 - o.1| + B ≤ L / 16) (h₂ : |y₀.2 - o.2| + B ≤ L / 16) {t : ℝ}
    (ht : 0 < t) (hβ : β - 3 / 4 * outgoingReach C ε R₀ t ≤ B) {v : Option (Fin 2) → FlatPoint → ℝ}
    (hv : ∀ a, IsFlat (v a))
    (hcone : ∀ x ∈ flatInner, coneRadius θ y₀ (flatChart o L x).1 <
      β - 3 / 4 * outgoingReach C ε R₀ t →
        49 / 100 * t ≤ flatSubst ((O.flatSystem F ε o L c).mass none) t v x ∧
        |O.d ε (t, flatChart o L x)| ≤ 21 / 10 ∧ ∀ i, |outerCoeff F.D (Sum.inr i) / ε +
          O.T₁ F ε (Sum.inr i) (t, flatChart o L x)| ≤ (κ / 2 + C / 200) * ε)
    (x : FlatPoint) (ξ : Option (Fin 2) → ℝ) :
    deriv Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t x) *
        -(3 / 4 * outgoingReachSpeed C ε t) *
          ∑ a, flatSubst ((O.flatSystem F ε o L c).mass a) t v x * ξ a ^ 2 +
      ∑ i, flatWord [i] (fun x ↦ Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t x)) x *
        ∑ a, ∑ b, flatSubst ((O.flatSystem F ε o L c).flux i a b) t v x * (ξ b * ξ a) ≤ 0 := by
  have hreg := isRegular_flatSystem (F := F) (ε := ε) hO hp hU o L hc
  have hW : IsFlat fun x ↦ Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t x) :=
    (isFlatWeight_cone (o := o) (L := L) (y₀ := y₀) (B := B) (β := β) (C := C) hε hR hθ
      (J := {t}) (fun s hs ↦ by rw [mem_singleton_iff.mp hs]; exact ht)).flat t (mem_singleton t)
  -- Reduction to the period cell.
  obtain ⟨y, hy, hxy⟩ := exists_flat_cell x
  have k₁ : coneLevel o L y₀ B θ β C ε R₀ t x = coneLevel o L y₀ B θ β C ε R₀ t y :=
    hxy _ fun l z ↦ by
      unfold coneLevel
      rw [(isFlat_distance o L y₀ B).periodic]
  have k₂ (i : BootLetter) := hxy _ (hW.word [i]).periodic
  have k₃ (a : Option (Fin 2)) := hxy _ ((hreg.mass a).isFlat_subst hv t).periodic
  have k₄ (i : BootLetter) (a b : Option (Fin 2)) := hxy _ ((hreg.flux i a b).isFlat_subst hv t).periodic
  rw [k₁]
  simp only [k₂, k₃, k₄]
  clear k₁ k₂ k₃ k₄ hxy x
  rcases le_or_gt (coneLevel o L y₀ B θ β C ε R₀ t y) 0 with hle | hpos
  · -- The weight has a minimum.
    have hzero : Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t y) = 0 :=
      Real.smoothTransition.zero_of_nonpos hle
    have hder (i : BootLetter) :
        flatWord [i] (fun x ↦ Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t x)) y = 0 := by
      have h₃ := hasDerivAt_flatWord hW i y 0
      have hmin : IsLocalMin (fun s : ℝ ↦ Real.smoothTransition
          (coneLevel o L y₀ B θ β C ε R₀ t (y + s • flatDir i))) 0 := by
        refine Filter.Eventually.of_forall fun s ↦ ?_
        change Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t (y + (0 : ℝ) • flatDir i)) ≤ _
        rw [zero_smul, add_zero, hzero]
        exact Real.smoothTransition.nonneg _
      have h₄ := hmin.hasDerivAt_eq_zero h₃
      rwa [zero_smul, add_zero] at h₄
    simp only [hder, deriv_smoothTransition_eq_zero hle, zero_mul, Finset.sum_const_zero, add_zero,
      le_refl]
  · obtain ⟨hin, -, hrad⟩ := inner_of_level_pos hL hB h₁ h₂ hβ hy hpos
    obtain ⟨hA, hd, hslow⟩ := hcone y hin hrad
    set D := deriv Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t y)
    have hD : 0 ≤ D := deriv_smoothTransition_nonneg _
    set r := coneRadius θ y₀ (flatChart o L y).1 with hr
    set Y := (flatChart o L y).1 - y₀ with hY
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by
      have := planarNormSq_nonneg' Y
      positivity)
    have hn : (Y.1 / r) ^ 2 + (Y.2 / r) ^ 2 ≤ 1 := by
      rw [div_pow, div_pow, ← add_div, div_le_one (pow_pos hrpos 2)]
      have h₃ : r ^ 2 = θ ^ 2 + planarNormSq Y := Real.sq_sqrt (by
        have := planarNormSq_nonneg' Y
        positivity)
      rw [h₃]
      exact le_add_of_nonneg_left (sq_nonneg θ)
    have hq := flux_quadratic (x := ξ none) (y₁ := ξ (some 0)) (y₂ := ξ (some 1)) hε ht hC hCκ hA hd
      (hslow 0) (hslow 1) hn
    have hword (l : BootLetter) := flatWord_weight (C := C) hθ hε hR hL hB h₁ h₂ ht hβ hy hpos l
    have hY' (i v : Fin 2) : outerCoeff (F.Y ε v) (Sum.inr i) = if i = v then ε else 0 := by
      rw [outerCoeff_Y]
      rfl
    have hdε : ε / (2 * ε) = 1 / 2 := by field_simp
    set Z : OuterChartPoint := (t, flatChart o L y)
    have hflux (i : Fin 2) : ∑ a, ∑ b, flatSubst ((O.flatSystem F ε o L c).flux (Sum.inr i) a b) t v y *
        (ξ b * ξ a) = L⁻¹ * ((outerCoeff F.D (Sum.inr i) / ε + O.T₁ F ε (Sum.inr i) Z) * ξ none ^ 2 +
          O.d ε Z * (ξ none * ξ (some i))) := by
      have e₁ : flatSubst ((O.flatSystem F ε o L c).flux (Sum.inr i) none none) t v y =
        L⁻¹ * (outerCoeff F.D (Sum.inr i) / ε + O.T₁ F ε (Sum.inr i) Z) := rfl
      have e₂ (w : Fin 2) : flatSubst ((O.flatSystem F ε o L c).flux (Sum.inr i) none (some w)) t v y =
        L⁻¹ * (outerCoeff (F.Y ε w) (Sum.inr i) / (2 * ε) * O.d ε Z) := rfl
      have e₃ (w : Fin 2) : flatSubst ((O.flatSystem F ε o L c).flux (Sum.inr i) (some w) none) t v y =
        L⁻¹ * (outerCoeff (F.Y ε w) (Sum.inr i) / (2 * ε) * O.d ε Z) := rfl
      have e₄ (w w' : Fin 2) :
        flatSubst ((O.flatSystem F ε o L c).flux (Sum.inr i) (some w) (some w')) t v y = 0 := rfl
      simp only [Fintype.sum_option, Fin.sum_univ_two, e₁, e₂, e₃, e₄, hY']
      fin_cases i <;> simp [hdε] <;> ring
    have hmass : ∑ a, flatSubst ((O.flatSystem F ε o L c).mass a) t v y * ξ a ^ 2 =
        flatSubst ((O.flatSystem F ε o L c).mass none) t v y * ξ none ^ 2 +
          (ξ (some 0) ^ 2 + ξ (some 1) ^ 2) := by
      have e₁ (w : Fin 2) : flatSubst ((O.flatSystem F ε o L c).mass (some w)) t v y = 1 := rfl
      simp only [Fintype.sum_option, Fin.sum_univ_two, e₁, one_mul]
    rw [hmass, Fintype.sum_sum_type]
    simp only [hword, hflux, Fin.sum_univ_two, mul_zero, neg_zero, zero_mul, add_zero, zero_add]
    simp only [ite_true, one_ne_zero, ite_false]
    have hLi : L * L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
    have hfin := mul_le_mul_of_nonneg_left hq hD
    refine le_of_eq_of_le ?_ (sub_nonpos.mpr hfin)
    linear_combination (-(D * (Y.1 / r * ((outerCoeff F.D (Sum.inr 0) / ε + O.T₁ F ε (Sum.inr 0) Z) *
      ξ none ^ 2 + O.d ε Z * (ξ none * ξ (some 0))) + Y.2 / r * ((outerCoeff F.D (Sum.inr 1) / ε +
        O.T₁ F ε (Sum.inr 1) Z) * ξ none ^ 2 + O.d ε Z * (ξ none * ξ (some 1)))))) * hLi

/-- Appendix B.2, uniqueness on a cone. Only the values of the coefficients and the equations on the
cone are used. -/
theorem eq_on_cone (hO : O.Smooth) (hp : O.Periodic) (hU : ∀ z, O.speed F ε z ≠ 0) {c : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) (hε : 0 < ε) (hR : 0 < R₀) (hL : 0 < L) (hB : 0 ≤ B) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) (h₁ : |y₀.1 - o.1| + B ≤ L / 16) (h₂ : |y₀.2 - o.2| + B ≤ L / 16) {σ τ : ℝ}
    {J : Set ℝ} (hJo : IsOpen J) (hJ : Icc σ τ ⊆ J) (hJp : ∀ t ∈ J, 0 < t)
    (hβ : ∀ t ∈ Icc σ τ, β - 3 / 4 * outgoingReach C ε R₀ t ≤ B)
    {u q v p : ℝ → Option (Fin 2) → FlatPoint → ℝ} (hu : IsFlatPath J u q) (hv : IsFlatPath J v p)
    (hcone : ∀ t ∈ Icc σ τ, ∀ x ∈ flatInner, coneRadius θ y₀ (flatChart o L x).1 <
      β - 3 / 4 * outgoingReach C ε R₀ t →
        49 / 100 * t ≤ flatSubst ((O.flatSystem F ε o L c).mass none) t (v t) x ∧
        |O.d ε (t, flatChart o L x)| ≤ 21 / 10 ∧ ∀ i, |outerCoeff F.D (Sum.inr i) / ε +
          O.T₁ F ε (Sum.inr i) (t, flatChart o L x)| ≤ (κ / 2 + C / 200) * ε)
    (heq : ∀ t ∈ Icc σ τ, ∀ x ∈ flatInner, coneRadius θ y₀ (flatChart o L x).1 <
      β - 3 / 4 * outgoingReach C ε R₀ t → ∀ a,
        (O.flatSystem F ε o L c).defect t (u t) (q t) a x = 0 ∧
          (O.flatSystem F ε o L c).defect t (v t) (p t) a x = 0)
    (h₀ : ∀ x ∈ flatInner, coneRadius θ y₀ (flatChart o L x).1 <
      β - 3 / 4 * outgoingReach C ε R₀ σ → ∀ a, u σ a x = v σ a x) :
    ∀ t ∈ Icc σ τ, ∀ x ∈ flatInner ∩ flatCube, coneRadius θ y₀ (flatChart o L x).1 <
      β - 3 / 4 * outgoingReach C ε R₀ t → ∀ a, u t a x = v t a x := by
  have hreg := isRegular_flatSystem (F := F) (ε := ε) hO hp hU o L hc
  have hW := isFlatWeight_cone (o := o) (L := L) (y₀ := y₀) (B := B) (β := β) (C := C) hε hR hθ hJp
  have hpos {t : ℝ} {x : FlatPoint}
      (h : Real.smoothTransition (coneLevel o L y₀ B θ β C ε R₀ t x) ≠ 0) :
      0 < coneLevel o L y₀ B θ β C ε R₀ t x := by
    by_contra hle
    exact h (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  -- Reduction to the period cell.
  have hcell {t : ℝ} (x : FlatPoint) : ∃ y ∈ flatCube,
      coneLevel o L y₀ B θ β C ε R₀ t x = coneLevel o L y₀ B θ β C ε R₀ t y ∧
        ∀ f : FlatPoint → ℝ, IsFlat f → f x = f y := by
    obtain ⟨y, hy, hxy⟩ := exists_flat_cell x
    exact ⟨y, hy, hxy _ fun l z ↦ by
      unfold coneLevel
      rw [(isFlat_distance o L y₀ B).periodic], fun f hf ↦ hxy f hf.periodic⟩
  intro t ht x hx hr a
  have hσ : σ ∈ Icc σ τ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hmain := eq_of_weight hreg hJo hJ hu hv hW (fun t ht x ξ ↦ weight_flux_le hO hp hU hc hθ hε
    hR hL hB hC hCκ h₁ h₂ (hJp t (hJ ht)) (hβ t ht) (hv.flat_u t (hJ ht)) (hcone t ht) x ξ)
    (fun t ht x hx a ↦ by
      obtain ⟨y, hy, hl, hf⟩ := hcell (t := t) x
      have hl' := hpos hx
      rw [hl] at hl'
      obtain ⟨hin, -, hr⟩ := inner_of_level_pos hL hB h₁ h₂ (hβ t ht) hy hl'
      obtain ⟨k₁, k₂⟩ := heq t ht y hin hr a
      exact ⟨(hf _ (FlatSystem.isFlat_defect hreg (hu.flat_u t (hJ ht)) (hu.flat_q t (hJ ht)) t
        a)).trans k₁, (hf _ (FlatSystem.isFlat_defect hreg (hv.flat_u t (hJ ht))
          (hv.flat_q t (hJ ht)) t a)).trans k₂⟩) fun x hx a ↦ by
      obtain ⟨y, hy, hl, hf⟩ := hcell (t := σ) x
      have hl' := hpos hx
      rw [hl] at hl'
      obtain ⟨hin, -, hr⟩ := inner_of_level_pos hL hB h₁ h₂ (hβ σ hσ) hy hl'
      rw [hf _ (hu.flat_u σ (hJ hσ) a), hf _ (hv.flat_u σ (hJ hσ) a)]
      exact h₀ y hin hr a
  refine hmain t ht x ?_ a
  -- The level is positive at the point.
  have hlt := hr.trans_le (hβ t ht)
  have hn : planarNormSq ((flatChart o L x).1 - y₀) < B ^ 2 := by
    have h₃ := (Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) hlt)).mp hlt
    have := sq_nonneg θ
    linarith only [h₃, this]
  have hc' := flatChart_inner (o := o) (L := L) hx.1
  have hnear {a b s : ℝ} (h : |b - a| + B ≤ L / 16) (hs : (a + L * (s - 1 / 2) - b) ^ 2 < B ^ 2) :
      flatNear s = 1 := by
    refine flatNear_eq_one ?_
    have h₃ : |a + L * (s - 1 / 2) - b| < B := abs_lt_of_sq_lt_sq hs hB
    have h₄ : |L * (s - 1 / 2)| ≤ |a + L * (s - 1 / 2) - b| + |b - a| := by
      have := abs_add_le (a + L * (s - 1 / 2) - b) (b - a)
      have e : a + L * (s - 1 / 2) - b + (b - a) = L * (s - 1 / 2) := by ring
      rwa [e] at this
    rw [abs_mul, abs_of_pos hL] at h₄
    refine le_of_mul_le_mul_left ?_ hL
    linarith only [h, h₃, h₄]
  rw [hc'] at hn
  have h₃ : (o.1 + L * (x.1.1 - 1 / 2) - y₀.1) ^ 2 < B ^ 2 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hn
  have h₄ : (o.2 + L * (x.1.2 - 1 / 2) - y₀.2) ^ 2 < B ^ 2 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hn
  have hone : flatNearSlow x = 1 := by
    unfold flatNearSlow
    rw [hnear h₁ h₃, hnear h₂ h₄, mul_one]
  have hl : 0 < coneLevel o L y₀ B θ β C ε R₀ t x := by
    unfold coneLevel flatDistance
    rw [hone, one_mul, sub_self, zero_mul, add_zero]
    unfold coneRadius at hr
    linarith only [hr]
  exact (Real.smoothTransition.pos_of_pos hl).ne'

end OuterProfile

end NLW
