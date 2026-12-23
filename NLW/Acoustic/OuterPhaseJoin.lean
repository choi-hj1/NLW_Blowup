module

public import NLW.Acoustic.OuterPhasePrimitive
import NLW.Acoustic.VanishClosePathEstOverlap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interpolation of the two primitives

Theorem 2, (2.11) (Section 6.4): the functions `Z^in` and `Z^out` are joined by interpolation with a
smooth cutoff on `1 - ε² ≤ κ ≤ 1`. The radial derivative of the cutoff costs `ε⁻²` and is multiplied
by a difference of size `O(ε²)`. The derivative in the slow time is a convex combination of the two,
so that both lower bounds give the lower bound for the joined function without loss. The two
primitives with their bounds, their agreement at `κ = 1`, the vanishing of the inward one near `K`
and the first inequality of (2.11) are hypotheses.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The cutoff in `κ`: zero for `κ ≤ 1 - ε²` and one for `κ ≥ 1`. -/
@[expose] def outerPhaseCutoff (ε κ : ℝ) : ℝ := Real.smoothTransition ((κ - (1 - ε ^ 2)) / ε ^ 2)

/-- The interpolation of the function `Zi` on the inward side and `Zo` on the outgoing side. -/
@[expose] def outerPhaseJoin (ε : ℝ) (Zi Zo : Seed → ℝ) (x : Seed) : ℝ :=
  outerPhaseCutoff ε x.2.1 * Zi x + (1 - outerPhaseCutoff ε x.2.1) * Zo x

private theorem contDiff_cutoff (ε : ℝ) : ContDiff ℝ ∞ (outerPhaseCutoff ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

variable {J K ε η C C₁ L₁ L₂ κ : ℝ} {rate : Angles} {Gc Zi Zo : Seed → ℝ}

private theorem slice_contDiffAt {Z : Seed → ℝ} {θ : Angles} {n : UnitSphere}
    (h : ContDiffAt ℝ 1 Z (θ, κ, (n : Space))) :
    ContDiffAt ℝ 1 (rayGeomSlice rate θ Z) (0, κ, (n : Space)) := by
  have h' : ContDiffAt ℝ 1 Z (((0, κ, (n : Space)) : Profile).1 • rate + θ,
      ((0, κ, (n : Space)) : Profile).2) := by
    rwa [zero_smul, zero_add]
  exact ContDiffAt.comp (0, κ, (n : Space)) h'
    (((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd)

/-- The derivative of the interpolation of two profiles. -/
private theorem fderiv_join {zi zo : Profile → ℝ} {p : Profile} (hi : DifferentiableAt ℝ zi p)
    (ho : DifferentiableAt ℝ zo p) (v : Profile) :
    fderiv ℝ (fun q : Profile ↦ outerPhaseCutoff ε q.2.1 * zi q +
      (1 - outerPhaseCutoff ε q.2.1) * zo q) p v =
        outerPhaseCutoff ε p.2.1 * fderiv ℝ zi p v +
          (1 - outerPhaseCutoff ε p.2.1) * fderiv ℝ zo p v +
            deriv (outerPhaseCutoff ε) p.2.1 * v.2.1 * (zi p - zo p) := by
  let P : Profile →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  have hc : HasDerivAt (outerPhaseCutoff ε) (deriv (outerPhaseCutoff ε) p.2.1) (P p) :=
    (((contDiff_cutoff ε).differentiable (by simp)) p.2.1).hasDerivAt
  have hχ : HasFDerivAt (fun q : Profile ↦ outerPhaseCutoff ε q.2.1)
      (deriv (outerPhaseCutoff ε) p.2.1 • P) p := hc.comp_hasFDerivAt p P.hasFDerivAt
  have h := (hχ.fun_mul hi.hasFDerivAt).fun_add ((hχ.const_sub 1).fun_mul ho.hasFDerivAt)
  rw [h.fderiv]
  change outerPhaseCutoff ε p.2.1 * fderiv ℝ zi p v +
    zi p * (deriv (outerPhaseCutoff ε) p.2.1 * v.2.1) +
      ((1 - outerPhaseCutoff ε p.2.1) * fderiv ℝ zo p v +
        zo p * (-(deriv (outerPhaseCutoff ε) p.2.1 * v.2.1))) = _
  ring

private theorem cutoff_mem (ε κ : ℝ) : outerPhaseCutoff ε κ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem deriv_cutoff_le {S : ℝ} (hS : ∀ t, |deriv Real.smoothTransition t| ≤ S) (ε κ : ℝ) :
    |deriv (outerPhaseCutoff ε) κ| ≤ S / ε ^ 2 := by
  have h₁ : HasDerivAt (fun x : ℝ ↦ (x - (1 - ε ^ 2)) / ε ^ 2) (1 / ε ^ 2) κ :=
    ((hasDerivAt_id κ).sub_const _).div_const _
  have h₂ := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    ((κ - (1 - ε ^ 2)) / ε ^ 2)).hasDerivAt.comp κ h₁
  have h₃ : deriv (outerPhaseCutoff ε) κ =
      deriv Real.smoothTransition ((κ - (1 - ε ^ 2)) / ε ^ 2) * (1 / ε ^ 2) := h₂.deriv
  rw [h₃, abs_mul, abs_of_nonneg (show 0 ≤ 1 / ε ^ 2 by positivity), mul_one_div]
  exact div_le_div_of_nonneg_right (hS _) (by positivity)

/-- Two functions which agree at `κ = 1` differ by at most `2 C₁ ε²` on `1 - ε² ≤ κ ≤ 1`. -/
private theorem abs_sub_le_of_agree {zi zo : ℝ → ℝ} (hκ : 1 - ε ^ 2 ≤ κ) (hκ₁ : κ ≤ 1)
    (hi : ∀ t ∈ Icc κ 1, DifferentiableAt ℝ zi t ∧ |deriv zi t| ≤ C₁)
    (ho : ∀ t ∈ Icc κ 1, DifferentiableAt ℝ zo t ∧ |deriv zo t| ≤ C₁) (h₁ : zi 1 = zo 1) :
    |zi κ - zo κ| ≤ 2 * C₁ * ε ^ 2 := by
  have hC : 0 ≤ C₁ := (abs_nonneg _).trans (hi κ (left_mem_Icc.mpr hκ₁)).2
  have h := (convex_Icc κ 1).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun t ↦ zi t - zo t) (f' := fun t ↦ deriv zi t - deriv zo t) (C := 2 * C₁)
    (fun t ht ↦ ((hi t ht).1.hasDerivAt.sub (ho t ht).1.hasDerivAt).hasDerivWithinAt)
    (fun t ht ↦ (abs_sub _ _).trans (by linarith only [(hi t ht).2, (ho t ht).2]))
    (right_mem_Icc.mpr hκ₁) (left_mem_Icc.mpr hκ₁)
  simp only [h₁, sub_self, sub_zero, Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [abs_sub_comm, abs_of_nonneg (by linarith only [hκ₁])]
  linarith only [hκ]

/-- (2.11) for the joined function, with `J > 0`, `0 < ε ≤ 1` and `K > 1`. Suppose that `Zi`
satisfies the last three inequalities for `1 - ε² ≤ κ ≤ K` and `Zo` for `-1/4 ≤ κ ≤ 1`, that they
agree at `κ = 1`, and that `Zi` vanishes near `K`. Then the interpolation satisfies them on `-1/4 ≤
κ ≤ K`, with the same constants, except that `C₁` is multiplied by a numerical constant. The bound
of `(κ - 1 / R)₊` is a hypothesis. -/
theorem exists_rayPhasePrimitive_join : ∃ A ≥ (1 : ℝ), ∀ {J K ε η C C₁ L₁ L₂ : ℝ} {rate : Angles}
    {Gc Zi Zo : Seed → ℝ}, 0 < J → 0 < ε → ε ≤ 1 → 1 < K →
    OuterPhasePrimitiveOn (Icc (1 - ε ^ 2) K) J ε η C C₁ L₁ L₂ rate Gc Zi →
    OuterPhasePrimitiveOn (Icc (-(1 / 4 : ℝ)) 1) J ε η C C₁ L₁ L₂ rate Gc Zo →
    (∀ (θ : Angles) (n : UnitSphere), Zi (θ, 1, (n : Space)) = Zo (θ, 1, (n : Space))) →
    (∃ K' < K, ∀ θ : Angles, ∀ κ ∈ Icc K' K, ∀ n : UnitSphere, Zi (θ, κ, (n : Space)) = 0) →
    (∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      max (κ - 1 / phaseGraphRadial (rayGeomSlice rate θ Gc) (0, κ, (n : Space))) 0 ≤ C₁ * ε) →
    RayPhasePrimitive J K ε η C (A * C₁) L₁ L₂ rate Gc (outerPhaseJoin ε Zi Zo) := by
  obtain ⟨S, hS₀, hS⟩ := exists_abs_deriv_step_le
  refine ⟨1 + 2 * S, by linarith only [hS₀], ?_⟩
  intro J K ε η C C₁ L₁ L₂ rate Gc Zi Zo hJ hε hε₁ hK hi ho hag hvan hdef
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε2₁ : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
  have mi {κ : ℝ} (h₁ : 1 - ε ^ 2 ≤ κ) (h₂ : κ ≤ K) : κ ∈ Icc (1 - ε ^ 2) K := ⟨h₁, h₂⟩
  have mo {κ : ℝ} (h₁ : -(1 / 4) ≤ κ) (h₂ : κ ≤ 1) : κ ∈ Icc (-(1 / 4 : ℝ)) 1 := ⟨h₁, h₂⟩
  have hC₁ : 0 ≤ C₁ := by
    have n₀ : UnitSphere := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
    exact (add_nonneg (abs_nonneg _) (norm_nonneg _)).trans
      (ho.gradient 0 1 (mo (by norm_num) le_rfl) n₀)
  have hAC : C₁ ≤ (1 + 2 * S) * C₁ := le_mul_of_one_le_left hC₁ (by linarith only [hS₀])
  -- The joined function away from the interval of the cutoff.
  have hright (θ : Angles) (n : UnitSphere) {κ : ℝ} (h : 1 < κ) :
      outerPhaseJoin ε Zi Zo =ᶠ[𝓝 (θ, κ, (n : Space))] Zi := by
    have hc : ContinuousAt (fun x : Seed ↦ x.2.1) (θ, κ, (n : Space)) := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds h)] with x hx
    have h₁ : outerPhaseCutoff ε x.2.1 = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div hε2).mpr (by linarith only [show 1 < x.2.1 from hx]))
    rw [outerPhaseJoin, h₁, sub_self, zero_mul, one_mul, add_zero]
  have hleft (θ : Angles) (n : UnitSphere) {κ : ℝ} (h : κ < 1 - ε ^ 2) :
      outerPhaseJoin ε Zi Zo =ᶠ[𝓝 (θ, κ, (n : Space))] Zo := by
    have hc : ContinuousAt (fun x : Seed ↦ x.2.1) (θ, κ, (n : Space)) := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds h)] with x hx
    have h₁ : outerPhaseCutoff ε x.2.1 = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [show x.2.1 < 1 - ε ^ 2 from hx]) hε2.le)
    rw [outerPhaseJoin, h₁, sub_zero, zero_mul, one_mul, zero_add]
  have hslice {Z Z' : Seed → ℝ} {θ : Angles} {n : UnitSphere} {κ : ℝ}
      (h : Z =ᶠ[𝓝 (θ, κ, (n : Space))] Z') :
      rayGeomSlice rate θ Z =ᶠ[𝓝 (0, κ, (n : Space))] rayGeomSlice rate θ Z' := by
    have hc : ContinuousAt (fun q : Profile ↦ ((q.1 • rate + θ, q.2) : Seed)) (0, κ, (n : Space)) := by
      fun_prop
    have h₀ : ((((0, κ, (n : Space)) : Profile).1 • rate + θ, ((0, κ, (n : Space)) : Profile).2) :
        Seed) = (θ, κ, (n : Space)) := by simp
    rw [ContinuousAt, h₀] at hc
    exact hc.eventually h
  have hgrad {z z' : Profile → ℝ} {n : UnitSphere} {κ : ℝ}
      (h : z =ᶠ[𝓝 (0, κ, (n : Space))] z') :
      phaseGraphAngularGradient J z 0 κ n = phaseGraphAngularGradient J z' 0 κ n := by
    have hc : ContinuousAt (fun y : Space ↦ ((0, κ, y) : Profile)) (n : Space) := by fun_prop
    have h₁ : (fun y ↦ z (0, κ, y)) =ᶠ[𝓝 (n : Space)] fun y ↦ z' (0, κ, y) := hc.eventually h
    unfold phaseGraphAngularGradient sphericalGradientAtRadius sphericalGradientAt gradient
    rw [h₁.fderiv_eq]
  -- The three inequalities and the regularity at every point.
  have hpoint (θ : Angles) (κ : ℝ) (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) (n : UnitSphere) :
      let R := phaseGraphRadial (rayGeomSlice rate θ Gc)
      let q : Profile := (0, κ, (n : Space))
      let Z := rayGeomSlice rate θ (outerPhaseJoin ε Zi Zo)
      ContDiffAt ℝ 1 (outerPhaseJoin ε Zi Zo) (θ, κ, (n : Space)) ∧
        fderiv ℝ Z q (1, 0, 0) - η ≤ 1 + κ * fderiv ℝ R q (0, 1, 0) / R q ∧
        |outerPhaseJoin ε Zi Zo (θ, κ, (n : Space))| ≤ C * ε ∧
        |fderiv ℝ Z q (0, 1, 0)| + ‖phaseGraphAngularGradient J Z 0 κ n‖ ≤ (1 + 2 * S) * C₁ := by
    intro R q Z
    rcases lt_or_ge 1 κ with h₁ | h₁
    · have he := hright θ n h₁
      have hes := hslice he
      have hm := mi (by linarith only [h₁, hε2]) hκ.2
      refine ⟨(hi.regular θ κ hm n).congr_of_eventuallyEq he, ?_, ?_, ?_⟩
      · change fderiv ℝ (rayGeomSlice rate θ (outerPhaseJoin ε Zi Zo)) q (1, 0, 0) - η ≤ _
        rw [hes.fderiv_eq]
        exact hi.expansion θ κ hm n
      · rw [he.eq_of_nhds]
        exact hi.size θ κ hm n
      · change |fderiv ℝ (rayGeomSlice rate θ (outerPhaseJoin ε Zi Zo)) q (0, 1, 0)| +
          ‖phaseGraphAngularGradient J (rayGeomSlice rate θ (outerPhaseJoin ε Zi Zo)) 0 κ n‖ ≤ _
        rw [hes.fderiv_eq, hgrad hes]
        exact (hi.gradient θ κ hm n).trans hAC
    rcases lt_or_ge κ (1 - ε ^ 2) with h₂ | h₂
    · have he := hleft θ n h₂
      have hes := hslice he
      have hm := mo hκ.1 h₁
      refine ⟨(ho.regular θ κ hm n).congr_of_eventuallyEq he, ?_, ?_, ?_⟩
      · change fderiv ℝ (rayGeomSlice rate θ (outerPhaseJoin ε Zi Zo)) q (1, 0, 0) - η ≤ _
        rw [hes.fderiv_eq]
        exact ho.expansion θ κ hm n
      · rw [he.eq_of_nhds]
        exact ho.size θ κ hm n
      · change |fderiv ℝ (rayGeomSlice rate θ (outerPhaseJoin ε Zi Zo)) q (0, 1, 0)| +
          ‖phaseGraphAngularGradient J (rayGeomSlice rate θ (outerPhaseJoin ε Zi Zo)) 0 κ n‖ ≤ _
        rw [hes.fderiv_eq, hgrad hes]
        exact (ho.gradient θ κ hm n).trans hAC
    -- The interval of the cutoff.
    have hmi := mi h₂ hκ.2
    have hmo := mo hκ.1 h₁
    let zi := rayGeomSlice rate θ Zi
    let zo := rayGeomSlice rate θ Zo
    let χ := outerPhaseCutoff ε κ
    obtain ⟨χ₀, χ₁⟩ := cutoff_mem ε κ
    have ci := slice_contDiffAt (rate := rate) (hi.regular θ κ hmi n)
    have co := slice_contDiffAt (rate := rate) (ho.regular θ κ hmo n)
    have hd (v : Profile) : fderiv ℝ Z q v = χ * fderiv ℝ zi q v + (1 - χ) * fderiv ℝ zo q v +
        deriv (outerPhaseCutoff ε) κ * v.2.1 * (zi q - zo q) :=
      fderiv_join (ci.differentiableAt (by simp)) (co.differentiableAt (by simp)) v
    have hreg : ContDiffAt ℝ 1 (outerPhaseJoin ε Zi Zo) (θ, κ, (n : Space)) := by
      have hχ : ContDiffAt ℝ 1 (fun x : Seed ↦ outerPhaseCutoff ε x.2.1) (θ, κ, (n : Space)) :=
        (((contDiff_cutoff ε).of_le (by simp)).comp contDiff_snd.fst).contDiffAt
      exact (hχ.mul (hi.regular θ κ hmi n)).add
        ((contDiffAt_const.sub hχ).mul (ho.regular θ κ hmo n))
    refine ⟨hreg, ?_, ?_, ?_⟩
    · rw [hd]
      have a₁ := mul_le_mul_of_nonneg_left (hi.expansion θ κ hmi n) χ₀
      have a₂ := mul_le_mul_of_nonneg_left (ho.expansion θ κ hmo n) (sub_nonneg.mpr χ₁)
      change χ * (fderiv ℝ zi q (1, 0, 0) - η) ≤ χ * (1 + κ * fderiv ℝ R q (0, 1, 0) / R q) at a₁
      change (1 - χ) * (fderiv ℝ zo q (1, 0, 0) - η) ≤
        (1 - χ) * (1 + κ * fderiv ℝ R q (0, 1, 0) / R q) at a₂
      simp only [mul_zero, zero_mul, add_zero]
      linarith only [a₁, a₂]
    · have a₁ := mul_le_mul_of_nonneg_left (hi.size θ κ hmi n) χ₀
      have a₂ := mul_le_mul_of_nonneg_left (ho.size θ κ hmo n) (sub_nonneg.mpr χ₁)
      change |χ * Zi (θ, κ, (n : Space)) + (1 - χ) * Zo (θ, κ, (n : Space))| ≤ _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg χ₀, abs_of_nonneg (sub_nonneg.mpr χ₁)]
      linarith only [a₁, a₂]
    · have b₁ := hi.gradient θ κ hmi n
      have b₂ := ho.gradient θ κ hmo n
      change |fderiv ℝ zi q (0, 1, 0)| + ‖phaseGraphAngularGradient J zi 0 κ n‖ ≤ C₁ at b₁
      change |fderiv ℝ zo q (0, 1, 0)| + ‖phaseGraphAngularGradient J zo 0 κ n‖ ≤ C₁ at b₂
      -- The difference of the two functions.
      have hline {Z : Seed → ℝ} {t : ℝ} (h : ContDiffAt ℝ 1 Z (θ, t, (n : Space))) :
          HasDerivAt (fun x : ℝ ↦ rayGeomSlice rate θ Z (0, x, (n : Space)))
            (fderiv ℝ (rayGeomSlice rate θ Z) (0, t, (n : Space)) (0, 1, 0)) t := by
        have h₃ : HasDerivAt (fun x : ℝ ↦ ((0, x, (n : Space)) : Profile)) (0, 1, 0) t :=
          (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))
        have h₄ : HasFDerivAt (rayGeomSlice rate θ Z)
            (fderiv ℝ (rayGeomSlice rate θ Z) (0, t, (n : Space))) (0, t, (n : Space)) :=
          ((slice_contDiffAt h).differentiableAt (by simp)).hasFDerivAt
        exact h₄.comp_hasDerivAt t h₃
      have hdiff : |zi q - zo q| ≤ 2 * C₁ * ε ^ 2 := by
        refine abs_sub_le_of_agree (zi := fun x ↦ zi (0, x, (n : Space)))
          (zo := fun x ↦ zo (0, x, (n : Space))) h₂ h₁ (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_
        · have hmt := mi (h₂.trans ht.1) (ht.2.trans hK.le)
          have h₃ := hline (hi.regular θ t hmt n)
          refine ⟨h₃.differentiableAt, ?_⟩
          rw [h₃.deriv]
          exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hi.gradient θ t hmt n)
        · have hmt := mo (hκ.1.trans ht.1) ht.2
          have h₃ := hline (ho.regular θ t hmt n)
          refine ⟨h₃.differentiableAt, ?_⟩
          rw [h₃.deriv]
          exact (le_add_of_nonneg_right (norm_nonneg _)).trans (ho.gradient θ t hmt n)
        · change Zi ((0 : ℝ) • rate + θ, 1, (n : Space)) = Zo ((0 : ℝ) • rate + θ, 1, (n : Space))
          exact hag _ n
      have hcut : |deriv (outerPhaseCutoff ε) κ * (zi q - zo q)| ≤ 2 * S * C₁ := by
        rw [abs_mul]
        refine (mul_le_mul (deriv_cutoff_le hS ε κ) hdiff (abs_nonneg _) (by positivity)).trans_eq ?_
        field_simp
      have hrad : |fderiv ℝ Z q (0, 1, 0)| ≤ χ * |fderiv ℝ zi q (0, 1, 0)| +
          (1 - χ) * |fderiv ℝ zo q (0, 1, 0)| + 2 * S * C₁ := by
        rw [hd, mul_one]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) hcut)
        rw [abs_mul, abs_mul, abs_of_nonneg χ₀, abs_of_nonneg (sub_nonneg.mpr χ₁)]
      have hang : ‖phaseGraphAngularGradient J Z 0 κ n‖ ≤
          χ * ‖phaseGraphAngularGradient J zi 0 κ n‖ +
            (1 - χ) * ‖phaseGraphAngularGradient J zo 0 κ n‖ := by
        have htan {z : Profile → ℝ} (hz : DifferentiableAt ℝ z q) {v : Space}
            (hv : ⟪(n : Space), v⟫_ℝ = 0) :
            |fderiv ℝ z q (0, 0, J⁻¹ • v)| ≤ ‖phaseGraphAngularGradient J z 0 κ n‖ * ‖v‖ := by
          have h₃ := inner_phaseGraphAngularGradient J hz v
          rw [hv, zero_smul, sub_zero] at h₃
          have h₄ : ((0, 0, J⁻¹ • v) : Profile) = J⁻¹ • ((0, 0, v) : Profile) := by simp
          rw [h₄, map_smul, smul_eq_mul, ← h₃]
          exact abs_real_inner_le_norm _ _
        refine norm_phaseGraphAngularGradient_le_of_tangent (add_nonneg
          (mul_nonneg χ₀ (norm_nonneg _)) (mul_nonneg (sub_nonneg.mpr χ₁) (norm_nonneg _)))
            ((slice_contDiffAt hreg).differentiableAt (by simp)) fun v hv ↦ ?_
        have h₅ := mul_le_mul_of_nonneg_left (htan (ci.differentiableAt (by simp)) hv) χ₀
        have h₆ := mul_le_mul_of_nonneg_left (htan (co.differentiableAt (by simp)) hv)
          (sub_nonneg.mpr χ₁)
        rw [hd, mul_zero, zero_mul, add_zero]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg χ₀, abs_of_nonneg (sub_nonneg.mpr χ₁)]
        linarith only [h₅, h₆]
      have a₁ := mul_le_mul_of_nonneg_left b₁ χ₀
      have a₂ := mul_le_mul_of_nonneg_left b₂ (sub_nonneg.mpr χ₁)
      linarith only [hrad, hang, a₁, a₂]
  obtain ⟨K', hK', hvan⟩ := hvan
  have hper {Z : Seed → ℝ} {a : Angles} {κ : ℝ} {n : UnitSphere} {θ : Angles}
      (h₁ : 1 - ε ^ 2 ≤ κ → Zi (θ + a, κ, (n : Space)) = Zi (θ, κ, (n : Space)))
      (h₂ : κ ≤ 1 → Zo (θ + a, κ, (n : Space)) = Zo (θ, κ, (n : Space))) :
      outerPhaseJoin ε Zi Zo (θ + a, κ, (n : Space)) = outerPhaseJoin ε Zi Zo (θ, κ, (n : Space)) := by
    rcases lt_or_ge 1 κ with h | h
    · rw [(hright (θ + a) n h).eq_of_nhds, (hright θ n h).eq_of_nhds, h₁ (by linarith only [h, hε2])]
    · rcases lt_or_ge κ (1 - ε ^ 2) with h' | h'
      · rw [(hleft (θ + a) n h').eq_of_nhds, (hleft θ n h').eq_of_nhds, h₂ h]
      · change _ * Zi _ + _ * Zo _ = _ * Zi _ + _ * Zo _
        rw [h₁ h', h₂ h]
  refine ⟨fun θ κ hκ n ↦ (hpoint θ κ hκ n).1,
    fun θ κ hκ n ↦ hper (Z := Zi) (fun h ↦ hi.periodic_fst θ κ (mi h hκ.2) n)
      (fun h ↦ ho.periodic_fst θ κ (mo hκ.1 h) n),
    fun θ κ hκ n ↦ hper (Z := Zi) (fun h ↦ hi.periodic_snd θ κ (mi h hκ.2) n)
      (fun h ↦ ho.periodic_snd θ κ (mo hκ.1 h) n),
    ⟨max K' ((1 + K) / 2), max_lt hK' (by linarith only [hK]), fun θ κ hκ n ↦ ?_⟩,
    fun θ κ hκ n ↦ (hdef θ κ hκ n).trans (mul_le_mul_of_nonneg_right hAC hε.le),
    fun θ κ hκ n ↦ (hpoint θ κ hκ n).2.1, fun θ κ hκ n ↦ (hpoint θ κ hκ n).2.2.1,
    fun θ κ hκ n ↦ (hpoint θ κ hκ n).2.2.2⟩
  have h₁ : 1 < κ := by linarith only [hK, (le_max_right _ _).trans hκ.1]
  rw [(hright θ n h₁).eq_of_nhds]
  exact hvan θ κ ⟨(le_max_left _ _).trans hκ.1, hκ.2⟩ n

end NLW
