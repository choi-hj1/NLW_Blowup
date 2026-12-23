module

public import NLW.Acoustic.OuterChartRefFields
public import NLW.Acoustic.OuterChartDataLocal
import all NLW.Acoustic.OuterChartRefFields
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scalars of the section over a chart

Section 6.3, for the proof of (6.9). Over a chart, where the height is that of an outgoing profile
and the potential is read from the chart, the scalars of the outgoing system are those of the
difference system of Section 4.4 at the exact solution, up to metric errors. The time coefficient is
the coefficient `A` of (4.19).
-/

public section

open Set
open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter

/-- The relation between a chart with frame `e`, the frequencies `Ω` in the angles of period one and
the frame of the profiles with angles of period `2 π`. -/
structure OuterChartRefSetting (ε J : ℝ) (Ω : Angles) (e : Fin 2 → Space) (F : OuterFrame) : Prop where
  eps_pos : 0 < ε
  eps_le : ε ≤ 1
  one_le : 1 ≤ J
  frame : ∀ v w, ⟪e v, e w⟫_ℝ = if v = w then 1 else 0
  clock : F.time = (2 * Real.pi) • Ω

variable {ε J : ℝ} {Ω : Angles} {e : Fin 2 → Space} {F : OuterFrame} {O : OuterProfile}
  {g w : OuterChartPoint → ℝ} {h : Phys → ℝ} {z : Phys}

/-- The evolution derivative of the height of a profile. -/
theorem outerChartRef_time_height (hO : O.Smooth) (ζ : OuterChartPoint) :
    outerChartTime (O.height ε) ζ = -O.d ε ζ := by
  have hQ : HasFDerivAt O.Q (fderiv ℝ O.Q ζ) ζ := (hO.Q.differentiable (by simp) ζ).hasFDerivAt
  have h₁ := (((ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters).hasFDerivAt (x := ζ)).const_sub 1).add
    (hQ.const_mul (ε ^ 2))
  have h₂ : fderiv ℝ (O.height ε) ζ = _ := h₁.fderiv
  change fderiv ℝ (O.height ε) ζ (1, 0) = _
  rw [h₂]
  change -(1 : ℝ) + ε ^ 2 * outerChartTime O.Q ζ = -(1 + ε * -(ε * outerChartTime O.Q ζ))
  ring

/-- The spatial derivatives of the height of a profile. -/
theorem outerChartRef_dir_height (hO : O.Smooth) (V : InwardTraceParameters) (ζ : OuterChartPoint) :
    outerDir V (O.height ε) ζ = ε ^ 2 * outerDir V O.Q ζ := by
  have hQ : HasFDerivAt O.Q (fderiv ℝ O.Q ζ) ζ := (hO.Q.differentiable (by simp) ζ).hasFDerivAt
  have h₁ := (((ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters).hasFDerivAt (x := ζ)).const_sub 1).add
    (hQ.const_mul (ε ^ 2))
  have h₂ : fderiv ℝ (O.height ε) ζ = _ := h₁.fderiv
  change fderiv ℝ (O.height ε) ζ (0, V) = _
  rw [h₂]
  change -(0 : ℝ) + ε ^ 2 * outerDir V O.Q ζ = _
  ring

theorem outerChartRef_dir_const_mul {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (V : InwardTraceParameters) (ζ : OuterChartPoint) : outerDir V (fun ζ ↦ c * f ζ) ζ = c * outerDir V f ζ := by
  have h₁ := ((hf.differentiable (by simp) ζ).hasFDerivAt.const_mul c).fderiv
  exact congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ T (0, V)) h₁

theorem outerChartRef_contDiff_height (hO : O.Smooth) : ContDiff ℝ ∞ (O.height ε) :=
  (contDiff_const.sub contDiff_fst).add (contDiff_const.mul hO.Q)

/-- The derivative of the speed of the graph in a spatial direction. -/
theorem outerChartRef_dir_speed (hO : O.Smooth) (V : InwardTraceParameters) (ζ : OuterChartPoint) :
    outerDir V (fun ζ ↦ -O.d ε ζ) ζ = -(ε * outerDir V (O.d₁ ε) ζ) := by
  have hd : HasFDerivAt (O.d₁ ε) (fderiv ℝ (O.d₁ ε) ζ) ζ :=
    ((OuterProfile.Smooth.d₁ (ε := ε) hO).differentiable (by simp) ζ).hasFDerivAt
  have h₁ : fderiv ℝ (fun ζ ↦ -O.d ε ζ) ζ = _ := ((hd.const_mul ε).const_add 1).neg.fderiv
  exact congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ T (0, V)) h₁

/-- Section 6.3, for the proof of (6.9): the scalars of the section over a chart at a point of the
sphere. The words of the height through order two are those of the height of the profile, and the
velocity of the chart potential `g` on the graphs is `R^out + w` near the point. -/
theorem outerChartRef_scalars (S : OuterChartRefSetting ε J Ω e F) (hO : O.Smooth) (hg : ContDiff ℝ ∞ g)
    (hU : ∀ ζ, O.speed F ε ζ ≠ 0) (hz : ‖z.2.2‖ = 1)
    (hh : ∀ v : List MixedLetter, v.length ≤ 2 → dampingAmbientWord J h v z =
      dampingAmbientWord J (fun z ↦ O.height ε (outerChartRefMap ε (ε * J) e F z)) v z)
    (hR : ∀ᶠ ζ in nhds (outerChartRefMap ε (ε * J) e F z),
      OuterProfile.radialVelocity g (O.graphPoint ε ζ) = O.speed F ε ζ + w ζ)
    (hUw : O.speed F ε (outerChartRefMap ε (ε * J) e F z) + w (outerChartRefMap ε (ε * J) e F z) ≠ 0)
    (p : Fin 2 → OuterChartPoint → ℝ) :
    let Ψ := outerChartRefMap ε (ε * J) e F
    let ζ := Ψ z
    let G : Phys → ℝ := fun z ↦ g (Ψ z)
    let X := fun v ↦ ⟪e v, z.2.2⟫_ℝ
    dampingAmbientWord J h [none] z = -O.d ε ζ ∧
      (∀ j, dampingAmbientWord J h [some (.inr j)] z =
        ε ^ 2 * ∑ v, outerChartRefCoef e j v z.2.2 * outerDir (F.Y ε v) O.Q ζ) ∧
      outerChartRefVelocity J h G z = O.speed F ε ζ + w ζ ∧
      outerChartRefTimeFun ε J Ω h (outerChartRefVelocity J h G) z =
        (O.system F ε w p).A ζ + ε ^ 2 / 4 * (∑ v, X v * outerDir (F.Y ε v) O.Q ζ) ^ 2 ∧
      outerChartRefReactionFun ε J h (outerChartRefVelocity J h G) (outerChartRefVelocity' J h G) z =
        -(outerChartTime (fun ζ ↦ O.speed F ε ζ + w ζ) ζ * (O.speed F ε ζ + w ζ)⁻¹ ^ 2) -
          O.d ε ζ / 4 * (∑ v, outerDir (F.Y ε v) (outerDir (F.Y ε v) O.Q) ζ -
            (∑ v, X v * ∑ u, X u * outerDir (F.Y ε u) (outerDir (F.Y ε v) O.Q) ζ +
              2 * J⁻¹ * ∑ v, X v * outerDir (F.Y ε v) O.Q ζ)) ∧
      outerChartRefClock J Ω (dampingAmbientWord J h [none]) z = -(ε * outerDir F.D (O.d₁ ε) ζ) ∧
      ∀ j, dampingAmbientWord J h [some (.inr j), none] z =
        -(ε * ∑ v, outerChartRefCoef e j v z.2.2 * outerDir (F.Y ε v) (O.d₁ ε) ζ) := by
  intro Ψ ζ G X
  have hε : ε ≠ 0 := S.eps_pos.ne'
  have hJ : J ≠ 0 := (zero_lt_one.trans_le S.one_le).ne'
  let H := O.height ε
  have hH : ContDiff ℝ ∞ H := outerChartRef_contDiff_height hO
  have hl (z : Phys) := outerChartRef_letter (J := J) (e := e) (F := F) hε hJ hH z
  have hhz : h z = H ζ := hh [] (by simp)
  -- The rate as a function on the section.
  have hrate : dampingAmbientWord J (fun z ↦ H (Ψ z)) [none] = fun z ↦ (fun ζ ↦ -O.d ε ζ) (Ψ z) :=
    funext fun z ↦ (hl z).1.trans (outerChartRef_time_height hO _)
  have hdn : ContDiff ℝ ∞ fun ζ ↦ -O.d ε ζ := (OuterProfile.Smooth.d (ε := ε) hO).neg
  have h₁ : dampingAmbientWord J h [none] z = -O.d ε ζ :=
    (hh [none] (by simp)).trans (congrFun hrate z)
  have h₂ (j : Fin 3) : dampingAmbientWord J h [some (.inr j)] z =
      ε ^ 2 * ∑ v, outerChartRefCoef e j v z.2.2 * outerDir (F.Y ε v) O.Q ζ := by
    rw [hh _ (by simp), (hl z).2.2 j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [outerChartRef_dir_height hO]
    ring
  -- The foot of the point.
  have hfoot : Ψ (h z, z.2) = O.graphPoint ε ζ := Prod.ext hhz rfl
  have hv : outerChartRefVelocity J h G z = O.speed F ε ζ + w ζ := by
    have h₃ : dampingAmbientWord J G [none] (h z, z.2) = outerChartTime g (Ψ (h z, z.2)) :=
      (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ hg (h z, z.2)).1
    rw [outerChartRefVelocity, h₃, hfoot]
    exact hR.self_of_nhds
  have hclock (f : Phys → ℝ) (f' : OuterChartPoint → ℝ) (hf' : ContDiff ℝ ∞ f')
      (hff : ∀ i, dampingAmbientWord J f [some (.inl i)] z = dampingAmbientWord J (fun z ↦ f' (Ψ z)) [some (.inl i)] z) :
      outerChartRefClock J Ω f z = outerDir F.D f' ζ := by
    rw [← outerChartRef_clock_map (e := e) hε hJ hf' S.clock z]
    simp only [outerChartRefClock, hff]
    rfl
  refine ⟨h₁, h₂, hv, ?_, ?_, ?_, fun j ↦ ?_⟩
  · -- The time coefficient.
    have h₃ : outerChartRefClock J Ω h z = ε ^ 2 * outerDir F.D O.Q ζ := by
      rw [hclock h H hH fun i ↦ hh _ (by simp), outerChartRef_dir_height hO]
    have h₄ : ∑ j : Fin 3, dampingAmbientWord J h [some (.inr j)] z ^ 2 =
        ε ^ 4 * (∑ v, outerDir (F.Y ε v) O.Q ζ ^ 2 - (∑ v, X v * outerDir (F.Y ε v) O.Q ζ) ^ 2) := by
      have h₅ := outerChartRef_gradient_map (J := J) (F := F) hε hJ hH S.frame hz
      simp only [Fin.sum_univ_three, hh [some (.inr _)] (by simp)] at h₅ ⊢
      refine h₅.trans ?_
      have h₆ (v : Fin 2) : outerDir (F.Y ε v) H (outerChartRefMap ε (ε * J) e F z) =
          ε ^ 2 * outerDir (F.Y ε v) O.Q ζ := outerChartRef_dir_height hO _ _
      simp only [h₆, Fin.sum_univ_two, X]
      ring
    rw [OuterProfile.time_eq hε hU ζ hUw, outerChartRefTimeFun, hv, h₃, h₄, hhz]
    simp only [outgoingTimeCoeff, graphTilt, planarNormSq, Fin.sum_univ_two, H]
    field_simp
    ring
  · -- The reaction.
    have h₃ : ∑ j : Fin 3, dampingAmbientWord J h [some (.inr j), some (.inr j)] z =
        ε ^ 2 * (∑ v, outerDir (F.Y ε v) (outerDir (F.Y ε v) O.Q) ζ -
            (∑ v, X v * ∑ u, X u * outerDir (F.Y ε u) (outerDir (F.Y ε v) O.Q) ζ +
              2 * J⁻¹ * ∑ v, X v * outerDir (F.Y ε v) O.Q ζ)) := by
      have h₅ := outerChartRef_laplace_map (J := J) (F := F) hε hJ hH S.frame hz
      simp only [Fin.sum_univ_three, hh [some (.inr _), some (.inr _)] (by simp)] at h₅ ⊢
      refine h₅.trans ?_
      have h₆ (v : Fin 2) : outerDir (F.Y ε v) H = fun ζ ↦ ε ^ 2 * outerDir (F.Y ε v) O.Q ζ :=
        funext fun ζ ↦ outerChartRef_dir_height hO _ _
      have h₇ (u v : Fin 2) : outerDir (F.Y ε u) (outerDir (F.Y ε v) H) (outerChartRefMap ε (ε * J) e F z) =
          ε ^ 2 * outerDir (F.Y ε u) (outerDir (F.Y ε v) O.Q) ζ := by
        rw [h₆]
        exact outerChartRef_dir_const_mul (contDiff_outerDir hO.Q _) _ _ _
      simp only [h₇]
      simp only [h₆, Fin.sum_univ_two, X, Ψ, ζ]
      ring
    -- The derivative of the velocity along the graphs.
    have h₄ : outerChartTime (fun ζ ↦ O.speed F ε ζ + w ζ) ζ = -O.d ε ζ * outerChartRefVelocity' J h G z := by
      have hrv : ContDiff ℝ ∞ (OuterProfile.radialVelocity g) :=
        contDiff_const.mul ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      have hgp : HasFDerivAt (O.graphPoint ε) (fderiv ℝ (O.graphPoint ε) ζ) ζ :=
        ((OuterProfile.contDiff_graphPoint (ε := ε) hO.Q).differentiable (by simp) ζ).hasFDerivAt
      have k₁ : (fun ζ ↦ O.speed F ε ζ + w ζ) =ᶠ[nhds ζ] fun ζ ↦ OuterProfile.radialVelocity g (O.graphPoint ε ζ) :=
        hR.mono fun ζ hζ ↦ hζ.symm
      have k₂ : outerChartTime (fun ζ ↦ O.speed F ε ζ + w ζ) ζ =
          fderiv ℝ (OuterProfile.radialVelocity g) (O.graphPoint ε ζ) (fderiv ℝ (O.graphPoint ε) ζ (1, 0)) := by
        change fderiv ℝ (fun ζ ↦ O.speed F ε ζ + w ζ) ζ (1, 0) = _
        rw [k₁.fderiv_eq]
        exact congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ T (1, 0))
          ((hrv.differentiable (by simp) (O.graphPoint ε ζ)).hasFDerivAt.comp ζ hgp).fderiv
      have k₃ : fderiv ℝ (O.graphPoint ε) ζ (1, 0) = -O.d ε ζ • ((1, 0) : OuterChartPoint) := by
        have k₄ : HasFDerivAt (O.graphPoint ε) ((fderiv ℝ H ζ).prod
            (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)) ζ :=
          (hH.differentiable (by simp) ζ).hasFDerivAt.prodMk hasFDerivAt_snd
        rw [k₄.fderiv]
        refine Prod.ext ?_ ?_
        · change fderiv ℝ H ζ (1, 0) = -O.d ε ζ * 1
          rw [mul_one]
          exact outerChartRef_time_height hO ζ
        · exact (smul_zero _).symm
      have k₅ : outerChartRefVelocity' J h G z = fderiv ℝ (OuterProfile.radialVelocity g) (O.graphPoint ε ζ) (1, 0) := by
        have k₆ : dampingAmbientWord J G [none] = fun z ↦ outerChartTime g (Ψ z) :=
          funext fun z ↦ (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ hg z).1
        have k₇ : dampingAmbientWord J G [none, none] (h z, z.2) = outerChartTime (outerChartTime g) (Ψ (h z, z.2)) := by
          change dampingAmbientWord J (dampingAmbientWord J G [none]) [none] (h z, z.2) = _
          rw [k₆]
          exact (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ (contDiff_outerChartTime hg) _).1
        rw [outerChartRefVelocity', k₇, hfoot]
        have k₈ := (((contDiff_outerChartTime hg).differentiable (by simp) (O.graphPoint ε ζ)).hasFDerivAt.const_mul 2).fderiv
        exact (congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ T (1, 0)) k₈).symm
      rw [k₂, k₃, map_smul, smul_eq_mul, k₅]
    rw [outerChartRefReactionFun, hv, h₁, h₃, h₄]
    field_simp
  · refine (hclock _ (fun ζ ↦ -O.d ε ζ) hdn fun i ↦ ?_).trans (outerChartRef_dir_speed hO _ _)
    have h₃ := hh [some (.inl i), none] (by simp)
    change dampingAmbientWord J h [some (.inl i), none] z = _
    rw [h₃]
    change dampingAmbientWord J (dampingAmbientWord J (fun z ↦ H (Ψ z)) [none]) [some (.inl i)] z = _
    rw [hrate]
  · rw [hh _ (by simp)]
    change dampingAmbientWord J (dampingAmbientWord J (fun z ↦ H (Ψ z)) [none]) [some (.inr j)] z = _
    rw [hrate, (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ hdn z).2.2 j]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [outerChartRef_dir_speed hO]
    ring

end NLW
