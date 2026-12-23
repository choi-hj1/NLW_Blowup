module

public import NLW.Acoustic.OuterChartRefLocal
import all NLW.Acoustic.OuterChartRefLocal
import all NLW.Acoustic.OuterChartRefCap
import all NLW.Acoustic.OuterExactModelClose
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scaled equation for a solution of the flat equation

The residual `F` in the proof of Corollary 6.4: the chart solutions of Section 4.4 solve the leading
equation in the flat metric. On the sphere of radius `ε J` the residual of the leading equation is
the flat residual plus the metric error `outerChartRefMetric`, whose terms have the slow coordinates
divided by the radius, or the reciprocal of the radius, as a factor.
-/

public section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter

/-- The metric error in the residual of the leading equation, at fixed height. -/
@[expose] noncomputable def outerChartRefMetric (ε J : ℝ) (e : Fin 2 → Space) (F : OuterFrame)
    (g : OuterChartPoint → ℝ) (x : Phys) : ℝ :=
  -(ε⁻¹ ^ 2 / 2) * (∑ v, ⟪e v, x.2.2⟫_ℝ * ∑ u, ⟪e u, x.2.2⟫_ℝ *
      outerDir (F.Y ε u) (outerDir (F.Y ε v) g) (outerChartRefMap ε (ε * J) e F x) +
    2 * J⁻¹ * ∑ v, ⟪e v, x.2.2⟫_ℝ * outerDir (F.Y ε v) g (outerChartRefMap ε (ε * J) e F x))

variable {ε J L : ℝ} {Ω : Angles} {e : Fin 2 → Space} {F : OuterFrame} {g : OuterChartPoint → ℝ}

/-- The residual `F` in the proof of Corollary 6.4: the residual of the leading equation on the
sphere for a chart potential. -/
theorem outerChartRef_model (S : OuterChartRefSetting ε J Ω e F) (hg : ContDiff ℝ ∞ g) {x : Phys}
    (hx : ‖x.2.2‖ = 1) :
    outerExactModel (ε * J) L (ε⁻¹ • Ω) (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) x =
      OuterProfile.flatResidual F ε L g (outerChartRefMap ε (ε * J) e F x) + outerChartRefMetric ε J e F g x := by
  have hε : ε ≠ 0 := S.eps_pos.ne'
  have hJ : J ≠ 0 := (zero_lt_one.trans_le S.one_le).ne'
  let Ψ := outerChartRefMap ε (ε * J) e F
  let G : Phys → ℝ := fun z ↦ g (Ψ z)
  have hG : ContDiff ℝ ∞ G := hg.comp Ψ.contDiff
  have ht : ContDiff ℝ ∞ (outerChartTime g) := contDiff_outerChartTime hg
  have h₀ : dampingAmbientWord J G [none] = fun z ↦ outerChartTime g (Ψ z) :=
    funext fun z ↦ (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ hg z).1
  have h₀₀ : dampingAmbientWord J G [none, none] x = outerChartTime (outerChartTime g) (Ψ x) := by
    change dampingAmbientWord J (dampingAmbientWord J G [none]) [none] x = _
    rw [h₀]
    exact (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ ht x).1
  have hc : outerChartRefClock J Ω (dampingAmbientWord J G [none]) x = outerDir F.D (outerChartTime g) (Ψ x) := by
    rw [h₀]
    exact outerChartRef_clock_map (e := e) hε hJ ht S.clock x
  have hlap := outerChartRef_laplace_map (J := J) (F := F) hε hJ hg S.frame hx
  have hpair (i : Fin 3) : dampingAmbientWord (ε * J) G [some (.inr i), some (.inr i)] x =
      (ε⁻¹ * ε⁻¹) * dampingAmbientWord J G [some (.inr i), some (.inr i)] x :=
    congrFun (slow_pair (J := J) (ε := ε) (hG.of_le (by simp)) i) x
  -- The pieces of the flat residual.
  have hR : OuterProfile.radialVelocity g = fun ζ ↦ 2 * outerChartTime g ζ := rfl
  have hRd (V : OuterChartPoint) : fderiv ℝ (OuterProfile.radialVelocity g) (Ψ x) V =
      2 * fderiv ℝ (outerChartTime g) (Ψ x) V := by
    rw [hR]
    exact congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ T V)
      ((ht.differentiable (by simp) (Ψ x)).hasFDerivAt.const_mul 2).fderiv
  have hflat : OuterProfile.flatResidual F ε L g (Ψ x) = 2 * outerDir F.D (outerChartTime g) (Ψ x) / ε +
      (x.1 - 1 / (2 * outerChartTime g (Ψ x))) * (2 * outerChartTime (outerChartTime g) (Ψ x)) + 2 * L +
        ∑ v, outerDir (F.Y ε v) (outerDir (F.Y ε v) g) (Ψ x) / (2 * ε ^ 2) := by
    unfold OuterProfile.flatResidual flatGraphResidual
    rw [hRd, hRd, Fin.sum_univ_two]
    change _ + ((Ψ x).1 - 1 / (2 * outerChartTime g (Ψ x))) * (2 * outerChartTime (outerChartTime g) (Ψ x)) +
      2 * L + (outerDir (F.Y ε 0) (outerDir (F.Y ε 0) g) (Ψ x) +
        outerDir (F.Y ε 1) (outerDir (F.Y ε 1) g) (Ψ x)) / (2 * ε ^ 2) = _
    have h₁ : (Ψ x).1 = x.1 := rfl
    rw [h₁]
    change 2 * outerDir F.D (outerChartTime g) (Ψ x) / ε + _ + _ + _ = _
    ring
  have hc' : outerChartRefClock J Ω (dampingAmbientWord J G [none]) x =
      Ω.1 * dampingAmbientWord (ε * J) G [some (.inl 0), none] x +
        Ω.2 * dampingAmbientWord (ε * J) G [some (.inl 1), none] x := rfl
  have hmodel : outerExactModel (ε * J) L (ε⁻¹ • Ω) G x =
      2 * ε⁻¹ * outerChartRefClock J Ω (dampingAmbientWord J G [none]) x +
        (x.1 - 1 / (2 * dampingAmbientWord J G [none] x)) * (2 * dampingAmbientWord J G [none, none] x) +
          ε⁻¹ ^ 2 / 2 * ∑ i : Fin 3, dampingAmbientWord J G [some (.inr i), some (.inr i)] x + 2 * L := by
    rw [hc']
    have e₁ : dampingAmbientWord (ε * J) G [none] x = dampingAmbientWord J G [none] x := rfl
    have e₂ : dampingAmbientWord (ε * J) G [none, none] x = dampingAmbientWord J G [none, none] x := rfl
    simp only [outerExactModel, hpair, e₁, e₂, Fin.sum_univ_three]
    change 2 * (ε⁻¹ * Ω.1 * _ + ε⁻¹ * Ω.2 * _) + _ + _ + _ = _
    ring
  change outerExactModel (ε * J) L (ε⁻¹ • Ω) G x = _
  rw [hmodel, hc, h₀₀, hflat, show dampingAmbientWord J G [none] x = outerChartTime g (Ψ x) from congrFun h₀ x]
  have hlap' : ∑ i : Fin 3, dampingAmbientWord J G [some (.inr i), some (.inr i)] x = _ := hlap
  rw [hlap', outerChartRefMetric]
  simp only [Fin.sum_univ_two, Ψ]
  field_simp
  ring

/-- The flat residual is smooth where the velocity does not vanish. -/
theorem contDiffAt_flatResidual (hg : ContDiff ℝ ∞ g) {ζ : OuterChartPoint}
    (hR : OuterProfile.radialVelocity g ζ ≠ 0) : ContDiffAt ℝ ∞ (OuterProfile.flatResidual F ε L g) ζ := by
  have h₁ : ContDiff ℝ ∞ (OuterProfile.radialVelocity g) :=
    contDiff_const.mul ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have h₂ (V : OuterChartPoint) : ContDiff ℝ ∞ fun ζ ↦ fderiv ℝ (OuterProfile.radialVelocity g) ζ V :=
    (h₁.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h₃ (V : OuterChartPoint) : ContDiff ℝ ∞ fun ζ ↦ graphSecond g ζ V :=
    (((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const
  unfold OuterProfile.flatResidual flatGraphResidual
  exact ((((h₂ _).div_const _).contDiffAt.add ((contDiff_fst.contDiffAt.sub
    (contDiffAt_const.div h₁.contDiffAt hR)).mul (h₂ _).contDiffAt)).add contDiffAt_const).add
      (((h₃ _).add (h₃ _)).div_const _).contDiffAt

/-- Two functions which are smooth near a point and agree near points of a sequence of times
converging to it have the same words there. -/
theorem outerChartRef_word_eq_of_frequently {J : ℝ} {f f' : ℝ × E → ℝ} {t : ℝ} {x : E}
    (hf : ∀ᶠ z in 𝓝 (t, x), ContDiffAt ℝ ∞ f z) (hf' : ∀ᶠ z in 𝓝 (t, x), ContDiffAt ℝ ∞ f' z)
    (h : ∃ᶠ τ in 𝓝 t, f =ᶠ[𝓝 (τ, x)] f') (w : List MixedLetter) :
    dampingAmbientWord J f w (t, x) = dampingAmbientWord J f' w (t, x) := by
  have c {u : ℝ × E → ℝ} (hu : ∀ᶠ z in 𝓝 (t, x), ContDiffAt ℝ ∞ u z) :
      ContinuousAt (fun τ : ℝ ↦ dampingAmbientWord J u w (τ, x)) t :=
    ContinuousAt.comp (g := dampingAmbientWord J u w) (f := fun τ : ℝ ↦ ((τ, x) : ℝ × E))
      (contDiffAt_outerSlowWord hu.self_of_nhds w).continuousAt (by fun_prop)
  by_contra hne
  have h₁ := ((c hf).sub (c hf')).eventually_ne (sub_ne_zero.mpr hne)
  exact h (h₁.mono fun τ hτ h' ↦ hτ (sub_eq_zero.mpr (outerExactWord_congr h' w).eq_of_nhds))

end NLW
