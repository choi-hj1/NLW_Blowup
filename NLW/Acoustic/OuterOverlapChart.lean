module

public import NLW.Acoustic.OuterOverlapSides
public import NLW.Acoustic.OuterChartRefForce
public import NLW.Acoustic.OuterChartRefChart
import all NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterChartRefForcing
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The chart solutions as pieces of the comparison

Section 4.4, Proposition 4.6, and Section 6.3. A solution on the chart about a packet, read on the
section, satisfies at the points of its graphs the bounds of the energy estimate for two approximate
solutions of the leading equation on the sphere. It solves the flat equation; the residual on the
sphere is the metric error, which is smaller than every power of `ε` if the slow coordinates divided
by the radius and `1 / J` are.
-/

public section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter

variable {ε J L C s : ℝ} {M q : ℕ} {Ω : Angles} {e : Fin 2 → Space} {F : OuterFrame} {O : OuterProfile}
  {g w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ} {h : Phys → ℝ}

/-- The height derivative of the velocity at a point of the graphs, from the reaction coefficient. -/
private theorem second_le (hO : O.Smooth) (hg : ContDiff ℝ ∞ g) {ζ : OuterChartPoint} (hC : 0 ≤ C)
    (hR : ∀ᶠ ζ in 𝓝 ζ, OuterProfile.radialVelocity g (O.graphPoint ε ζ) = O.speed F ε ζ + w ζ)
    (hd : 1 / 2 ≤ O.d ε ζ) (hlow : 3 / 4 ≤ O.speed F ε ζ + w ζ) (hup : O.speed F ε ζ + w ζ ≤ 3 / 2)
    (hreact : |outerChartTime (fun ζ ↦ O.speed F ε ζ + w ζ) ζ * (O.speed F ε ζ + w ζ)⁻¹ ^ 2| ≤ C) :
    |outerChartTime (OuterProfile.radialVelocity g) (O.graphPoint ε ζ)| ≤ 9 / 2 * C := by
  have hRs : ContDiff ℝ ∞ (OuterProfile.radialVelocity g) :=
    contDiff_const.mul ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hH : ContDiff ℝ ∞ (O.height ε) := outerChartRef_contDiff_height hO
  have h₁ : HasFDerivAt (O.graphPoint ε) ((fderiv ℝ (O.height ε) ζ).prod
      (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)) ζ :=
    ((hH.differentiable (by simp) ζ).hasFDerivAt).prodMk hasFDerivAt_snd
  have h₂ := ((hRs.differentiable (by simp) (O.graphPoint ε ζ)).hasFDerivAt.comp ζ h₁).fderiv
  have h₃ : outerChartTime (fun ζ ↦ O.speed F ε ζ + w ζ) ζ =
      -O.d ε ζ * outerChartTime (OuterProfile.radialVelocity g) (O.graphPoint ε ζ) := by
    have h₄ : fderiv ℝ (fun ζ ↦ O.speed F ε ζ + w ζ) ζ =
        fderiv ℝ (OuterProfile.radialVelocity g ∘ O.graphPoint ε) ζ :=
      (Filter.EventuallyEq.fderiv_eq (hR.mono fun ζ hζ ↦ hζ)).symm
    change fderiv ℝ (fun ζ ↦ O.speed F ε ζ + w ζ) ζ (1, 0) = _
    rw [h₄, h₂]
    have h₅ : fderiv ℝ (O.height ε) ζ (1, 0) = -O.d ε ζ := outerChartRef_time_height hO ζ
    change fderiv ℝ (OuterProfile.radialVelocity g) (O.graphPoint ε ζ) (fderiv ℝ (O.height ε) ζ (1, 0), 0) = _
    rw [h₅]
    have h₆ : ((-O.d ε ζ, 0) : OuterChartPoint) = -O.d ε ζ • ((1, 0) : OuterChartPoint) := by simp
    rw [h₆, map_smul]
    rfl
  set R := O.speed F ε ζ + w ζ
  set K := outerChartTime (OuterProfile.radialVelocity g) (O.graphPoint ε ζ)
  have hR₀ : 0 < R := by linarith only [hlow]
  have hd₀ : 0 < O.d ε ζ := by linarith only [hd]
  rw [h₃, abs_mul, abs_mul, abs_neg, abs_of_pos hd₀, abs_of_pos (pow_pos (inv_pos.mpr hR₀) 2), inv_pow,
    ← div_eq_mul_inv, div_le_iff₀ (pow_pos hR₀ 2)] at hreact
  have h₄ : R ^ 2 ≤ 9 / 4 := by nlinarith only [hR₀, hup]
  have h₅ := mul_le_mul_of_nonneg_left h₄ hC
  have h₆ := mul_le_mul_of_nonneg_right hd (abs_nonneg K)
  linarith only [hreact, h₅, h₆]

/-- The slope of the graphs in one rotation. -/
private theorem slope_le (hJ : 1 ≤ J) (he : ∀ v, ‖e v‖ ≤ 1) {x : Space} (hx : ‖x‖ ≤ 1) {Y : Fin 2 → ℝ} {D : ℝ}
    (hY : ∀ v, |Y v| ≤ D) (j : Fin 3) : |∑ v, outerChartRefCoef e j v x * Y v| ≤ 2 * D := by
  have h₁ (v : Fin 2) : |outerChartRefCoef e j v x * Y v| ≤ D := by
    have h₂ := (outerChartRefCoef_tame (M := 0) (lam := 1) (tau := 1) (z := ((0, (0, x)) : Phys)) hJ one_pos le_rfl
      one_pos le_rfl he hx j v).value
    rw [abs_mul]
    exact (mul_le_mul h₂ (hY v) (abs_nonneg _) zero_le_one).trans_eq (one_mul D)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ ↦ h₁ v).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The letters of the rotations with the slow radius. -/
private theorem slow_letter (H : Phys → ℝ) (i : Fin 3) (z : Phys) :
    dampingAmbientWord (ε * J) H [some (.inr i)] z = ε⁻¹ * dampingAmbientWord J H [some (.inr i)] z := by
  have hv : dampingVelocity (ε * J) (some (.inr i)) z = ε⁻¹ • dampingVelocity J (some (.inr i)) z := by
    change ((0, (0, (ε * J)⁻¹ • acousticOuterRotationVector z.2.2 i)) : Phys) =
      ε⁻¹ • ((0, (0, J⁻¹ • acousticOuterRotationVector z.2.2 i)) : Phys)
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    change (ε * J)⁻¹ • acousticOuterRotationVector z.2.2 i = ε⁻¹ • J⁻¹ • acousticOuterRotationVector z.2.2 i
    rw [smul_smul, mul_inv]
  exact (congrArg (fderiv ℝ H z) hv).trans (map_smul _ _ _)

private theorem frame_norm_le (S : OuterChartRefSetting ε J Ω e F) (v : Fin 2) : ‖e v‖ ≤ 1 := by
  have h₁ := S.frame v v
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h₁
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h₁.le

/-- The second height derivative on the section at a point over a graph point of the chart. -/
private theorem section_second (S : OuterChartRefSetting ε J Ω e F) (hg : ContDiff ℝ ∞ g) (x : Phys) :
    2 * dampingAmbientWord (ε * J) (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) [none, none] x =
      outerChartTime (OuterProfile.radialVelocity g) (outerChartRefMap ε (ε * J) e F x) := by
  have hε := S.eps_pos.ne'
  have hJ : J ≠ 0 := (zero_lt_one.trans_le S.one_le).ne'
  have ht₁ : ContDiff ℝ ∞ (outerChartTime g) := contDiff_outerChartTime hg
  have h₀ : dampingAmbientWord J (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) [none] =
      fun z ↦ outerChartTime g (outerChartRefMap ε (ε * J) e F z) :=
    funext fun z ↦ (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ hg z).1
  have h₁ : dampingAmbientWord J (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) [none, none] x =
      outerChartTime (outerChartTime g) (outerChartRefMap ε (ε * J) e F x) := by
    change dampingAmbientWord J (dampingAmbientWord J _ [none]) [none] x = _
    rw [h₀]
    exact (outerChartRef_letter (J := J) (e := e) (F := F) hε hJ ht₁ x).1
  change 2 * dampingAmbientWord J (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) [none, none] x = _
  rw [h₁]
  exact (congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ T (1, 0))
    ((ht₁.differentiable (by simp) (outerChartRefMap ε (ε * J) e F x)).hasFDerivAt.const_mul 2).fderiv).symm

/-- The flat equation at a graph point which is a limit of graph points where it holds. -/
private theorem flat_of_frequently {ζ : OuterChartPoint} (hO : O.Smooth) (hg : ContDiff ℝ ∞ g)
    (hR : OuterProfile.radialVelocity g (O.graphPoint ε ζ) ≠ 0)
    (h : ∃ᶠ τ in 𝓝 ζ.1, OuterProfile.flatResidual F ε L g (O.graphPoint ε (τ, ζ.2)) = 0) :
    OuterProfile.flatResidual F ε L g (O.graphPoint ε ζ) = 0 := by
  have hc : ContinuousAt (fun τ : ℝ ↦ OuterProfile.flatResidual F ε L g (O.graphPoint ε (τ, ζ.2))) ζ.1 := by
    have h₁ : ContinuousAt (fun τ : ℝ ↦ O.graphPoint ε (τ, ζ.2)) ζ.1 :=
      (((outerChartRef_contDiff_height hO).continuous.comp
        (Continuous.prodMk_left ζ.2)).prodMk continuous_const).continuousAt
    have h₂ : ContinuousAt (OuterProfile.flatResidual F ε L g) (O.graphPoint ε (ζ.1, ζ.2)) :=
      (contDiffAt_flatResidual hg hR).continuousAt
    exact ContinuousAt.comp (g := OuterProfile.flatResidual F ε L g) h₂ h₁
  by_contra hne
  exact h ((hc.eventually_ne hne).mono fun τ hτ h' ↦ hτ h')

/-- The residual of the leading equation on the sphere at a graph point is smaller than a given power of `ε`. -/
private theorem exists_residual_le (q A : ℕ) (hC : 0 ≤ C) : ∃ ε₀ > (0 : ℝ), ∀ {ε J L : ℝ} {Ω : Angles}
    {e : Fin 2 → Space} {F : OuterFrame} {g : OuterChartPoint → ℝ} {x : Phys}, ε < ε₀ →
    OuterChartRefSetting ε J Ω e F → ContDiff ℝ ∞ g → ‖x.2.2‖ = 1 → (ε ^ (2 + q + A + 1))⁻¹ ≤ J →
    (∀ v, |⟪e v, x.2.2⟫_ℝ| ≤ ε ^ (2 + q + A + 1)) → (∀ v j, |outerCoeff (F.Y ε v) j| ≤ C) →
    OuterChartRefBounded 1 1 (0 + 2) (ε ^ q)⁻¹ g (outerChartRefMap ε (ε * J) e F x) →
    OuterProfile.flatResidual F ε L g (outerChartRefMap ε (ε * J) e F x) = 0 →
    |outerExactModel (ε * J) L (ε⁻¹ • Ω) (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) x| ≤ ε ^ A := by
  obtain ⟨K, hK, hmetric⟩ := exists_outerChartRefMetric_le 0 hC
  refine ⟨1 / (K + 1), by positivity, ?_⟩
  intro ε J L Ω e F g x hε₀ S hg hx hJN hX hF hB hflat
  have hε := S.eps_pos
  have hKε : ε * (K + 1) ≤ 1 := ((lt_div_iff₀ (by positivity)).mp hε₀).le
  have hκ : ε ^ (2 + q + A + 1) ≤ 1 := pow_le_one₀ hε.le S.eps_le
  have hJi : J⁻¹ ≤ ε ^ (2 + q + A + 1) := inv_le_of_inv_le₀ (pow_pos hε _) hJN
  rw [outerChartRef_model S hg hx, hflat, zero_add]
  refine (hmetric (κ := ε ^ (2 + q + A + 1)) S hF hx hJi hκ hX hB).value.trans ?_
  calc K * (ε⁻¹ ^ 2 * (ε ^ (2 + q + A + 1) * (ε ^ q)⁻¹)) = (ε * K) * ε ^ A := by
        field_simp
        ring
    _ ≤ 1 * ε ^ A := mul_le_mul_of_nonneg_right (by linarith only [hKε, hε]) (pow_nonneg hε.le _)
    _ = _ := one_mul _

/-- The words of a chart function on the section at a point, from polynomial bounds in the chart. -/
private theorem exists_words_le (M q : ℕ) (C : ℝ) : ∃ ε₀ > (0 : ℝ), ∀ {ε J : ℝ} {Ω : Angles} {e : Fin 2 → Space}
    {F : OuterFrame} {g : OuterChartPoint → ℝ} {x : Phys}, ε < ε₀ → OuterChartRefSetting ε J Ω e F → ‖x.2.2‖ = 1 →
    (∀ v j, |outerCoeff (F.Y ε v) j| ≤ C) →
    OuterChartRefBounded 1 1 M (ε ^ q)⁻¹ g (outerChartRefMap ε (ε * J) e F x) →
    ∀ v : List MixedLetter, v.length ≤ M →
      ‖dampingAmbientWord J (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) v x‖ ≤ (ε ^ (q + 1))⁻¹ := by
  obtain ⟨K, hK, hmap⟩ := exists_outerChartRefTame_map M C
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨1 / K, by positivity, ?_⟩
  intro ε J Ω e F g x hε₀ S hx hF hB v hv
  have hε := S.eps_pos
  have hKε : K ≤ ε⁻¹ := by
    have h₁ := ((lt_div_iff₀ hK₀).mp hε₀).le
    rw [← one_div, le_div_iff₀ hε]
    linarith only [h₁]
  have h₂ := (hmap (F := F) (e := e) (z := x) hε.ne' S.one_le one_pos le_rfl one_pos le_rfl (frame_norm_le S) hF
    hx.le).1 hB
  have hω : ∀ v : List MixedLetter, mixedWordWeight (1 : ℝ) 1 v = 1 := fun v ↦ by
    induction v with
    | nil => rfl
    | cons j v ih =>
      rcases j with _ | j
      · exact (one_mul _).trans ih
      · exact (one_mul _).trans ih
  have h₃ : |dampingAmbientWord J (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) v x| ≤ K * (ε ^ q)⁻¹ := by
    rcases Nat.eq_zero_or_pos v.length with h₀ | h₀
    · obtain rfl := List.length_eq_zero_iff.mp h₀
      exact h₂.value
    · have h₄ := h₂.word v h₀ hv
      rwa [hω, one_mul, mul_one] at h₄
  rw [Real.norm_eq_abs]
  refine h₃.trans ((mul_le_mul_of_nonneg_right hKε (by positivity)).trans_eq ?_)
  rw [← mul_inv, pow_succ']

/-- The graphs at a point where the height is a limit of profile heights: value, speed, slopes, velocity and time
coefficient. -/
private theorem graph_bounds {t D κ : ℝ} {θ : Angles} {y : UnitSphere} (S : OuterChartRefSetting ε J Ω e F)
    (hh : ContDiff ℝ ∞ h) (hhp : AcousticPhysicalPeriodic h) (hκ : κ ≤ 1)
    (hX : ∀ v, |⟪e v, (y : Space)⟫_ℝ| ≤ κ) (hDt : 48 * D ^ 2 * ε ^ 2 ≤ t) (hDε : D * ε ≤ 1 / 8)
    (hsol : OuterChartRefSolution ε C (2 / 3 * t) M q O F g w p
      (outerChartRefMap ε (ε * J) e F (t, (θ, (y : Space)))))
    (hD : ∀ v, |outerDir (F.Y ε v) O.Q (outerChartRefMap ε (ε * J) e F (t, (θ, (y : Space))))| ≤ D)
    (hgr : ∃ᶠ τ in 𝓝 t, OuterChartRefGraph ε J e F O h τ y) :
    outerChartRefMap ε (ε * J) e F (outerExactLift h (t, (θ, (y : Space)))) =
      O.graphPoint ε (outerChartRefMap ε (ε * J) e F (t, (θ, (y : Space)))) ∧
    outerExactModelRate (ε * J) h (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) (t, (θ, (y : Space))) =
      O.speed F ε (outerChartRefMap ε (ε * J) e F (t, (θ, (y : Space)))) +
        w (outerChartRefMap ε (ε * J) e F (t, (θ, (y : Space)))) ∧
    OuterOverlapGraph (ε * J) (ε⁻¹ • Ω) h (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) (t, (θ, (y : Space))) := by
  have hε := S.eps_pos
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hwords (v : List MixedLetter) := outerChartRef_words_of_frequently hgr hh hhp hsol.profile_smooth
    hsol.profile_periodic θ v
  have hr (i : Fin 3) (z : Phys) := slow_letter (ε := ε) (J := J) h i z
  obtain ⟨s₁, s₂, s₃, s₄, -, -, -⟩ := outerChartRef_scalars S hsol.profile_smooth hsol.smooth hsol.outgoing_ne
    (z := (t, (θ, (y : Space)))) hy (fun v _ ↦ hwords v) hsol.velocity (hsol.velocity_ne _) p
  set ζ := outerChartRefMap ε (ε * J) e F (t, (θ, (y : Space))) with hζ
  set z : Phys := (t, (θ, (y : Space))) with hz
  set G : Phys → ℝ := fun z ↦ g (outerChartRefMap ε (ε * J) e F z) with hG
  have hrate : outerExactModelRate (ε * J) h G z = O.speed F ε ζ + w ζ := s₃
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hslope₂ : ∑ i : Fin 3, dampingAmbientWord (ε * J) h [some (.inr i)] z ^ 2 ≤ 12 * D ^ 2 * ε ^ 2 := by
    have h₁ (i : Fin 3) : dampingAmbientWord (ε * J) h [some (.inr i)] z ^ 2 ≤ 4 * D ^ 2 * ε ^ 2 := by
      have hs := slope_le S.one_le (frame_norm_le S) hy.le hD i
      rw [hr, s₂ i, mul_pow, mul_pow, ← sq_abs (∑ v, _)]
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) hs 2
      calc _ ≤ ε⁻¹ ^ 2 * ((ε ^ 2) ^ 2 * (2 * D) ^ 2) := by gcongr
        _ = _ := by
          field_simp
          ring
    refine (Finset.sum_le_sum fun i _ ↦ h₁ i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨Prod.ext (hwords []) rfl, hrate, ⟨?_, ?_, ?_⟩⟩
  · change dampingAmbientWord J h [none] z ∈ _
    rw [s₁]
    exact ⟨by linarith only [hsol.speed_upper], by linarith only [hsol.speed_lower]⟩
  · have h₁ : outerExactModelMass (ε * J) (ε⁻¹ • Ω) h G z = (O.system F ε w p).A ζ +
        ε ^ 2 / 4 * (∑ v, ⟪e v, (y : Space)⟫_ℝ * outerDir (F.Y ε v) O.Q ζ) ^ 2 +
          (∑ i : Fin 3, dampingAmbientWord (ε * J) h [some (.inr i)] z ^ 2) / 4 := by
      have s₄' := s₄.symm
      unfold outerChartRefTimeFun outerChartRefClock at s₄'
      rw [s₃] at s₄'
      rw [s₄']
      unfold outerExactModelMass
      rw [hrate]
      simp only [hr, mul_pow, Fin.sum_univ_three]
      change 1 / _ - h z + (ε⁻¹ * Ω.1 * dampingAmbientWord J h [some (.inl 0)] z +
        ε⁻¹ * Ω.2 * dampingAmbientWord J h [some (.inl 1)] z) = _
      rw [one_div]
      ring
    have h₂ : |∑ v, ⟪e v, (y : Space)⟫_ℝ * outerDir (F.Y ε v) O.Q ζ| ≤ 2 * D := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ D) fun v _ ↦ ?_).trans_eq ?_)
      · rw [abs_mul]
        exact (mul_le_mul ((hX v).trans hκ) (hD v) (abs_nonneg _) zero_le_one).trans_eq (one_mul D)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at h₃
    have h₄ : D ^ 2 * ε ^ 2 ≤ 1 / 64 := by
      have := pow_le_pow_left₀ (mul_nonneg hD₀ hε.le) hDε 2
      rw [mul_pow] at this
      linarith only [this]
    have h₅ : 0 ≤ ∑ i : Fin 3, dampingAmbientWord (ε * J) h [some (.inr i)] z ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    set T := (∑ v, ⟪e v, (y : Space)⟫_ℝ * outerDir (F.Y ε v) O.Q ζ) ^ 2
    have h₆ : 0 ≤ ε ^ 2 / 4 * T := mul_nonneg (by positivity) (sq_nonneg _)
    have h₇ : ε ^ 2 / 4 * T ≤ ε ^ 2 / 4 * (2 * D) ^ 2 := mul_le_mul_of_nonneg_left h₃ (by positivity)
    have ht₀ : 0 ≤ t := le_trans (by positivity) hDt
    rw [h₁]
    change _ ∈ Icc (t / 4) 4
    have h₈ : 3 / 4 * (2 / 3 * t) ≤ (O.system F ε w p).A ζ := hsol.time_lower
    have h₉ := hsol.time_upper
    exact ⟨by linarith only [h₅, h₆, h₈, ht₀], by linarith only [h₇, h₉, hslope₂, h₄]⟩
  · refine hslope₂.trans ?_
    change _ ≤ t / 4
    linarith only [hDt]

/-- Section 6.3, for a chart solution at a point of its graph. The constant `C ≥ 0` of the chart
bounds is given. For every exponent `q` of the polynomial bounds, every order `M` and every accuracy
`A` there are `N` and `ε₀` with the following property. Let `ε < ε₀` and `J ≥ ε ^ (-N)`, and let the
slow components of the direction `y` be at most `ε ^ N`. Let the chart solution `g` satisfy
`OuterChartRefSolution` over `(t, θ, y)`, with `2 t / 3` as the parameter of the lower bound of the
time coefficient, and with a velocity at most `3 / 2`. Suppose that at times converging to `t` the
height `h` is the one of the profile near `y` and the flat equation holds. Let `D` bound the scaled
spatial derivatives of `O.Q` there, with `48 D² ε² ≤ t` and `D ε ≤ 1 / 8`. Then the function on the
section satisfies `OuterOverlapSide` with `Λ = 9 C / 2` and residual at most `ε ^ A`, the graphs
satisfy `OuterOverlapGraph` with this function, and its words through order `M + 2` on the graph are
at most `ε ^ (-(q + 1))`. Its value and its velocity on the graph are those of `g` at the graph
point of the chart. -/
theorem exists_outerOverlap_chart (M q A : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∃ N : ℕ, ∃ ε₀ > (0 : ℝ),
    ∀ {ε J L D : ℝ} {Ω : Angles} {e : Fin 2 → Space} {F : OuterFrame} {O : OuterProfile} {g w : OuterChartPoint → ℝ}
      {p : Fin 2 → OuterChartPoint → ℝ} {h : Phys → ℝ} {t : ℝ} {θ : Angles} {y : UnitSphere},
    ε < ε₀ → OuterChartRefSetting ε J Ω e F → ContDiff ℝ ∞ h → AcousticPhysicalPeriodic h →
    (ε ^ N)⁻¹ ≤ J → (∀ v, |⟪e v, (y : Space)⟫_ℝ| ≤ ε ^ N) → 48 * D ^ 2 * ε ^ 2 ≤ t → D * ε ≤ 1 / 8 →
    let ζ := outerChartRefMap ε (ε * J) e F (t, (θ, (y : Space)))
    let G : Phys → ℝ := fun z ↦ g (outerChartRefMap ε (ε * J) e F z)
    OuterChartRefSolution ε C (2 / 3 * t) M q O F g w p ζ → O.speed F ε ζ + w ζ ≤ 3 / 2 →
    (∀ v, |outerDir (F.Y ε v) O.Q ζ| ≤ D) →
    (∃ᶠ τ in 𝓝 t, OuterChartRefGraph ε J e F O h τ y ∧ ∀ᶠ ζ' in 𝓝 ((τ, ζ.2) : OuterChartPoint),
      OuterProfile.flatResidual F ε L g (O.graphPoint ε ζ') = 0) →
    OuterOverlapSide (ε * J) L (ε⁻¹ • Ω) (9 / 2 * C) (ε ^ A) h G (t, (θ, (y : Space))) ∧
    OuterOverlapGraph (ε * J) (ε⁻¹ • Ω) h G (t, (θ, (y : Space))) ∧
    (∀ v : List MixedLetter, v.length ≤ M + 2 →
      ‖dampingAmbientWord J G v (outerExactLift h (t, (θ, (y : Space))))‖ ≤ (ε ^ (q + 1))⁻¹) ∧
    G (outerExactLift h (t, (θ, (y : Space)))) = g (O.graphPoint ε ζ) ∧
    outerExactModelRate (ε * J) h G (t, (θ, (y : Space))) = OuterProfile.radialVelocity g (O.graphPoint ε ζ) := by
  obtain ⟨ε₁, hε₁, hres⟩ := exists_residual_le (C := C) q A hC
  obtain ⟨ε₂, hε₂, hwordle⟩ := exists_words_le (M + 2) q C
  refine ⟨2 + q + A + 1, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ε J L D Ω e F O g w p h t θ y hε₀ S hh hhp hJN hX hDt hDε ζ G hsol hup hD hfreq
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  obtain ⟨hx, hrate, hgraph⟩ := graph_bounds S hh hhp (pow_le_one₀ S.eps_pos.le S.eps_le) hX hDt hDε hsol hD
    (hfreq.mono fun _ h ↦ h.1)
  have hflat := flat_of_frequently (L := L) (F := F) (ζ := ζ) hsol.profile_smooth hsol.smooth (by
    rw [hsol.velocity.self_of_nhds]
    exact hsol.velocity_ne ζ) (hfreq.mono fun _ h ↦ h.2.self_of_nhds)
  have hpot : OuterChartRefBounded 1 1 (M + 2) (ε ^ q)⁻¹ g
      (outerChartRefMap ε (ε * J) e F (outerExactLift h (t, (θ, (y : Space))))) := by
    rw [hx]
    exact hsol.potential_word
  refine ⟨⟨?_, ?_, ?_⟩, hgraph, hwordle (hε₀.trans_le (min_le_right _ _)) S hy hsol.bounds.fast hpot,
    congrArg g hx, hrate.trans hsol.velocity.self_of_nhds.symm⟩
  · rw [hrate]
    exact ⟨by linarith only [hsol.velocity_lower], by linarith only [hup]⟩
  · rw [section_second S hsol.smooth, hx]
    exact second_le hsol.profile_smooth hsol.smooth hC hsol.velocity hsol.speed_lower hsol.velocity_lower hup
      hsol.bounds.react.value
  · exact hres (hε₀.trans_le (min_le_left _ _)) S hsol.smooth hy hJN hX hsol.bounds.fast
      ⟨hpot.smooth, fun u hu ↦ hpot.word u (by omega)⟩ (by rw [hx]; exact hflat)

end NLW
