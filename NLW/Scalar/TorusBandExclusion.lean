module

public import NLW.Scalar.BandInterior
public import NLW.Scalar.SingleBandExclusion
public import NLW.Scalar.TwoMeasuresSymbol

import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Exclusion of a finite positive torus-ray band

The null gaps localize the two-measure equation to the actual closed band.
Signed current domination produces the control used in the dilated ray equation.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The torus transport field subtracted from the free Hamiltonian field
per unit of signed current. -/
@[expose] noncomputable def torusRayTransport (k m : TorusRayPhase F → ℝ)
    (freq : ℝ × ℝ) (δ : ℝ) (x : TorusRayPhase F) : TorusRayPhase F :=
  torusRayVelocity k m freq δ x 0 - torusRayVelocity k m freq δ x 1

/-- The ray field is the free Hamiltonian field minus the control times the transport. -/
theorem torus_ray_velocity_eq_sub_smul_transport (k m : TorusRayPhase F → ℝ)
    (freq : ℝ × ℝ) (δ : ℝ) (x : TorusRayPhase F) (v : ℝ) :
    torusRayVelocity k m freq δ x v =
      torusRayVelocity k m freq δ x 0 - v • torusRayTransport k m freq δ x := by
  let Z := torusRayVelocity k m freq δ x
  change Z v = Z 0 - v • (Z 0 - Z 1)
  have hv : Z v = Z.linear v + Z 0 := congrFun Z.decomp v
  have h₁ : Z.linear 1 = Z 1 - Z 0 := congrFun Z.decomp' 1
  have hlinear : Z.linear v = v • Z.linear 1 := by
    rw [← Z.linear.map_smul, smul_eq_mul, mul_one]
  rw [hv, hlinear, h₁]
  calc
    v • (Z 1 - Z 0) + Z 0 = -(v • (Z 0 - Z 1)) + Z 0 := by rw [← smul_neg, neg_sub]
    _ = Z 0 - v • (Z 0 - Z 1) := neg_add_eq_sub _ _

private theorem torus_ray_fderiv_free (k m Q : TorusRayPhase F → ℝ)
    (freq : ℝ × ℝ) (δ : ℝ) (x : TorusRayPhase F) :
    fderiv ℝ Q x (torusRayVelocity k m freq δ x 0) = torusRayBracket k Q x := by
  simpa only [zero_mul, sub_zero] using
    torus_ray_fderiv_velocity_eq_bracket_sub_slowDeriv k m Q freq δ 0 x

/-- Evaluating the transport field on a test gives the slow derivative in the
two-measure identity. -/
theorem torus_ray_fderiv_transport (k m Q : TorusRayPhase F → ℝ)
    (freq : ℝ × ℝ) (δ : ℝ) (x : TorusRayPhase F) :
    fderiv ℝ Q x (torusRayTransport k m freq δ x) = torusRaySlowDeriv m Q freq δ x := by
  have h₁ : fderiv ℝ Q x (torusRayVelocity k m freq δ x 1) =
      torusRayBracket k Q x - torusRaySlowDeriv m Q freq δ x := by
    simpa only [one_mul] using
      torus_ray_fderiv_velocity_eq_bracket_sub_slowDeriv k m Q freq δ 1 x
  rw [torusRayTransport, map_sub, torus_ray_fderiv_free, h₁, sub_sub_cancel]

private theorem continuousOn_torus_ray_error {k m : TorusRayPhase F → ℝ}
    {S U : Set (TorusRayPhase F)} (hU : IsOpen U) (hk : ContDiffOn ℝ 1 k U)
    (hm : ContDiffOn ℝ 1 m U) (hSU : S ⊆ U) (hpos : ∀ x ∈ S, k x ≠ 0)
    (freq : ℝ × ℝ) : ContinuousOn (torusRayError k m freq) S := by
  have hgrad {f : TorusRayPhase F → ℝ} (hf : ContDiffOn ℝ 1 f U)
      (j : F →L[ℝ] TorusRayPhase F) :
      ContinuousOn (fun x ↦ (InnerProductSpace.toDual ℝ F).symm ((fderiv ℝ f x).comp j)) U :=
    (InnerProductSpace.toDual ℝ F).symm.continuous.comp_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_comp continuousOn_const)
  have ht : Continuous (fun x : TorusRayPhase F ↦
      (torusAngularVelocity freq x.1, (0 : F), (0 : F))) := by
    simp only [torusAngularVelocity]
    fun_prop
  have htime : ContinuousOn (torusRayTimeDeriv k freq) U :=
    (hk.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply ht.continuousOn
  have hb : ContinuousOn (torusRayBracket k m) U :=
    ((hgrad hm _ : ContinuousOn (torusRayBaseGrad m) U).inner
      (hgrad hk _ : ContinuousOn (torusRayFiberGrad k) U)).sub
      ((hgrad hm _ : ContinuousOn (torusRayFiberGrad m) U).inner
        (hgrad hk _ : ContinuousOn (torusRayBaseGrad k) U))
  exact ((hb.sub htime).mono hSU).div (hk.continuousOn.mono hSU) hpos

variable [MeasurableSpace F] [BorelSpace F]

private theorem measurable_torus_ray_grad (f : TorusRayPhase F → ℝ)
    (j : F →L[ℝ] TorusRayPhase F) :
    Measurable (fun x ↦ (InnerProductSpace.toDual ℝ F).symm ((fderiv ℝ f x).comp j)) :=
  ((InnerProductSpace.toDual ℝ F).symm.continuous.measurable.comp
    ((continuous_id.clm_comp continuous_const :
      Continuous (fun A : TorusRayPhase F →L[ℝ] ℝ ↦ A.comp j)).measurable)).comp
    (measurable_fderiv ℝ f)

private theorem measurable_torus_ray_velocity (k m : TorusRayPhase F → ℝ)
    (freq : ℝ × ℝ) (δ v : ℝ) :
    Measurable (fun x ↦ torusRayVelocity k m freq δ x v) := by
  have ht : Continuous (fun x : TorusRayPhase F ↦ torusAngularVelocity freq x.1) := by
    simp only [torusAngularVelocity]
    fun_prop
  have hkx : Measurable (torusRayBaseGrad k) := measurable_torus_ray_grad k _
  have hkζ : Measurable (torusRayFiberGrad k) := measurable_torus_ray_grad k _
  have hmx : Measurable (torusRayBaseGrad m) := measurable_torus_ray_grad m _
  have hmζ : Measurable (torusRayFiberGrad m) := measurable_torus_ray_grad m _
  simp only [torusRayVelocity_apply]
  exact ((measurable_const (a := -v)).smul ht.measurable).prodMk
    ((hkζ.sub ((measurable_const (a := v)).smul hmζ)).prodMk
      ((hkx.neg.add ((measurable_const (a := v)).smul hmx)).add
        ((measurable_const (a := δ * v)).smul (measurable_snd.comp measurable_snd))))

private theorem measurable_torus_ray_error {k m : TorusRayPhase F → ℝ}
    (hk : Measurable k) (freq : ℝ × ℝ) : Measurable (torusRayError k m freq) := by
  have hkx : Measurable (torusRayBaseGrad k) := measurable_torus_ray_grad k _
  have hkζ : Measurable (torusRayFiberGrad k) := measurable_torus_ray_grad k _
  have hmx : Measurable (torusRayBaseGrad m) := measurable_torus_ray_grad m _
  have hmζ : Measurable (torusRayFiberGrad m) := measurable_torus_ray_grad m _
  have ht : Continuous (fun x : TorusRayPhase F ↦
      (torusAngularVelocity freq x.1, (0 : F), (0 : F))) := by
    simp only [torusAngularVelocity]
    fun_prop
  have heval : Continuous (fun p : (TorusRayPhase F →L[ℝ] ℝ) × TorusRayPhase F ↦
      p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have htime : Measurable (torusRayTimeDeriv k freq) :=
    heval.measurable.comp ((measurable_fderiv ℝ k).prodMk ht.measurable)
  have hinner {f g : TorusRayPhase F → F} (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun x ↦ ⟪f x, g x⟫_ℝ) :=
    continuous_inner.measurable.comp (hf.prodMk hg)
  exact ((((hinner hmx hkζ).sub (hinner hmζ hkx)).sub htime).div hk :
    Measurable (torusRayError k m freq))

/-- A positive closed band between adjacent null gaps has zero mass. The
two-measure equation is tested on an open neighborhood of the positive
expanded band. The magnitude is continuous everywhere and C¹ on the
positive part of the neighborhood. Shrinking the left gap places the
expanded band in that positive region.
The compact support conditions concern the restrictions of the three
measures, and the growth condition concerns complete rays after dilation
by the inverse of the actual lower endpoint. -/
theorem measure_torus_ray_band_eq_zero_of_two_measures
    {μ νPlus νMinus : Measure (TorusRayPhase F)}
    [IsFiniteMeasure μ] [IsFiniteMeasure νPlus] [IsFiniteMeasure νMinus]
    {k m : TorusRayPhase F → ℝ} {K U : Set (TorusRayPhase F)}
    {n N wn wN M C c δ : ℝ} (freq : ℝ × ℝ)
    (hn : 0 < n) (hwn : 0 < wn) (hwN : 0 < wN) (hRatio : N / n ≤ M)
    (hk : Continuous k) (hU : IsOpen U)
    (hstrip : {x | 0 < k x ∧ n - wn < k x ∧ k x < N + wN} ⊆ U)
    (hks : ContDiffOn ℝ 1 k (U ∩ k ⁻¹' Ioi 0)) (hm : ContDiffOn ℝ 1 m U)
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (ha : 0 < 2 * c - δ) (hC : 0 ≤ C)
    (hgap₁ : μ {x | |k x - n| < wn} = 0 ∧ νPlus {x | |k x - n| < wn} = 0 ∧
      νMinus {x | |k x - n| < wn} = 0)
    (hgap₂ : μ {x | |k x - N| < wN} = 0 ∧ νPlus {x | |k x - N| < wN} = 0 ∧
      νMinus {x | |k x - N| < wN} = 0)
    (hK : IsCompact K)
    (hμK : ∀ᵐ x ∂μ.restrict (k ⁻¹' Icc n N), x ∈ K)
    (hPlusK : ∀ᵐ x ∂νPlus.restrict (k ⁻¹' Icc n N), x ∈ K)
    (hMinusK : ∀ᵐ x ∂νMinus.restrict (k ⁻¹' Icc n N), x ∈ K)
    (hdom : ∀ A, MeasurableSet A → A ⊆ k ⁻¹' Icc n N →
      |νPlus.real A - νMinus.real A| ≤ C * μ.real A)
    (hIdentity : ∀ Q : TorusRayPhase F → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ U →
      (∫ x, torusRayBracket k Q x ∂μ) =
        (∫ x, (torusRaySlowDeriv m Q freq δ x -
          (2 * c + torusRayError k m freq x) * Q x) ∂νPlus) -
        (∫ x, (torusRaySlowDeriv m Q freq δ x -
          (2 * c + torusRayError k m freq x) * Q x) ∂νMinus))
    (hgrowth : ∀ x v, single_band_admissible_path
        ((torusRayFiberScaleEquiv n⁻¹ (inv_ne_zero hn.ne')) '' (K ∩ k ⁻¹' Icc n N)) k M C
        (torusRayVelocity k m freq δ) x v →
      0 < liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop) :
    μ (k ⁻¹' Icc n N) = 0 := by
  let B := k ⁻¹' Icc n N
  let J := K ∩ B
  let V := U ∩ k ⁻¹' Ioi 0
  let w := min wn (n / 2)
  let H := fun y ↦ torusRayVelocity k m freq δ y 0
  let T := torusRayTransport k m freq δ
  let e := torusRayError k m freq
  have hw : 0 < w := lt_min hwn (half_pos hn)
  have hw_le : w ≤ wn := min_le_left _ _
  have hleft : 0 < n - w :=
    sub_pos.mpr ((min_le_right wn (n / 2)).trans_lt (half_lt_self hn))
  have hstrip' : {x | n - w < k x ∧ k x < N + wN} ⊆ V := by
    rintro x ⟨hxl, hxr⟩
    have hpos := hleft.trans hxl
    exact ⟨hstrip ⟨hpos, (sub_le_sub_left hw_le n).trans_lt hxl, hxr⟩, hpos⟩
  have hgap_sub : {x | |k x - n| < w} ⊆ {x | |k x - n| < wn} :=
    fun _ hx ↦ hx.trans_le hw_le
  have hgap : μ {x | |k x - n| < w} = 0 ∧ νPlus {x | |k x - n| < w} = 0 ∧
      νMinus {x | |k x - n| < w} = 0 :=
    ⟨measure_mono_null hgap_sub hgap₁.1, measure_mono_null hgap_sub hgap₁.2.1,
      measure_mono_null hgap_sub hgap₁.2.2⟩
  have hV : IsOpen V := hU.inter (isOpen_Ioi.preimage hk)
  have hB : IsClosed B := isClosed_Icc.preimage hk
  have hJ : IsCompact J := hK.inter_right hB
  have hJV : J ⊆ V := by
    rintro x ⟨_, hxl, hxr⟩
    exact hstrip' ⟨(sub_lt_self n hw).trans_le hxl, hxr.trans_lt (lt_add_of_pos_right N hwN)⟩
  have hJpos : ∀ x ∈ J, k x ≠ 0 := fun _ hx ↦ (hn.trans_le hx.2.1).ne'
  have hKJ {ξ : Measure (TorusRayPhase F)} (hξ : ∀ᵐ x ∂ξ.restrict B, x ∈ K) :
      ∀ᵐ x ∂ξ.restrict B, x ∈ J := hξ.and (ae_restrict_mem hB.measurableSet)
  have hk₁ : ContDiffOn ℝ 1 k V := hks
  have hm₁ : ContDiffOn ℝ 1 m V := hm.mono inter_subset_left
  have hvel := continuousOn_torusRayVelocity hV hk₁ hm₁ freq δ
  have hvelJ (v : ℝ) : ContinuousOn (fun x ↦ torusRayVelocity k m freq δ x v) J := by
    let j : TorusRayPhase F → TorusRayPhase F × ℝ := fun x ↦ (x, v)
    have hj : Continuous j := continuous_id.prodMk continuous_const
    have hjV : MapsTo j J (V ×ˢ univ) := fun _ hx ↦ ⟨hJV hx, mem_univ _⟩
    exact ContinuousOn.comp' (f := j)
      (g := fun p : TorusRayPhase F × ℝ ↦ torusRayVelocity k m freq δ p.1 p.2)
      (s := J) (t := V ×ˢ univ) hvel hj.continuousOn hjV
  have heJ : ContinuousOn e J := continuousOn_torus_ray_error hV hk₁ hm₁ hJV hJpos freq
  have hpair (Q : TorusRayPhase F → ℝ) (hQ : ContDiff ℝ ∞ Q)
      (hQc : HasCompactSupport Q) (hQU : tsupport Q ⊆ U) :
      (∫ x, stationaryIntegrand H 0 Q x ∂μ) =
        (∫ x, stationaryIntegrand T (fun y ↦ -(2 * c + e y)) Q x ∂νPlus) -
        (∫ x, stationaryIntegrand T (fun y ↦ -(2 * c + e y)) Q x ∂νMinus) := by
    simpa only [stationaryIntegrand, H, T, e, torus_ray_fderiv_free k m Q freq δ,
      torus_ray_fderiv_transport, Pi.zero_apply, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg]
      using hIdentity Q hQ hQc hQU
  obtain ⟨v, hv, hvC, _, hstationary⟩ :=
    exists_bounded_current_density_stationary_on_band
      (μ := μ) (νPlus := νPlus) (νMinus := νMinus) (K := J) (H := H) (T := T)
      (e := e) (k := k) (a := n) (b := N) (wa := w) (wb := wN) (c := c) (C := C)
      hk hw hwN hgap hgap₂ hJ
      (hKJ hμK) (hKJ hPlusK) (hKJ hMinusK)
      (measurable_torus_ray_velocity k m freq δ 0)
      ((measurable_torus_ray_velocity k m freq δ 0).sub
        (measurable_torus_ray_velocity k m freq δ 1))
      (measurable_torus_ray_error hk.measurable freq)
      (hvelJ 0) ((hvelJ 0).sub (hvelJ 1)) heJ hC hdom
      (fun Q hQ hQc hQV ↦ hpair Q hQ hQc ((hQV.trans hstrip').trans inter_subset_left))
  apply (Measure.restrict_eq_zero (s := B)).mp
  refine measure_eq_zero_of_torus_ray_band_stationarity (μ := μ.restrict B) (k := k) (m := m)
    (n := n) (K := J) (U := V) (M₀ := N / n) (M := M) (C := C) (c := c) (δ := δ)
    (u := v) freq hn hJ hV hJV ?_ hRatio hkh hmh hk₁ hm₁ ha
    (hKJ hμK) hv.aemeasurable (ae_of_all _ hvC) ?_ hgrowth
  · intro x hx
    have hN : n * (N / n) = N := by rw [mul_comm, div_mul_cancel₀ _ hn.ne']
    rw [hN]
    exact hx.2
  · intro Q hQ _ _
    have hZ : (fun y ↦ torusRayVelocity k m freq δ y (v y)) =
        (fun y ↦ H y - v y • T y) :=
      funext fun y ↦ torus_ray_velocity_eq_sub_smul_transport k m freq δ y (v y)
    rw [hZ]
    exact (hstationary Q (hQ.of_le (by simp))).2.1

end NLW
