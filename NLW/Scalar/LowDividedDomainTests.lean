module

public import NLW.Scalar.LowCrossTime
public import NLW.Scalar.LowDiagonalDomain
public import NLW.Scalar.LowDividedTime

import NLW.Scalar.FourierField
import NLW.Scalar.LowDenominator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Divided low-mode tests on the weighted Fourier domain -/

public section

open Filter MeasureTheory Set
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²

/-- The mixed boundary identity on the weighted Fourier domain. The test may
have a nonzero value at either temporal endpoint. The phase derivative is
included in the leading term, so the same identity handles the constant mode. -/
theorem integral_low_mixed_boundary_weyl
    {μ ν ρ : Measure Space} [SFinite μ] [SFinite ν] {a b : ℝ}
    {pj pt q : ℝ → Space → Space → ℂ} {Aj At B : ℝ → Space → ℝ}
    {Y Z Fj Ft : ℝ → L²} {S S' : ℝ → Op} {w w' : ℝ → ℂ}
    (hpj : ∀ x, Measurable (Function.uncurry (pj x)))
    (hpt : ∀ x, Measurable (Function.uncurry (pt x)))
    (hAj : ∀ x, ∀ᵐ z ∂μ, ∀ ξ, ‖pj x z ξ‖ ≤ Aj x z * japaneseBracket ξ)
    (hAt : ∀ x, ∀ᵐ z ∂ν, ∀ ξ, ‖pt x z ξ‖ ≤ At x z * japaneseBracket ξ)
    (hAjm : ∀ x, Integrable (fun z ↦ Aj x z * (2 * japaneseBracket z)) μ)
    (hAtm : ∀ x, Integrable (fun z ↦ At x z * (2 * japaneseBracket z)) ν)
    (hν : Measure.map (fun z : Space ↦ -z) ν = ν)
    (hreal : ∀ x z ξ, conj (pt x (-z) ξ) = pt x z ξ)
    (hq : ∀ x, Measurable (Function.uncurry (q x)))
    (hB : ∀ x, ∀ᵐ z ∂ρ, ∀ ξ, ‖q x z ξ‖ ≤ B x z)
    (hBm : ∀ x, Integrable (fun z ↦ B x z * (2 * japaneseBracket z)) ρ)
    (hrep : ∀ x, (S x (Y x) : Space → ℂ) =ᵐ[volume] weylFourierOp ρ (q x) (Y x))
    (hYdom : ∀ x, Y x ∈ lowWeylFourierDomain)
    (hZdom : ∀ x, Z x ∈ lowWeylFourierDomain)
    (hS : ∀ x ∈ uIcc a b, HasDerivAt S (S' x) x)
    (hw : ∀ x ∈ uIcc a b, HasDerivAt w (w' x) x) :
    let Pj := fun x ↦ lowWeylFourierGenerator (hpj x) (hAj x) (hAjm x)
    let Pt := fun x ↦ lowWeylFourierGenerator (hpt x) (hAt x) (hAtm x)
    let hSYdom := fun x ↦
      mem_lowWeylFourierDomain_of_orderZero (hq x) (hB x) (hBm x) (hYdom x) (hrep x)
    let L := fun x ↦ Pt x ⟨S x (Y x), hSYdom x⟩ - S x (Pj x ⟨Y x, hYdom x⟩)
    (∀ x ∈ uIcc a b, HasDerivAt Y (-Complex.I • Pj x ⟨Y x, hYdom x⟩ + Fj x) x) →
    (∀ x ∈ uIcc a b, HasDerivAt Z (-Complex.I • Pt x ⟨Z x, hZdom x⟩ + Ft x) x) →
    let f := fun x ↦ w' x * inner ℂ (Z x) (S x (Y x)) +
      w x * (Complex.I * inner ℂ (Z x) (L x) + inner ℂ (Z x) (S' x (Y x)) +
        inner ℂ ((S x).adjoint (Z x)) (Fj x) + inner ℂ (Ft x) (S x (Y x)))
    IntervalIntegrable f volume a b →
    (∫ x in a..b, f x) =
      w b * inner ℂ (Z b) (S b (Y b)) - w a * inner ℂ (Z a) (S a (Y a)) := by
  intro Pj Pt hSYdom L hY hZ f hf
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hf
  intro x hx
  let R := ContinuousLinearMap.restrictScalarsL ℂ L² L² ℝ ℝ
  have hRS : HasDerivAt (fun t ↦ R (S t)) (R (S' x)) x :=
    R.hasFDerivAt.comp_hasDerivAt x (hS x hx)
  have hd := (hw x hx).mul ((hZ x hx).inner ℂ (hRS.clm_apply (hY x hx)))
  refine hd.congr_deriv ?_
  have hs : inner ℂ (Pt x ⟨Z x, hZdom x⟩) (S x (Y x)) =
      inner ℂ (Z x) (Pt x ⟨S x (Y x), hSYdom x⟩) :=
    inner_lowWeylFourierGenerator (hpt x) (hAt x) (hAtm x) hν (hreal x)
      ⟨Z x, hZdom x⟩ ⟨S x (Y x), hSYdom x⟩
  have hF : inner ℂ (Z x) (S x (Fj x)) = inner ℂ ((S x).adjoint (Z x)) (Fj x) :=
    (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  have hi : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
  change w' x * inner ℂ (Z x) (S x (Y x)) + w x *
    (inner ℂ (Z x) (S' x (Y x) + S x (-Complex.I • Pj x ⟨Y x, hYdom x⟩ + Fj x)) +
      inner ℂ (-Complex.I • Pt x ⟨Z x, hZdom x⟩ + Ft x) (S x (Y x))) = _
  simp only [f, L, map_add, map_smul, inner_add_right, inner_add_left, inner_smul_left,
    inner_smul_right, inner_sub_right, hs, hF, hi]
  ring

private theorem integrable_low_divided_shift_moment :
    Integrable (fun z : Space ↦
      japaneseBracket ((2 * Real.pi : ℝ)⁻¹ • z) ^ (-8 : ℤ) *
        (2 * japaneseBracket z)) radianShiftMeasure := by
  let k : ℝ := 2 * Real.pi
  have hk : 0 < k := mul_pos (by norm_num) Real.pi_pos
  let e := (Homeomorph.smulOfNeZero (α := Space) k hk.ne').toMeasurableEquiv
  change Integrable (fun z : Space ↦ japaneseBracket (k⁻¹ • z) ^ (-8 : ℤ) *
    (2 * japaneseBracket z)) (volume.map e)
  apply e.measurableEmbedding.integrable_map_iff.mpr
  change Integrable (fun x : Space ↦ japaneseBracket (k⁻¹ • (k • x)) ^ (-8 : ℤ) *
    (2 * japaneseBracket (k • x))) volume
  simp only [inv_smul_smul₀ hk.ne']
  have hj := (lipschitzWith_japaneseBracket (E := Space)).continuous
  have h₁ : Continuous (fun x : Space ↦ japaneseBracket x ^ (-8 : ℤ)) :=
    hj.zpow₀ _ (fun x ↦ Or.inl (japaneseBracket_pos x).ne')
  have hs : Continuous (fun x : Space ↦ k • x) := continuous_id.const_smul k
  have h₂ : Continuous (fun x : Space ↦ 2 * japaneseBracket (k • x)) :=
    continuous_const.mul (hj.comp hs)
  refine (integrable_japaneseBracket_neg_four.const_mul (2 * (1 + k))).mono'
    (h₁.mul h₂).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hJ : japaneseBracket (k • x) ≤ (1 + k) * japaneseBracket x := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num)
      (mul_nonneg (by linarith only [hk]) (japaneseBracket_pos x).le)
    rw [mul_pow, japaneseBracket, Real.sq_sqrt (by positivity)]
    rw [japaneseBracket, Real.sq_sqrt (by positivity), norm_smul, Real.norm_of_nonneg hk.le,
      mul_pow]
    have hbase : k ^ 2 ≤ (1 + k) ^ 2 := by nlinarith only [hk]
    have hone : 1 ≤ (1 + k) ^ 2 := by nlinarith only [hk]
    nlinarith only [hone, mul_le_mul_of_nonneg_right hbase (sq_nonneg ‖x‖)]
  have hx := japaneseBracket_pos x
  rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hx.le _) (mul_nonneg (by norm_num) (japaneseBracket_pos (k • x)).le))]
  calc
    _ ≤ japaneseBracket x ^ (-8 : ℤ) * (2 * ((1 + k) * japaneseBracket x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ (by norm_num))
        (zpow_nonneg hx.le _)
    _ = (2 * (1 + k)) * japaneseBracket x ^ (-7 : ℤ) := by
      rw [show (-7 : ℤ) = -8 + 1 by decide, zpow_add_one₀ hx.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (one_le_japaneseBracket x) (by decide)) (by positivity)

/-- Compact auxiliary parameters control all three spatial jets of a smooth
time-dependent profile. The time rates are taken with the parameters held
fixed. The envelope can be used on any interval within the compact time set. -/
theorem exists_low_divided_compact_time_jets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {A : Set E} {K : Set Space} {F : (ℝ × E) × Space → ℂ}
    (hI : IsCompact I) (hA : IsCompact A) (hK : IsCompact K)
    (hF : ContDiff ℝ ∞ F)
    (hvan : ∀ t p y, y ∉ K → F ((t, p), y) = 0) :
    let Ft := fun x ↦ fderiv ℝ F x ((1, 0), 0)
    let Ftt := fun x ↦ fderiv ℝ Ft x ((1, 0), 0)
    ContDiff ℝ ∞ Ft ∧ ContDiff ℝ ∞ Ftt ∧
    (∀ t p y, HasDerivAt (fun s ↦ F ((s, p), y)) (Ft ((t, p), y)) t ∧
      HasDerivAt (fun s ↦ Ft ((s, p), y)) (Ftt ((t, p), y)) t) ∧
    ∃ C ≥ 0, ∀ t ∈ I, ∀ p ∈ A,
      (∀ G ∈ ({F, Ft, Ftt} : Set ((ℝ × E) × Space → ℂ)),
        tsupport (fun y ↦ G ((t, p), y)) ⊆ K ∧
        ∀ m ≤ 8, ∀ y, ‖iteratedFDeriv ℝ m (fun v ↦ G ((t, p), v)) y‖ ≤ C) := by
  intro Ft Ftt
  have hdiff {G : (ℝ × E) × Space → ℂ} (hG : ContDiff ℝ ∞ G) :
      ContDiff ℝ ∞ (fun x ↦ fderiv ℝ G x ((1, 0), 0)) :=
    (hG.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const
  have hFt : ContDiff ℝ ∞ Ft := hdiff hF
  have hFtt : ContDiff ℝ ∞ Ftt := hdiff hFt
  have hder {G : (ℝ × E) × Space → ℂ} (hG : ContDiff ℝ ∞ G) (t : ℝ) (p : E) (y : Space) :
      HasDerivAt (fun s ↦ G ((s, p), y)) (fderiv ℝ G ((t, p), y) ((1, 0), 0)) t := by
    have hl : HasDerivAt (fun s : ℝ ↦ ((s, p), y)) ((1, 0), 0) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t p)).prodMk (hasDerivAt_const t y)
    exact (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl
  have hv' {G : (ℝ × E) × Space → ℂ} (hG : ContDiff ℝ ∞ G)
      (hv : ∀ t p y, y ∉ K → G ((t, p), y) = 0) (t : ℝ) (p : E) (y : Space)
      (hy : y ∉ K) : fderiv ℝ G ((t, p), y) ((1, 0), 0) = 0 := by
    have he : (fun s ↦ G ((s, p), y)) = fun _ : ℝ ↦ (0 : ℂ) :=
      funext fun s ↦ hv s p y hy
    simpa only [he, deriv_const] using (hder hG t p y).deriv.symm
  have hvs {G : (ℝ × E) × Space → ℂ}
      (hv : ∀ t p y, y ∉ K → G ((t, p), y) = 0) (v : ℝ × E) :
      tsupport (fun y ↦ G (v, y)) ⊆ K :=
    closure_minimal (fun y hy ↦ by
      by_contra hn
      exact hy (hv v.1 v.2 y hn)) hK.isClosed
  have hs := hvs hvan
  have hst := hvs (G := Ft) (hv' hF hvan)
  have hstt := hvs (G := Ftt) (hv' hFt (hv' hF hvan))
  obtain ⟨C, hC, hb⟩ := exists_uniform_spatial_jet_of_compact_parameters
    (hI.prod hA) hK (fun _ _ ↦ hF.contDiffAt) (fun v _ ↦ hs v) 8
  obtain ⟨D, hD, hbt⟩ := exists_uniform_spatial_jet_of_compact_parameters
    (hI.prod hA) hK (fun _ _ ↦ hFt.contDiffAt) (fun v _ ↦ hst v) 8
  obtain ⟨J, hJ, hbtt⟩ := exists_uniform_spatial_jet_of_compact_parameters
    (hI.prod hA) hK (fun _ _ ↦ hFtt.contDiffAt) (fun v _ ↦ hstt v) 8
  refine ⟨hFt, hFtt, fun t p y ↦ ⟨hder hF t p y, hder hFt t p y⟩,
    C + D + J, by positivity, ?_⟩
  intro t ht p hp G hG
  rcases hG with (rfl | rfl | rfl)
  · exact ⟨hs _, fun m hm y ↦ (hb _ ⟨ht, hp⟩ m hm y).trans (by linarith)⟩
  · exact ⟨hst _, fun m hm y ↦ (hbt _ ⟨ht, hp⟩ m hm y).trans (by linarith)⟩
  · exact ⟨hstt _, fun m hm y ↦ (hbtt _ ⟨ht, hp⟩ m hm y).trans (by linarith)⟩

/-- Quantize a locally controlled time family in operator norm. One shift
moment controls the weighted Fourier domain, and two time derivatives of the
compact spatial slices give the local Taylor envelope of the amplitude.
The operators are realized only on the open time interval where the jets are
controlled. -/
theorem exists_low_divided_domain_operators
    {a r : ℝ} (_hr : 0 < r) {K : Set Space} (hK : IsCompact K)
    {q qt qtt : ℝ → Space → Space → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ G ∈ ({q, qt, qtt} : Set (ℝ → Space → Space → ℂ)),
      Measurable (fun p : ℝ × Space × Space ↦ G p.1 p.2.1 p.2.2))
    (hj : ∀ G ∈ ({q, qt, qtt} : Set (ℝ → Space → Space → ℂ)),
      ∀ t ∈ Metric.ball a r, ∀ ξ,
        ContDiff ℝ 8 (fun y ↦ G t y ξ) ∧ tsupport (fun y ↦ G t y ξ) ⊆ K ∧
        ∀ m ≤ 8, ∀ y, ‖iteratedFDeriv ℝ m (fun x ↦ G t x ξ) y‖ ≤ C)
    (hd : ∀ t ∈ Metric.ball a r, ∀ y ξ,
      HasDerivAt (fun s ↦ q s y ξ) (qt t y ξ) t ∧
      HasDerivAt (fun s ↦ qt s y ξ) (qtt t y ξ) t) :
    ∃ (A : Space → ℝ) (S T : ℝ → Op),
      Integrable A radianShiftMeasure ∧
      Integrable (fun z ↦ A z * (2 * japaneseBracket z)) radianShiftMeasure ∧
      ∀ t ∈ Metric.ball a r,
        HasDerivAt S (T t) t ∧
        (∀ u : L², S t u =ᵐ[volume] weylFourierOp radianShiftMeasure (lowCrossAmplitude (q t)) u) ∧
        (∀ u : L², T t u =ᵐ[volume] weylFourierOp radianShiftMeasure (lowCrossAmplitude (qt t)) u) ∧
        (∀ z ξ, ‖lowCrossAmplitude (q t) z ξ‖ ≤ A z) ∧
        (∀ b ∈ Metric.ball a r, ∀ z ξ,
          ‖lowCrossAmplitude (q b) z ξ - lowCrossAmplitude (q t) z ξ -
            (b - t) • lowCrossAmplitude (qt t) z ξ‖ ≤ ‖b - t‖ ^ 2 * A z) := by
  let I := Metric.ball a r
  classical
  let U (G : ℝ → Space → Space → ℂ) (t : ℝ) (y ξ : Space) :=
    if t ∈ I then G t y ξ else 0
  have hU (G : ℝ → Space → Space → ℂ) {t : ℝ} (ht : t ∈ I) :
      U G t = G t := by funext y ξ; exact ite_eq_left ht
  have hU₀ (G : ℝ → Space → Space → ℂ) {t : ℝ} (ht : t ∉ I) :
      U G t = 0 := by funext y ξ; exact ite_eq_right ht
  let M := compactFourierDecayConstant 4 K * C
  let A (z : Space) := M * japaneseBracket ((2 * Real.pi : ℝ)⁻¹ • z) ^ (-8 : ℤ)
  have hM : 0 ≤ M := mul_nonneg (by unfold compactFourierDecayConstant; positivity) hC
  have hA₀ (z : Space) : 0 ≤ A z := by dsimp only [A]; positivity
  have hA₁ : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) radianShiftMeasure := by
    simpa only [A, mul_assoc] using integrable_low_divided_shift_moment.const_mul M
  have hA : Integrable A radianShiftMeasure := by
    refine hA₁.mono' ?_ (.of_forall fun z ↦ ?_)
    · have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.comp
          (continuous_const_smul ((2 * Real.pi : ℝ)⁻¹) : Continuous (fun z : Space ↦ _))
      exact (continuous_const.mul (hJ.zpow₀ _ (fun _ ↦
        Or.inl (japaneseBracket_pos _).ne'))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hA₀ z)]
      exact le_mul_of_one_le_right (hA₀ z) (by linarith [one_le_japaneseBracket z])
  have hmk {G : ℝ → Space → Space → ℂ} (hG : G ∈ ({q, qt, qtt} : Set _)) (t : ℝ) :
      Measurable (Function.uncurry (lowCrossAmplitude (U G t))) := by
    apply (measurable_lowCrossAmplitude _).comp (measurable_const.prodMk measurable_id)
    exact Measurable.ite ((measurable_fst (β := Space × Space)) measurableSet_ball)
      (hm G hG) measurable_const
  have hbound {G : ℝ → Space → Space → ℂ} (hG : G ∈ ({q, qt, qtt} : Set _))
      (t : ℝ) (z ξ : Space) : ‖lowCrossAmplitude (U G t) z ξ‖ ≤ A z := by
    by_cases ht : t ∈ I
    · rw [hU G ht]
      obtain ⟨hreg, hs, hb⟩ := hj G hG t ht ξ
      exact norm_fourier_le_compact_derivative_bound (n := 4) hK hreg hs hb _
    · rw [hU₀ G ht]
      simpa only [lowCrossAmplitude, windowSpatialFourier, Real.fourier_eq',
        Pi.zero_apply, smul_zero, integral_zero, norm_zero] using hA₀ z
  have hq : q ∈ ({q, qt, qtt} : Set (ℝ → Space → Space → ℂ)) := by simp
  have hqt : qt ∈ ({q, qt, qtt} : Set (ℝ → Space → Space → ℂ)) := by simp
  have hqtt : qtt ∈ ({q, qt, qtt} : Set (ℝ → Space → Space → ℂ)) := by simp
  let _ : SFinite radianShiftMeasure := by unfold radianShiftMeasure; infer_instance
  choose S hS _ using fun t ↦ exists_weylFourierOp_clm (hmk hq t) hA (.of_forall (hbound hq t))
  choose T hT _ using fun t ↦ exists_weylFourierOp_clm (hmk hqt t) hA (.of_forall (hbound hqt t))
  have hdiff {G G' : ℝ → Space → Space → ℂ} (hG : G ∈ ({q, qt, qtt} : Set _))
      (hG' : G' ∈ ({q, qt, qtt} : Set _))
      (hD : ∀ t ∈ I, ∀ y ξ, HasDerivAt (fun s ↦ G s y ξ) (G' t y ξ) t)
      (t : ℝ) (ht : t ∈ I) (z ξ : Space) :
      HasDerivAt (fun s ↦ lowCrossAmplitude (U G s) z ξ)
        (lowCrossAmplitude (U G' t) z ξ) t := by
    have hmeas (s : ℝ) (J : ℝ → Space → Space → ℂ) (hJ : J ∈ ({q, qt, qtt} : Set _)) :
        Measurable (fun y ↦ U J s y ξ) := by
      by_cases hs : s ∈ I
      · rw [hU J hs]
        exact (hm J hJ).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      · rw [hU₀ J hs]
        exact measurable_const
    have hzero {J : ℝ → Space → Space → ℂ} (hJ : J ∈ ({q, qt, qtt} : Set _))
        (s : ℝ) (y : Space) (hy : y ∉ K) : U J s y ξ = 0 := by
      by_cases hs : s ∈ I
      · rw [hU J hs]
        exact image_eq_zero_of_notMem_tsupport (f := fun v ↦ J s v ξ)
          (fun he ↦ hy ((hj J hJ s hs ξ).2.1 he))
      · rw [hU₀ J hs]
        rfl
    have hv {J : ℝ → Space → Space → ℂ} (hJ : J ∈ ({q, qt, qtt} : Set _))
        (s : ℝ) (hs : s ∈ I) (y : Space) : ‖U J s y ξ‖ ≤ C := by
      rw [hU J hs]
      simpa only [norm_iteratedFDeriv_zero] using (hj J hJ s hs ξ).2.2 0 (by decide) y
    apply hasDerivAt_lowCrossAmplitude hK (Metric.isOpen_ball.mem_nhds ht) z ξ
      (fun s ↦ hmeas s G hG) (hmeas t G' hG') (hzero hG)
      (fun s _ ↦ hzero hG' s) (hv hG t ht) (fun s hs ↦ hv hG' s hs)
    intro s hs y
    rw [hU G' hs]
    apply (hD s hs y ξ).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds hs] with v hv
    rw [hU G hv]
  have hfirst := hdiff hq hqt (fun t ht y ξ ↦ (hd t ht y ξ).1)
  have hsecond := hdiff hqt hqtt (fun t ht y ξ ↦ (hd t ht y ξ).2)
  refine ⟨A, S, T, hA, hA₁, fun t ht ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball t ht
    exact hasDerivAt_weylFourierOp_clm hδ hA (hmk hq) (hmk hqt t)
      (fun s ↦ .of_forall (hbound hq s)) (.of_forall (hbound hqt t)) hS (hT t)
      (.of_forall fun z s hs ξ ↦
        ⟨hfirst s (hδI hs) z ξ, hsecond s (hδI hs) z ξ, hbound hqtt s z ξ⟩)
  · simpa only [hU q ht] using hS t
  · simpa only [hU qt ht] using hT t
  · simpa only [hU q ht] using hbound hq t
  · intro b hb z ξ
    have hsub : uIcc t b ⊆ I := (convex_ball a r).ordConnected.uIcc_subset ht hb
    have h := norm_lowCross_amplitude_taylor_le
      (fun s hs ↦ hfirst s (hsub hs) z ξ) (fun s hs ↦ hsecond s (hsub hs) z ξ)
      (hA₀ z) (fun s _ ↦ hbound hqtt s z ξ)
    simpa only [hU q ht, hU q hb, hU qt ht] using h

/-- A local frequency cutoff allows compact physical covectors to be used
for the two time derivatives. The directional argument can be any measurable
map to the unit ball, including at the zero covector. -/
theorem exists_low_divided_domain_operators_of_profile
    {a r : ℝ} (hr : 0 < r) {K : Set Space} (hK : IsCompact K)
    {R : ℝ} {d : Space → Space} (hd : Measurable d) (hd₁ : ∀ ξ, ‖d ξ‖ ≤ 1)
    {F : (ℝ × (Space × Space)) × Space → ℂ} (hF : ContDiff ℝ ∞ F)
    (hvan : ∀ t p y, y ∉ K → F ((t, p), y) = 0)
    (hfreq : ∀ t ∈ Metric.ball a r, ∀ d ξ y, R < ‖ξ‖ → F ((t, (d, ξ)), y) = 0) :
    let q := fun t y ξ ↦ F ((t, (d ξ, ξ)), y)
    let qt := fun t y ξ ↦ deriv (fun s ↦ q s y ξ) t
    ∃ (A : Space → ℝ) (S T : ℝ → Op),
      Integrable A radianShiftMeasure ∧
      Integrable (fun z ↦ A z * (2 * japaneseBracket z)) radianShiftMeasure ∧
      ∀ t ∈ Metric.ball a r,
        HasDerivAt S (T t) t ∧
        (∀ u : L², S t u =ᵐ[volume] weylFourierOp radianShiftMeasure (lowCrossAmplitude (q t)) u) ∧
        (∀ u : L², T t u =ᵐ[volume] weylFourierOp radianShiftMeasure (lowCrossAmplitude (qt t)) u) ∧
        (∀ z ξ, ‖lowCrossAmplitude (q t) z ξ‖ ≤ A z) ∧
        (∀ b ∈ Metric.ball a r, ∀ z ξ,
          ‖lowCrossAmplitude (q b) z ξ - lowCrossAmplitude (q t) z ξ -
            (b - t) • lowCrossAmplitude (qt t) z ξ‖ ≤ ‖b - t‖ ^ 2 * A z) := by
  intro q qt
  let I := Metric.ball a r
  let D := Metric.closedBall (0 : Space) 1 ×ˢ Metric.closedBall (0 : Space) R
  obtain ⟨hFt, hFtt, hder, C, hC, hjet⟩ := exists_low_divided_compact_time_jets
    (isCompact_closedBall a r) (show IsCompact D from
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    hK hF hvan
  let Ft := fun x : (ℝ × (Space × Space)) × Space ↦ fderiv ℝ F x ((1, 0), 0)
  let Ftt := fun x : (ℝ × (Space × Space)) × Space ↦ fderiv ℝ Ft x ((1, 0), 0)
  let ev (G : (ℝ × (Space × Space)) × Space → ℂ) (t : ℝ) (y ξ : Space) :=
    G ((t, (d ξ, ξ)), y)
  have heq : qt = ev Ft := by
    funext t y ξ
    exact (hder t (d ξ, ξ) y).1.deriv
  rw [heq]
  have hp (t : ℝ) (ht : t ∈ I) (ξ : Space) (hξ : ‖ξ‖ ≤ R) :
      t ∈ Metric.closedBall a r ∧ (d ξ, ξ) ∈ D :=
    ⟨Metric.ball_subset_closedBall ht, by
      simpa only [D, mem_prod, Metric.mem_closedBall, dist_zero_right] using
        (And.intro (hd₁ ξ) hξ)⟩
  have hnull {G G' : (ℝ × (Space × Space)) × Space → ℂ}
      (hGG' : ∀ t p y, HasDerivAt (fun s ↦ G ((s, p), y)) (G' ((t, p), y)) t)
      (hz : ∀ t ∈ I, ∀ u ξ y, R < ‖ξ‖ → G ((t, (u, ξ)), y) = 0)
      (t : ℝ) (ht : t ∈ I) (u ξ y : Space) (hξ : R < ‖ξ‖) : G' ((t, (u, ξ)), y) = 0 := by
    have he : (fun s ↦ G ((s, (u, ξ)), y)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      exact hz s hs u ξ y hξ
    exact ((hGG' t (u, ξ) y).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t 0)
  have hnull₁ := hnull (G := F) (G' := Ft) (fun t p y ↦ (hder t p y).1) hfreq
  have hnull₂ := hnull (G := Ft) (G' := Ftt) (fun t p y ↦ (hder t p y).2) hnull₁
  have hmeas {G : (ℝ × (Space × Space)) × Space → ℂ} (hG : ContDiff ℝ ∞ G) :
      Measurable (fun p : ℝ × Space × Space ↦ ev G p.1 p.2.1 p.2.2) :=
    hG.continuous.measurable.comp ((measurable_fst.prodMk
      ((hd.comp measurable_snd.snd).prodMk measurable_snd.snd)).prodMk measurable_snd.fst)
  have hj {G : (ℝ × (Space × Space)) × Space → ℂ}
      (hG : G ∈ ({F, Ft, Ftt} : Set _)) (hreg : ContDiff ℝ ∞ G)
      (hz : ∀ t ∈ I, ∀ u ξ y, R < ‖ξ‖ → G ((t, (u, ξ)), y) = 0)
      (t : ℝ) (ht : t ∈ I) (ξ : Space) :
      ContDiff ℝ 8 (fun y ↦ ev G t y ξ) ∧ tsupport (fun y ↦ ev G t y ξ) ⊆ K ∧
        ∀ m ≤ 8, ∀ y, ‖iteratedFDeriv ℝ m (fun x ↦ ev G t x ξ) y‖ ≤ C := by
    by_cases hξ : ‖ξ‖ ≤ R
    · obtain ⟨hs, hb⟩ := hjet t (hp t ht ξ hξ).1 _ (hp t ht ξ hξ).2 G hG
      exact ⟨(hreg.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp), hs, hb⟩
    · have hz' : (fun y ↦ ev G t y ξ) = 0 := funext fun y ↦ hz t ht (d ξ) ξ y (lt_of_not_ge hξ)
      rw [hz']
      exact ⟨show ContDiff ℝ 8 (fun _ : Space ↦ (0 : ℂ)) from contDiff_const, by simp [hC]⟩
  apply exists_low_divided_domain_operators hr hK (qtt := ev Ftt) hC
  · intro G hG
    rcases hG with (rfl | rfl | rfl)
    · exact hmeas hF
    · exact hmeas hFt
    · exact hmeas hFtt
  · intro G hG
    rcases hG with (rfl | rfl | rfl)
    · exact hj (G := F) (by simp) hF hfreq
    · exact hj (G := Ft) (by simp) hFt hnull₁
    · exact hj (G := Ftt) (by simp) hFtt hnull₂
  · exact fun t _ y ξ ↦ hder t (d ξ, ξ) y

/-- The two physical divided tests have a second-time Taylor envelope on every
ball where the scale has a positive lower bound. The frequency cutoff bounds
the physical covector on that ball, so the estimate does not excise the zero
covector. Use a nonzero integer for the harmonic test and `none` for the
constant cross test. -/
theorem exists_low_physical_divided_domain_operators
    {a r Hmin c R j t : ℝ} (hr : 0 < r) (hHmin : 0 < Hmin) (hc : 0 < c)
    {K : Set Space} (hK : IsCompact K)
    {B : ℝ × Space → Space →L[ℝ] Space} {H : ℝ → ℝ}
    {χ : Space → ℂ} {Q : ℝ × Space × Space × ℝ → ℂ} {β b : ℝ → ℝ}
    {d : Space → Space} (mode : Option ℤ)
    (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H)
    (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q)
    (hβ : ContDiff ℝ ∞ β) (hb : ContDiff ℝ ∞ b)
    (hEll : ∀ s y ξ, c * ‖ξ‖ ^ 2 ≤ ⟪ξ, B (s, y) ξ⟫_ℝ)
    (hH₀ : ∀ s, 0 ≤ H s) (hHlo : ∀ s ∈ Metric.ball a r, Hmin ≤ H s)
    (hχK : tsupport χ ⊆ K)
    (hQR : ∀ s y u k, R ≤ k → Q (s, y, u, k) = 0)
    (hmode : match mode with
      | some n => n ≠ 0 ∧ (j = 1 ∨ j = -1) ∧ (t = 1 ∨ t = -1) ∧
          (∀ k ≥ 0, |2 * β k| < 1 / 2)
      | none => j ≠ t ∧ ∀ k ≥ 0, 0 < b k)
    (hd : Measurable d) (hd₁ : ∀ ξ, ‖d ξ‖ ≤ 1) :
    let disp := fun s y (ξ : Space) ↦ Real.sqrt (1 + ⟪ξ, B (s, y) ξ⟫_ℝ)
    let k := fun s y ξ ↦ H s * disp s y ξ
    let N := fun s y ξ ↦ χ y * Q (s, y, d ξ, k s y ξ)
    let q : ℝ → Space → Space → ℂ := fun s ↦ match mode with
      | some n => fun y ξ ↦ (H s : ℂ) •
          lowWeylHarmonicTest n j t (fun y ξ ↦ β (k s y ξ)) (N s) y ξ
      | none => lowWeylCrossTest j t (disp s) (fun y ξ ↦ b (k s y ξ)) (N s)
    let qt := fun s y ξ ↦ deriv (fun v ↦ q v y ξ) s
    ∃ (A : Space → ℝ) (S T : ℝ → Op),
      Integrable A radianShiftMeasure ∧
      Integrable (fun z ↦ A z * (2 * japaneseBracket z)) radianShiftMeasure ∧
      ∀ s ∈ Metric.ball a r,
        HasDerivAt S (T s) s ∧
        (∀ u : L², S s u =ᵐ[volume] weylFourierOp radianShiftMeasure (lowCrossAmplitude (q s)) u) ∧
        (∀ u : L², T s u =ᵐ[volume] weylFourierOp radianShiftMeasure (lowCrossAmplitude (qt s)) u) ∧
        (∀ z ξ, ‖lowCrossAmplitude (q s) z ξ‖ ≤ A z) ∧
        (∀ v ∈ Metric.ball a r, ∀ z ξ,
          ‖lowCrossAmplitude (q v) z ξ - lowCrossAmplitude (q s) z ξ -
            (v - s) • lowCrossAmplitude (qt s) z ξ‖ ≤ ‖v - s‖ ^ 2 * A z) := by
  intro disp k N q qt
  let X := (ℝ × (Space × Space)) × Space
  let lam (x : X) := disp x.1.1 x.2 x.1.2.2
  let kx (x : X) := k x.1.1 x.2 x.1.2.2
  let N₀ (x : X) := χ x.2 * Q (x.1.1, x.2, x.1.2.1, kx x)
  let F (x : X) : ℂ := match mode with
    | some n => (H x.1.1 : ℂ) * (N₀ x / (((n : ℝ) + (j - t) * β (kx x) : ℝ) : ℂ))
    | none => N₀ x / ((lam x * ((j - t) * b (kx x)) : ℝ) : ℂ)
  have hrad (x : X) : 0 < 1 + ⟪x.1.2.2, B (x.1.1, x.2) x.1.2.2⟫_ℝ :=
    add_pos_of_pos_of_nonneg zero_lt_one ((by positivity : 0 ≤ c * ‖x.1.2.2‖ ^ 2).trans
      (hEll x.1.1 x.2 x.1.2.2))
  have hlam : ContDiff ℝ ∞ lam := by
    have hB' : ContDiff ℝ ∞ (fun x : X ↦ B (x.1.1, x.2) x.1.2.2) := by fun_prop
    have hx : ContDiff ℝ ∞ (fun x : X ↦ x.1.2.2) := by fun_prop
    exact (contDiff_const.add (hx.inner ℝ hB')).sqrt (fun x ↦ (hrad x).ne')
  have hkx : ContDiff ℝ ∞ kx := by
    change ContDiff ℝ ∞ (fun x : X ↦ H x.1.1 * lam x)
    fun_prop
  have hk₀ (x : X) : 0 ≤ kx x := mul_nonneg (hH₀ _) (Real.sqrt_nonneg _)
  have hN : ContDiff ℝ ∞ N₀ :=
    (hχ.comp contDiff_snd).mul (hQ.comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk hkx))))
  have hcast : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hF : ContDiff ℝ ∞ F := by
    cases mode with
    | none =>
      obtain ⟨hjt, hbpos⟩ := hmode
      change ContDiff ℝ ∞ (fun x ↦ N₀ x / ((lam x * ((j - t) * b (kx x)) : ℝ) : ℂ))
      have hden : ContDiff ℝ ∞ (fun x ↦ ((lam x * ((j - t) * b (kx x)) : ℝ) : ℂ)) :=
        hcast.comp (hlam.mul (contDiff_const.mul (hb.comp hkx)))
      rw [show (fun x ↦ N₀ x / ((lam x * ((j - t) * b (kx x)) : ℝ) : ℂ)) =
        (fun x ↦ N₀ x * ((lam x * ((j - t) * b (kx x)) : ℝ) : ℂ)⁻¹) from
        funext fun x ↦ div_eq_mul_inv _ _]
      exact hN.mul (hden.fun_inv fun x ↦ Complex.ofReal_ne_zero.mpr
        (mul_ne_zero (Real.sqrt_pos.2 (hrad x)).ne'
          (mul_ne_zero (sub_ne_zero.mpr hjt) (hbpos _ (hk₀ x)).ne')))
    | some n =>
      obtain ⟨hn, hj, ht, hsmall⟩ := hmode
      change ContDiff ℝ ∞ (fun x ↦ (H x.1.1 : ℂ) *
        (N₀ x / (((n : ℝ) + (j - t) * β (kx x) : ℝ) : ℂ)))
      have hden : ContDiff ℝ ∞ (fun x ↦ (((n : ℝ) + (j - t) * β (kx x) : ℝ) : ℂ)) :=
        hcast.comp (contDiff_const.add (contDiff_const.mul (hβ.comp hkx)))
      simp only [div_eq_mul_inv]
      refine (hcast.comp (hH.comp (contDiff_fst.comp contDiff_fst))).mul
        (hN.mul (hden.fun_inv fun x ↦ Complex.ofReal_ne_zero.mpr ?_))
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      exact abs_pos.mp ((div_pos (abs_pos.mpr hn') (by norm_num)).trans_le
        (half_abs_int_le_abs_low_denominator hn hj ht (hsmall _ (hk₀ x))))
  have hzero (x : X) (hx : N₀ x = 0) : F x = 0 := by
    cases mode <;> simp only [F, hx, zero_div, mul_zero]
  have hvan (s : ℝ) (p : Space × Space) (y : Space) (hy : y ∉ K) :
      F ((s, p), y) = 0 :=
    hzero _ (by simp only [N₀, image_eq_zero_of_notMem_tsupport (fun hz ↦ hy (hχK hz)), zero_mul])
  have hh : 0 < Hmin * Real.sqrt c := mul_pos hHmin (Real.sqrt_pos.2 hc)
  have hfreq (s : ℝ) (hs : s ∈ Metric.ball a r) (u ξ y : Space)
      (hξ : R / (Hmin * Real.sqrt c) < ‖ξ‖) : F ((s, (u, ξ)), y) = 0 := by
    have hl : Real.sqrt c * ‖ξ‖ ≤ disp s y ξ := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      rw [mul_pow, Real.sq_sqrt hc.le, show disp s y ξ ^ 2 =
        1 + ⟪ξ, B (s, y) ξ⟫_ℝ from Real.sq_sqrt (hrad ((s, (u, ξ)), y)).le]
      linarith only [hEll s y ξ]
    have hk : R ≤ k s y ξ := by
      calc
        R ≤ ‖ξ‖ * (Hmin * Real.sqrt c) := (div_lt_iff₀ hh).mp hξ |>.le
        _ = Hmin * (Real.sqrt c * ‖ξ‖) := by ring
        _ ≤ H s * disp s y ξ := mul_le_mul (hHlo s hs) hl (by positivity) (hH₀ s)
    apply hzero
    change χ y * Q (s, y, u, k s y ξ) = 0
    rw [hQR s y u _ hk, mul_zero]
  have he (s : ℝ) : (fun y ξ ↦ F ((s, (d ξ, ξ)), y)) = q s := by
    funext y ξ
    cases mode <;> rfl
  have ht (s : ℝ) : (fun y ξ ↦ deriv (fun v ↦ F ((v, (d ξ, ξ)), y)) s) = qt s := by
    funext y ξ
    change deriv (fun v ↦ F ((v, (d ξ, ξ)), y)) s = deriv (fun v ↦ q v y ξ) s
    exact congrArg (fun f : ℝ → ℂ ↦ deriv f s) (funext fun v ↦ congrFun (congrFun (he v) y) ξ)
  obtain ⟨A, S, T, hA, hAm, hST⟩ := exists_low_divided_domain_operators_of_profile
    hr hK hd hd₁ hF hvan hfreq
  refine ⟨A, S, T, hA, hAm, fun s hs ↦ ?_⟩
  obtain ⟨hds, hS, hT, hb, hTaylor⟩ := hST s hs
  refine ⟨hds, ?_, ?_, ?_, fun v hv ↦ ?_⟩
  · simpa only [he s] using hS
  · simpa only [ht s] using hT
  · simpa only [he s] using hb
  · simpa only [he s, he v, ht s] using hTaylor v hv

private theorem integral_low_divided_add_three {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g h : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) :
    (∫ x, f x + g x + h x ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + ∫ x, h x ∂μ := by
  have e₁ := integral_add (hf.add hg) hh
  have e₂ := integral_add hf hg
  simp only [Pi.add_apply] at e₁ e₂
  rw [e₁, e₂]

/-- The slow time derivative and the two forcing pairings for the physical
nonzero harmonic are bounded by the maximum time scale times products of joint
square norms. The constant is independent of the time measure. -/
theorem exists_integral_low_harmonic_divided_time_error_physical
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    {A A' : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ : Space → ℂ} {Q : P × Space × Space × ℝ → ℂ} {β : ℝ → ℝ}
    {n : ℤ} {j t c r R : ℝ}
    (hA : IsCompact A) (hA' : IsCompact A') (hK : IsCompact K)
    (hc : 0 < c) (hEll : ∀ p ∈ A, ∀ y ξ, c * ‖ξ‖ ^ 2 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hβ : ContDiff ℝ ∞ β)
    (hn : n ≠ 0) (hj : j = 1 ∨ j = -1) (ht : t = 1 ∨ t = -1)
    (hsmall : ∀ k ≥ 0, |2 * β k| < 1 / 2)
    (hR : 0 ≤ R) (hβR : ∀ k ≥ R, β k = 0)
    (hQR : ∀ p y d k, R ≤ k → Q (p, y, d, k) = 0) :
    ∃ C ≥ 0, ∀ {τ : Measure ℝ} [SFinite τ] {H : ℝ → ℝ} {h : ℝ}
      {p p' : ℝ → P} {d : Space → Space} {Y Z Fj Ft : ℝ × Space → ℂ} {W : ℝ → ℂ},
      (∀ a, HasDerivAt p (p' a) a) → Measurable p' →
      (∀ a, p a ∈ A) → (∀ a, p' a ∈ A') →
      (∀ a, HasDerivAt H (r * H a) a) → (∀ a, 0 ≤ H a) →
      0 ≤ h → (∀ᵐ a ∂τ, |H a| ≤ h) →
      Measurable d → (∀ ξ, ‖d ξ‖ ≤ 1) →
      Measurable Y → Measurable Z →
      MemLp Y 2 (τ.prod volume) → MemLp Z 2 (τ.prod volume) →
      MemLp Fj 2 (τ.prod volume) → MemLp Ft 2 (τ.prod volume) →
      Measurable W → (∀ a, ‖W a‖ = 1) →
      let k := fun a y (ξ : Space) ↦ H a * Real.sqrt (1 + ⟪ξ, B (p a, y) ξ⟫_ℝ)
      let S := fun a y ξ ↦ (H a : ℂ) • lowWeylHarmonicTest n j t
        (fun y ξ ↦ β (k a y ξ)) (fun y ξ ↦ χ y * Q (p a, y, d ξ, k a y ξ)) y ξ
      let D := fun a y ξ ↦ deriv (fun b ↦ S b y ξ) a
      let SY := lowTimeWeylAction S Y
      let SZ := lowTimeWeylAction (fun a y ξ ↦ conj (S a y ξ)) Z
      let DY := lowTimeWeylAction D Y
      let ε := fun x : ℝ × Space ↦ W x.1 *
        (DY x * conj (Z x) + Fj x * conj (SZ x) + SY x * conj (Ft x))
      Integrable ε (τ.prod volume) ∧
      ‖∫ x, ε x ∂(τ.prod volume)‖ ≤ h * C *
        (lpNorm Y 2 (τ.prod volume) * lpNorm Z 2 (τ.prod volume) +
          lpNorm Fj 2 (τ.prod volume) * lpNorm Z 2 (τ.prod volume) +
          lpNorm Y 2 (τ.prod volume) * lpNorm Ft 2 (τ.prod volume)) := by
  obtain ⟨C, hC, hb⟩ := exists_lpNorm_low_harmonic_divided_time_physical
    (r := r) hA hA' hK hc hEll hB hχ hχK hQ hβ hn hj ht hsmall hR hβR hQR
  refine ⟨C, hC, ?_⟩
  intro τ _ H h p p' d Y Z Fj Ft W hp hp'm hpA hp'A hH hH₀ hh hHh hd hd₁
    hYm hZm hY hZ hFj hFt hW hW₁ k S D SY SZ DY ε
  obtain ⟨_, _, _, _, _, hSY, hSYb, _, _, hDY, hDYb⟩ :=
    hb (τ := τ) hp hp'm hpA hp'A hH hH₀ hh hHh hd hd₁ hYm hY
  obtain ⟨_, _, _, _, _, _, _, hSZ, hSZb, _, _⟩ :=
    hb (τ := τ) hp hp'm hpA hp'A hH hH₀ hh hHh hd hd₁ hZm hZ
  obtain ⟨h₁, hb₁⟩ := integrable_low_harmonic_time_error hDY hZ hW hW₁
  obtain ⟨h₂, hb₂⟩ := integrable_low_harmonic_time_error hFj hSZ hW hW₁
  obtain ⟨h₃, hb₃⟩ := integrable_low_harmonic_time_error hSY hFt hW hW₁
  have he : ε = (fun x ↦ W x.1 * (DY x * conj (Z x))) +
      (fun x ↦ W x.1 * (Fj x * conj (SZ x))) + (fun x ↦ W x.1 * (SY x * conj (Ft x))) := by
    funext x
    simp only [ε, Pi.add_apply, mul_add]
  rw [he]
  refine ⟨(h₁.add h₂).add h₃, ?_⟩
  simp only [Pi.add_apply]
  rw [integral_low_divided_add_three h₁ h₂ h₃]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
  refine (add_le_add (add_le_add hb₁ hb₂) hb₃).trans ?_
  have h₁b := mul_le_mul_of_nonneg_right hDYb (lpNorm_nonneg (f := Z) (p := 2) (μ := τ.prod volume))
  have h₂b := mul_le_mul_of_nonneg_left hSZb (lpNorm_nonneg (f := Fj) (p := 2) (μ := τ.prod volume))
  have h₃b := mul_le_mul_of_nonneg_right hSYb (lpNorm_nonneg (f := Ft) (p := 2) (μ := τ.prod volume))
  exact (add_le_add (add_le_add h₁b h₂b) h₃b).trans_eq (by ring)

/-- Constant-mode errors vanish when the two propagated fields escape bounded
frequencies. Both the divided test and its time derivative are controlled by
order-minus-one spatial jets. The time measure has no length restriction. -/
theorem tendsto_integral_low_cross_time_error
    {K : Set Space} (hK : IsCompact K) {C : ℝ} (hC : 0 ≤ C)
    {q qt : ℕ → ℝ → Space → Space → ℂ}
    (hm : ∀ G ∈ ({q, qt} : Set (ℕ → ℝ → Space → Space → ℂ)), ∀ n,
      Measurable (fun p : ℝ × Space × Space ↦ G n p.1 p.2.1 p.2.2))
    (hjet : ∀ G ∈ ({q, qt} : Set (ℕ → ℝ → Space → Space → ℂ)), ∀ n a ξ,
      ContDiff ℝ 8 (fun y ↦ G n a y ξ) ∧ tsupport (fun y ↦ G n a y ξ) ⊆ K ∧
        ∀ m ≤ 8, ∀ y, ‖iteratedFDeriv ℝ m (fun x ↦ G n a x ξ) y‖ ≤
          C * japaneseBracket ξ ^ (-1 : ℝ))
    {τ : Measure ℝ} [SFinite τ] {Y Z Fj Ft : ℕ → ℝ × Space → ℂ} {M : ℝ}
    (hYm : ∀ n, Measurable (Y n)) (hZm : ∀ n, Measurable (Z n))
    (hY : free_of_bounded_frequencies (τ.prod volume) Y)
    (hZ : free_of_bounded_frequencies (τ.prod volume) Z)
    (hFj : ∀ n, MemLp (Fj n) 2 (τ.prod volume)) (hFt : ∀ n, MemLp (Ft n) 2 (τ.prod volume))
    (hb : ∀ n, lpNorm (Z n) 2 (τ.prod volume) ≤ M ∧
      lpNorm (Fj n) 2 (τ.prod volume) ≤ M ∧ lpNorm (Ft n) 2 (τ.prod volume) ≤ M) :
    let SY := fun n ↦ lowTimeWeylAction (q n) (Y n)
    let SZ := fun n ↦ lowTimeWeylAction (fun a y ξ ↦ conj (q n a y ξ)) (Z n)
    let DY := fun n ↦ lowTimeWeylAction (qt n) (Y n)
    let ε := fun n (x : ℝ × Space) ↦
      DY n x * conj (Z n x) + Fj n x * conj (SZ n x) + SY n x * conj (Ft n x)
    (∀ n, Integrable (ε n) (τ.prod volume)) ∧
      Tendsto (fun n ↦ ∫ x, ε n x ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro SY SZ DY ε
  have hlim {G : ℕ → ℝ → Space → Space → ℂ} (hG : G ∈ ({q, qt} : Set _))
      {U : ℕ → ℝ × Space → ℂ} (hUm : ∀ n, Measurable (U n))
      (hU : free_of_bounded_frequencies (τ.prod volume) U) (adj : Bool) :=
    tendsto_lowCross_spacetime_of_free_of_bounded_frequencies hK hC (hm G hG)
      (fun n a ξ ↦ (hjet G hG n a ξ).1) (fun n a ξ ↦ (hjet G hG n a ξ).2.1)
      (fun n a ξ ↦ (hjet G hG n a ξ).2.2) hUm hU adj
  have hSY : (∀ n, MemLp (SY n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (SY n) 2 (τ.prod volume)) atTop (𝓝 0) := by
    simpa only [SY, lowTimeWeylAction, lowCrossAmplitude, windowSpatialFourier,
      Bool.false_eq_true, ite_false] using hlim (G := q) (by simp) hYm hY false
  have hDY : (∀ n, MemLp (DY n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (DY n) 2 (τ.prod volume)) atTop (𝓝 0) := by
    simpa only [DY, lowTimeWeylAction, lowCrossAmplitude, windowSpatialFourier,
      Bool.false_eq_true, ite_false] using hlim (G := qt) (by simp) hYm hY false
  have hSZ : (∀ n, MemLp (SZ n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (SZ n) 2 (τ.prod volume)) atTop (𝓝 0) := by
    simpa only [SZ, lowTimeWeylAction, lowCrossAdjointAmplitude, lowCrossAmplitude,
      windowSpatialFourier, ite_true, low_fourier_conjugate_symbol, smul_neg, Complex.star_def]
      using hlim (G := q) (by simp) hZm hZ true
  have hpair {U V : ℝ × Space → ℂ} (hU : MemLp U 2 (τ.prod volume))
      (hV : MemLp V 2 (τ.prod volume)) :
      Integrable (fun x ↦ U x * conj (V x)) (τ.prod volume) ∧
      ‖∫ x, U x * conj (V x) ∂(τ.prod volume)‖ ≤
        lpNorm U 2 (τ.prod volume) * lpNorm V 2 (τ.prod volume) := by
    simpa only [one_mul] using integrable_low_harmonic_time_error hU hV
      (measurable_const (a := (1 : ℂ))) (fun _ ↦ norm_one)
  have h₁ (n : ℕ) := hpair (hDY.1 n) (hZ.1 n)
  have h₂ (n : ℕ) := hpair (hFj n) (hSZ.1 n)
  have h₃ (n : ℕ) := hpair (hSY.1 n) (hFt n)
  refine ⟨fun n ↦ ((h₁ n).1.add (h₂ n).1).add (h₃ n).1, ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hconv := ((hDY.2.mul_const M).add (hSZ.2.const_mul M)).add (hSY.2.mul_const M)
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ (by simpa only [zero_mul, mul_zero, add_zero] using hconv)
  intro n
  change ‖∫ x, ((fun x ↦ DY n x * conj (Z n x)) + (fun x ↦ Fj n x * conj (SZ n x)) +
    (fun x ↦ SY n x * conj (Ft n x))) x ∂(τ.prod volume)‖ ≤ _
  simp only [Pi.add_apply]
  rw [integral_low_divided_add_three (h₁ n).1 (h₂ n).1 (h₃ n).1]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  refine add_le_add (add_le_add ((h₁ n).2.trans ?_) ((h₂ n).2.trans ?_)) ((h₃ n).2.trans ?_)
  · exact mul_le_mul_of_nonneg_left (hb n).1 lpNorm_nonneg
  · exact mul_le_mul_of_nonneg_right (hb n).2.1 lpNorm_nonneg
  · exact mul_le_mul_of_nonneg_left (hb n).2.2 lpNorm_nonneg

/-- Compact normalized profiles give the required inverse-bracket spatial
bounds for both symbols in the constant cross-mode error. The compact
parameters may include the trial rates and may depend on the covector. -/
theorem tendsto_integral_low_cross_time_error_of_compact_profiles
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    {A : Set P} {K : Set Space} {F D : P × Space → ℂ}
    (hA : IsCompact A) (hK : IsCompact K)
    (hF : ∀ x ∈ A ×ˢ K, ContDiffAt ℝ ∞ F x)
    (hD : ∀ x ∈ A ×ˢ K, ContDiffAt ℝ ∞ D x)
    (hFm : Measurable F) (hDm : Measurable D)
    (hsF : ∀ p ∈ A, tsupport (fun y ↦ F (p, y)) ⊆ K)
    (hsD : ∀ p ∈ A, tsupport (fun y ↦ D (p, y)) ⊆ K)
    {v : ℕ → ℝ × Space → P} (hvm : ∀ n, Measurable (v n))
    (hv : ∀ n x, v n x ∈ A)
    {τ : Measure ℝ} [SFinite τ] {Y Z Fj Ft : ℕ → ℝ × Space → ℂ} {M : ℝ}
    (hYm : ∀ n, Measurable (Y n)) (hZm : ∀ n, Measurable (Z n))
    (hY : free_of_bounded_frequencies (τ.prod volume) Y)
    (hZ : free_of_bounded_frequencies (τ.prod volume) Z)
    (hFj : ∀ n, MemLp (Fj n) 2 (τ.prod volume)) (hFt : ∀ n, MemLp (Ft n) 2 (τ.prod volume))
    (hb : ∀ n, lpNorm (Z n) 2 (τ.prod volume) ≤ M ∧
      lpNorm (Fj n) 2 (τ.prod volume) ≤ M ∧ lpNorm (Ft n) 2 (τ.prod volume) ≤ M) :
    let q := fun n a y ξ ↦ (japaneseBracket ξ ^ (-1 : ℝ)) • F (v n (a, ξ), y)
    let qt := fun n a y ξ ↦ (japaneseBracket ξ ^ (-1 : ℝ)) • D (v n (a, ξ), y)
    let SY := fun n ↦ lowTimeWeylAction (q n) (Y n)
    let SZ := fun n ↦ lowTimeWeylAction (fun a y ξ ↦ conj (q n a y ξ)) (Z n)
    let DY := fun n ↦ lowTimeWeylAction (qt n) (Y n)
    let ε := fun n (x : ℝ × Space) ↦
      DY n x * conj (Z n x) + Fj n x * conj (SZ n x) + SY n x * conj (Ft n x)
    (∀ n, Integrable (ε n) (τ.prod volume)) ∧
      Tendsto (fun n ↦ ∫ x, ε n x ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro q qt SY SZ DY ε
  obtain ⟨CF, hCF, hbF⟩ := exists_uniform_spatial_jet_of_compact_parameters hA hK hF hsF 8
  obtain ⟨CD, hCD, hbD⟩ := exists_uniform_spatial_jet_of_compact_parameters hA hK hD hsD 8
  have hm {G : P × Space → ℂ} (hG : Measurable G) (n : ℕ) :
      Measurable (fun p : ℝ × Space × Space ↦
        (japaneseBracket p.2.2 ^ (-1 : ℝ)) • G (v n (p.1, p.2.2), p.2.1)) := by
    exact ((continuous_japaneseBracket_rpow (-1)).measurable.comp measurable_snd.snd).smul
      (hG.comp (((hvm n).comp (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst))
  have hj {G : P × Space → ℂ} {C : ℝ}
      (hreg : ∀ x ∈ A ×ˢ K, ContDiffAt ℝ ∞ G x)
      (hs : ∀ p ∈ A, tsupport (fun y ↦ G (p, y)) ⊆ K)
      (hjets : ∀ p ∈ A, ∀ m ≤ 8, ∀ y,
        ‖iteratedFDeriv ℝ m (fun x ↦ G (p, x)) y‖ ≤ C)
      (hC : C ≤ CF + CD) (n : ℕ) (a : ℝ) (ξ : Space) :
      let g := fun y ↦ (japaneseBracket ξ ^ (-1 : ℝ)) • G (v n (a, ξ), y)
      ContDiff ℝ 8 g ∧ tsupport g ⊆ K ∧
        ∀ m ≤ 8, ∀ y, ‖iteratedFDeriv ℝ m g y‖ ≤ (CF + CD) * japaneseBracket ξ ^ (-1 : ℝ) := by
    let p := v n (a, ξ)
    let w := japaneseBracket ξ ^ (-1 : ℝ)
    have hw : 0 ≤ w := Real.rpow_nonneg (japaneseBracket_pos ξ).le _
    have hp : p ∈ A := hv n (a, ξ)
    have hd : ContDiff ℝ ∞ (fun y ↦ G (p, y)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      by_cases hy : y ∈ K
      · exact (hreg (p, y) ⟨hp, hy⟩).comp y (contDiffAt_const.prodMk contDiffAt_id)
      · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with x hx
        exact image_eq_zero_of_notMem_tsupport (f := fun v ↦ G (p, v))
          (fun he ↦ hx (hs p hp he))
    refine ⟨(hd.const_smul w).of_le (by simp), ?_, ?_⟩
    · apply closure_minimal _ hK.isClosed
      intro y hy
      by_contra h
      have he : G (p, y) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x ↦ G (p, x)) (fun hz ↦ h (hs p hp hz))
      exact hy (show w • G (p, y) = 0 by rw [he, smul_zero])
    · intro m hm y
      change ‖iteratedFDeriv ℝ m (w • fun x ↦ G (p, x)) y‖ ≤ (CF + CD) * w
      rw [iteratedFDeriv_const_smul_apply (hd.contDiffAt.of_le (by simp)), norm_smul,
        Real.norm_of_nonneg hw, mul_comm w]
      exact mul_le_mul_of_nonneg_right ((hjets p hp m hm y).trans hC) hw
  apply tendsto_integral_low_cross_time_error hK (add_nonneg hCF hCD) _ _
    hYm hZm hY hZ hFj hFt hb
  · intro G hG
    rcases hG with (rfl | rfl)
    · exact hm hFm
    · exact hm hDm
  · intro G hG
    rcases hG with (rfl | rfl)
    · exact hj hF hsF hbF (le_add_of_nonneg_right hCD)
    · exact hj hD hsD hbD (le_add_of_nonneg_left hCF)

/-- If the sign gap is included in the numerator, normalization of the
constant cross denominator extracts one inverse physical bracket. -/
theorem low_weyl_cross_test_eq_normalized
    {j t : ℝ} (lam b : Space → Space → ℝ)
    (Q : Space → Space → ℂ) (y ξ : Space) :
    lowWeylCrossTest j t lam b Q y ξ =
      (japaneseBracket ξ ^ (-1 : ℝ)) •
        ((Q y ξ / ((j - t : ℝ) : ℂ)) /
          ((lam y ξ * b y ξ / japaneseBracket ξ : ℝ) : ℂ)) := by
  rw [lowWeylCrossTest, Real.rpow_neg_one, Complex.real_smul]
  push_cast
  have hw : (japaneseBracket ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (japaneseBracket_pos ξ).ne'
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  calc
    _ = (Q y ξ * (((b y ξ : ℂ)⁻¹ * ((j : ℂ) - (t : ℂ))⁻¹) * (lam y ξ : ℂ)⁻¹)) *
        ((japaneseBracket ξ : ℂ)⁻¹ * (japaneseBracket ξ : ℂ)) := by
      rw [inv_mul_cancel₀ hw, mul_one]
    _ = _ := by ring

/-- For the normalized constant cross quotient, the compact trial parameters
and their compact time rates yield decay of the integrated error. The derivative
in the error is the actual fixed-covector time derivative of the quotient. -/
theorem tendsto_integral_low_cross_time_error_of_normalized_quotient
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P]
    {A A' : Set P} {K : Set Space} {D : P × Space → ℝ} {N : P × Space → ℂ}
    (hA : IsCompact A) (hA' : IsCompact A') (hK : IsCompact K)
    (hD : ∀ x ∈ A ×ˢ K, ContDiffAt ℝ ∞ D x)
    (hN : ∀ x ∈ A ×ˢ K, ContDiffAt ℝ ∞ N x)
    (hDm : Measurable D) (hNm : Measurable N)
    (hpos : ∀ x ∈ A ×ˢ K, 0 < D x)
    (hN₀ : ∀ p y, y ∉ K → N (p, y) = 0)
    {v v' : ℕ → ℝ × Space → P}
    (hvm : ∀ n, Measurable (v n)) (hv'm : ∀ n, Measurable (v' n))
    (hv : ∀ n x, v n x ∈ A) (hv' : ∀ n x, v' n x ∈ A')
    (hder : ∀ n a ξ, HasDerivAt (fun s ↦ v n (s, ξ)) (v' n (a, ξ)) a)
    {τ : Measure ℝ} [SFinite τ] {Y Z Fj Ft : ℕ → ℝ × Space → ℂ} {M : ℝ}
    (hYm : ∀ n, Measurable (Y n)) (hZm : ∀ n, Measurable (Z n))
    (hY : free_of_bounded_frequencies (τ.prod volume) Y)
    (hZ : free_of_bounded_frequencies (τ.prod volume) Z)
    (hFj : ∀ n, MemLp (Fj n) 2 (τ.prod volume)) (hFt : ∀ n, MemLp (Ft n) 2 (τ.prod volume))
    (hb : ∀ n, lpNorm (Z n) 2 (τ.prod volume) ≤ M ∧
      lpNorm (Fj n) 2 (τ.prod volume) ≤ M ∧ lpNorm (Ft n) 2 (τ.prod volume) ≤ M) :
    let q := fun n a y ξ ↦ (japaneseBracket ξ ^ (-1 : ℝ)) •
      (N (v n (a, ξ), y) / (D (v n (a, ξ), y) : ℂ))
    let qt := fun n a y ξ ↦ deriv (fun s ↦ q n s y ξ) a
    let SY := fun n ↦ lowTimeWeylAction (q n) (Y n)
    let SZ := fun n ↦ lowTimeWeylAction (fun a y ξ ↦ conj (q n a y ξ)) (Z n)
    let DY := fun n ↦ lowTimeWeylAction (qt n) (Y n)
    let ε := fun n (x : ℝ × Space) ↦
      DY n x * conj (Z n x) + Fj n x * conj (SZ n x) + SY n x * conj (Ft n x)
    (∀ n, Integrable (ε n) (τ.prod volume)) ∧
      Tendsto (fun n ↦ ∫ x, ε n x ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro q qt SY SZ DY ε
  let F (x : P × Space) := N x / (D x : ℂ)
  let pr (x : (P × P) × Space) : P × Space := (x.1.1, x.2)
  let G (x : (P × P) × Space) := F (pr x)
  let Gt (x : (P × P) × Space) := fderiv ℝ F (pr x) (x.1.2, 0)
  have hF (x : P × Space) (hx : x ∈ A ×ˢ K) : ContDiffAt ℝ ∞ F x :=
    by
    change ContDiffAt ℝ ∞ (fun w ↦ N w / (D w : ℂ)) x
    simp only [div_eq_mul_inv]
    exact (hN x hx).mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (hD x hx)).fun_inv
      (Complex.ofReal_ne_zero.mpr (hpos x hx).ne'))
  have hF₀ (p : P) (y : Space) (hy : y ∉ K) : F (p, y) = 0 := by
    simp only [F, hN₀ p y hy, zero_div]
  have hF' (p : P) (y : Space) (hy : y ∉ K) : fderiv ℝ F (p, y) = 0 := by
    have he : F =ᶠ[𝓝 (p, y)] (fun _ ↦ 0) := by
      filter_upwards [continuous_snd.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds hy)]
        with x hx
      exact hF₀ x.1 x.2 hx
    exact he.fderiv_eq.trans (hasFDerivAt_const (0 : ℂ) (p, y)).fderiv
  have hG (x : (P × P) × Space) (hx : x ∈ (A ×ˢ A') ×ˢ K) :
      ContDiffAt ℝ ∞ G x :=
    (hF (pr x) ⟨hx.1.1, hx.2⟩).comp x (by dsimp only [pr]; fun_prop)
  have hGt (x : (P × P) × Space) (hx : x ∈ (A ×ˢ A') ×ˢ K) :
      ContDiffAt ℝ ∞ Gt x := by
    have hf := (hF (pr x) ⟨hx.1.1, hx.2⟩).fderiv_right (m := ∞) (by simp)
    have hpr : ContDiffAt ℝ ∞ pr x := by dsimp only [pr]; fun_prop
    exact (hf.comp x hpr).clm_apply (by fun_prop)
  have hm : Measurable pr := measurable_fst.fst.prodMk measurable_snd
  have hGm : Measurable G := (hNm.div (Complex.continuous_ofReal.measurable.comp hDm)).comp hm
  have hGtm : Measurable Gt :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      (((measurable_fderiv ℝ F).comp hm).prodMk (measurable_fst.snd.prodMk measurable_const))
  have hsG (p : P × P) (_ : p ∈ A ×ˢ A') : tsupport (fun y ↦ G (p, y)) ⊆ K :=
    closure_minimal (fun y hy ↦ by_contra fun h ↦ hy (hF₀ p.1 y h)) hK.isClosed
  have hsGt (p : P × P) (_ : p ∈ A ×ˢ A') : tsupport (fun y ↦ Gt (p, y)) ⊆ K :=
    closure_minimal (fun y hy ↦ by_contra fun h ↦ hy (by
      change fderiv ℝ F (p.1, y) (p.2, 0) = 0
      simp [hF' p.1 y h])) hK.isClosed
  let V (n : ℕ) (x : ℝ × Space) : P × P := (v n x, v' n x)
  have hqt : qt = fun n a y ξ ↦ (japaneseBracket ξ ^ (-1 : ℝ)) • Gt (V n (a, ξ), y) := by
    funext n a y ξ
    by_cases hy : y ∈ K
    · have hl := (hder n a ξ).prodMk (hasDerivAt_const a y)
      have hFder := (hF (v n (a, ξ), y) ⟨hv n _, hy⟩).differentiableAt (by simp)
      change deriv (fun s ↦ (japaneseBracket ξ ^ (-1 : ℝ)) • F (v n (s, ξ), y)) a =
        (japaneseBracket ξ ^ (-1 : ℝ)) • fderiv ℝ F (v n (a, ξ), y) (v' n (a, ξ), 0)
      exact ((hFder.hasFDerivAt.comp_hasDerivAt a hl).const_smul
        (japaneseBracket ξ ^ (-1 : ℝ))).deriv
    · have he : (fun s ↦ q n s y ξ) = fun _ : ℝ ↦ (0 : ℂ) := by
        funext s
        simp only [q, hN₀ _ _ hy, zero_div, smul_zero]
      change deriv (fun s ↦ q n s y ξ) a = _
      rw [he, deriv_const]
      simp [Gt, pr, V, hF' _ _ hy]
  simpa only [ε, DY, SZ, SY, hqt] using
    tendsto_integral_low_cross_time_error_of_compact_profiles (hA.prod hA') hK hG hGt
      hGm hGtm hsG hsGt (v := V) (fun n ↦ (hvm n).prodMk (hv'm n))
      (fun n x ↦ ⟨hv n x, hv' n x⟩) hYm hZm hY hZ hFj hFt hb

/-- A joint Fourier representative of the input gives a joint representative
of the slice Weyl action. The midpoint shift preserves almost-everywhere
equality of the input on each spatial slice. -/
theorem ae_low_time_weyl_action_of_fourier_slices
    {τ : Measure ℝ} {q : ℝ → Space → Space → ℂ}
    {U V : ℝ → L²} {u : ℝ × Space → ℂ} (hum : Measurable u)
    (hu : ∀ᵐ a ∂τ, (U a : Space → ℂ) =ᵐ[volume] fun ξ ↦ u (a, ξ))
    (hV : ∀ᵐ a ∂τ, (V a : Space → ℂ) =ᵐ[volume]
      weylFourierOp radianShiftMeasure (lowCrossAmplitude (q a)) (U a)) :
    ∀ᵐ a ∂τ, (V a : Space → ℂ) =ᵐ[volume] fun ξ ↦ lowTimeWeylAction q u (a, ξ) := by
  let _ : SFinite radianShiftMeasure := by unfold radianShiftMeasure; infer_instance
  filter_upwards [hu, hV] with a ha hVa
  refine hVa.trans ?_
  have hs : Measurable (fun p : Space × Space ↦ p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have hu₀ : Measurable (fun ξ : Space ↦ u (a, ξ)) :=
    hum.comp (measurable_const.prodMk measurable_id)
  have hm := measurableSet_eq_fun ((Lp.stronglyMeasurable (U a)).measurable.comp hs) (hu₀.comp hs)
  have hshift : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ z ∂radianShiftMeasure,
      U a (x - z) = u (a, x - z) := by
    apply (Measure.ae_ae_comm hm).mpr
    exact .of_forall fun z ↦ (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae ha
  filter_upwards [hshift] with x hx
  change (∫ z, lowCrossAmplitude (q a) z (x - (1 / 2 : ℝ) • z) * U a (x - z)
    ∂radianShiftMeasure) = ∫ z, lowCrossAmplitude (q a) z (x - (1 / 2 : ℝ) • z) *
      u (a, x - z) ∂radianShiftMeasure
  exact integral_congr_ae (hx.mono fun z hz ↦ congrArg
    (fun c : ℂ ↦ lowCrossAmplitude (q a) z (x - (1 / 2 : ℝ) • z) * c) hz)

/-- With compatible Fourier representatives the time pairing in the boundary
identity equals its joint spacetime pairing. This also works when the time
measure is the restriction to an interval starting at zero. -/
theorem integral_low_time_inner_eq_joint
    {τ : Measure ℝ} [SFinite τ] {U V : ℝ → L²} {u v : ℝ × Space → ℂ} {W : ℝ → ℂ}
    (hU : ∀ᵐ a ∂τ, (U a : Space → ℂ) =ᵐ[volume] fun ξ ↦ u (a, ξ))
    (hV : ∀ᵐ a ∂τ, (V a : Space → ℂ) =ᵐ[volume] fun ξ ↦ v (a, ξ))
    (hu : MemLp u 2 (τ.prod volume)) (hv : MemLp v 2 (τ.prod volume))
    (hW : Measurable W) (hw : ∀ a, ‖W a‖ = 1) :
    (∫ a, W a * inner ℂ (U a) (V a) ∂τ) =
      ∫ x, W x.1 * (v x * conj (u x)) ∂(τ.prod volume) := by
  rw [integral_prod _ (integrable_low_harmonic_time_error hv hu hW hw).1]
  apply integral_congr_ae
  filter_upwards [hU, hV] with a ha hb
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ha, hb] with ξ h₁ h₂
  simp only [RCLike.inner_apply, h₁, h₂]

end NLW
