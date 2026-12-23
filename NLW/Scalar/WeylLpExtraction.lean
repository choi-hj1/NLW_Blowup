module

public import NLW.Scalar.WeylSmoothJetApproximation
public import NLW.Scalar.FrozenWeylPairings

import all NLW.Scalar.WeylPolynomialTests
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.WeylCompactLimit

/-! # Weyl extraction for joint square-integrable Fourier representatives -/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform TopologicalSpace
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace SchwartzMap Topology

private theorem slice_weyl_order_zero
    {q : Space → Space → ℂ} {W : Space → ℝ} (hq : Measurable (Function.uncurry q))
    (hW : Integrable W) (hb : ∀ z ξ, ‖q z ξ‖ ≤ W z)
    {v : Space → ℂ} (hv : MemLp v 2 volume) :
    (∀ᵐ ξ ∂(volume : Measure Space),
        Integrable (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z))) ∧
      MemLp (weylShiftIntegral volume q v) 2 volume ∧
      lpNorm (weylShiftIntegral volume q v) 2 volume ≤
        (∫ z, W z) * lpNorm v 2 volume := by
  have h := memLp_weylShiftIntegral (μ := (volume : Measure Space)) (A := W) 0 0 hq
    (.of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hb z ξ)
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hW)
    (by simpa only [Real.rpow_zero, one_smul] using hv)
  simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, one_smul, mul_one] using h

private theorem ae_weyl_translate
    {v w : Space → ℂ} (hv : Measurable v) (hw : Measurable w) (h : v =ᵐ[volume] w) :
    ∀ᵐ ξ ∂(volume : Measure Space), ∀ᵐ z ∂(volume : Measure Space), v (ξ - z) = w (ξ - z) := by
  apply (Measure.ae_ae_comm (p := fun ξ z ↦ v (ξ - z) = w (ξ - z)) ?_).2
  · exact .of_forall fun z ↦
      by
        simpa only [sub_eq_add_neg] using
          (measurePreserving_add_right (volume : Measure Space) (-z)).quasiMeasurePreserving.ae h
  · exact measurableSet_eq_fun (hv.comp (measurable_fst.sub measurable_snd))
      (hw.comp (measurable_fst.sub measurable_snd))

private theorem slice_weyl_congr {q : Space → Space → ℂ}
    {v w : Space → ℂ} (hv : Measurable v) (hw : Measurable w) (h : v =ᵐ[volume] w) :
    weylShiftIntegral volume q v =ᵐ[volume] weylShiftIntegral volume q w :=
  (ae_weyl_translate hv hw h).mono fun _ξ hξ ↦
    integral_congr_ae (hξ.mono fun _ hz ↦ congrArg (_ * ·) hz)

/-- A measurable spatial Weyl amplitude with an integrable shift envelope
acts continuously on square-integrable Fourier slices. -/
noncomputable def weylSliceLp
    {q : Space → Space → ℂ} {W : Space → ℝ} (hq : Measurable (Function.uncurry q))
    (hW : Integrable W) (hb : ∀ z ξ, ‖q z ξ‖ ≤ W z) :
    Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space) := by
  let A (f : Lp ℂ 2 (volume : Measure Space)) := weylShiftIntegral volume q f
  have hA f := slice_weyl_order_zero hq hW hb (Lp.memLp f)
  let L : Lp ℂ 2 (volume : Measure Space) →ₗ[ℂ] Lp ℂ 2 (volume : Measure Space) :=
    { toFun := fun f ↦ (hA f).2.1.toLp (A f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(hA (f + g)).2.1.coeFn_toLp,
          Lp.coeFn_add ((hA f).2.1.toLp (A f)) ((hA g).2.1.toLp (A g)),
          (hA f).2.1.coeFn_toLp, (hA g).2.1.coeFn_toLp,
          slice_weyl_congr (Lp.stronglyMeasurable (f + g)).measurable
            ((Lp.stronglyMeasurable f).measurable.add (Lp.stronglyMeasurable g).measurable) (Lp.coeFn_add f g),
          (hA f).1, (hA g).1] with ξ hfg hs hf hg he hif hig
        rw [hfg, hs, Pi.add_apply, hf, hg, he]
        simpa only [A, weylShiftIntegral, Pi.add_apply, mul_add] using integral_add hif hig
      map_smul' := fun a f ↦ by
        apply Lp.ext
        filter_upwards [(hA (a • f)).2.1.coeFn_toLp,
          Lp.coeFn_smul a ((hA f).2.1.toLp (A f)), (hA f).2.1.coeFn_toLp,
          slice_weyl_congr (Lp.stronglyMeasurable (a • f)).measurable
            ((Lp.stronglyMeasurable f).measurable.const_smul a) (Lp.coeFn_smul a f)] with ξ haf hs hf he
        simp only [RingHom.id_apply]
        rw [haf, hs, Pi.smul_apply, hf, he]
        simp only [weylShiftIntegral, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a,
          integral_const_mul] }
  refine L.mkContinuous (∫ z, W z) fun f ↦ ?_
  change ‖(hA f).2.1.toLp (A f)‖ ≤ (∫ z, W z) * ‖f‖
  rw [Lp.norm_def, eLpNorm_congr_ae (hA f).2.1.coeFn_toLp, toReal_eLpNorm,
    Lp.norm_def, toReal_eLpNorm]
  exact (hA f).2.2

/-- The continuous spatial Weyl action agrees with its shift integral on
every measurable square-integrable representative. -/
theorem weylSliceLp_toLp_ae
    {q : Space → Space → ℂ} {W : Space → ℝ} (hq : Measurable (Function.uncurry q))
    (hW : Integrable W) (hb : ∀ z ξ, ‖q z ξ‖ ≤ W z)
    {v : Space → ℂ} (hv : Measurable v) (hv₂ : MemLp v 2 volume) :
    (weylSliceLp hq hW hb (hv₂.toLp v) : Space → ℂ) =ᵐ[volume]
      weylShiftIntegral volume q v := by
  let f := hv₂.toLp v
  exact (slice_weyl_order_zero hq hW hb (Lp.memLp f)).2.1.coeFn_toLp.trans
    (slice_weyl_congr (Lp.stronglyMeasurable f).measurable hv hv₂.coeFn_toLp)

private theorem lpNorm_eq_norm_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : X → ℂ} (hv : MemLp v 2 μ) : lpNorm v 2 μ = ‖hv.toLp v‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae hv.coeFn_toLp, toReal_eLpNorm]

private theorem weighted_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → ℝ} (hm : Measurable m) (hb : ∀ x, ‖m x‖ ≤ 1)
    {v : X → ℂ} (hv : MemLp v 2 μ) : MemLp (fun x ↦ m x • v x) 2 μ :=
  hv.mono (hm.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb x))

private theorem continuous_weighted_lpNorm {m : Space → ℝ}
    (hm : Measurable m) (hb : ∀ x, ‖m x‖ ≤ 1) :
    Continuous (fun f : Lp ℂ 2 (volume : Measure Space) ↦
      lpNorm (fun x ↦ m x • f x) 2 volume) := by
  let F (f : Lp ℂ 2 (volume : Measure Space)) :=
    (weighted_memLp hm hb (Lp.memLp f)).toLp (fun x ↦ m x • f x)
  have hF : LipschitzWith 1 F := by
    refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (F f) (F g), Lp.coeFn_sub f g,
      (weighted_memLp hm hb (Lp.memLp f)).coeFn_toLp,
      (weighted_memLp hm hb (Lp.memLp g)).coeFn_toLp] with x hfg hsub hf hg
    rw [hfg, hsub, Pi.sub_apply, Pi.sub_apply, hf, hg, ← smul_sub, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  have he (f : Lp ℂ 2 (volume : Measure Space)) :
      lpNorm (fun x ↦ m x • f x) 2 volume = ‖F f‖ :=
    lpNorm_eq_norm_toLp (weighted_memLp hm hb (Lp.memLp f))
  simp_rw [he]
  exact hF.continuous.norm

/-- A weighted quadratic lower bound on Schwartz functions extends to every
measurable square-integrable spatial slice with the same constants. -/
theorem lower_bound_re_weyl_slice_of_schwartz
    {q : Space → Space → ℂ} {W m : Space → ℝ} {C t : ℝ}
    (hq : Measurable (Function.uncurry q)) (hW : Integrable W)
    (hb : ∀ z ξ, ‖q z ξ‖ ≤ W z) (hm : Measurable m) (hmb : ∀ x, ‖m x‖ ≤ 1)
    (hSchwartz : ∀ w : 𝓢(Space, ℂ),
      -(C * lpNorm (fun x ↦ m x • w x) 2 volume * lpNorm w 2 volume) -
          t * lpNorm w 2 volume ^ 2 ≤
        (∫ x, weylShiftIntegral volume q w x * conj (w x)).re)
    {v : Space → ℂ} (hv : Measurable v) (hv₂ : MemLp v 2 volume) :
    -(C * lpNorm (fun x ↦ m x • v x) 2 volume * lpNorm v 2 volume) -
        t * lpNorm v 2 volume ^ 2 ≤
      (∫ x, weylShiftIntegral volume q v x * conj (v x)).re := by
  let A := weylSliceLp hq hW hb
  let F (f : Lp ℂ 2 (volume : Measure Space)) :=
    -(C * lpNorm (fun x ↦ m x • f x) 2 volume * ‖f‖) - t * ‖f‖ ^ 2
  let G (f : Lp ℂ 2 (volume : Measure Space)) := (⟪f, A f⟫_ℂ).re
  have hF : Continuous F :=
    ((continuous_const.mul (continuous_weighted_lpNorm hm hmb)).mul continuous_norm).neg.sub
      (continuous_const.mul (continuous_norm.pow 2))
  have hG : Continuous G :=
    Complex.continuous_re.comp (continuous_inner.comp (continuous_id.prodMk A.continuous))
  have he {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
      F (hu₂.toLp u) =
        -(C * lpNorm (fun x ↦ m x • u x) 2 volume * lpNorm u 2 volume) -
          t * lpNorm u 2 volume ^ 2 ∧
      G (hu₂.toLp u) = (∫ x, weylShiftIntegral volume q u x * conj (u x)).re := by
    refine ⟨?_, ?_⟩
    · have hw : (fun x ↦ m x • (hu₂.toLp u) x) =ᵐ[volume] (fun x ↦ m x • u x) :=
        hu₂.coeFn_toLp.mono fun x hx ↦ congrArg (m x • ·) hx
      have hn : lpNorm (fun x ↦ m x • (hu₂.toLp u) x) 2 volume =
          lpNorm (fun x ↦ m x • u x) 2 volume := by
        rw [← toReal_eLpNorm, eLpNorm_congr_ae hw, toReal_eLpNorm]
      simp only [F, hn, ← lpNorm_eq_norm_toLp]
    · simp only [G, L2.inner_def, RCLike.inner_apply]
      congr 1
      apply integral_congr_ae
      filter_upwards [weylSliceLp_toLp_ae hq hW hb hu hu₂, hu₂.coeFn_toLp] with x hAx hx
      rw [hAx, hx]
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Space)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hall : ∀ f, F f ≤ G f := fun f ↦ hd.induction_on f (isClosed_le hF hG) fun w ↦ by
    have hw := he w.continuous.measurable (w.memLp 2 (by norm_num) volume)
    rw [SchwartzMap.toLpCLM_apply]
    have hwLp : w.toLp 2 volume = (w.memLp 2 (by norm_num) volume).toLp w := by
      rw [SchwartzMap.toLp_of_ne_zero _ (by norm_num)]
    rw [hwLp, hw.1, hw.2]
    exact hSchwartz w
  rw [← (he hv hv₂).1, ← (he hv hv₂).2]
  exact hall _

private theorem memLp_weyl_slices
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {u : T × Space → ℂ} (hu : MemLp u 2 (τ.prod volume)) :
    ∀ᵐ s ∂τ, MemLp (fun x ↦ u (s, x)) 2 volume := by
  filter_upwards [hu.aestronglyMeasurable.prodMk_left,
    (hu.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).prod_right_ae] with s hm hi
  apply (integrable_norm_rpow_iff hm (by norm_num) ENNReal.ofNat_ne_top).1
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hi

private theorem norm_direction_le_one (ξ : Space) : ‖‖ξ‖⁻¹ • ξ‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  rcases eq_or_lt_of_le (norm_nonneg ξ) with h | h
  · simp [← h]
  · rw [inv_mul_cancel₀ h.ne']

private theorem exists_evaluatedWeylJointAmplitude_envelope
    {P T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    [MeasurableSpace T]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {Q : P × Space × Space × (ℝ × ℝ) → ℝ} {c : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    {p : T → P} {H N : T → ℝ} (hp : Measurable p) (hpA : ∀ s, p s ∈ A)
    (hHm : Measurable H) (hH : ∀ s, 0 ≤ H s) (hNm : Measurable N) (hN : ∀ s, 0 < N s) :
    let a := evaluatedWeylJointAmplitude B χ ρ Q p H N
    Measurable a ∧ ∃ W : Space → ℝ, Integrable W ∧ ∀ s z ξ, ‖a (s, z, ξ)‖ ≤ W z := by
  intro a
  let χc (y : Space) := (χ y : ℂ)
  let ρc (ξ : Space) := (ρ ξ : ℂ) ^ 2
  let Qc (x : P × Space × Space × (ℝ × ℝ)) := (Q x : ℂ)
  let f (s : T) (ξ : Space) := compactWeylTestWithDirection B χc ρc Qc (p s) (H s) (N s) ξ
  have hχc : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  have hQc : ContDiff ℝ ∞ Qc := Complex.ofRealCLM.contDiff.comp hQ
  have hχKc : tsupport χc ⊆ K := by
    apply subset_trans _ hχK
    apply closure_mono
    intro y hy h
    exact hy (by simp [χc, h])
  have hρc : Measurable ρc := (Complex.continuous_ofReal.measurable.comp hρ).pow_const 2
  have hρbc (ξ : Space) : ‖ρc ξ‖ ≤ 1 := by
    simp only [ρc, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hρb ξ) 2
  have hf : Measurable (fun w : (T × Space) × Space ↦ f w.1.1 w.1.2 w.2) := by
    have hbe : Continuous (fun w : (P × Space) × Space ↦ B w.1 w.2) :=
      (hB.continuous.comp continuous_fst).clm_apply continuous_snd
    have hb := hbe.measurable.comp
      (((hp.comp measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd)
    have hq : Measurable (fun w : (T × Space) × Space ↦
        Real.sqrt (1 + ⟪w.1.2, B (p w.1.1, w.2) w.1.2⟫_ℝ)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.add
        (continuous_inner.measurable.comp (measurable_fst.snd.prodMk hb)))
    have hχm := hχc.continuous.measurable
    have hQm := hQc.continuous.measurable
    unfold f compactWeylTestWithDirection compactWeylTest twoScaleCoordinates
    fun_prop
  have ha : Measurable a := by
    have he : Measurable (fun w : T × Space × Space ↦ ((w.1, w.2.2), w.2.1)) :=
      (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
    change Measurable ((spatialFourierSlices (fun w ↦ f w.1.1 w.1.2 w.2)) ∘
      (fun w : T × Space × Space ↦ ((w.1, w.2.2), w.2.1)))
    exact (measurable_spatialFourierSlices (T := T × Space) hf).comp he
  refine ⟨ha, ?_⟩
  obtain ⟨D, hD, hj⟩ :=
    exists_uniform_spatial_jet_compactWeylTest hA hK hc hEll hB hχc hχKc hQc 8
  let M := compactFourierDecayConstant 4 K * D
  have hM : 0 ≤ M := mul_nonneg (by unfold compactFourierDecayConstant; positivity) hD
  let W (z : Space) := M * japaneseBracket z ^ (-8 : ℤ)
  have hW : Integrable W := by
    refine (integrable_japaneseBracket_neg_four.const_mul M).mono'
      (continuous_const.mul
        (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
          (fun z ↦ Or.inl (japaneseBracket_pos z).ne'))).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hM (zpow_nonneg (japaneseBracket_pos z).le _))]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)) hM
  refine ⟨W, hW, fun s z ξ ↦ ?_⟩
  have hlocal := compactWeylTest_contDiff_support hK hB hχc hχKc hQc
    (hH s) (hN s) (p := p s) (d := ‖ξ‖⁻¹ • ξ) (ξ := ξ)
    (fun y ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll (p s) (hpA s) y ξ))
  have hfs : ContDiff ℝ 8 (f s ξ) := (contDiff_const.mul hlocal.1).of_le (by simp)
  change ‖𝓕 (f s ξ) z‖ ≤ W z
  refine norm_fourier_le_compact_derivative_bound (n := 4) hK hfs
    (tsupport_mul_subset_right.trans hlocal.2) (fun j hj₀ y ↦ ?_) z
  let g := compactWeylTest B χc Qc (p s) (H s) (N s) (‖ξ‖⁻¹ • ξ)
  change ‖iteratedFDeriv ℝ j (ρc ξ • fun y ↦ g y ξ) y‖ ≤ D
  rw [iteratedFDeriv_const_smul_apply (hlocal.1.contDiffAt.of_le (by simp)), norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hρbc ξ)).trans
    (hj (p s) (hpA s) (H s) (hH s) (N s) (hN s) _ (norm_direction_le_one ξ) ξ j hj₀ y)

/-- The evaluated angular-radian formula agrees with the actual Fourier
density on joint representatives, with the Jacobian included in the shift. -/
theorem evaluatedWeylPairing_eq_radian_midpoint
    {P T : Type*} [MeasurableSpace T] (τ : Measure T)
    (B : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : P × Space × Space × (ℝ × ℝ) → ℝ) (p : T → P) (H N : T → ℝ)
    (u : T × Space → ℂ) :
    let f (s : T) (η : Space) :=
      compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
        (fun x ↦ (Q x : ℂ)) (p s) (H s) (N s) (((2 * Real.pi)⁻¹ : ℝ) • η)
    let v (s : T) (η : Space) := u (s, ((2 * Real.pi)⁻¹ : ℝ) • η)
    evaluatedWeylPairing τ B χ ρ Q p H N u =
      (∫ x, (∫ z : Space, ((2 * Real.pi) ^ 3)⁻¹ •
        (angularFourier (f x.1 ((2 * Real.pi) • x.2 - (1 / 2 : ℝ) • z)) z *
          v x.1 ((2 * Real.pi) • x.2 - z))) * conj (u x) ∂(τ.prod volume)).re := by
  intro f v
  have hc : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  unfold evaluatedWeylPairing
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    dsimp only
    rw [integral_radianWeyl_midpoint]
    simp only [f, v, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rfl

private theorem lpNorm_two_sq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℂ} (hu : MemLp u 2 μ) :
    lpNorm u 2 μ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← re_integral_mul_conj_self_eq_lpNorm_sq hu]
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]

private theorem neg_square_le_of_slice_bound
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ] {u g J : T × Space → ℂ}
    (hu : MemLp u 2 (τ.prod volume)) (hg : MemLp g 2 (τ.prod volume))
    (hJ : Integrable J (τ.prod volume)) {C t : ℝ} (ht : 0 < t)
    (hs : ∀ᵐ s ∂τ, -(C * lpNorm (fun x ↦ g (s, x)) 2 volume *
        lpNorm (fun x ↦ u (s, x)) 2 volume) - t * lpNorm (fun x ↦ u (s, x)) 2 volume ^ 2 ≤
          (∫ x, J (s, x)).re) :
    -((t + t) * lpNorm u 2 (τ.prod volume) ^ 2 +
      C ^ 2 / (4 * t) * lpNorm g 2 (τ.prod volume) ^ 2) ≤
      (∫ x, J x ∂(τ.prod volume)).re := by
  have huI := hu.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hgI := hg.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hJR := Complex.reCLM.integrable_comp hJ
  have hb : ∀ᵐ s ∂τ,
      -((t + t) * ∫ x, ‖u (s, x)‖ ^ 2) -
        (C ^ 2 / (4 * t)) * (∫ x, ‖g (s, x)‖ ^ 2) ≤ ∫ x, (J (s, x)).re := by
    filter_upwards [memLp_weyl_slices hu, memLp_weyl_slices hg, hJ.prod_right_ae, hs]
      with s hsu hsg hsJ hh
    let a := lpNorm (fun x ↦ g (s, x)) 2 volume
    let b := lpNorm (fun x ↦ u (s, x)) 2 volume
    have hy : C * a * b ≤ t * b ^ 2 + C ^ 2 / (4 * t) * a ^ 2 := by
      calc
        _ ≤ (t * b ^ 2 * (4 * t) + C ^ 2 * a ^ 2) / (4 * t) := by
          apply (le_div_iff₀ (show 0 < 4 * t by positivity)).2
          nlinarith only [sq_nonneg (2 * t * b - C * a)]
        _ = _ := by field_simp
    change _ ≤ Complex.reCLM (∫ x, J (s, x)) at hh
    rw [← Complex.reCLM.integral_comp_comm hsJ] at hh
    change C * a * b ≤ t * lpNorm (fun x ↦ u (s, x)) 2 volume ^ 2 +
      C ^ 2 / (4 * t) * lpNorm (fun x ↦ g (s, x)) 2 volume ^ 2 at hy
    rw [lpNorm_two_sq_integral hsu, lpNorm_two_sq_integral hsg] at hy
    rw [lpNorm_two_sq_integral hsu] at hh
    change _ ≤ ∫ x, Complex.reCLM (J (s, x))
    change -(C * a * b) - _ ≤ _ at hh
    linarith only [hy, hh]
  have hUi : Integrable (fun s ↦ -((t + t) * (∫ x : Space, ‖u (s, x)‖ ^ 2))) τ :=
    (huI.integral_prod_left.const_mul (t + t)).neg
  have hGi : Integrable (fun s ↦ (C ^ 2 / (4 * t)) * (∫ x : Space, ‖g (s, x)‖ ^ 2)) τ :=
    hgI.integral_prod_left.const_mul _
  have hInt := integral_mono_ae (hUi.sub hGi) hJR.integral_prod_left hb
  change (∫ s, (-((t + t) * (∫ x : Space, ‖u (s, x)‖ ^ 2)) -
    (C ^ 2 / (4 * t)) * (∫ x, ‖g (s, x)‖ ^ 2)) ∂τ) ≤
      (∫ s, (∫ x : Space, Complex.reCLM (J (s, x))) ∂τ) at hInt
  rw [integral_sub hUi hGi, integral_neg, integral_const_mul, integral_const_mul,
    ← integral_prod _ huI, ← integral_prod _ hgI, ← integral_prod _ hJR] at hInt
  change _ ≤ Complex.reCLM (∫ x, J x ∂(τ.prod volume))
  rw [← Complex.reCLM.integral_comp_comm hJ, lpNorm_two_sq_integral hu, lpNorm_two_sq_integral hg]
  linarith only [hInt]

private theorem memLp_weyl_joint_order_zero
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {a : T × Space × Space → ℂ} {W : Space → ℝ} (ha : Measurable a)
    (hW : Integrable W) (hb : ∀ s z ξ, ‖a (s, z, ξ)‖ ≤ W z)
    {u : T × Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume)) :
    MemLp (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) := by
  have h := memLp_timeWeylShiftIntegral (ν := (volume : Measure Space)) (A := fun z ↦ ‖W z‖) 0 0 ha hu
    (.of_forall fun s ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one, Real.norm_eq_abs] using (hb s z ξ).trans (le_abs_self (W z)))
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hW.norm)
    (C := ∫ z, ‖W z‖) (integral_nonneg fun z ↦ norm_nonneg (W z)) (by simp)
    (by simpa only [spatialFourierWeight_zero] using hu₂)
  simpa only [sub_zero, spatialFourierWeight_zero] using h.1

/-- A nonnegative evaluated test has asymptotically nonnegative real Weyl
pairing on measurable joint (L^2) inputs escaping bounded frequencies. -/
theorem eventually_neg_le_evaluatedWeylPairing_of_memLp
    {P T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {Q : P × Space × Space × (ℝ × ℝ) → ℝ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hpos : ∀ p ∈ A, ∀ y d, ‖d‖ ≤ 1 → ∀ k ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
      0 ≤ χ y * Q (p, y, d, k, l))
    {p : ℕ → T → P} {H N : ℕ → T → ℝ} (hp : ∀ n, Measurable (p n))
    (hpA : ∀ n s, p n s ∈ A) (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    {u : ℕ → T × Space → ℂ} (hu : ∀ n, Measurable (u n))
    (hfree : free_of_bounded_frequencies (τ.prod volume) u)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, -δ ≤ evaluatedWeylPairing τ B χ ρ Q (p n) (H n) (N n) (u n) := by
  obtain ⟨M, hM⟩ := hfree.2.1
  let t := δ / (4 * (1 + M ^ 2))
  have ht : 0 < t := by dsimp only [t]; positivity
  obtain ⟨C, _, hslice⟩ :=
    exists_lower_bound_re_weyl_evaluated hA hK hc hEll hB hχ hχK hQ ht hρ hρb hε hlo hhi hpos
  let g := fun n ↦ spatialFourierWeight (-1) (u n)
  have hg n : MemLp (g n) 2 (τ.prod volume) :=
    (memLp_spatialFourierWeight_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) (hfree.1 n)).1
  have hglim : Tendsto (fun n ↦ lpNorm (g n) 2 (τ.prod volume)) atTop (𝓝 0) :=
    (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
      (s := -1) (by norm_num) hfree.1 hfree.2.1).1 hfree
  have hweight : Measurable (fun x : Space ↦ (japaneseBracket x)⁻¹) :=
    lipschitzWith_japaneseBracket.continuous.measurable.inv
  have hweightb (x : Space) : ‖(japaneseBracket x)⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos x).le)]
    exact inv_le_one_of_one_le₀ (one_le_japaneseBracket x)
  have hlow (n : ℕ) :
      -((t + t) * lpNorm (u n) 2 (τ.prod volume) ^ 2 +
          C ^ 2 / (4 * t) * lpNorm (g n) 2 (τ.prod volume) ^ 2) ≤
        evaluatedWeylPairing τ B χ ρ Q (p n) (H n) (N n) (u n) := by
    let a := evaluatedWeylJointAmplitude B χ ρ Q (p n) (H n) (N n)
    let V := timeWeylShiftIntegral volume a (u n)
    obtain ⟨ha, W, hW, hb⟩ := exists_evaluatedWeylJointAmplitude_envelope hA hK hc hEll
      hB hχ hχK hQ hρ.continuous.measurable hρb (hp n) (hpA n) (hHm n) (hH n) (hNm n) (hN n)
    have hV : MemLp V 2 (τ.prod volume) :=
      memLp_weyl_joint_order_zero ha hW hb (hu n) (hfree.1 n)
    have huc : MemLp (fun x ↦ conj (u n x)) 2 (τ.prod volume) := (hfree.1 n).mono
      (Complex.continuous_conj.comp_aestronglyMeasurable (hfree.1 n).aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_conj _).le)
    refine neg_square_le_of_slice_bound (hfree.1 n) (hg n) (hV.integrable_mul huc) ht ?_
    filter_upwards [memLp_weyl_slices (hfree.1 n)] with s hs
    have ha' : Measurable (Function.uncurry (fun z ξ ↦ a (s, z, ξ))) :=
      ha.comp (measurable_const.prodMk measurable_id)
    have hu' : Measurable (fun x ↦ u n (s, x)) := (hu n).comp (measurable_const.prodMk measurable_id)
    have hh := lower_bound_re_weyl_slice_of_schwartz ha' hW (hb s) hweight hweightb
      (fun w ↦ hslice (p n s) (hpA n s) (H n s) (hH n s) (N n s) (hN n s) w) hu' hs
    simpa only [g, spatialFourierWeight, Real.rpow_neg_one, V, timeWeylShiftIntegral, Pi.mul_apply]
      using hh
  have hsmall : (t + t) * M ^ 2 ≤ δ / 2 := by
    dsimp only [t]
    have hh : (0 : ℝ) < 4 * (1 + M ^ 2) := by positivity
    rw [← add_div, div_mul_eq_mul_div, div_le_iff₀ hh]
    nlinarith only [hδ]
  have hl := (tendsto_const_nhds (x := C ^ 2 / (4 * t))).mul (hglim.pow 2)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hl
  filter_upwards [hl.eventually_lt_const (show 0 < δ / 2 by positivity)] with n hn
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (hM n) 2)
    (add_nonneg ht.le ht.le)
  exact (show -δ ≤ -((t + t) * lpNorm (u n) 2 (τ.prod volume) ^ 2 +
      C ^ 2 / (4 * t) * lpNorm (g n) 2 (τ.prod volume) ^ 2) by linarith only [hb, hsmall, hn]).trans
    (hlow n)

/-- One subsequence can meet countably many subsequence conditions when each
condition is inherited by further subsequences and is attainable on every
increasing subsequence. -/
theorem exists_strictMono_diagonal_subseq
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hsub : ∀ k {σ ψ : ℕ → ℕ}, StrictMono σ → Tendsto ψ atTop atTop → P k σ → P k (σ ∘ ψ))
    (hcongr : ∀ k {σ ψ : ℕ → ℕ}, σ =ᶠ[atTop] ψ → P k σ → P k ψ)
    (hex : ∀ (k : ℕ) (σ : ℕ → ℕ), StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (σ ∘ ψ)) :
    ∃ σ, StrictMono σ ∧ ∀ k, P k σ := by
  classical
  let step (k : ℕ) (s : {σ : ℕ → ℕ // StrictMono σ}) : ℕ → ℕ :=
    (hex k s.val s.property).choose
  have hstep (k : ℕ) (s : {σ : ℕ → ℕ // StrictMono σ}) :
      StrictMono (step k s) ∧ P k (s.val ∘ step k s) :=
    (hex k s.val s.property).choose_spec
  let seq : ℕ → {σ : ℕ → ℕ // StrictMono σ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun k s ↦
      ⟨s.val ∘ step k s, s.property.comp (hstep k s).1⟩
  let σ (n : ℕ) := (seq n).val n
  have hσ : StrictMono σ := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (seq n).val n < (seq n).val (step n (seq n) (n + 1))
    exact (seq n).property ((Nat.lt_succ_self n).trans_le ((hstep n (seq n)).1.le_apply))
  have hnest : ∀ {k n : ℕ}, k ≤ n → range (seq n).val ⊆ range (seq k).val := by
    intro k n hkn
    induction n, hkn using Nat.le_induction with
    | base => exact Subset.rfl
    | succ n _ ih =>
      rintro x ⟨m, rfl⟩
      exact ih ⟨step n (seq n) m, rfl⟩
  refine ⟨σ, hσ, fun k ↦ ?_⟩
  have hr (n : ℕ) (hn : k + 1 ≤ n) : ∃ m, (seq (k + 1)).val m = σ n :=
    hnest hn (mem_range_self n)
  let ψ (n : ℕ) := if hn : k + 1 ≤ n then (hr n hn).choose else 0
  have hψ (n : ℕ) (hn : k + 1 ≤ n) : (seq (k + 1)).val (ψ n) = σ n := by
    simpa only [ψ, dite_eq_left hn] using (hr n hn).choose_spec
  have hψtop : Tendsto ψ atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (k + 1),
      hσ.tendsto_atTop.eventually (eventually_ge_atTop ((seq (k + 1)).val b))] with n hn hb
    apply (seq (k + 1)).property.le_iff_le.mp
    simpa only [hψ n hn] using hb
  have hk : P k (seq (k + 1)).val := (hstep k (seq k)).2
  exact hcongr k ((eventually_ge_atTop (k + 1)).mono fun n hn ↦ hψ n hn)
    (hsub k (seq (k + 1)).property hψtop hk)

/-- The bounded total energy of two Fourier representatives has a
subsequential limit in a closed interval containing zero. -/
theorem exists_subseq_weyl_trace_energy
    {T : Type*} [MeasurableSpace T] {τ : Measure T}
    {u v : ℕ → T × Space → ℂ} {M₁ M₂ : ℝ}
    (hu : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M₁)
    (hv : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M₂) :
    ∃ (σ : ℕ → ℕ) (E : ℝ), StrictMono σ ∧ E ∈ Icc 0 (M₁ ^ 2 + M₂ ^ 2) ∧
      Tendsto (fun n ↦ lpNorm (u (σ n)) 2 (τ.prod volume) ^ 2 +
        lpNorm (v (σ n)) 2 (τ.prod volume) ^ 2) atTop (𝓝 E) := by
  have he n : lpNorm (u n) 2 (τ.prod volume) ^ 2 + lpNorm (v n) 2 (τ.prod volume) ^ 2 ∈
      Icc 0 (M₁ ^ 2 + M₂ ^ 2) :=
    ⟨add_nonneg (sq_nonneg _) (sq_nonneg _),
      add_le_add (pow_le_pow_left₀ lpNorm_nonneg (hu n) 2)
        (pow_le_pow_left₀ lpNorm_nonneg (hv n) 2)⟩
  obtain ⟨E, hE, σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq he
  exact ⟨σ, E, hσ, hE, hlim⟩

/-- The actual polynomial Weyl pairing on a joint square-integrable input is
a real linear functional with the same jet bound as on Schwartz slices. -/
theorem exists_linear_evaluatedWeylPairing_weylPolynomialTest_of_memLp
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} [CompactSpace S] {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) :
    ∃ C ≥ 0, ∀ {p : T → WeylPhaseAmbient} {H N : T → ℝ}, Measurable p →
      (∀ t, p t ∈ weylPhaseTorus) → Measurable H → (∀ t, 0 ≤ H t) →
      Measurable N → (∀ t, 0 < N t) → ∀ {u : T × Space → ℂ},
      Measurable u → MemLp u 2 (τ.prod volume) →
      ∃ L : PolynomialJetSpace weylTestCoordinates S 8 →ₗ[ℝ] ℝ,
        ∀ v, L v = evaluatedWeylPairing τ B χ ρ (weylPolynomialTest v) p H N u ∧
          ‖L v‖ ≤ C * ‖v‖ * lpNorm u 2 (τ.prod volume) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_polynomialWeylPairing_bounds (τ := τ)
    hXS hc hEll hB hχ hχK hρ hρb
  refine ⟨C, hC, ?_⟩
  intro p H N hp hpA hHm hH hNm hN u hu hu₂
  let J := PolynomialJetSpace weylTestCoordinates S 8
  let f := polynomialWeylSymbol (S := S) B χ ρ p H N
  let a := polynomialWeylAmplitude (S := S) B χ ρ p H N
  let V (v : J) := timeWeylShiftIntegral volume (a v) u
  let F (v : J) (x : T × Space) := V v x * conj (u x)
  have hV (v : J) := hb v hp hpA hHm hH hNm hN hu hu₂
  have hfi (v : J) (t : T) (ξ : Space) : Integrable (f v t ξ) := (hV v).2.2.1 t ξ
  have henv (v : J) : Measurable (a v) ∧ ∃ W : Space → ℝ, Integrable W ∧
      ∀ s z ξ, ‖a v (s, z, ξ)‖ ≤ W z :=
    exists_evaluatedWeylJointAmplitude_envelope isCompact_weylPhaseTorus
      (isCompact_closedBall _ _) hc hEll hB hχ hχK (contDiff_weylPolynomialTest v)
      hρ hρb hp hpA hHm hH hNm hN
  have hcu : MemLp (fun x ↦ conj (u x)) 2 (τ.prod volume) :=
    hu₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hu₂.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_conj _).le)
  have hFi (v : J) : Integrable (F v) (τ.prod volume) := (hV v).2.1.integrable_mul hcu
  have hfa (v v' : J) (t : T) (ξ : Space) : f (v + v') t ξ = f v t ξ + f v' t ξ := by
    funext y
    let L := polynomialWeylSymbolLinear (B := B) (ρ := ρ) hXS hχK hpA hH hN t ξ y
    change f (v + v') t ξ y = f v t ξ y + f v' t ξ y
    dsimp only [f]
    rw [← L.property (v + v'), ← L.property v, ← L.property v', map_add]
  have hfs (b : ℝ) (v : J) (t : T) (ξ : Space) : f (b • v) t ξ = b • f v t ξ := by
    funext y
    let L := polynomialWeylSymbolLinear (B := B) (ρ := ρ) hXS hχK hpA hH hN t ξ y
    change f (b • v) t ξ y = b • f v t ξ y
    dsimp only [f]
    rw [← L.property (b • v), ← L.property v, map_smul]
  have haa (v v' : J) (x : T × Space × Space) :
      a (v + v') x = a v x + a v' x := by
    change 𝓕 (f (v + v') x.1 x.2.2) x.2.1 = _
    rw [hfa]
    simp only [a, polynomialWeylAmplitude, Real.fourier_eq, Pi.add_apply, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff x.2.1).2 (hfi v x.1 x.2.2))
      ((Real.fourierIntegral_convergent_iff x.2.1).2 (hfi v' x.1 x.2.2))
  have has (b : ℝ) (v : J) (x : T × Space × Space) :
      a (b • v) x = b • a v x := by
    change 𝓕 (f (b • v) x.1 x.2.2) x.2.1 = _
    rw [hfs]
    simp only [a, f, polynomialWeylAmplitude, Real.fourier_eq, Pi.smul_apply,
      smul_comm (Real.fourierChar _) b, integral_smul]
  have hVa (v v' : J) : V (v + v') =ᵐ[τ.prod volume] V v + V v' := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_timeWeylShiftIntegral (henv (v + v')).1 hu)
      ((measurable_timeWeylShiftIntegral (henv v).1 hu).add
        (measurable_timeWeylShiftIntegral (henv v').1 hu)))).2
    filter_upwards [memLp_weyl_slices hu₂] with s hs
    have hki (w : J) : ∀ᵐ ξ ∂(volume : Measure Space),
        Integrable (fun z ↦ a w (s, z, ξ - (1 / 2 : ℝ) • z) * u (s, ξ - z)) := by
      obtain ⟨hm, W, hW, hb⟩ := henv w
      have hm' : Measurable (Function.uncurry (fun z ξ ↦ a w (s, z, ξ))) :=
        hm.comp (measurable_const.prodMk measurable_id)
      exact (slice_weyl_order_zero hm' hW (hb s) hs).1
    filter_upwards [hki v, hki v'] with ξ hξ hξ'
    simp only [timeWeylShiftIntegral, weylShiftIntegral, haa, add_mul, Pi.add_apply]
    exact integral_add hξ hξ'
  have hVs (b : ℝ) (v : J) (x : T × Space) : V (b • v) x = b • V v x := by
    simp only [V, timeWeylShiftIntegral, weylShiftIntegral, has, smul_mul_assoc, integral_smul]
  let L : J →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (∫ x, F v x ∂(τ.prod volume)).re
      map_add' := fun v v' ↦ by
        have h : F (v + v') =ᵐ[τ.prod volume] F v + F v' :=
          (hVa v v').mono fun x hx ↦ by
            simp only [F, hx, Pi.add_apply, add_mul]
        simp only [integral_congr_ae h, Pi.add_apply, integral_add (hFi v) (hFi v'),
          Complex.add_re]
      map_smul' := fun b v ↦ by
        have h : F (b • v) = b • F v := funext fun x ↦ by
          simp only [F, hVs, Pi.smul_apply, smul_mul_assoc]
        simp only [h, Pi.smul_apply, Complex.real_smul, integral_const_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul] }
  exact ⟨L, fun v ↦ ⟨rfl, (hV v).1⟩⟩

private theorem re_pair_polarization_conj (A B C D a b : ℂ) :
    (conj a * a * A + conj b * b * B + conj a * b * C + conj b * a * D).re =
      ∑ j, weylPolarizationWeights a b j *
        (![A.re, B.re, (A + B + C + D).re,
          (A + B + Complex.I * C - Complex.I * D).re] : Fin 4 → ℝ) j := by
  simp [Fin.sum_univ_succ, weylPolarizationWeights, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

private theorem integral_pair_polarization_of_memLp
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {q : T × Space × Space → ℂ} {W : Space → ℝ} (hq : Measurable q) (hW : Integrable W)
    (hb : ∀ t z ξ, ‖q (t, z, ξ)‖ ≤ W z)
    {u v : T × Space → ℂ} (hum : Measurable u) (hvm : Measurable v) (a b : ℂ)
    (hu : MemLp u 2 (τ.prod volume)) (hv : MemLp v 2 (τ.prod volume))
    (hAu : MemLp (timeWeylShiftIntegral volume q u) 2 (τ.prod volume))
    (hAv : MemLp (timeWeylShiftIntegral volume q v) 2 (τ.prod volume)) :
    let J := fun (f : T × Space → ℂ) ↦ (∫ x, timeWeylShiftIntegral volume q f x *
      conj (f x) ∂(τ.prod volume)).re
    J (conj a • u + conj b • v) =
      ∑ j, weylPolarizationWeights a b j *
        (![J u, J v, J (u + v), J (u + (-Complex.I) • v)] : Fin 4 → ℝ) j := by
  intro J
  let U := timeWeylShiftIntegral volume q u
  let V := timeWeylShiftIntegral volume q v
  let A (x : T × Space) := U x * conj (u x)
  let B (x : T × Space) := V x * conj (v x)
  let C (x : T × Space) := U x * conj (v x)
  let D (x : T × Space) := V x * conj (u x)
  have hA : Integrable A (τ.prod volume) := hAu.integrable_mul (memLp_joint_conj hu)
  have hB : Integrable B (τ.prod volume) := hAv.integrable_mul (memLp_joint_conj hv)
  have hC : Integrable C (τ.prod volume) := hAu.integrable_mul (memLp_joint_conj hv)
  have hD : Integrable D (τ.prod volume) := hAv.integrable_mul (memLp_joint_conj hu)
  have h (r s : ℂ) : J (r • u + s • v) =
      (r * conj r * (∫ x, A x ∂(τ.prod volume)) +
       s * conj s * (∫ x, B x ∂(τ.prod volume)) +
       r * conj s * (∫ x, C x ∂(τ.prod volume)) +
       s * conj r * (∫ x, D x ∂(τ.prod volume))).re := by
    have hlin : timeWeylShiftIntegral volume q (r • u + s • v) =ᵐ[τ.prod volume]
        fun x ↦ r * U x + s * V x := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        (measurable_timeWeylShiftIntegral hq ((hum.const_smul r).add (hvm.const_smul s)))
        (((measurable_timeWeylShiftIntegral hq hum).const_mul r).add
          ((measurable_timeWeylShiftIntegral hq hvm).const_mul s)))).2
      filter_upwards [memLp_weyl_slices hu, memLp_weyl_slices hv] with t ht ht'
      have hm : Measurable (Function.uncurry (fun z ξ ↦ q (t, z, ξ))) :=
        hq.comp (measurable_const.prodMk measurable_id)
      filter_upwards [(slice_weyl_order_zero hm hW (hb t) ht).1,
        (slice_weyl_order_zero hm hW (hb t) ht').1] with ξ hξ hξ'
      simp only [timeWeylShiftIntegral, weylShiftIntegral, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_add, mul_left_comm (_ : ℂ) r, mul_left_comm (_ : ℂ) s]
      rw [integral_add (hξ.const_mul r) (hξ'.const_mul s), integral_const_mul, integral_const_mul]
    dsimp only [J]
    have hlin' : (fun x ↦ timeWeylShiftIntegral volume q (r • u + s • v) x *
        conj ((r • u + s • v) x)) =ᵐ[τ.prod volume]
        (fun x ↦ (r * U x + s * V x) * conj ((r • u + s • v) x)) :=
      hlin.mono fun x hx ↦ congrArg (· * conj ((r • u + s • v) x)) hx
    rw [integral_congr_ae hlin']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    have he (x : T × Space) :
        (r * U x + s * V x) * (conj r * conj (u x) + conj s * conj (v x)) =
          r * conj r * A x + s * conj s * B x + r * conj s * C x + s * conj r * D x := by
      dsimp only [A, B, C, D]
      ring
    change (∫ x, (r * U x + s * V x) *
      (conj r * conj (u x) + conj s * conj (v x)) ∂(τ.prod volume)).re = _
    simp_rw [he]
    rw [integral_add, integral_add, integral_add]
    · simp only [integral_const_mul]
    · exact hA.const_mul _
    · exact hB.const_mul _
    · exact (hA.const_mul _).add (hB.const_mul _)
    · exact hC.const_mul _
    · exact ((hA.const_mul _).add (hB.const_mul _)).add (hC.const_mul _)
    · exact hD.const_mul _
  rw [h (conj a) (conj b), Complex.conj_conj, Complex.conj_conj, re_pair_polarization_conj]
  have h11 := h 1 1
  have h1i := h 1 (-Complex.I)
  simp only [one_smul] at h11 h1i
  simp only [map_one, mul_one, one_mul, Complex.conj_I, map_neg, neg_neg] at h11 h1i
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  fin_cases k
  · rfl
  · rfl
  · simp only [Matrix.cons_val_succ', Matrix.cons_val_zero']
    exact h11.symm
  · simp only [Matrix.cons_val_succ', Matrix.cons_val_zero']
    simpa only [sub_eq_add_neg, neg_mul, Complex.I_mul_I, neg_one_mul, neg_neg, one_mul] using h1i.symm

/-- A smooth frequency cutoff equal to one at infinity preserves the limiting
energy of a spatially localized sequence. Spatial localization is expressed
by the Fourier representative of the multiplication cutoff. -/
theorem tendsto_re_weylLp_plateau_sub_energy
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    (χ : 𝓢(Space, ℂ)) {u : ℕ → T × Space → ℂ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hum : ∀ n, Measurable (u n))
    (hloc : Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun p : T × Space × Space ↦ 𝓕 (χ : Space → ℂ) p.2.1) (u n) - u n)
      2 (τ.prod volume)) atTop (𝓝 0))
    {ρ : Space → ℂ} (hρ : Continuous ρ) {R : ℝ} (hR : 0 ≤ R)
    (hρ₁ : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1) :
    Tendsto (fun n ↦ (∫ x, timeWeylShiftIntegral volume
      (fun p : T × Space × Space ↦ ρ p.2.2 * 𝓕 (χ : Space → ℂ) p.2.1)
        (u n) x * conj (u n x) ∂(τ.prod volume)).re -
          lpNorm (u n) 2 (τ.prod volume) ^ 2) atTop (𝓝 0) := by
  let F (ξ : Space) := ρ ξ - 1
  let a (p : T × Space × Space) := 𝓕 (χ : Space → ℂ) p.2.1
  let W (z : Space) := ‖(𝓕 χ) z‖
  let v := fun n ↦ timeWeylShiftIntegral volume (fun p ↦ F p.2.2 * a p) (u n)
  have hF : Continuous F := hρ.sub continuous_const
  have hFz (ξ : Space) (hξ : R ≤ ‖ξ‖) : F ξ = 0 := sub_eq_zero.mpr (hρ₁ ξ hξ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn
    hF.continuousOn
  have hFb (ξ : Space) : ‖F ξ‖ ≤ max M 0 := by
    by_cases hξ : R ≤ ‖ξ‖
    · rw [hFz ξ hξ, norm_zero]
      exact le_max_right _ _
    · apply (hM ξ ?_).trans (le_max_left _ _)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (lt_of_not_ge hξ)
  have hW : Integrable (fun z ↦ W z * (2 * japaneseBracket z)) := by
    refine (((𝓕 χ).integrable.norm.add ((𝓕 χ).integrable_pow_mul volume 1)).const_mul
      2).mono' (((𝓕 χ).continuous.norm.mul
        (continuous_const.mul lipschitzWith_japaneseBracket.continuous)).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    have hj := japaneseBracket_add_le (0 : Space) z
    have hz : japaneseBracket (0 : Space) = 1 := by norm_num [japaneseBracket]
    rw [zero_add, hz] at hj
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (by norm_num) (japaneseBracket_pos z).le))]
    simp only [Pi.add_apply, pow_one]
    calc
      ‖(𝓕 χ) z‖ * (2 * japaneseBracket z) ≤ ‖(𝓕 χ) z‖ * (2 * (1 + ‖z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by norm_num)) (norm_nonneg _)
      _ = _ := by ring
  have ham : Measurable a := by
    simpa only [a, ← SchwartzMap.fourier_coe] using
      (𝓕 χ).continuous.measurable.comp (measurable_snd.fst : Measurable (fun p : T × Space × Space ↦ p.2.1))
  obtain ⟨hv, hvlim⟩ := tendsto_timeWeylShiftIntegral_of_midpoint_cutoff
    (ν := volume) (a := fun _ ↦ a) hu hum (fun _ ↦ ham) hF.measurable hFb hR hFz
    (fun _ ↦ norm_nonneg _) hW (fun _ ↦ .of_forall fun _ ↦ .of_forall fun z _ ↦ by
      simp only [a, SchwartzMap.fourier_coe]
      exact le_rfl)
  let k (n : ℕ) := timeWeylShiftIntegral volume a (u n)
  have hk (n : ℕ) : MemLp (k n) 2 (τ.prod volume) :=
    memLp_weyl_joint_order_zero ham (𝓕 χ).integrable.norm
      (fun _ _ _ ↦ by simp only [a, SchwartzMap.fourier_coe]; exact le_rfl)
      (hum n) (hu.1 n)
  let j (n : ℕ) := timeWeylShiftIntegral volume
    (fun p : T × Space × Space ↦ ρ p.2.2 * a p) (u n)
  have hj (n : ℕ) : j n =ᵐ[τ.prod volume] v n + k n := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_timeWeylShiftIntegral ((hρ.measurable.comp measurable_snd.snd).mul ham) (hum n))
      ((measurable_timeWeylShiftIntegral ((hF.measurable.comp measurable_snd.snd).mul ham) (hum n)).add
        (measurable_timeWeylShiftIntegral ham (hum n))))).2
    filter_upwards [memLp_weyl_slices (hu.1 n)] with s hs
    have ha' : Measurable (Function.uncurry (fun z ξ ↦ a (s, z, ξ))) :=
      ham.comp (measurable_const.prodMk measurable_id)
    have hFa : Measurable (Function.uncurry (fun z ξ ↦ F ξ * a (s, z, ξ))) :=
      (hF.measurable.comp measurable_snd).mul ha'
    have haW (z ξ : Space) : ‖a (s, z, ξ)‖ ≤ W z := by
      simp only [a, W, SchwartzMap.fourier_coe]
      exact le_rfl
    have hFaW (z ξ : Space) : ‖F ξ * a (s, z, ξ)‖ ≤ max M 0 * W z := by
      rw [norm_mul]
      exact mul_le_mul (hFb ξ) (haW z ξ) (norm_nonneg _) (le_max_right _ _)
    filter_upwards [(slice_weyl_order_zero ha' (𝓕 χ).integrable.norm haW hs).1,
      (slice_weyl_order_zero hFa ((𝓕 χ).integrable.norm.const_mul (max M 0)) hFaW hs).1]
      with ξ hξ hξ'
    simp only [timeWeylShiftIntegral, weylShiftIntegral, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    rw [← integral_add hξ' hξ]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by dsimp only [F]; ring
  obtain ⟨U, hU⟩ := hu.2.1
  have hnorm : Tendsto (fun n ↦ lpNorm (v n + (k n - u n)) 2 (τ.prod volume)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ lpNorm_add_le (hv n) (by norm_num))
    simpa only [add_zero] using hvlim.add hloc
  have hpair (n : ℕ) :
      (∫ x, j n x * conj (u n x) ∂(τ.prod volume)).re -
        lpNorm (u n) 2 (τ.prod volume) ^ 2 =
          (∫ x, (v n + (k n - u n)) x * conj (u n x) ∂(τ.prod volume)).re := by
    rw [← re_integral_mul_conj_self_eq_lpNorm_sq (hu.1 n), ← Complex.sub_re]
    have hji : Integrable (fun x ↦ j n x * conj (u n x)) (τ.prod volume) :=
      (((hv n).add (hk n)).integrable_mul (memLp_joint_conj (hu.1 n))).congr
        ((hj n).symm.mul EventuallyEq.rfl)
    have hui : Integrable (fun x ↦ u n x * conj (u n x)) (τ.prod volume) :=
      (hu.1 n).integrable_mul (memLp_joint_conj (hu.1 n))
    rw [← integral_sub hji hui]
    congr 1
    apply integral_congr_ae
    filter_upwards [hj n] with x hx
    simp only [hx, Pi.add_apply, Pi.sub_apply]
    ring
  change Tendsto (fun n ↦ (∫ x, j n x * conj (u n x) ∂(τ.prod volume)).re -
    lpNorm (u n) 2 (τ.prod volume) ^ 2) atTop (𝓝 0)
  simp_rw [hpair]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun n ↦ lpNorm (v n + (k n - u n)) 2 (τ.prod volume) * U)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact (abs_re_integral_mul_conj_le ((hv n).add ((hk n).sub (hu.1 n))) (hu.1 n)).trans
      (mul_le_mul_of_nonneg_left (hU n) lpNorm_nonneg)
  · simpa only [zero_mul] using hnorm.mul_const U

private theorem evaluatedWeylPairing_congr_on_testSet
    {T : Type*} [MeasurableSpace T] {τ : Measure T} {r : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    {p : T → WeylPhaseAmbient} {H N : T → ℝ}
    (hp : ∀ s, p s ∈ weylPhaseTorus) (hH : ∀ s, 0 ≤ H s) (hN : ∀ s, 0 < N s)
    {q q' : WeylTestAmbient → ℝ}
    (he : EqOn q q' (weylPolynomialTestSet r (Metric.closedBall 0 1)))
    (u : T × Space → ℂ) :
    evaluatedWeylPairing τ B χ ρ q p H N u = evaluatedWeylPairing τ B χ ρ q' p H N u := by
  have heq : evaluatedWeylJointAmplitude B χ ρ q p H N =
      evaluatedWeylJointAmplitude B χ ρ q' p H N := by
    funext w
    unfold evaluatedWeylJointAmplitude
    apply congrArg (fun (f : Space → ℂ) ↦ 𝓕 f w.2.1)
    funext y
    by_cases hy : y ∈ Metric.closedBall 0 r
    · let k := H w.1 * Real.sqrt (1 + ⟪w.2.2, B (p w.1, y) w.2.2⟫_ℝ)
      have hk : 0 ≤ k := mul_nonneg (hH w.1) (Real.sqrt_nonneg _)
      have hc (l : ℝ) (hl : 0 ≤ l) : l / (1 + l) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
      have hx : (p w.1, y, ‖w.2.2‖⁻¹ • w.2.2, twoScaleCoordinates k (N w.1)) ∈
          weylPolynomialTestSet r (Metric.closedBall 0 1) :=
        ⟨hp w.1, hy, by simpa only [Metric.mem_closedBall, dist_zero_right] using
          norm_direction_le_one w.2.2, hc k hk, hc _ (div_nonneg hk (hN w.1).le)⟩
      simp only [compactWeylTestWithDirection, compactWeylTest]
      change _ * (_ * (q (p w.1, y, ‖w.2.2‖⁻¹ • w.2.2, twoScaleCoordinates k (N w.1)) : ℂ)) =
        _ * (_ * (q' (p w.1, y, ‖w.2.2‖⁻¹ • w.2.2, twoScaleCoordinates k (N w.1)) : ℂ))
      rw [he hx]
    · have hχ : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hχK h))
      simp only [compactWeylTestWithDirection, compactWeylTest, hχ, Complex.ofReal_zero, zero_mul, mul_zero]
  change (∫ x, timeWeylShiftIntegral volume (evaluatedWeylJointAmplitude B χ ρ q p H N)
    u x * conj (u x) ∂(τ.prod volume)).re =
    (∫ x, timeWeylShiftIntegral volume (evaluatedWeylJointAmplitude B χ ρ q' p H N)
      u x * conj (u x) ∂(τ.prod volume)).re
  rw [heq]

/-- The two diagonal states and their real and imaginary superpositions. -/
@[expose] def weylLpPolarization {X : Type*} (u v : X → ℂ) : Fin 4 → X → ℂ :=
  ![u, v, u + v, u + (-Complex.I) • v]

private theorem weylLp_polynomial_eventually_nonnegative
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {r R c ε Rρ : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ y, 0 ≤ χ y)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r) (hρ : ContDiff ℝ ∞ ρ)
    (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hε : 0 < ε)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, Rρ ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    {u v : ℕ → T × Space → ℂ} (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hv : free_of_bounded_frequencies (τ.prod volume) v)
    (L : ℕ → Fin 4 → PolynomialJetSpace weylTestCoordinates (weylPolynomialBox R) 8 →ₗ[ℝ] ℝ)
    (hL : ∀ n j f, L n j f = evaluatedWeylPairing τ B χ ρ (weylPolynomialTest f) (p n) (H n)
      (N n) (weylLpPolarization (u n) (v n) j))
    [CompactSpace (weylPolynomialBox R)]
    [CompactSpace (weylPolynomialTestSet r (Metric.closedBall 0 1))]
    (a b : ℚ × ℚ) (f : PolynomialJetSpace weylTestCoordinates (weylPolynomialBox R) 8)
    (hf : ∀ x, 0 ≤ polynomialJetRestriction weylTestCoordinates hXS 8 f x)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, -δ ≤ ∑ j, weylPolarizationWeights ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ j * L n j f := by
  let α : ℂ := ⟨a.1, a.2⟩
  let β : ℂ := ⟨b.1, b.2⟩
  have hQpos (x : WeylPhaseAmbient) (hx : x ∈ weylPhaseTorus) (y d : Space) (hd : ‖d‖ ≤ 1)
      (k : ℝ) (hk : k ∈ Icc 0 1) (l : ℝ) (hl : l ∈ Icc 0 1) :
      0 ≤ χ y * weylPolynomialTest f (x, y, d, k, l) := by
    by_cases hy : y ∈ Metric.closedBall 0 r
    · obtain ⟨z, hz⟩ := exists_restrict_weylPolynomialTest hXS hx hy hd hk hl
      rw [hz f]
      exact mul_nonneg (hχ₀ y) (hf z)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hχK h)), zero_mul]
  have h := eventually_neg_le_evaluatedWeylPairing_of_memLp isCompact_weylPhaseTorus
    (isCompact_closedBall _ _) hc hEll hB hχ hχK (contDiff_weylPolynomialTest f)
    hρ hρb hε hlo hhi hQpos hp hpA hHm hH hNm hN
    (fun n ↦ ((hum n).const_smul (conj α)).add ((hvm n).const_smul (conj β)))
    (free_frequency_linear_combination hu hv (conj α) (conj β)) δ hδ
  refine h.mono fun n hn ↦ hn.trans_eq ?_
  obtain ⟨ha, W, hW, hb⟩ := exists_evaluatedWeylJointAmplitude_envelope isCompact_weylPhaseTorus
    (isCompact_closedBall _ _) hc hEll hB hχ hχK (contDiff_weylPolynomialTest f)
    hρ.continuous.measurable hρb (hp n) (hpA n) (hHm n) (hH n) (hNm n) (hN n)
  have hpol := integral_pair_polarization_of_memLp ha hW hb (hum n) (hvm n) α β
    (hu.1 n) (hv.1 n) (memLp_weyl_joint_order_zero ha hW hb (hum n) (hu.1 n))
    (memLp_weyl_joint_order_zero ha hW hb (hvm n) (hv.1 n))
  let J := fun g ↦ evaluatedWeylPairing τ B χ ρ (weylPolynomialTest f) (p n) (H n) (N n) g
  change J (conj α • u n + conj β • v n) =
    ∑ j, weylPolarizationWeights α β j * ![J (u n), J (v n), J (u n + v n), J (u n + (-Complex.I) • v n)] j at hpol
  change J (conj α • u n + conj β • v n) = ∑ j, weylPolarizationWeights α β j * L n j f
  rw [hpol]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [hL n j f]
  fin_cases j <;> rfl

private theorem weylLp_trace_pairing_sub_energy
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {r R Rρ : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    [CompactSpace (weylPolynomialBox R)]
    [CompactSpace (weylPolynomialTestSet r (Metric.closedBall 0 1))]
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r) (hρ : Continuous ρ)
    (hRρ : 0 ≤ Rρ) (hhi : ∀ ξ, Rρ ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hpA : ∀ n s, p n s ∈ weylPhaseTorus) (hH : ∀ n s, 0 ≤ H n s)
    (hN : ∀ n s, 0 < N n s)
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ y, κ y = (χ y : ℂ))
    {u v : ℕ → T × Space → ℂ} (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hv : free_of_bounded_frequencies (τ.prod volume) v)
    (hloc : ∀ j : Fin 2,
      let f := (![u, v] : Fin 2 → ℕ → T × Space → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (f n) - f n)
        2 (τ.prod volume)) atTop (𝓝 0))
    (unit : PolynomialJetSpace weylTestCoordinates (weylPolynomialBox R) 8)
    (hunit : polynomialJetRestriction weylTestCoordinates hXS 8 unit = 1) :
    Tendsto (fun n ↦
      (evaluatedWeylPairing τ B χ ρ (weylPolynomialTest unit) (p n) (H n) (N n) (u n) -
        lpNorm (u n) 2 (τ.prod volume) ^ 2) +
      (evaluatedWeylPairing τ B χ ρ (weylPolynomialTest unit) (p n) (H n) (N n) (v n) -
        lpNorm (v n) 2 (τ.prod volume) ^ 2)) atTop (𝓝 0) := by
  let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
  have hunitPair (n : ℕ) (f : T × Space → ℂ) :
      evaluatedWeylPairing τ B χ ρ (weylPolynomialTest unit) (p n) (H n) (N n) f =
        (∫ x, timeWeylShiftIntegral volume
          (fun w : T × Space × Space ↦ (ρ w.2.2 : ℂ) ^ 2 * 𝓕 (κ : Space → ℂ) w.2.1)
          f x * conj (f x) ∂(τ.prod volume)).re := by
    have hq : EqOn (weylPolynomialTest unit) (fun _ ↦ 1) X := by
      intro x hx
      have hi := polynomialJetRestriction_apply weylTestCoordinates hXS 8 unit ⟨x, hx⟩
      change (polynomialJetRestriction weylTestCoordinates hXS 8 unit) ⟨x, hx⟩ = weylPolynomialTest unit x at hi
      rw [hunit, one_apply] at hi
      exact hi.symm
    rw [evaluatedWeylPairing_congr_on_testSet hχK (hpA n) (hH n) (hN n) hq]
    change (∫ x, timeWeylShiftIntegral volume (evaluatedWeylJointAmplitude B χ ρ (fun _ ↦ 1)
      (p n) (H n) (N n)) f x * conj (f x) ∂(τ.prod volume)).re = _
    have he : evaluatedWeylJointAmplitude B χ ρ (fun _ ↦ 1) (p n) (H n) (N n) =
        fun w : T × Space × Space ↦ (ρ w.2.2 : ℂ) ^ 2 * 𝓕 (κ : Space → ℂ) w.2.1 :=
      funext (evaluatedWeylJointAmplitude_unit B χ ρ κ hκ (p n) (H n) (N n))
    rw [he]
  have hρc : Continuous (fun ξ ↦ (ρ ξ : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.comp hρ).pow 2
  have hρc₁ (ξ : Space) (hξ : Rρ ≤ ‖ξ‖) : (ρ ξ : ℂ) ^ 2 = 1 := by simp [hhi ξ hξ]
  have ht₀ := tendsto_re_weylLp_plateau_sub_energy κ hu hum (hloc 0) hρc hRρ hρc₁
  have ht₁ := tendsto_re_weylLp_plateau_sub_energy κ hv hvm (hloc 1) hρc hRρ hρc₁
  simpa only [hunitPair, add_zero] using ht₀.add ht₁

private theorem exists_uniform_linear_weylLp_polynomialPolarizations
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} [CompactSpace S] {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r) (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    {w : Fin 4 → ℕ → T × Space → ℂ} (hwm : ∀ j n, Measurable (w j n))
    (hw : ∀ j, free_of_bounded_frequencies (τ.prod volume) (w j)) :
    let V := PolynomialJetSpace weylTestCoordinates S 8
    ∃ (L : ℕ → Fin 4 → V →ₗ[ℝ] ℝ) (C : ℝ) (M : Fin 4 → ℝ), 0 ≤ C ∧
      (∀ j n, lpNorm (w j n) 2 (τ.prod volume) ≤ M j) ∧
      (∀ n j f, ‖L n j f‖ ≤ C * ‖f‖) ∧
      (∀ n j f, L n j f = evaluatedWeylPairing τ B χ ρ (weylPolynomialTest f)
        (p n) (H n) (N n) (w j n)) := by
  intro V
  obtain ⟨M, hM⟩ := Classical.axiomOfChoice (fun j ↦ (hw j).2.1)
  let U := ∑ j, (M j) ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hUb j : (M j) ^ 2 ≤ U :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (M k)) (Finset.mem_univ j)
  obtain ⟨C, hC, hlin⟩ := exists_linear_evaluatedWeylPairing_weylPolynomialTest_of_memLp
    (τ := τ) hXS hc hEll hB hχ hχK hρ hρb
  have hL' (n : ℕ) (j : Fin 4) := hlin (hp n) (hpA n) (hHm n) (hH n) (hNm n) (hN n)
    (hwm j n) ((hw j).1 n)
  choose L hL using hL'
  have hbound (n : ℕ) (j : Fin 4) (f : V) : ‖L n j f‖ ≤ (C * U) * ‖f‖ := by
    calc
      _ ≤ C * ‖f‖ * lpNorm (w j n) 2 (τ.prod volume) ^ 2 := (hL n j f).2
      _ ≤ C * ‖f‖ * U := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ lpNorm_nonneg (hM j n) 2).trans (hUb j)) (mul_nonneg hC (norm_nonneg _))
      _ = _ := by ring
  exact ⟨L, C * U, M, mul_nonneg hC hU, hM, hbound, fun n j f ↦ (hL n j f).1⟩

private theorem exists_joint_polarized_measure_subseq
    {X V : Type*} [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SeparableSpace V] (i : V →L[ℝ] C(X, ℝ)) (hi : DenseRange i) (unit : V)
    (hunit : i unit = 1) (L : ℕ → Fin 4 → V →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n j f, ‖L n j f‖ ≤ M * ‖f‖)
    (hpos : ∀ (a b : ℚ × ℚ) f, (∀ x, 0 ≤ i f x) → ∀ δ > 0,
      ∀ᶠ n in atTop, -δ ≤ ∑ j, weylPolarizationWeights ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ j * L n j f)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {E : ℝ}
    (ht : Tendsto (fun n ↦ L (σ n) 0 unit + L (σ n) 1 unit) atTop (𝓝 E)) :
    ∃ (ψ : ℕ → ℕ) (μ : Fin 4 → Measure X), StrictMono ψ ∧
      (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ j f, Tendsto (fun n ↦ L (σ (ψ n)) j f) atTop (𝓝 (∫ x, i f x ∂μ j))) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = E := by
  have hp (a b : ℚ × ℚ) (f : V) (hf : ∀ x, 0 ≤ i f x) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, -δ ≤ ∑ j, weylPolarizationWeights ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ j * L (σ n) j f :=
    hσ.tendsto_atTop.eventually (hpos a b f hf δ hδ)
  exact exists_joint_polarized_measure i hi unit hunit (L ∘ σ) hM
    (fun n ↦ hbound (σ n)) hp ht

private theorem exists_weylPolynomial_matrix_measure_subseq
    {r R : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    [CompactSpace (weylPolynomialBox R)]
    [CompactSpace (weylPolynomialTestSet r (Metric.closedBall 0 1))] :
    let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
    let V := PolynomialJetSpace weylTestCoordinates (weylPolynomialBox R) 8
    let i : V →L[ℝ] C(X, ℝ) := polynomialJetRestriction weylTestCoordinates hXS 8
    ∀ (unit : V), i unit = 1 →
    ∀ (L : ℕ → Fin 4 → V →ₗ[ℝ] ℝ) {M : ℝ}, 0 ≤ M →
    (∀ n j f, ‖L n j f‖ ≤ M * ‖f‖) →
    (∀ (a b : ℚ × ℚ) f, (∀ x, 0 ≤ i f x) → ∀ δ > 0,
      ∀ᶠ n in atTop, -δ ≤ ∑ j, weylPolarizationWeights ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ j * L n j f) →
    ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ {E : ℝ},
    Tendsto (fun n ↦ L (σ n) 0 unit + L (σ n) 1 unit) atTop (𝓝 E) →
    ∃ (ψ : ℕ → ℕ) (μ : Fin 4 → Measure X), StrictMono ψ ∧
      (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ j f, Tendsto (fun n ↦ L (σ (ψ n)) j f) atTop (𝓝 (∫ x, i f x ∂μ j))) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = E := by
  intro X V i unit hunit L M hM hbound hpos σ hσ E ht
  let hV : SeparableSpace V :=
    instSeparablePolynomialJetSpace weylTestCoordinates (weylPolynomialBox R) 8
  have hi : DenseRange i :=
    denseRange_weylPolynomialRestriction (D := Metric.closedBall (0 : Space) 1) hXS 8
  let hXm : MetrizableSpace X := MetrizableSpace.subtype
    (weylPolynomialTestSet r (Metric.closedBall 0 1))
  let hXb : BorelSpace X := inferInstanceAs (BorelSpace
    (weylPolynomialTestSet r (Metric.closedBall 0 1)))
  let hVn : NormedAddCommGroup V := inferInstanceAs (NormedAddCommGroup
    (PolynomialJetSpace weylTestCoordinates (weylPolynomialBox R) 8))
  let : NormedAddCommGroup V := hVn
  let hVs : NormedSpace ℝ V :=
    { toModule := (LinearMap.range (polynomialJet weylTestCoordinates (weylPolynomialBox R) 8)).module
      norm_smul_le := fun a f ↦ by
        change ‖(a • f : V).val‖ ≤ ‖a‖ * ‖f.val‖
        have h₀ := mul_nonneg (norm_nonneg a) (norm_nonneg f.val)
        refine (pi_norm_le_iff_of_nonneg h₀).2 fun k ↦ (ContinuousMap.norm_le _ h₀).2 fun x ↦ ?_
        change ‖a • f.val k x‖ ≤ ‖a‖ * ‖f.val‖
        exact ((f.val k x).opNorm_smul_le a).trans (mul_le_mul_of_nonneg_left
          ((ContinuousMap.norm_coe_le_norm (f.val k) x).trans (norm_le_pi_norm f.val k)) (norm_nonneg a)) }
  let hXt : TopologicalSpace X := inferInstanceAs (TopologicalSpace
    (weylPolynomialTestSet r (Metric.closedBall 0 1)))
  let hXc : CompactSpace X := inferInstanceAs (CompactSpace
    (weylPolynomialTestSet r (Metric.closedBall 0 1)))
  let hXmeas : MeasurableSpace X := inferInstanceAs (MeasurableSpace
    (weylPolynomialTestSet r (Metric.closedBall 0 1)))
  exact @exists_joint_polarized_measure_subseq X V hXt hXm hXc hXmeas hXb hVn hVs hV
    i hi unit hunit L M hM hbound hpos σ hσ E ht

private theorem tendsto_weyl_trace_of_difference {a b u v : ℕ → ℝ} {E : ℝ}
    (h : Tendsto (fun n ↦ (a n - u n) + (b n - v n)) atTop (𝓝 0))
    (hE : Tendsto (fun n ↦ u n + v n) atTop (𝓝 E)) :
    Tendsto (fun n ↦ a n + b n) atTop (𝓝 E) := by
  simpa only [zero_add] using (h.add hE).congr (fun n ↦ by ring)

/-- Two joint square-integrable Fourier states yield a positive matrix measure
whose trace is the subsequential sum of their squared norms. Smooth Weyl
tests converge on the same subsequence as the polynomial tests. -/
theorem exists_subseq_weylLp_matrix_measure
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {r R c ε Rρ : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ y, 0 ≤ χ y)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r) (hρ : ContDiff ℝ ∞ ρ)
    (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hε : 0 < ε) (hRρ : 0 ≤ Rρ)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, Rρ ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ y, κ y = (χ y : ℂ))
    {u v : ℕ → T × Space → ℂ} (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hv : free_of_bounded_frequencies (τ.prod volume) v)
    (hloc : ∀ j : Fin 2,
      let f := (![u, v] : Fin 2 → ℕ → T × Space → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (f n) - f n)
        2 (τ.prod volume)) atTop (𝓝 0)) :
    let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure X) (E : ℝ), StrictMono σ ∧ 0 ≤ E ∧
      (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
      Tendsto (fun n ↦ lpNorm (u (σ n)) 2 (τ.prod volume) ^ 2 +
        lpNorm (v (σ n)) 2 (τ.prod volume) ^ 2) atTop (𝓝 E) ∧
      ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p (σ n)) (H (σ n)) (N (σ n))
          (weylLpPolarization (u (σ n)) (v (σ n)) j)) atTop
          (𝓝 (∫ x : X, q x ∂μ j)) := by
  intro X
  let hX := isCompact_weylPolynomialTestSet r (isCompact_closedBall (0 : Space) 1)
  let : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let : CompactSpace (weylPolynomialBox R) :=
    isCompact_iff_compactSpace.mp (isCompact_weylPolynomialBox R)
  let V := PolynomialJetSpace weylTestCoordinates (weylPolynomialBox R) 8
  let i : V →L[ℝ] C(X, ℝ) := polynomialJetRestriction weylTestCoordinates hXS 8
  let unit : V := toPolynomialJet weylTestCoordinates _ 8 1
  have hunit : i unit = 1 := polynomialJetRestriction_one weylTestCoordinates hXS 8
  let w (j : Fin 4) (n : ℕ) := weylLpPolarization (u n) (v n) j
  have hwm (j : Fin 4) (n : ℕ) : Measurable (w j n) := by
    fin_cases j
    · exact hum n
    · exact hvm n
    · exact (hum n).add (hvm n)
    · exact (hum n).add ((hvm n).const_smul (-Complex.I))
  have hw (j : Fin 4) : free_of_bounded_frequencies (τ.prod volume) (w j) := by
    fin_cases j
    · exact hu
    · exact hv
    · simpa only [w, weylLpPolarization, Matrix.cons_val_succ', Matrix.cons_val_zero', one_smul]
        using free_frequency_linear_combination hu hv 1 1
    · simpa only [w, weylLpPolarization, Matrix.cons_val_succ', Matrix.cons_val_zero', one_smul]
        using free_frequency_linear_combination hu hv 1 (-Complex.I)
  obtain ⟨L, C, M, hC, hM, hbound, hL⟩ :=
    exists_uniform_linear_weylLp_polynomialPolarizations hXS hc hEll hB hχ hχK
      hρ.continuous.measurable hρb hp hpA hHm hH hNm hN hwm hw
  have hpos := weylLp_polynomial_eventually_nonnegative hXS hc hEll hB hχ hχ₀ hχK
    hρ hρb hε hlo hhi hp hpA hHm hH hNm hN hum hvm hu hv L hL
  have htraceDiff : Tendsto (fun n ↦
      (L n 0 unit - lpNorm (u n) 2 (τ.prod volume) ^ 2) +
      (L n 1 unit - lpNorm (v n) 2 (τ.prod volume) ^ 2)) atTop (𝓝 0) := by
    simpa only [hL, w, weylLpPolarization, Matrix.cons_val_zero, Matrix.cons_val_one]
      using weylLp_trace_pairing_sub_energy hXS hχK hρ.continuous hRρ hhi hpA hH hN κ hκ
        hum hvm hu hv hloc unit hunit
  obtain ⟨σ, E, hσ, hE, hElim⟩ :=
    exists_subseq_weyl_trace_energy (u := u) (v := v) (hM 0) (hM 1)
  have ht : Tendsto (fun n ↦ L (σ n) 0 unit + L (σ n) 1 unit) atTop (𝓝 E) :=
    tendsto_weyl_trace_of_difference (htraceDiff.comp hσ.tendsto_atTop) hElim
  obtain ⟨ψ, μ, hψ, hfin, hreg, hlim, hPSD, hmass⟩ :=
    exists_weylPolynomial_matrix_measure_subseq hXS unit hunit L hC hbound hpos σ hσ ht
  refine ⟨σ ∘ ψ, μ, E, hσ.comp hψ, hE.1, hfin, hreg, hPSD, hmass,
    hElim.comp hψ.tendsto_atTop, fun j q hq ↦ ?_⟩
  let : IsFiniteMeasure (μ j) := hfin j
  apply tendsto_evaluatedWeylPairing_smoothTest_of_polynomial hXS hX hXS (μ j)
    hc hEll hB hχ hχK hρ.continuous.measurable hρb hp hpA hHm hH hNm hN
    (hwm j) (hw j).1 (hM j) (σ ∘ ψ) ?_ hq
  intro f
  have hi : (∫ x : X, polynomialJetRestriction weylTestCoordinates hXS 8 f x ∂μ j) =
      ∫ x : X, weylPolynomialTest f x ∂μ j :=
    integral_congr_ae (.of_forall (polynomialJetRestriction_apply weylTestCoordinates hXS 8 f))
  rw [← hi]
  exact (hlim j f).congr (fun n ↦ hL (σ (ψ n)) j f)

/-- A single subsequence yields positive matrix measures and convergence
against every smooth test for a countable family of cutoff choices. -/
theorem exists_diagonal_weylLp_matrix_measures
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {r R c : ℝ} {ε Rρ : ℕ → ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : ℕ → Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ∀ k, ContDiff ℝ ∞ (χ k)) (hχ₀ : ∀ k y, 0 ≤ χ k y)
    (hχK : ∀ k, tsupport (χ k) ⊆ Metric.closedBall 0 r) (hρ : ∀ k, ContDiff ℝ ∞ (ρ k))
    (hρb : ∀ k ξ, |ρ k ξ| ≤ 1) (hε : ∀ k, 0 < ε k) (hRρ : ∀ k, 0 ≤ Rρ k)
    (hlo : ∀ k ξ, ‖ξ‖ < ε k → ρ k ξ = 0) (hhi : ∀ k ξ, Rρ k ≤ ‖ξ‖ → ρ k ξ = 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    (κ : ℕ → 𝓢(Space, ℂ)) (hκ : ∀ k y, κ k y = (χ k y : ℂ))
    {u v : ℕ → ℕ → T × Space → ℂ} (hum : ∀ k n, Measurable (u k n))
    (hvm : ∀ k n, Measurable (v k n))
    (hu : ∀ k, free_of_bounded_frequencies (τ.prod volume) (u k))
    (hv : ∀ k, free_of_bounded_frequencies (τ.prod volume) (v k))
    (hloc : ∀ (k : ℕ) (j : Fin 2),
      let f := (![u k, v k] : Fin 2 → ℕ → T × Space → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ k : Space → ℂ) w.2.1) (f n) - f n)
        2 (τ.prod volume)) atTop (𝓝 0)) :
    let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k : ℕ,
      ∃ (μ : Fin 4 → Measure X) (E : ℝ), 0 ≤ E ∧
        (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
        (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
        (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
        Tendsto (fun n ↦ lpNorm (u k (σ n)) 2 (τ.prod volume) ^ 2 +
          lpNorm (v k (σ n)) 2 (τ.prod volume) ^ 2) atTop (𝓝 E) ∧
        ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
          Tendsto (fun n ↦ evaluatedWeylPairing τ B (χ k) (ρ k) q (p (σ n)) (H (σ n)) (N (σ n))
            (weylLpPolarization (u k (σ n)) (v k (σ n)) j)) atTop
            (𝓝 (∫ x : X, q x ∂μ j)) := by
  intro X
  let P (k : ℕ) (σ : ℕ → ℕ) : Prop :=
    ∃ (μ : Fin 4 → Measure X) (E : ℝ), 0 ≤ E ∧
        (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
        (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
        (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
        Tendsto (fun n ↦ lpNorm (u k (σ n)) 2 (τ.prod volume) ^ 2 +
          lpNorm (v k (σ n)) 2 (τ.prod volume) ^ 2) atTop (𝓝 E) ∧
        ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
          Tendsto (fun n ↦ evaluatedWeylPairing τ B (χ k) (ρ k) q (p (σ n)) (H (σ n)) (N (σ n))
            (weylLpPolarization (u k (σ n)) (v k (σ n)) j)) atTop
            (𝓝 (∫ x : X, q x ∂μ j))
  apply exists_strictMono_diagonal_subseq P
  · intro k σ ψ _ hψ h
    obtain ⟨μ, E, hE, hfin, hreg, hPSD, hmass, henergy, hlim⟩ := h
    exact ⟨μ, E, hE, hfin, hreg, hPSD, hmass, henergy.comp hψ,
      fun j _ hq ↦ (hlim j hq).comp hψ⟩
  · intro k σ ψ hψ h
    obtain ⟨μ, E, hE, hfin, hreg, hPSD, hmass, henergy, hlim⟩ := h
    exact ⟨μ, E, hE, hfin, hreg, hPSD, hmass,
      henergy.congr' (hψ.mono fun n hn ↦ by rw [hn]),
      fun j _ hq ↦ (hlim j hq).congr' (hψ.mono fun n hn ↦ by rw [hn])⟩
  · intro k σ hσ
    have hfree {f : ℕ → T × Space → ℂ}
        (hf : free_of_bounded_frequencies (τ.prod volume) f) :
        free_of_bounded_frequencies (τ.prod volume) (f ∘ σ) := by
      obtain ⟨M, hM⟩ := hf.2.1
      exact ⟨fun n ↦ hf.1 (σ n), ⟨M, fun n ↦ hM (σ n)⟩,
        fun b ↦ (hf.2.2 b).comp hσ.tendsto_atTop⟩
    have hl (j : Fin 2) :
        let f := (![u k ∘ σ, v k ∘ σ] : Fin 2 → ℕ → T × Space → ℂ) j
        Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
          (fun w : T × Space × Space ↦ 𝓕 (κ k : Space → ℂ) w.2.1) (f n) - f n)
          2 (τ.prod volume)) atTop (𝓝 0) := by
      fin_cases j
      · exact (hloc k 0).comp hσ.tendsto_atTop
      · exact (hloc k 1).comp hσ.tendsto_atTop
    obtain ⟨ψ, μ, E, hψ, hE, hfin, hreg, hPSD, hmass, henergy, hlim⟩ :=
      exists_subseq_weylLp_matrix_measure hXS hc hEll hB (hχ k) (hχ₀ k) (hχK k) (hρ k)
        (hρb k) (hε k) (hRρ k) (hlo k) (hhi k) (fun n ↦ hp (σ n)) (fun n ↦ hpA (σ n))
        (fun n ↦ hHm (σ n)) (fun n ↦ hH (σ n)) (fun n ↦ hNm (σ n)) (fun n ↦ hN (σ n))
        (κ k) (hκ k) (fun n ↦ hum k (σ n)) (fun n ↦ hvm k (σ n))
        (hfree (hu k)) (hfree (hv k)) hl
    exact ⟨ψ, hψ, μ, E, hE, hfin, hreg, hPSD, hmass, henergy, hlim⟩

/-- The scalar probe of a matrix test in a polarization coordinate of its
real trace pairing. -/
@[expose] noncomputable def weylMatrixTraceProbe {X : Type*}
    (Q : X → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 4) (x : X) : ℝ :=
  (Matrix.trace (Q x * weylPolarizationMatrix (Pi.single j 1))).re

/-- The real matrix trace pairing obtained by quantizing the four scalar
trace probes on the corresponding joint Fourier polarizations. -/
@[expose] noncomputable def evaluatedWeylLpMatrixPairing
    {T : Type*} [MeasurableSpace T] (τ : Measure T)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : WeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ) (p : T → WeylPhaseAmbient) (H N : T → ℝ)
    (u v : T × Space → ℂ) : ℝ :=
  ∑ j, evaluatedWeylPairing τ B χ ρ (weylMatrixTraceProbe Q j) p H N (weylLpPolarization u v j)

/-- Convergence of the scalar probes on a common subsequence gives
convergence of the matrix trace pairing for the frozen covariance test. -/
theorem tendsto_evaluatedWeylLpMatrixPairing_frozen
    {T : Type*} [MeasurableSpace T] {τ : Measure T} {X : Set WeylTestAmbient}
    (μ : Fin 4 → Measure X)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ} {u v : ℕ → T × Space → ℂ}
    (hlim : ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p n) (H n) (N n)
        (weylLpPolarization (u n) (v n) j)) atTop (𝓝 (∫ x : X, q x ∂μ j)))
    (Q Qθ A : WeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ)
    (hs : ∀ j, ContDiff ℝ ∞ (weylMatrixTraceProbe
      (fun x ↦ Qθ x + (star (A x) * Q x + Q x * A x)) j)) :
    Tendsto (fun n ↦ evaluatedWeylLpMatrixPairing τ B χ ρ
      (fun x ↦ Qθ x + (star (A x) * Q x + Q x * A x)) (p n) (H n) (N n) (u n) (v n))
      atTop (𝓝 (weylMatrixMeasureTraceIntegral μ
        (fun x : X ↦ Qθ x + (star (A x) * Q x + Q x * A x)))) := by
  exact tendsto_finsetSum Finset.univ fun j _ ↦ hlim j (hs j)

private def weylLpPolarizationCoefficients : Fin 4 → Fin 2 → ℂ :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, -Complex.I]]

private theorem hermitian_eq_sum_weylMatrixTraceProbe
    (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.IsHermitian) (i j : Fin 2) :
    B i j = ∑ k : Fin 4, (weylMatrixTraceProbe (fun _ : Unit ↦ B) k () : ℂ) *
      conj (weylLpPolarizationCoefficients k i) * weylLpPolarizationCoefficients k j := by
  have h₀ : (B 0 0).im = 0 := by
    have h := congrArg Complex.im (hB.apply 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith only [h]
  have h₁ : (B 1 1).im = 0 := by
    have h := congrArg Complex.im (hB.apply 1 1)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith only [h]
  have hr : (B 1 0).re = (B 0 1).re := by
    simpa only [Complex.star_def, Complex.conj_re] using (congrArg Complex.re (hB.apply 1 0)).symm
  have hi : (B 1 0).im = -(B 0 1).im := by
    simpa only [Complex.star_def, Complex.conj_im] using (congrArg Complex.im (hB.apply 1 0)).symm
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [weylMatrixTraceProbe, weylLpPolarizationCoefficients, weylPolarizationMatrix,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, Pi.single_apply,
      Complex.mul_re, Complex.mul_im, h₀, h₁, hr, hi] <;> ring

private theorem weylLpPolarization_eq_sum {X : Type*} (u v : X → ℂ) (k : Fin 4) (x : X) :
    weylLpPolarization u v k x =
      ∑ j : Fin 2, weylLpPolarizationCoefficients k j * (![u, v] : Fin 2 → X → ℂ) j x := by
  fin_cases k <;>
    simp [weylLpPolarization, weylLpPolarizationCoefficients, Fin.sum_univ_succ, smul_eq_mul]

/-- Fourier amplitude of each entry of the evaluated matrix symbol, with
the same direction cutoff and spatial cutoff as the scalar test. -/
@[expose] noncomputable def evaluatedWeylLpMatrixAmplitude
    {T : Type*} (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : WeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ) (p : T → WeylPhaseAmbient) (H N : T → ℝ)
    (w : T × Space × Space) (i j : Fin 2) : ℂ :=
  𝓕 (compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
    (fun x ↦ Q x i j) (p w.1) (H w.1) (N w.1) w.2.2) w.2.1

private theorem evaluatedWeylLpMatrixAmplitude_expand
    {T : Type*} {r c : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {Q : WeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hQ : ∀ x, (Q x).IsHermitian) (hs : ∀ k, ContDiff ℝ ∞ (weylMatrixTraceProbe Q k))
    {p : T → WeylPhaseAmbient} {H N : T → ℝ}
    (hpA : ∀ s, p s ∈ weylPhaseTorus) (hH : ∀ s, 0 ≤ H s) (hN : ∀ s, 0 < N s)
    (w : T × Space × Space) (i j : Fin 2) :
    evaluatedWeylLpMatrixAmplitude B χ ρ Q p H N w i j =
      ∑ k, (conj (weylLpPolarizationCoefficients k i) * weylLpPolarizationCoefficients k j) *
        evaluatedWeylJointAmplitude B χ ρ (weylMatrixTraceProbe Q k) p H N w := by
  let χc (y : Space) := (χ y : ℂ)
  let ρc (ξ : Space) := (ρ ξ : ℂ) ^ 2
  let f (k : Fin 4) := compactWeylTestWithDirection B χc ρc
    (fun x ↦ (weylMatrixTraceProbe Q k x : ℂ)) (p w.1) (H w.1) (N w.1) w.2.2
  let d (k : Fin 4) := conj (weylLpPolarizationCoefficients k i) * weylLpPolarizationCoefficients k j
  have hχc : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  have hχKc : tsupport χc ⊆ Metric.closedBall 0 r := by
    apply subset_trans _ hχK
    apply closure_mono
    intro y hy hz
    exact hy (by simp [χc, hz])
  have hfi (k : Fin 4) : Integrable (f k) := by
    have h0 := compactWeylTest_contDiff_support (isCompact_closedBall _ _) hB hχc hχKc
      (Complex.ofRealCLM.contDiff.comp (hs k)) (hH w.1) (hN w.1)
      (p := p w.1) (d := ‖w.2.2‖⁻¹ • w.2.2) (ξ := w.2.2)
      (fun y ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll (p w.1) (hpA w.1) y w.2.2))
    exact (contDiff_const.mul h0.1).continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (tsupport_mul_subset_right.trans h0.2))
  have he : compactWeylTestWithDirection B χc ρc (fun x ↦ Q x i j)
      (p w.1) (H w.1) (N w.1) w.2.2 = ∑ k, d k • f k := by
    funext y
    simp only [f, Pi.smul_apply, Finset.sum_apply, compactWeylTestWithDirection,
      compactWeylTest, smul_eq_mul]
    rw [hermitian_eq_sum_weylMatrixTraceProbe _ (hQ _) i j, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [d, weylMatrixTraceProbe]
    ring
  change 𝓕 (compactWeylTestWithDirection B χc ρc (fun x ↦ Q x i j)
    (p w.1) (H w.1) (N w.1) w.2.2) w.2.1 = ∑ k, d k * 𝓕 (f k) w.2.1
  rw [he]
  simp only [Real.fourier_eq, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    simp_rw [smul_comm (Real.fourierChar _) (d k), integral_smul, smul_eq_mul]
  · intro k _
    exact (Real.fourierIntegral_convergent_iff _).2 ((hfi k).const_mul (d k))

/-- The real polarized Weyl pairing is the actual entrywise matrix Weyl
pairing of a smooth Hermitian test on the two joint Fourier representatives. -/
theorem evaluatedWeylLpMatrixPairing_eq_frozenWeylMatrixAction
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ] {r c : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {Q : WeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    (hQ : ∀ x, (Q x).IsHermitian) (hs : ∀ k, ContDiff ℝ ∞ (weylMatrixTraceProbe Q k))
    {p : T → WeylPhaseAmbient} {H N : T → ℝ} (hp : Measurable p)
    (hpA : ∀ s, p s ∈ weylPhaseTorus) (hHm : Measurable H) (hH : ∀ s, 0 ≤ H s)
    (hNm : Measurable N) (hN : ∀ s, 0 < N s)
    {u v : T × Space → ℂ} (hu : Measurable u) (hv : Measurable v)
    (hu₂ : MemLp u 2 (τ.prod volume)) (hv₂ : MemLp v 2 (τ.prod volume)) :
    let F : Fin 2 → T × Space → ℂ := ![u, v]
    evaluatedWeylLpMatrixPairing τ B χ ρ Q p H N u v =
      (∫ x, ∑ i, frozenWeylMatrixAction volume
        (fun z ξ ↦ evaluatedWeylLpMatrixAmplitude B χ ρ Q p H N (x.1, z, ξ))
        (fun j ξ ↦ F j (x.1, ξ)) i x.2 * conj (F i x) ∂(τ.prod volume)).re := by
  intro F
  let d := weylLpPolarizationCoefficients
  let a (k : Fin 4) := evaluatedWeylJointAmplitude B χ ρ (weylMatrixTraceProbe Q k) p H N
  let V (k : Fin 4) := timeWeylShiftIntegral volume (a k) (weylLpPolarization u v k)
  have henv (k : Fin 4) : Measurable (a k) ∧ ∃ W : Space → ℝ, Integrable W ∧
      ∀ s z ξ, ‖a k (s, z, ξ)‖ ≤ W z :=
    exists_evaluatedWeylJointAmplitude_envelope isCompact_weylPhaseTorus
      (isCompact_closedBall _ _) hc hEll hB hχ hχK (hs k) hρ hρb hp hpA hHm hH hNm hN
  have hum (k : Fin 4) : Measurable (weylLpPolarization u v k) := by
    fin_cases k
    · exact hu
    · exact hv
    · exact hu.add hv
    · exact hu.add (hv.const_smul (-Complex.I))
  have hmem (k : Fin 4) : MemLp (weylLpPolarization u v k) 2 (τ.prod volume) := by
    fin_cases k
    · exact hu₂
    · exact hv₂
    · exact hu₂.add hv₂
    · exact hu₂.add (hv₂.const_smul (-Complex.I))
  have hV (k : Fin 4) : MemLp (V k) 2 (τ.prod volume) := by
    obtain ⟨ha, W, hW, hb⟩ := henv k
    exact memLp_weyl_joint_order_zero ha hW hb (hum k) (hmem k)
  have hF (j : Fin 2) : MemLp (F j) 2 (τ.prod volume) := by
    fin_cases j
    · exact hu₂
    · exact hv₂
  have hFm (j : Fin 2) : Measurable (F j) := by
    fin_cases j
    · exact hu
    · exact hv
  let U (k : Fin 4) (j : Fin 2) := timeWeylShiftIntegral volume (a k) (F j)
  have haj (k : Fin 4) (j : Fin 2) : Measurable (U k j) :=
    measurable_timeWeylShiftIntegral (henv k).1 (hFm j)
  have hrow (i j : Fin 2) :
      (fun x : T × Space ↦ weylFourierOp volume
        (fun z ξ ↦ evaluatedWeylLpMatrixAmplitude B χ ρ Q p H N (x.1, z, ξ) i j)
        (fun ξ ↦ F j (x.1, ξ)) x.2) =ᵐ[τ.prod volume]
      (fun x ↦ ∑ k, (conj (d k i) * d k j) * U k j x) := by
    have he := fun w ↦ evaluatedWeylLpMatrixAmplitude_expand (ρ := ρ) hc hEll hB hχ hχK hQ hs hpA hH hN w i j
    have ham : Measurable (fun w ↦ evaluatedWeylLpMatrixAmplitude B χ ρ Q p H N w i j) := by
      simp_rw [he]
      exact Finset.measurable_fun_sum _ fun k _ ↦ ((henv k).1.const_mul (conj (d k i) * d k j))
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_timeWeylShiftIntegral ham (hFm j))
      (Finset.measurable_fun_sum _ fun k _ ↦ (haj k j).const_mul _))).2
    filter_upwards [memLp_weyl_slices (hF j)] with s hsj
    have hi (k : Fin 4) : ∀ᵐ ξ ∂(volume : Measure Space),
        Integrable (fun z ↦ a k (s, z, ξ - (1 / 2 : ℝ) • z) * F j (s, ξ - z)) := by
      obtain ⟨ha, W, hW, hb⟩ := henv k
      have ha' : Measurable (Function.uncurry (fun z ξ ↦ a k (s, z, ξ))) :=
        ha.comp (measurable_const.prodMk measurable_id)
      exact (slice_weyl_order_zero ha' hW (hb s) hsj).1
    filter_upwards [ae_all_iff.2 hi] with ξ hξ
    simp only [timeWeylShiftIntegral, weylShiftIntegral, U, he, Finset.sum_mul]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      simp only [mul_assoc, integral_const_mul, d, a]
    · intro k _
      simpa only [mul_assoc] using (hξ k).const_mul (conj (d k i) * d k j)
  have hVeq (k : Fin 4) : V k =ᵐ[τ.prod volume] fun x ↦ ∑ j, d k j * U k j x := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_timeWeylShiftIntegral (henv k).1 (hum k))
      (Finset.measurable_fun_sum _ fun j _ ↦ (haj k j).const_mul _))).2
    filter_upwards [ae_all_iff.2 (fun j ↦ memLp_weyl_slices (hF j))] with s hsj
    obtain ⟨ha, W, hW, hb⟩ := henv k
    have ha' : Measurable (Function.uncurry (fun z ξ ↦ a k (s, z, ξ))) :=
      ha.comp (measurable_const.prodMk measurable_id)
    have hi (j : Fin 2) := (slice_weyl_order_zero ha' hW (hb s) (hsj j)).1
    filter_upwards [ae_all_iff.2 hi] with ξ hξ
    change (∫ z, a k (s, z, ξ - (1 / 2 : ℝ) • z) * weylLpPolarization u v k (s, ξ - z)) =
      ∑ j, d k j * ∫ z, a k (s, z, ξ - (1 / 2 : ℝ) • z) * F j (s, ξ - z)
    have he (z : Space) :
        a k (s, z, ξ - (1 / 2 : ℝ) • z) * weylLpPolarization u v k (s, ξ - z) =
        ∑ j, d k j * (a k (s, z, ξ - (1 / 2 : ℝ) • z) * F j (s, ξ - z)) := by
      simp only [weylLpPolarization_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change _ * (d k j * F j (s, ξ - z)) = _
      ring
    simp_rw [he]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro j _
      exact (hξ j).const_mul _
  let G (k : Fin 4) (x : T × Space) := V k x * conj (weylLpPolarization u v k x)
  have hG (k : Fin 4) : Integrable (G k) (τ.prod volume) :=
    (hV k).integrable_mul (memLp_joint_conj (hmem k))
  have he : (fun x : T × Space ↦ ∑ i, frozenWeylMatrixAction volume
      (fun z ξ ↦ evaluatedWeylLpMatrixAmplitude B χ ρ Q p H N (x.1, z, ξ))
      (fun j ξ ↦ F j (x.1, ξ)) i x.2 * conj (F i x)) =ᵐ[τ.prod volume]
      (fun x ↦ ∑ k, G k x) := by
    filter_upwards [ae_all_iff.2 (fun i ↦ ae_all_iff.2 (hrow i)), ae_all_iff.2 hVeq] with x hx hVx
    simp only [frozenWeylMatrixAction, hx, G, hVx, weylLpPolarization_eq_sum,
      Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
    simp only [Fin.sum_univ_succ]
    ring
  rw [integral_congr_ae he, integral_finsetSum Finset.univ (fun k _ ↦ hG k)]
  simp only [Complex.re_sum, evaluatedWeylLpMatrixPairing]
  rfl

/-- On the extraction subsequence, the actual entrywise Weyl pairing of
the frozen covariance symbol converges to its matrix measure trace. -/
theorem tendsto_frozenWeylMatrixAction_of_weylLp
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {X : Set WeylTestAmbient} (μ : Fin 4 → Measure X) {r c : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    {u v : ℕ → T × Space → ℂ} (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n))
    (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume)) (hv₂ : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hlim : ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p n) (H n) (N n)
        (weylLpPolarization (u n) (v n) j)) atTop (𝓝 (∫ x : X, q x ∂μ j)))
    (Q Qθ A : WeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ)
    (hQ : ∀ x, (Q x).IsHermitian) (hQθ : ∀ x, (Qθ x).IsHermitian)
    (hs : ∀ j, ContDiff ℝ ∞ (weylMatrixTraceProbe
      (fun x ↦ Qθ x + (star (A x) * Q x + Q x * A x)) j)) :
    let F (n : ℕ) : Fin 2 → T × Space → ℂ := ![u n, v n]
    let S (x : WeylTestAmbient) := Qθ x + (star (A x) * Q x + Q x * A x)
    Tendsto (fun n ↦ (∫ x, ∑ i, frozenWeylMatrixAction volume
        (fun z ξ ↦ evaluatedWeylLpMatrixAmplitude B χ ρ S (p n) (H n) (N n) (x.1, z, ξ))
        (fun j ξ ↦ F n j (x.1, ξ)) i x.2 * conj (F n i x) ∂(τ.prod volume)).re)
      atTop (𝓝 (weylMatrixMeasureTraceIntegral μ (fun x : X ↦ S x))) := by
  intro F S
  have hS (x : WeylTestAmbient) : (S x).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    change star (S x) = S x
    simp only [S, star_add, star_mul, star_star, (hQ x).star_eq, (hQθ x).star_eq]
    rw [add_comm (star (A x) * Q x)]
  exact (tendsto_evaluatedWeylLpMatrixPairing_frozen μ hlim Q Qθ A hs).congr fun n ↦
    evaluatedWeylLpMatrixPairing_eq_frozenWeylMatrixAction hc hEll hB hχ hχK hρ hρb hS hs
      (hp n) (hpA n) (hHm n) (hH n) (hNm n) (hN n) (hu n) (hv n) (hu₂ n) (hv₂ n)

/-- The directional coordinate of an extracted scalar polarization lies on
the unit sphere almost everywhere. The low-frequency cutoff removes the
zero covector where normalization would give a vector of norm zero. -/
theorem ae_norm_direction_eq_one_of_evaluatedWeyl_limit
    {T : Type*} [MeasurableSpace T] {τ : Measure T} {r : ℝ}
    (μ : Measure (weylPolynomialTestSet r (Metric.closedBall 0 1))) [IsFiniteMeasure μ]
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ} {u : ℕ → T × Space → ℂ}
    (hρ₀ : ρ 0 = 0)
    (hlim : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p n) (H n) (N n) (u n))
        atTop (𝓝 (∫ x, q x ∂μ))) :
    ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1 := by
  let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (isCompact_weylPolynomialTestSet r (isCompact_closedBall _ _))
  let d (x : WeylTestAmbient) := x.2.2.1
  let q (x : WeylTestAmbient) := 1 - ⟪d x, d x⟫_ℝ
  have hd : ContDiff ℝ ∞ d := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub (hd.inner ℝ hd)
  have ha (n : ℕ) :
      evaluatedWeylJointAmplitude B χ ρ q (p n) (H n) (N n) = 0 := by
    funext w
    have he : compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
        (fun x ↦ (q x : ℂ)) (p n w.1) (H n w.1) (N n w.1) w.2.2 = 0 := by
      funext y
      by_cases hz : w.2.2 = 0
      · simp [compactWeylTestWithDirection, hz, hρ₀]
      · have hn : ‖‖w.2.2‖⁻¹ • w.2.2‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
        simp [compactWeylTestWithDirection, compactWeylTest, q, d, hn]
    unfold evaluatedWeylJointAmplitude
    rw [he]
    simp [Real.fourier_eq]
  have hz (n : ℕ) : evaluatedWeylPairing τ B χ ρ q (p n) (H n) (N n) (u n) = 0 := by
    change (∫ x, timeWeylShiftIntegral volume (evaluatedWeylJointAmplitude B χ ρ q (p n) (H n) (N n))
      (u n) x * conj (u n x) ∂(τ.prod volume)).re = _
    rw [ha n]
    simp [timeWeylShiftIntegral, weylShiftIntegral]
  have hzero : (∫ x : X, q x ∂μ) = 0 :=
    tendsto_nhds_unique (hlim hq) (by simp only [hz]; exact tendsto_const_nhds)
  have hqi : Integrable (fun x : X ↦ q x) μ :=
    (hq.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hq₀ (x : X) : 0 ≤ q x := by
    have hd₁ : ‖d x.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.property.2.2.1
    simp only [q, real_inner_self_eq_norm_sq, sub_nonneg]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hd₁ 2
  filter_upwards [(integral_eq_zero_iff_of_nonneg (f := fun x : X ↦ q x) hq₀ hqi).1 hzero] with x hx
  change 1 - ⟪d x.val, d x.val⟫_ℝ = 0 at hx
  rw [real_inner_self_eq_norm_sq] at hx
  change ‖d x.val‖ = 1
  nlinarith only [hx, norm_nonneg (d x.val)]

end NLW
