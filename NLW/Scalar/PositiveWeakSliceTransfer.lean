module

public import NLW.Scalar.PositiveFrequencyEvolution

import NLW.Scalar.LevelGapCommutator
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint cutoff limits for the positive-frequency evolution

Upper Fourier cutoffs exhaust the displacement in the joint weighted norms.
The reciprocal product estimate applies to measurable representatives and
retains the inverse-square time scale before the joint limit.
-/

public section

namespace NLW

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff SchwartzMap

local notation "J" => japaneseBracket

/-- The upper truncation acts on spatial frequency only. The time coordinate
and any weights on it are retained. -/
@[expose] noncomputable def positiveUpperTruncation
    (n : ℕ) (u : ℝ × Space → ℂ) : ℝ × Space → ℂ :=
  {z : ℝ × Space | ‖z.2‖ ≤ (n : ℝ)}.indicator u

/-- Truncating the spatial Fourier variable gives a joint strong limit in
every weighted norm in which the original field is square integrable. -/
theorem tendsto_lpNorm_positiveUpperTruncation_sub
    {τ : Measure ℝ} {u : ℝ × Space → ℂ} {m : ℝ × Space → ℝ}
    (hu : MemLp (fun z ↦ m z • u z) 2 (τ.prod volume)) :
    Tendsto (fun n ↦ lpNorm
      (fun z ↦ m z • (positiveUpperTruncation n u z - u z))
      2 (τ.prod volume)) atTop (𝓝 0) := by
  let μ := τ.prod (volume : Measure Space)
  let f (z : ℝ × Space) := m z • u z
  let D (n : ℕ) := {z : ℝ × Space | ‖z.2‖ ≤ (n : ℝ)}
  let e (n : ℕ) := (D n)ᶜ.indicator (-f)
  have hD (n : ℕ) : MeasurableSet (D n) :=
    measurableSet_le measurable_snd.norm measurable_const
  have he (n : ℕ) (z : ℝ × Space) :
      m z • (positiveUpperTruncation n u z - u z) = e n z := by
    by_cases hz : z ∈ D n
    · simp [positiveUpperTruncation, D, e, hz]
    · simp [positiveUpperTruncation, D, e, f, hz, smul_neg]
  have hm (n : ℕ) : MemLp (e n) 2 μ := hu.neg.indicator (hD n).compl.nullMeasurableSet
  have hbound (n : ℕ) (z : ℝ × Space) : ‖e n z‖ ≤ ‖f z‖ := by
    by_cases hz : z ∈ D n <;> simp [e, hz]
  have hlim (z : ℝ × Space) :
      Tendsto (fun n ↦ ‖e n z‖ ^ 2) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖z.2‖
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz : z ∈ D n := hN.trans (Nat.cast_le.mpr hn)
    simp [e, hz]
  have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun z ↦ ‖f z‖ ^ 2)
    (f := fun _ ↦ (0 : ℝ)) (fun n ↦ (hm n).aestronglyMeasurable.norm.pow 2)
    hi (fun n ↦ .of_forall fun z ↦ by
      change ‖‖e n z‖ ^ 2‖ ≤ ‖f z‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound n z) 2) (.of_forall hlim)
  rw [integral_zero] at h
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun n ↦ ?_
  simp_rw [he]
  change Real.sqrt (∫ z, ‖e n z‖ ^ 2 ∂μ) = lpNorm (e n) 2 μ
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (hm n).aestronglyMeasurable, Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

/-- A smooth nonvanishing weight can be retained in a joint smooth
approximation. Every approximant has compact spatial Fourier support on
each time slice. -/
theorem exists_smooth_compact_joint_weight_approximation
    {τ : Measure ℝ} [SFinite τ] [IsFiniteMeasureOnCompacts τ]
    {u : ℝ × Space → ℂ} {m : ℝ × Space → ℝ}
    (hm : ContDiff ℝ ∞ m) (hm₀ : ∀ z, m z ≠ 0)
    (hu : MemLp (fun z ↦ m z • u z) 2 (τ.prod volume)) :
    ∃ g : ℕ → ℝ × Space → ℂ,
      (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      Tendsto (fun n ↦ lpNorm (fun z ↦ m z • (g n z - u z))
        2 (τ.prod volume)) atTop (𝓝 0) := by
  let f := fun z ↦ m z • u z
  let F := hu.toLp f
  obtain ⟨U, hU, hlim⟩ := mem_closure_iff_seq_limit.mp
    (Lp.dense_hasCompactSupport_contDiff (μ := τ.prod (volume : Measure Space))
      (F := ℂ) (p := 2) (by norm_num) F)
  choose p hp hpc hps using hU
  let g (n : ℕ) (z : ℝ × Space) := (m z)⁻¹ • p n z
  refine ⟨g, fun n ↦ ⟨(hm.inv hm₀).smul (hps n), ?_⟩, ?_⟩
  · change HasCompactSupport ((fun z ↦ (m z)⁻¹) • p n)
    exact (hpc n).smul_left
  have he (n : ℕ) : (fun z ↦ m z • (g n z - u z)) = p n - f := by
    funext z
    simp only [g, f, smul_sub, smul_inv_smul₀ (hm₀ z), Pi.sub_apply]
  have hn (n : ℕ) : ‖U n - F‖ = lpNorm (fun z ↦ m z • (g n z - u z)) 2
      (τ.prod volume) := by
    rw [he, Lp.norm_def, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      ((Lp.coeFn_sub _ _).trans ((hp n).sub hu.coeFn_toLp)))
  have hd : Tendsto (fun n ↦ U n - F) atTop (𝓝 (F - F)) :=
    hlim.sub tendsto_const_nhds
  simpa only [hn, sub_self, norm_zero] using hd.norm

/-- The scaled reciprocal Taylor term on the measurable joint high
displacement. The cutoff converts the spatial order minus two into the
factor that cancels the inverse square of the time scale. -/
theorem memLp_positive_reciprocal_remainder_joint
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {p q : ℝ → Space → Space → ℂ} {u : ℝ × Space → ℂ}
    {H : ℝ → ℝ} {V : ℝ → ℂ} {a K : ℝ}
    (hp : ∀ t, WeylAmplitudeBounds (p t) (-1))
    (hq : ∀ t, WeylAmplitudeBounds (q t) 1)
    (ha : 0 < a) (hK : 0 ≤ K) (hH : ∀ᵐ t ∂τ, 0 < H t)
    (hμ : Integrable (weylPairMoment (-2) (-2)) μ)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν)
    (hC : ∀ᵐ t ∂τ,
      ‖V t‖ * (positiveReciprocalErrorConstant μ ν (hp t) (hq t) / a ^ 2) ≤ K)
    (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hs : ∀ᵐ t ∂τ, ∀ x, H t * J x < a → u (t, x) = 0)
    (hR : Measurable (fun z : ℝ × Space ↦
      V z.1 • ((H z.1 ^ 2)⁻¹ •
        weylPairIntegral μ ν (weylPairRemainderAmplitude (p z.1) (q z.1))
          (fun x ↦ u (z.1, x))) z.2)) :
    let R := fun z : ℝ × Space ↦
      V z.1 • ((H z.1 ^ 2)⁻¹ •
        weylPairIntegral μ ν (weylPairRemainderAmplitude (p z.1) (q z.1))
          (fun x ↦ u (z.1, x))) z.2
    MemLp R 2 (τ.prod volume) ∧ lpNorm R 2 (τ.prod volume) ≤
      K * lpNorm u 2 (τ.prod volume) := by
  intro R
  apply memLp_metric_remainder_of_slice_bound hK hu₂ hR
  have huI := (memLp_two_iff_integrable_sq_norm hu₂.aestronglyMeasurable).mp hu₂
  filter_upwards [hH, hC, hs, huI.prod_right_ae] with t ht htC hts htI
  have htm := hu.comp (measurable_prodMk_left (x := t))
  have ht₂ := (memLp_two_iff_integrable_sq_norm htm.aestronglyMeasurable).mpr htI
  obtain ⟨hR₂, hRn⟩ := memLp_high_reciprocal_pair_remainder ht ha (hp t) (hq t)
    hμ hν htm ht₂ hts
  refine ⟨(hR₂.const_smul ((H t ^ 2)⁻¹)).const_smul (V t), ?_⟩
  change lpNorm (V t • _) 2 (volume : Measure Space) ≤ _
  rw [lpNorm_const_smul, coe_nnNorm]
  exact (mul_le_mul_of_nonneg_left hRn (norm_nonneg _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right htC lpNorm_nonneg)


/-- The joint reciprocal error before and after upper truncation differs by
the same operator on the cutoff tail. The convergence is in the joint
square norm with the inverse-square scale already included. -/
theorem tendsto_lpNorm_positive_reciprocal_remainder_joint
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {p q : ℝ → Space → Space → ℂ} {u : ℝ × Space → ℂ}
    {H : ℝ → ℝ} {V : ℝ → ℂ} {a K : ℝ}
    (hp : ∀ t, WeylAmplitudeBounds (p t) (-1))
    (hq : ∀ t, WeylAmplitudeBounds (q t) 1)
    (ha : 0 < a) (hK : 0 ≤ K) (hH : ∀ᵐ t ∂τ, 0 < H t)
    (hμ : Integrable (weylPairMoment (-2) (-2)) μ)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν)
    (hC : ∀ᵐ t ∂τ,
      ‖V t‖ * (positiveReciprocalErrorConstant μ ν (hp t) (hq t) / a ^ 2) ≤ K)
    (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hs : ∀ᵐ t ∂τ, ∀ x, H t * J x < a → u (t, x) = 0) :
    let R := fun (v : ℝ × Space → ℂ) (z : ℝ × Space) ↦
      V z.1 • ((H z.1 ^ 2)⁻¹ •
        weylPairIntegral μ ν (weylPairRemainderAmplitude (p z.1) (q z.1))
          (fun x ↦ v (z.1, x))) z.2
    (∀ f, Measurable f → Measurable (R f)) →
    Tendsto (fun n ↦ lpNorm (R (positiveUpperTruncation n u) - R u)
      2 (τ.prod volume)) atTop (𝓝 0) := by
  intro R hR
  let D (n : ℕ) := {z : ℝ × Space | ‖z.2‖ ≤ (n : ℝ)}
  have hD (n : ℕ) : MeasurableSet (D n) :=
    measurableSet_le measurable_snd.norm measurable_const
  have hum (n : ℕ) : Measurable (positiveUpperTruncation n u) := hu.indicator (hD n)
  have hun (n : ℕ) : MemLp (positiveUpperTruncation n u) 2 (τ.prod volume) :=
    hu₂.indicator (hD n).nullMeasurableSet
  have hdiff (n : ℕ) :
      R (positiveUpperTruncation n u) - R u =ᵐ[τ.prod volume]
        R (positiveUpperTruncation n u - u) := by
    have huI := (memLp_two_iff_integrable_sq_norm hu₂.aestronglyMeasurable).mp hu₂
    have hnI := (memLp_two_iff_integrable_sq_norm (hun n).aestronglyMeasurable).mp (hun n)
    have hslice (t : ℝ) (f : Space → ℂ) (hfm : Measurable f) (hf : MemLp f 2 volume) :
        ∀ᵐ x ∂(volume : Measure Space), Integrable
          (fun z : Space × Space ↦
            weylPairRemainderAmplitude (p t) (q t) z
              (x - (1 / 2 : ℝ) • (z.1 + z.2)) * f (x - (z.1 + z.2))) (μ.prod ν) := by
      have hw : MemLp (fun x ↦ J x ^ (-2 : ℝ) • f x) 2 volume := by
        apply hf.mono (((continuous_japaneseBracket_rpow (-2)).measurable.smul hfm).aestronglyMeasurable)
        refine .of_forall fun x ↦ ?_
        change ‖J x ^ (-2 : ℝ) • f x‖ ≤ ‖f x‖
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket _) (by norm_num))
      have ho : (-1 : ℝ) + 1 - 2 = -2 := by norm_num
      exact (memLp_weyl_pair_remainder (-2) (hp t) (hq t)
        (by constructor <;> norm_num) (by constructor <;> norm_num)
        (by rwa [ho]) (by rwa [ho]) hfm hw).1
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [huI.prod_right_ae, hnI.prod_right_ae] with t ht ht'
      have hmu := hu.comp (measurable_prodMk_left (x := t))
      have hmn := (hum n).comp (measurable_prodMk_left (x := t))
      filter_upwards [hslice t _ hmu ((memLp_two_iff_integrable_sq_norm
        hmu.aestronglyMeasurable).mpr ht), hslice t _ hmn ((memLp_two_iff_integrable_sq_norm
        hmn.aestronglyMeasurable).mpr ht')] with x hx hx'
      let A := weylPairRemainderAmplitude (p t) (q t)
      have he :
          weylPairIntegral μ ν A (fun y ↦ positiveUpperTruncation n u (t, y) - u (t, y)) x =
            weylPairIntegral μ ν A (fun y ↦ positiveUpperTruncation n u (t, y)) x -
              weylPairIntegral μ ν A (fun y ↦ u (t, y)) x := by
        simp only [weylPairIntegral, mul_sub]
        exact integral_sub hx' hx
      change V t • ((H t ^ 2)⁻¹ • _) - V t • ((H t ^ 2)⁻¹ • _) =
        V t • ((H t ^ 2)⁻¹ • weylPairIntegral μ ν A
          (fun y ↦ positiveUpperTruncation n u (t, y) - u (t, y)) x)
      rw [he, smul_sub, smul_sub]
    · exact measurableSet_eq_fun ((hR _ (hum n)).sub (hR _ hu))
        (hR _ ((hum n).sub hu))
  have hest (n : ℕ) : lpNorm (R (positiveUpperTruncation n u) - R u) 2 (τ.prod volume) ≤
      K * lpNorm (positiveUpperTruncation n u - u) 2 (τ.prod volume) := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae (hdiff n), toReal_eLpNorm]
    exact (memLp_positive_reciprocal_remainder_joint hp hq ha hK hH hμ hν hC
      ((hum n).sub hu) ((hun n).sub hu₂)
      (hs.mono fun t ht x hx ↦ by
        simp [positiveUpperTruncation, Set.indicator_apply, ht x hx]) (hR _ ((hum n).sub hu))).2
  apply tendsto_lpNorm_metric_remainder_zero (.of_forall hest)
  simpa only [one_smul, ← Pi.sub_def] using
    (tendsto_lpNorm_positiveUpperTruncation_sub (m := fun _ ↦ 1) (by simpa using hu₂))


/-- A constant reconstructed symbol has its scalar action on every
measurable square-integrable Fourier representative. Compactly supported
smooth Fourier data determine the bounded two-shift action uniquely. -/
theorem ae_weylPairIntegral_eq_const_mul_of_symbol_memLp
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {A : Space × Space → Space → ℂ} {B : Space × Space → ℝ} {c : ℂ}
    (hAm : Measurable (Function.uncurry A)) (hB : Measurable B)
    (hBi : Integrable B (μ.prod ν)) (hAB : ∀ z x, ‖A z x‖ ≤ B z)
    (hrec : ∀ y ξ, weylPairShiftSymbol μ ν A y ξ = c)
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    weylPairIntegral μ ν A u =ᵐ[volume] fun x ↦ c * u x := by
  let L := Lp ℂ 2 (volume : Measure Space)
  obtain ⟨T, hT, _⟩ := exists_weyl_pair_integral_clm hAm hB hBi hAB
  have hAu (w : L) {v : Space → ℂ} (hv : Measurable v) (hw : w =ᵐ[volume] v) :
      T w =ᵐ[volume] weylPairIntegral μ ν A v :=
    (hT w).trans (weyl_pair_integral_congr_ae (Lp.stronglyMeasurable w).measurable hv hw)
  have hAc (x : Space) : Integrable (fun z ↦ A z x) (μ.prod ν) :=
    hBi.mono' (hAm.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall fun z ↦ hAB z x)
  have heq : (fun w : L ↦ T w) = fun w : L ↦ c • w := by
    apply Continuous.ext_on
      (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure Space))
        (F := ℂ) (p := 2) (by norm_num)) T.continuous (continuous_id.const_smul c)
    rintro w ⟨f, hfw, hfc, hfs⟩
    let g := hfc.toSchwartzMap hfs
    have hgw : w =ᵐ[volume] (g : Space → ℂ) := hfw
    have hTg := hAu w g.continuous.measurable hgw
    have hL : LocallyIntegrable (weylPairIntegral μ ν A g) volume :=
      ((Lp.memLp (T w)).ae_eq hTg).locallyIntegrable (by norm_num)
    have hI (k : 𝓢(Space, ℂ)) : Integrable
        (fun z : (Space × Space) × Space ↦
          A z.1 (z.2 - (1 / 2 : ℝ) • (z.1.1 + z.1.2)) *
            (g (z.2 - (z.1.1 + z.1.2)) * star (k z.2))) ((μ.prod ν).prod volume) := by
      let M := SchwartzMap.seminorm ℝ 0 0 g
      have hM := g.norm_le_seminorm ℝ
      have hmajor := (hBi.mul_prod (k.integrable (μ := (volume : Measure Space))).norm).const_mul M
      refine hmajor.mono' ?_ (.of_forall fun z ↦ ?_)
      · have hm : Measurable (fun z : (Space × Space) × Space ↦
            (z.1, z.2 - (1 / 2 : ℝ) • (z.1.1 + z.1.2))) := by fun_prop
        exact ((hAm.comp hm).mul ((g.continuous.measurable.comp (by fun_prop)).mul
          ((Complex.continuous_conj.comp k.continuous).measurable.comp measurable_snd))).aestronglyMeasurable
      · have hB₀ := (norm_nonneg _).trans (hAB z.1 z.2)
        simp only [norm_mul, norm_star]
        change _ ≤ M * (B z.1 * ‖k z.2‖)
        exact (mul_le_mul (hAB _ _) (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB₀).trans_eq (by dsimp only [M]; ring)
    have hg := ae_weylPairIntegral_eq_const_mul_of_symbol A g c hAc hrec hI hL
    apply Lp.ext
    filter_upwards [hTg.trans hg, hgw, Lp.coeFn_smul c w] with x hx hwx hc
    change T w x = (c • w : L) x
    exact hx.trans (by rw [hc]; change c * g x = c * w x; rw [hwx])
  let w := hu₂.toLp u
  filter_upwards [hAu w hu hu₂.coeFn_toLp, Lp.coeFn_smul c w, hu₂.coeFn_toLp]
    with x h₁ h₂ h₃
  rw [← h₁, congrFun heq w, h₂]
  change c * w x = c * u x
  exact congrArg (c * ·) h₃


private theorem ae_integrable_positive_reciprocal_comp
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {p q : Space → Space → ℂ} {u : Space → ℂ}
    (hp : WeylAmplitudeBounds p (-1)) (hq : WeylAmplitudeBounds q 1)
    (hμ : Integrable (weylPairMoment (-2) (-2)) μ)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν)
    (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    ∀ᵐ x ∂(volume : Measure Space), Integrable
      (fun z : Space × Space ↦
        weylComposeAmplitude p q z.1 z.2 (x - (1 / 2 : ℝ) • (z.1 + z.2)) *
          u (x - (z.1 + z.2))) (μ.prod ν) := by
  let W (z : Space) := 2 * J z
  let C := hp.C₀ * hq.C₀
  let B (z : Space × Space) := C * (W z.1 * W z.2)
  let shift (z : Space × Space) := z.1 + z.2
  let mid (x : Space) (z : Space × Space) := x - (1 / 2 : ℝ) • shift z
  have hW : Measurable W := lipschitzWith_japaneseBracket.continuous.measurable.const_mul 2
  have hWi {σ : Measure Space} (hσ : Integrable (weylPairMoment (-2) (-2)) σ) :
      Integrable W σ := by
    refine hσ.mono' hW.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have hz : 1 ≤ W z := (one_le_japaneseBracket z).trans
      (le_mul_of_one_le_left (japaneseBracket_pos z).le (by norm_num))
    rw [Real.norm_of_nonneg (zero_le_one.trans hz), weylPairMoment, ← Real.rpow_one (W z)]
    exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have hC₀ {r : ℝ} {a : Space → Space → ℂ} (ha : WeylAmplitudeBounds a r) :
      0 ≤ ha.C₀ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (ha.norm_le 0 0))
      (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  have hB₀ (z : Space × Space) : 0 ≤ B z :=
    mul_nonneg (mul_nonneg (hC₀ hp) (hC₀ hq))
      (mul_nonneg (by dsimp [W]; positivity [japaneseBracket_pos z.1])
        (by dsimp [W]; positivity [japaneseBracket_pos z.2]))
  have hpm : Measurable (fun s : Space × (Space × Space) ↦
      (s.2.1, mid s.1 s.2 + (1 / 2 : ℝ) • s.2.2)) := by dsimp only [mid, shift]; fun_prop
  have hqm : Measurable (fun s : Space × (Space × Space) ↦
      (s.2.2, mid s.1 s.2 - (1 / 2 : ℝ) • s.2.1)) := by dsimp only [mid, shift]; fun_prop
  have hum : Measurable (fun s : Space × (Space × Space) ↦ s.1 - shift s.2) := by
    dsimp only [shift]
    fun_prop
  refine (memLp_integral_of_norm_le_parametric_shift (s := shift) (B := B)
    (σ := μ.prod ν) (g := u) (K := fun x z ↦
      weylComposeAmplitude p q z.1 z.2 (mid x z) * u (x - shift z))
    (measurable_fst.add measurable_snd)
    (((hp.measurable.comp hpm).mul (hq.measurable.comp hqm)).mul (hu.comp hum))
    (((hW.comp measurable_fst).mul (hW.comp measurable_snd)).const_mul C)
    (((hWi hμ).mul_prod (hWi hν)).const_mul C) hB₀ hu hu₂ ?_).1
  intro x z
  let y := mid x z
  have hp' := (hp.norm_le z.1 (y + (1 / 2 : ℝ) • z.2)).trans
    (mul_le_mul_of_nonneg_left
      (japaneseBracket_add_smul_rpow_le y z.2 (by norm_num : |(1 / 2 : ℝ)| ≤ 1) (-1))
      (hC₀ hp))
  have hq' := (hq.norm_le z.2 (y - (1 / 2 : ℝ) • z.1)).trans
    (mul_le_mul_of_nonneg_left
      (by simpa only [neg_smul, sub_eq_add_neg] using
        japaneseBracket_add_smul_rpow_le y z.1 (by norm_num : |(-(1 / 2) : ℝ)| ≤ 1) 1)
      (hC₀ hq))
  have hprod := mul_le_mul hp' hq' (norm_nonneg _) ((norm_nonneg _).trans hp')
  simp only [abs_neg, abs_one, Real.rpow_one, Real.rpow_neg_one] at hprod
  rw [norm_mul, weylComposeAmplitude, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine hprod.trans_eq ?_
  have hy := (japaneseBracket_pos y).ne'
  dsimp only [B, C, W]
  calc
    _ = hp.C₀ * hq.C₀ * ((2 * J z.1) * (2 * J z.2)) * ((J y)⁻¹ * J y) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hy, mul_one]

/-- Absolute integrability of the ordered pair kernel justifies the
composition on square-integrable data. After reciprocal and Poisson
cancellation the only term left is the second-order remainder. -/
theorem ae_weyl_reciprocal_comp_sub_memLp
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {p q : Space → Space → ℂ} {B : Space × Space → ℝ}
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume)
    (hp : WeylAmplitudeBounds p (-1)) (hq : WeylAmplitudeBounds q 1)
    (hμ : Integrable (weylPairMoment (-2) (-2)) μ)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν)
    (hm : Measurable (Function.uncurry (weylPairTaylorAmplitude p q)))
    (hB : Measurable B) (hBi : Integrable B (μ.prod ν))
    (hAB : ∀ z x, ‖weylPairTaylorAmplitude p q z x‖ ≤ B z)
    (hpI : ∀ y ξ, Integrable (fun z ↦ radianPhase y z * p z ξ) μ)
    (hqI : ∀ y ξ, Integrable (fun z ↦ radianPhase y z * q z ξ) ν)
    (hBI : ∀ y ξ, Integrable (fun z ↦ radianPhase y (z.1 + z.2) *
      weylPairPoissonAmplitude p q z ξ) (μ.prod ν))
    (hrec : ∀ y ξ, weylShiftSymbol μ p y ξ * weylShiftSymbol ν q y ξ = 1)
    (hbr : ∀ y ξ, weylPairShiftSymbol μ ν (weylPairPoissonAmplitude p q) y ξ = 0)
    :
    (fun x ↦ weylFourierOp μ p (weylFourierOp ν q u) x - u x) =ᵐ[volume]
      weylPairIntegral μ ν (weylPairRemainderAmplitude p q) u := by
  let A := weylPairTaylorAmplitude p q
  have hsym (y ξ : Space) : weylPairShiftSymbol μ ν A y ξ = 1 := by
    rw [show A = weylPairTaylorAmplitude p q from rfl,
      weylPairShiftSymbol_taylor_eq_mul_add_poisson p q y ξ (hpI y ξ) (hqI y ξ) (hBI y ξ),
      hrec, hbr, mul_zero, add_zero]
  have ht := ae_weylPairIntegral_eq_const_mul_of_symbol_memLp hm hB hBi hAB hsym hu hu₂
  have hw : MemLp (fun x ↦ J x ^ (-2 : ℝ) • u x) 2 volume := by
    apply hu₂.mono (((continuous_japaneseBracket_rpow (-2)).measurable.smul hu).aestronglyMeasurable)
    refine .of_forall fun x ↦ ?_
    change ‖J x ^ (-2 : ℝ) • u x‖ ≤ ‖u x‖
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket _) (by norm_num))
  have ho : (-1 : ℝ) + 1 - 2 = -2 := by norm_num
  have hr := (memLp_weyl_pair_remainder (μ := μ) (ν := ν) (-2) hp hq
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by rwa [ho]) (by rwa [ho]) hu hw).1
  filter_upwards [ht, ae_integrable_positive_reciprocal_comp hp hq hμ hν hu hu₂, hr] with x hx hc hrx
  let κ (a : Space × Space → Space → ℂ) (z : Space × Space) :=
    a z (x - (1 / 2 : ℝ) • (z.1 + z.2)) * u (x - (z.1 + z.2))
  let C := fun z : Space × Space ↦ weylComposeAmplitude p q z.1 z.2
  let R := weylPairRemainderAmplitude p q
  have hsplit : κ C = κ A + κ R := by
    funext z
    simp only [κ, C, A, R, Pi.add_apply, weylPairRemainderAmplitude, sub_mul, add_sub_cancel]
  have hti : Integrable (κ A) (μ.prod ν) := by
    have he : κ A = κ C - κ R := by rw [hsplit, add_sub_cancel_right]
    rw [he]
    exact hc.sub hrx
  have hprod : weylFourierOp μ p (weylFourierOp ν q u) x = ∫ z, κ C z ∂(μ.prod ν) := by
    rw [integral_prod _ hc]
    unfold weylFourierOp
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    change p z (x - (1 / 2 : ℝ) • z) *
        (∫ s, q s (x - z - (1 / 2 : ℝ) • s) * u (x - z - s) ∂ν) =
      ∫ s, κ C (z, s) ∂ν
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun s ↦ ?_
    simp only [κ, C, weylComposeAmplitude, smul_add, sub_add_eq_sub_sub]
    have he₂ : x - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • s - (1 / 2 : ℝ) • z =
        x - z - (1 / 2 : ℝ) • s := by module
    rw [sub_add_cancel, he₂, mul_assoc]
  change weylFourierOp μ p (weylFourierOp ν q u) x - u x = ∫ z, κ R z ∂(μ.prod ν)
  have hprincipal : (∫ z, κ A z ∂(μ.prod ν)) = u x := by
    change weylPairIntegral μ ν (weylPairTaylorAmplitude p q) u x = u x
    simpa only [one_mul] using hx
  rw [hprod, hsplit]
  change (∫ z, κ A z + κ R z ∂(μ.prod ν)) - u x = ∫ z, κ R z ∂(μ.prod ν)
  rw [integral_add hti hrx, hprincipal, add_sub_cancel_left]


private theorem measurable_positive_joint_weyl
    {σ : Measure Space} [SFinite σ] {q : ℝ → Space → Space → ℂ}
    {u : ℝ × Space → ℂ}
    (hq : Measurable (fun z : ℝ × Space × Space ↦ q z.1 z.2.1 z.2.2))
    (hu : Measurable u) :
    Measurable (fun z : ℝ × Space ↦ weylFourierOp σ (q z.1) (fun x ↦ u (z.1, x)) z.2) := by
  have harg : Measurable (fun z : (ℝ × Space) × Space ↦
      (z.1.1, z.2, z.1.2 - (1 / 2 : ℝ) • z.2)) := by fun_prop
  have huarg : Measurable (fun z : (ℝ × Space) × Space ↦ (z.1.1, z.1.2 - z.2)) := by fun_prop
  exact ((hq.comp harg).mul (hu.comp huarg)).stronglyMeasurable.integral_prod_right'.measurable

/-- The reciprocal identity holds on the actual measurable joint field,
with its physical potential prefactor. The time measure can be restricted
to any test slab. -/
theorem ae_scaled_weyl_reciprocal_comp_joint
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {p q : ℝ → Space → Space → ℂ} {B : ℝ → Space × Space → ℝ}
    {u : ℝ × Space → ℂ} {H : ℝ → ℝ} {V : ℝ → ℂ}
    (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hp : ∀ t, WeylAmplitudeBounds (p t) (-1))
    (hq : ∀ t, WeylAmplitudeBounds (q t) 1)
    (hμ : Integrable (weylPairMoment (-2) (-2)) μ)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν)
    (hPm : Measurable (fun z : ℝ × Space × Space ↦ p z.1 z.2.1 z.2.2))
    (hQm : Measurable (fun z : ℝ × Space × Space ↦ q z.1 z.2.1 z.2.2))
    (hTm : Measurable (fun z : ℝ × (Space × Space) × Space ↦
      weylPairTaylorAmplitude (p z.1) (q z.1) z.2.1 z.2.2))
    (hB : ∀ t, Measurable (B t))
    (hBi : ∀ t, Integrable (B t) (μ.prod ν))
    (hAB : ∀ t z x, ‖weylPairTaylorAmplitude (p t) (q t) z x‖ ≤ B t z)
    (hpI : ∀ t y ξ, Integrable (fun z ↦ radianPhase y z * p t z ξ) μ)
    (hqI : ∀ t y ξ, Integrable (fun z ↦ radianPhase y z * q t z ξ) ν)
    (hBI : ∀ t y ξ, Integrable (fun z ↦ radianPhase y (z.1 + z.2) *
      weylPairPoissonAmplitude (p t) (q t) z ξ) (μ.prod ν))
    (hrec : ∀ t y ξ, weylShiftSymbol μ (p t) y ξ * weylShiftSymbol ν (q t) y ξ = 1)
    (hbr : ∀ t y ξ, weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (p t) (q t)) y ξ = 0) :
    (fun z : ℝ × Space ↦ V z.1 • ((H z.1 ^ 2)⁻¹ •
      (weylFourierOp μ (p z.1) (weylFourierOp ν (q z.1) (fun y ↦ u (z.1, y))) z.2 - u z)))
      =ᵐ[τ.prod volume] fun z ↦ V z.1 • ((H z.1 ^ 2)⁻¹ •
        weylPairIntegral μ ν (weylPairRemainderAmplitude (p z.1) (q z.1))
          (fun y ↦ u (z.1, y)) z.2) := by
  have hcomp := (measurable_positive_joint_weyl (σ := μ) hPm
    (measurable_positive_joint_weyl (σ := ν) hQm hu)).sub hu
  have hR : Measurable (fun z : ℝ × Space ↦
      weylPairIntegral μ ν (weylPairRemainderAmplitude (p z.1) (q z.1))
        (fun y ↦ u (z.1, y)) z.2) := by
    let mid (z : (ℝ × Space) × (Space × Space)) :=
      z.1.2 - (1 / 2 : ℝ) • (z.2.1 + z.2.2)
    have hpa : Measurable (fun z : (ℝ × Space) × (Space × Space) ↦
        (z.1.1, z.2.1, mid z + (1 / 2 : ℝ) • z.2.2)) := by dsimp only [mid]; fun_prop
    have hqa : Measurable (fun z : (ℝ × Space) × (Space × Space) ↦
        (z.1.1, z.2.2, mid z - (1 / 2 : ℝ) • z.2.1)) := by dsimp only [mid]; fun_prop
    have hta : Measurable (fun z : (ℝ × Space) × (Space × Space) ↦
        (z.1.1, z.2, mid z)) := by dsimp only [mid]; fun_prop
    have hua : Measurable (fun z : (ℝ × Space) × (Space × Space) ↦
        (z.1.1, z.1.2 - (z.2.1 + z.2.2))) := by fun_prop
    exact ((((hPm.comp hpa).mul (hQm.comp hqa)).sub (hTm.comp hta)).mul
      (hu.comp hua)).stronglyMeasurable.integral_prod_right'.measurable
  have hi := (memLp_two_iff_integrable_sq_norm hu₂.aestronglyMeasurable).mp hu₂
  have he : (fun z : ℝ × Space ↦
      weylFourierOp μ (p z.1) (weylFourierOp ν (q z.1) (fun y ↦ u (z.1, y))) z.2 - u z)
      =ᵐ[τ.prod volume] fun z ↦
        weylPairIntegral μ ν (weylPairRemainderAmplitude (p z.1) (q z.1))
          (fun y ↦ u (z.1, y)) z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hcomp hR)).mpr
    filter_upwards [hi.prod_right_ae] with t ht
    have hm := hu.comp (measurable_prodMk_left (x := t))
    have ht₂ := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ht
    have hTm' := hTm.comp (measurable_prodMk_left (x := t))
    exact ae_weyl_reciprocal_comp_sub_memLp hm ht₂ (hp t) (hq t) hμ hν hTm'
      (hB t) (hBi t) (hAB t) (hpI t) (hqI t) (hBI t) (hrec t) (hbr t)
  filter_upwards [he] with z hz
  exact congrArg (fun u : ℂ ↦ V z.1 • ((H z.1 ^ 2)⁻¹ • u)) hz

/-- The metric multiplication correction on Fourier representatives. Its
constant part is minus the identity, and its variable part is the Fourier
convolution of the coefficient from the divergence-form calculation. -/
@[expose] noncomputable def positiveMetricFourierCorrection
    (b : Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (u : Space → ℂ) (x : Space) : ℂ :=
  (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) : ℂ) *
    (∫ z, unitaryAngularFourier (positiveMetricCorrectionCoefficient b) z * u (x - z)) - u x

/-- The measurable Fourier correction agrees with the physical
multiplication correction on Schwartz slices, with unitary normalization. -/
theorem positiveMetricFourierCorrection_eq_slice
    (b : Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (u : 𝓢(Space, ℂ)) (x : Space) :
    positiveMetricFourierCorrection b (unitaryAngularFourier u) x =
      unitaryAngularFourier (positiveMetricCorrection b u) x := by
  have he : positiveMetricCorrection b u =
      schwartzMul (positiveMetricCorrectionCoefficient b) u - u := by
    ext y
    simp only [positiveMetricCorrection, positiveMetricCorrectionCoefficient, sub_apply,
      sum_apply, smul_apply, smul_eq_mul, schwartzMul_apply,
      Finset.sum_mul, mul_assoc]
  rw [he, positiveMetricFourierCorrection]
  have hsub (f g : 𝓢(Space, ℂ)) :
      unitaryAngularFourier (f - g) x =
        unitaryAngularFourier f x - unitaryAngularFourier g x := by
    simp only [unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_sub, sub_apply, mul_sub]
  rw [hsub, unitaryAngularFourier_schwartzMul_apply]

/-- The rough metric error is square integrable at fixed time. Its constant
is the coefficient moment and the absolute two-shift moment from the
Schwartz-slice calculation. -/
theorem memLp_positive_metric_remainder_of_measurable
    {ν : Measure Space} [SFinite ν] {q : Space → Space → ℂ}
    {u : Space → ℂ} (b : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hq : WeylAmplitudeBounds q 1)
    (hν : Integrable (fun z : Space ↦ (2 * J z) ^ (6 : ℕ)) ν)
    (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    let F := weylPairIntegral ν ν (weylSquareRemainderAmplitude q) u -
      positiveMetricFourierCorrection b u
    MemLp F 2 volume ∧ lpNorm F 2 volume ≤
      positiveMetricErrorConstant ν b hq * lpNorm u 2 volume := by
  intro F
  let c := Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)
  let a := unitaryAngularFourier (positiveMetricCorrectionCoefficient b)
  let K (x z : Space) := (c : ℂ) * (a z * u (x - z))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hK : Measurable (Function.uncurry K) := by
    exact (measurable_const.mul ((a.continuous.measurable.comp measurable_snd).mul
      (hu.comp (measurable_fst.sub measurable_snd))))
  obtain ⟨_, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift
    (σ := (volume : Measure Space)) (s := id) (K := K) (B := fun z ↦ c * ‖a z‖)
    measurable_id hK (a.continuous.measurable.norm.const_mul c)
    (a.integrable.norm.const_mul c) (fun z ↦ mul_nonneg hc (norm_nonneg _))
    hu hu₂ (fun x z ↦ by
      simp only [K, id_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_assoc, le_refl])
  have he : positiveMetricFourierCorrection b u = (fun x ↦ ∫ z, K x z) - u := by
    funext x
    simp only [positiveMetricFourierCorrection, Pi.sub_apply, K, c, a, integral_const_mul]
  obtain ⟨hRm, hRn⟩ := memLp_weyl_square_remainder hq hν hu hu₂
  have hcorr := (lpNorm_sub_le hm (g := u) (by norm_num)).trans
    (add_le_add hn le_rfl)
  refine ⟨hRm.sub (he.symm ▸ hm.sub hu₂), (lpNorm_sub_le hRm
    (g := positiveMetricFourierCorrection b u) (by norm_num)).trans ?_⟩
  rw [he]
  refine (add_le_add hRn hcorr).trans_eq ?_
  rw [integral_const_mul, positiveMetricErrorConstant]
  dsimp only [c, a]
  ring

/-- On the joint high input the metric error costs one scale times the
spatial energy. This uses the measurable extension of the physical
multiplication correction. -/
theorem memLp_positive_metric_remainder_joint
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [SFinite ν]
    {q : ℝ → Space → Space → ℂ} {u : ℝ × Space → ℂ} {H : ℝ → ℝ}
    {a ε C : ℝ} (b : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hq : ∀ t, WeylAmplitudeBounds (q t) 1)
    (ha : 0 < a) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hH : ∀ᵐ t ∂τ, 0 ≤ H t ∧ H t ≤ ε)
    (hν : Integrable (fun z : Space ↦ (2 * J z) ^ (6 : ℕ)) ν)
    (hbound : ∀ᵐ t ∂τ, positiveMetricErrorConstant ν (b t) (hq t) ≤ C)
    (hu : Measurable u) (hu₂ : MemLp (fun z ↦ J z.2 • u z) 2 (τ.prod volume))
    (hs : ∀ᵐ t ∂τ, ∀ x, H t * J x < a → u (t, x) = 0) :
    let F := fun z : ℝ × Space ↦
      weylPairIntegral ν ν (weylSquareRemainderAmplitude (q z.1)) (fun y ↦ u (z.1, y)) z.2 -
        positiveMetricFourierCorrection (b z.1) (fun y ↦ u (z.1, y)) z.2
    Measurable F →
      MemLp F 2 (τ.prod volume) ∧ lpNorm F 2 (τ.prod volume) ≤
        (C * (ε / a)) * lpNorm (fun z ↦ J z.2 • u z) 2 (τ.prod volume) := by
  intro F hF
  apply memLp_metric_remainder_of_slice_bound (mul_nonneg hC (div_nonneg hε ha.le)) hu₂ hF
  have hi := (memLp_two_iff_integrable_sq_norm hu₂.aestronglyMeasurable).mp hu₂
  filter_upwards [hH, hbound, hs, hi.prod_right_ae] with t ht htC hts htI
  let v := fun x ↦ u (t, x)
  let w := fun x ↦ J x • v x
  have hv : Measurable v := hu.comp (measurable_prodMk_left (x := t))
  have hwm : Measurable w := lipschitzWith_japaneseBracket.continuous.measurable.smul hv
  have hw := (memLp_two_iff_integrable_sq_norm hwm.aestronglyMeasurable).mpr htI
  have hdom (x : Space) : ‖v x‖ ≤ (ε / a) * ‖w x‖ := by
    by_cases hx : H t * J x < a
    · rw [show v x = 0 from hts x hx, norm_zero]
      exact mul_nonneg (div_nonneg hε ha.le) (norm_nonneg _)
    · have hx' : 1 ≤ (ε / a) * J x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha, one_mul]
        exact (le_of_not_gt hx).trans (mul_le_mul_of_nonneg_right ht.2 (japaneseBracket_pos _).le)
      change ‖v x‖ ≤ (ε / a) * ‖J x • v x‖
      rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos _).le, ← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) hx'
  have hdom' (x : Space) : ‖v x‖ ≤ ‖((ε / a) • w) x‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (div_nonneg hε ha.le)] using hdom x
  have hbig := hw.const_smul (ε / a)
  have hv₂ := hbig.mono hv.aestronglyMeasurable (.of_forall hdom')
  have hvn := lpNorm_mono_real hbig.norm hdom'
  rw [lpNorm_norm hbig.aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm,
    Real.norm_of_nonneg (div_nonneg hε ha.le)] at hvn
  obtain ⟨hFm, hFn⟩ := memLp_positive_metric_remainder_of_measurable (b t) (hq t) hν hv hv₂
  exact ⟨hFm, hFn.trans ((mul_le_mul_of_nonneg_right htC lpNorm_nonneg).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hvn hC))⟩

/-- The two terms of the rough second-row remainder agree with the
compact-slice formula, including the sign of the metric correction and
the inverse-square prefactor on the reciprocal error. -/
theorem positiveMetricPotentialError_eq_fourier_slice
    (μ ν : Measure Space) (b : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (q p : Space → Space → ℂ) (H : ℝ) (V : ℂ)
    (u : 𝓢(Space, ℂ)) (x : Space) :
    positiveMetricPotentialError μ ν b q p H V u x =
      weylPairIntegral ν ν (weylSquareRemainderAmplitude q) (unitaryAngularFourier u) x -
        positiveMetricFourierCorrection b (unitaryAngularFourier u) x +
        V • ((H ^ 2)⁻¹ •
          weylPairIntegral μ ν (weylPairRemainderAmplitude p q) (unitaryAngularFourier u)) x := by
  rw [positiveMetricFourierCorrection_eq_slice]
  simp only [positiveMetricPotentialError, Pi.add_apply, Pi.neg_apply, neg_sub, Pi.smul_apply]

end NLW
