module

public import NLW.Radial.JoinedFibreWaveTest
public import NLW.Radial.OuterAverage
public import NLW.Radial.JoinedLocalCoercivity

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Integrated phase flux for the joined wave test

The flux is differentiated in a normed space of functions before taking its
signed Haar mean. No periodicity of individual phase trajectories is needed.
-/

public section

open Function MeasureTheory Set Filter
open scoped InnerProductSpace Topology BigOperators

namespace NLW

private theorem hasDerivAt_continuousMap_of_joint {Θ E : Type*}
    [TopologicalSpace Θ] [CompactSpace Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : ℝ → C(Θ, E)) (hG : Continuous G)
    (hd : ∀ t θ, HasDerivAt (fun s => F s θ) (G t θ) t) (t : ℝ) :
    HasDerivAt F (G t) t := by
  apply hasDerivAt_iff_isLittleO.mpr
  refine Asymptotics.isLittleO_iff.mpr (fun η hη => ?_)
  have hc : ContinuousAt G t := hG.continuousAt
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc η hη
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro θ
  change ‖F s θ - F t θ - (s - t) • G t θ‖ ≤ η * ‖s - t‖
  have hb (x : ℝ) (hx : x ∈ Metric.ball t δ) : ‖G x θ - G t θ‖ ≤ η :=
    (ContinuousMap.norm_coe_le_norm (G x - G t) θ).trans
      (le_of_lt (by rw [← dist_eq_norm]; exact hnear hx))
  have hder (x : ℝ) (_ : x ∈ Metric.ball t δ) :
      HasDerivWithinAt (fun y => F y θ - (y - t) • G t θ)
        (G x θ - G t θ) (Metric.ball t δ) x := by
    exact (((hd x θ).sub (((hasDerivAt_id x).sub_const t).smul_const (G t θ))).congr_deriv
      (by rw [one_smul])).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
    (convex_ball t δ) (Metric.mem_ball_self hδ) hs
  simpa only [sub_self, zero_smul, sub_zero, sub_right_comm] using h

/-- Smooth compact-domain data have the expected directional derivative in
spatial `L²`. Applying a bounded chart map preserves this derivative, with
no derivative of the chart map since it is independent of the phase. -/
theorem hasDerivAt_joinedWaveChartInput {Y H : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : Lp ℂ 2 ν →L[ℝ] H) (f g : ℝ → C(Y, ℂ)) (hg : Continuous g)
    (hf : ∀ t y, HasDerivAt (fun s => f s y) (g t y) t) (t : ℝ) :
    HasDerivAt (fun s => B (ContinuousMap.toLp 2 ν ℝ (f s)))
      (B (ContinuousMap.toLp 2 ν ℝ (g t))) t :=
  (B.comp (ContinuousMap.toLp 2 ν ℝ)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_continuousMap_of_joint f g hg hf t)

/-- Translation of the torus along the direction `Ω` of Section 5.1 preserves normalized Haar
measure. -/
theorem measurePreserving_joinedWavePhaseShift (Ω : ℝ × ℝ) (t : ℝ) :
    MeasurePreserving (fun θ => θ + outerPhaseShift Ω t) outerTorusMeasure outerTorusMeasure :=
  (measurePreserving_add_right (volume : Measure UnitAddCircle) (outerPhaseShift Ω t).1).prod
    (measurePreserving_add_right (volume : Measure UnitAddCircle) (outerPhaseShift Ω t).2)

private theorem outerPhaseShift_add_aux (Ω : ℝ × ℝ) (s t : ℝ) :
    outerPhaseShift Ω (s + t) = outerPhaseShift Ω s + outerPhaseShift Ω t := by
  simp only [outerPhaseShift, mul_add, AddCircle.coe_add, Prod.mk_add_mk]

private theorem continuous_outerPhaseShift_aux (Ω : ℝ × ℝ) : Continuous (outerPhaseShift Ω) :=
  ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)).prodMk
    ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id))

/-- Section 5.3, Lemma 5.5: the translated flux has a strong `L¹` derivative if its directional
derivative on the compact phase torus is continuous. -/
theorem hasDerivAt_joinedWavePhaseFlux_orbit (Ω : ℝ × ℝ) (e d : C(OuterTorus, ℝ))
    (hd : ∀ θ, HasDerivAt (fun t => e (θ + outerPhaseShift Ω t)) (d θ) 0) :
    HasDerivAt (fun t => Lp.compMeasurePreserving _ (measurePreserving_joinedWavePhaseShift Ω t)
      (ContinuousMap.toLp 1 outerTorusMeasure ℝ e)) (ContinuousMap.toLp 1 outerTorusMeasure ℝ d) 0 := by
  let φ := fun (p : ℝ × OuterTorus) => p.2 + outerPhaseShift Ω p.1
  have hφ : Continuous φ := continuous_snd.add ((continuous_outerPhaseShift_aux Ω).comp continuous_fst)
  let F (t : ℝ) : C(OuterTorus, ℝ) := ⟨fun θ => e (φ (t, θ)), (e.continuous.comp hφ).comp
    (continuous_const.prodMk continuous_id)⟩
  let G (t : ℝ) : C(OuterTorus, ℝ) := ⟨fun θ => d (φ (t, θ)), (d.continuous.comp hφ).comp
    (continuous_const.prodMk continuous_id)⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _ (d.continuous.comp hφ)
  have hp (t : ℝ) (θ : OuterTorus) : HasDerivAt (fun s => F s θ) (G t θ) t := by
    have h := HasDerivAt.comp_sub_const t t (by simpa only [sub_self] using hd (φ (t, θ)))
    have ht (s : ℝ) : t + (s - t) = s := by ring
    simpa only [F, G, ContinuousMap.coe_mk, φ, add_assoc, ← outerPhaseShift_add_aux, ht] using h
  have h := (ContinuousMap.toLp 1 outerTorusMeasure ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_continuousMap_of_joint F G hG hp 0)
  have hz : outerPhaseShift Ω 0 = 0 := by
    change outerPhaseShift Ω 0 = (0, 0)
    simp [outerPhaseShift]
  have h0 : G 0 = d := by ext θ; simp [G, φ, hz]
  rw [h0] at h
  have he : (fun t => Lp.compMeasurePreserving _ (measurePreserving_joinedWavePhaseShift Ω t)
      (ContinuousMap.toLp 1 outerTorusMeasure ℝ e)) =
      (ContinuousMap.toLp 1 outerTorusMeasure ℝ) ∘ F := by
    funext t
    apply Lp.ext
    have hm := measurePreserving_joinedWavePhaseShift Ω t
    filter_upwards [Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 1 outerTorusMeasure ℝ e) hm,
      hm.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) outerTorusMeasure e),
      ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) outerTorusMeasure (F t)] with θ h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  rw [he]
  exact h

/-- The phase derivative of a norm-summable harmonic expansion is obtained
by multiplying each harmonic operator by its imaginary phase frequency.
Both summable majorants are independent of the phase. -/
theorem hasDerivAt_joinedWave_harmonicSeries {ι H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (ω : ι → ℝ) (A : ι → H) (hA : Summable fun i => ‖A i‖)
    (hω : Summable fun i => |ω i| * ‖A i‖) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑' i, Complex.exp (↑(ω i * s) * Complex.I) • A i)
      (∑' i, (Complex.exp (↑(ω i * t) * Complex.I) * (↑(ω i) * Complex.I)) • A i) t := by
  refine hasDerivAt_tsum (g := fun i s => Complex.exp (↑(ω i * s) * Complex.I) • A i)
    (g' := fun i s => (Complex.exp (↑(ω i * s) * Complex.I) * (↑(ω i) * Complex.I)) • A i)
    hω (fun i s => ?_) (fun i s => ?_) (y₀ := 0) ?_ t
  · have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).const_mul (ω i))
    simpa only [Function.comp_apply, id_eq, Complex.ofRealCLM_apply, mul_one] using
      (((h.mul_const Complex.I).cexp).smul_const (A i))
  · rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · exact hA.of_norm_bounded (fun i => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])

/-- An inverse-cube bound on the harmonic coefficients is enough for the
operator-norm phase derivative, including the one frequency lost to the
phase differentiation. -/
theorem hasDerivAt_joinedWave_harmonicSeries_of_decay {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (ν : ℝ) (A : {l : ℤ // l ≠ 0} → H) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ l, ‖A l‖ ≤ B / (1 + |(l.1 : ℝ)|) ^ 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑' l, Complex.exp (↑((ν * (l.1 : ℝ)) * s) * Complex.I) • A l)
      (∑' l, (Complex.exp (↑((ν * (l.1 : ℝ)) * t) * Complex.I) *
        (↑(ν * (l.1 : ℝ)) * Complex.I)) • A l) t := by
  let w (l : {l : ℤ // l ≠ 0}) := 1 + |(l.1 : ℝ)|
  have hw (l) : 1 ≤ w l := le_add_of_nonneg_right (abs_nonneg _)
  have hs (b : ℝ) : Summable fun l => b / w l ^ 2 := by
    simpa only [div_eq_mul_inv, one_mul] using (summable_shift_harmonic_inverse_square.mul_left b)
  apply hasDerivAt_joinedWave_harmonicSeries (fun l => ν * (l.1 : ℝ)) A _ _ t
  · refine (hs B).of_nonneg_of_le (fun l => norm_nonneg _) (fun l => (hA l).trans ?_)
    exact div_le_div_of_nonneg_left hB (pow_pos (zero_lt_one.trans_le (hw l)) 2)
      (pow_le_pow_right₀ (hw l) (by decide))
  · refine (hs (|ν| * B)).of_nonneg_of_le (fun l => by positivity) (fun l => ?_)
    have hy : 0 < w l := zero_lt_one.trans_le (hw l)
    have hz : |(l.1 : ℝ)| ≤ w l := le_add_of_nonneg_left zero_le_one
    rw [abs_mul]
    calc
      _ ≤ (|ν| * w l) * (B / w l ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) (hA l) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [hy.ne']

section Charts

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "S" => SchwartzMap Space ℂ
local notation "j" => shellWaveEmbedding

/-- The chart fluxes added with their signs, as a continuous function of phase. -/
noncomputable def joinedWaveChartFlux {ι : Type*} (I : Finset ι)
    (A : ι → C(OuterTorus, Op)) (u : ι → C(OuterTorus, L²)) : C(OuterTorus, ℝ) :=
  ⟨fun θ => ∑ i ∈ I, (⟪u i θ, A i θ (u i θ)⟫_ℂ).re,
    continuous_finsetSum _ fun i _ => Complex.continuous_re.comp
      ((u i).continuous.inner ((A i).continuous.clm_apply (u i).continuous))⟩

/-- The directional flux derivative given by the product rule on each chart. -/
noncomputable def joinedWaveChartFluxJet {ι : Type*} (I : Finset ι)
    (A B : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, L²)) : C(OuterTorus, ℝ) :=
  ⟨fun θ => ∑ i ∈ I, (2 * (⟪v i θ, A i θ (u i θ)⟫_ℂ).re +
      (⟪u i θ, B i θ (u i θ)⟫_ℂ).re),
    continuous_finsetSum _ fun i _ => (continuous_const.mul (Complex.continuous_re.comp
      ((v i).continuous.inner ((A i).continuous.clm_apply (u i).continuous)))).add
      (Complex.continuous_re.comp ((u i).continuous.inner ((B i).continuous.clm_apply (u i).continuous)))⟩

/-- Section 5.3, Lemma 5.5: the strong `L¹` derivative is the sum of the chart product-rule
derivatives, not the sum of their absolute values. -/
theorem hasDerivAt_joinedWaveChartFlux_orbit {ι : Type*} (I : Finset ι)
    (Ω : ℝ × ℝ) (A B : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, L²))
    (hA : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (B i θ) 0)
    (hu : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0)
    (hs : ∀ i ∈ I, ∀ θ x y, ⟪A i θ x, y⟫_ℂ = ⟪x, A i θ y⟫_ℂ) :
    HasDerivAt (fun t => Lp.compMeasurePreserving _ (measurePreserving_joinedWavePhaseShift Ω t)
      (ContinuousMap.toLp 1 outerTorusMeasure ℝ (joinedWaveChartFlux I A u)))
      (ContinuousMap.toLp 1 outerTorusMeasure ℝ (joinedWaveChartFluxJet I A B u v)) 0 := by
  apply hasDerivAt_joinedWavePhaseFlux_orbit
  intro θ
  have hz : θ + outerPhaseShift Ω 0 = θ := by
    rw [show outerPhaseShift Ω 0 = (0 : OuterTorus) by
      change outerPhaseShift Ω 0 = (0, 0); simp [outerPhaseShift], add_zero]
  apply HasDerivAt.fun_sum
  intro i hi
  simpa only [hz] using hasDerivAt_joinedWavePhaseFlux (hA i hi θ) (hu i hi θ)
    (fun x y => by rw [hz]; exact hs i hi θ x y)

private theorem opNorm_le_of_shellWaveEmbedding (T : Op) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z : S, ‖T (j z)‖ ≤ c * ‖j z‖) : ‖T‖ ≤ c := by
  apply T.opNorm_le_bound hc
  have hd : DenseRange j := SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ)
    (μ := volume) ENNReal.ofNat_ne_top
  intro z
  exact hd.induction_on z (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) h

/-- Pass a uniform Taylor remainder on the planar smooth core to an
operator-norm phase derivative. The Taylor bound is needed only in `L²`;
no assertion of norm differentiability of phase translations is used. -/
theorem hasDerivAt_shellWave_of_core_taylor {A : ℝ → Op} {D : Op} {t C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ s in 𝓝 t, ∀ z : S,
      ‖A s (j z) - A t (j z) - (s - t) • D (j z)‖ ≤ C * ‖s - t‖ ^ 2 * ‖j z‖) :
    HasDerivAt A D t := by
  apply hasDerivAt_iff_isLittleO.mpr
  refine Asymptotics.isLittleO_iff.mpr fun η hη => ?_
  have hc : ContinuousAt (fun s : ℝ => C * ‖s - t‖) t := by fun_prop
  have he : ∀ᶠ s in 𝓝 t, C * ‖s - t‖ < η := hc.eventually (gt_mem_nhds (by simpa using hη))
  filter_upwards [h, he] with s hs hsmall
  have hb : ‖A s - A t - (s - t) • D‖ ≤ C * ‖s - t‖ ^ 2 := by
    apply opNorm_le_of_shellWaveEmbedding _ (mul_nonneg hC (sq_nonneg _))
    intro z
    simpa only [sub_apply, smul_apply] using hs z
  refine hb.trans ?_
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)

local notation "End" => Module.End ℂ S
local notation "p" => schwartzWaveSeminorm

/-- Section 5.3, Lemma 5.5: insert the differentiated middle operator between the two radial
momenta. A two-order Taylor estimate for the middle coefficient family gives the derivative of the
bounded sandwich. -/
theorem exists_hasDerivAt_joinedWaveMomentumSandwich (x : Space) (M : ℝ → End)
    (M₁ : End) (A : ℝ → Op) {t b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hM₁ : WaveGain p 2 b M₁) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    (∀ s z, A s (j z) = j ((X * M s * X) z)) →
    (∀ᶠ s in 𝓝 t, WaveGain p 2 (c * ‖s - t‖ ^ 2) (M s - M t - (s - t) • M₁)) →
    ∃ D : Op, HasDerivAt A D t ∧ ‖D‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * b ∧
      (∀ z : S, D (j z) = j ((X * M₁ * X) z)) := by
  dsimp only
  intro hA ht
  obtain ⟨D, hD, hDz⟩ := exists_waveMomentumSandwich_extension x hb hM₁
  refine ⟨D, ?_, hD, hDz⟩
  apply hasDerivAt_shellWave_of_core_taylor (C := (2 * Real.pi * ‖x‖) ^ 2 * c) (by positivity)
  filter_upwards [ht] with s hs
  obtain ⟨R, hR, hRz⟩ := exists_waveMomentumSandwich_extension x (by positivity) hs
  intro z
  rw [hA s, hA t, show D (j z) = j (((SchwartzMap.fourierMultiplierCLM ℂ
    (waveMomentumSymbol x)).toLinearMap * M₁ *
    (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap) z) from hDz z]
  have he : R (j z) = j (((SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap *
      (M s - M t - (s - t) • M₁) *
      (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap) z) := hRz z
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, LinearMap.map_smul_of_tower] at he
  rw [← he]
  exact R.le_of_opNorm_le (hR.trans_eq (by ring)) (j z)

/-- Realize the corrected spatial commutator on the common core. The
negative phase derivative of the sandwich enters with coefficient one. -/
theorem exists_joinedWaveCorrectedCommutator (X M K : End) (D : Op) {δ : ℝ}
    (hδ : 0 ≤ δ) (hK : WaveGain p 0 δ (waveTestCommutator X M K 0)) :
    ∃ F : Op, ‖F + D‖ ≤ δ ∧
      ∀ z : S, F (j z) = j (waveTestCommutator X M K 0 z) - D (j z) := by
  obtain ⟨G, hG, hGz⟩ := exists_wave_l2_extension _ hδ
    (fun z => by simpa only [zero_add] using hK 0 z)
  refine ⟨G - D, ?_, fun z => ?_⟩
  · rwa [sub_add_cancel]
  · rw [sub_apply, show G (j z) = j (waveTestCommutator X M K 0 z) from hGz z]

/-- Section 5.3, Lemma 5.5: transfer a planar cancellation budget to the corrected commutator. The
order-zero gain is spent only on the difference of the two smooth-core expressions; the planar
cancellation itself may involve unbounded summands before they are combined. -/
theorem exists_joinedWaveCorrectedCommutator_of_planar (X M K M₁ G : End)
    (D F₀ W P : Op) {δ r σ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∀ z : S, D (j z) = j ((X * M₁ * X) z))
    (hF₀ : ∀ z : S, F₀ (j z) = j (G z))
    (hg : WaveGain p 0 δ (waveTestCommutator X M K 0 - X * M₁ * X - G))
    (hF : ‖F₀ - ((-2 * σ : ℝ) : ℂ) • (W - P)‖ ≤ r) :
    ∃ F : Op, ‖F - ((-2 * σ : ℝ) : ℂ) • (W - P)‖ ≤ r + δ ∧
      ∀ z : S, F (j z) = j (waveTestCommutator X M K 0 z) - D (j z) := by
  obtain ⟨E, hE, hEz⟩ := exists_wave_l2_extension _ hδ
    (fun z => by simpa only [zero_add] using hg 0 z)
  refine ⟨E + F₀, ?_, fun z => ?_⟩
  · rw [add_sub_assoc]
    exact (norm_add_le _ _).trans ((add_le_add hE hF).trans_eq (add_comm _ _))
  · have he : E (j z) = j ((waveTestCommutator X M K 0 - X * M₁ * X - G) z) := hEz z
    rw [add_apply, he, hF₀, hD]
    simp only [LinearMap.sub_apply, map_sub, sub_add_cancel]

end Charts

/-- Section 5.3, Lemma 5.5: the slow-amplitude and chart terms can be collected without multiplying
the direction-independent cone constant by chart or load-transfer constants. -/
theorem joinedWave_chart_budget_le {ε r δ q b d C R Δ Q D : ℝ} {N : ℕ}
    (σ : ℝ) (hb : 0 ≤ b)
    (hr : r ≤ R * ε ^ (7 / 8 : ℝ)) (hδ : δ ≤ Δ * ε ^ (7 / 8 : ℝ))
    (hq : q ≤ C / Real.sqrt N + Q * ε ^ (7 / 8 : ℝ))
    (hd : d ≤ D * ε ^ (7 / 8 : ℝ)) :
    (r + δ) / 2 + |σ| * q + b * d ≤
      C * |σ| / Real.sqrt N + ((R + Δ) / 2 + |σ| * Q + b * D) * ε ^ (7 / 8 : ℝ) := by
  calc
    _ ≤ (R * ε ^ (7 / 8 : ℝ) + Δ * ε ^ (7 / 8 : ℝ)) / 2 +
        |σ| * (C / Real.sqrt N + Q * ε ^ (7 / 8 : ℝ)) + b * (D * ε ^ (7 / 8 : ℝ)) :=
      add_le_add (add_le_add (div_le_div_of_nonneg_right (add_le_add hr hδ) (by norm_num))
        (mul_le_mul_of_nonneg_left hq (abs_nonneg _))) (mul_le_mul_of_nonneg_left hd hb)
    _ = _ := by ring

/-- Section 5.3, Lemma 5.5: signed integration for complex chart fields. The energy estimate uses
real parts and the derivative of the real flux. -/
theorem abs_re_inner_add_le_of_ae_outerPhase_sub_flux
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (L T WU U : Lp G 2 outerTorusMeasure) {σ c : ℝ}
    (Ω : ℝ × ℝ) (e d : C(OuterTorus, ℝ))
    (hd : ∀ θ, HasDerivAt (fun t => e (θ + outerPhaseShift Ω t)) (d θ) 0)
    (hf : ∀ᵐ θ ∂outerTorusMeasure,
      |(⟪L θ, T θ⟫_ℂ).re + σ * (⟪WU θ, U θ⟫_ℂ).re - d θ / 2| ≤ c * ‖U θ‖ ^ 2) :
    |(⟪L, T⟫_ℂ).re + σ * (⟪WU, U⟫_ℂ).re| ≤ c * ‖U‖ ^ 2 := by
  let instJoinedIntegratedWaveRealInner : InnerProductSpace ℝ G := InnerProductSpace.rclikeToReal ℂ G
  let D := ContinuousMap.toLp 1 outerTorusMeasure ℝ d
  have hD : D =ᵐ[outerTorusMeasure] d := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) _ d
  have h := abs_inner_add_le_of_ae_fiber_sub_phaseFlux L T WU U D _
    (measurePreserving_joinedWavePhaseShift Ω) (ContinuousMap.toLp 1 outerTorusMeasure ℝ e)
    (hasDerivAt_joinedWavePhaseFlux_orbit Ω e d hd) (B := c) (c := σ) (by
      filter_upwards [hD, hf] with θ hθ hfθ
      rw [hθ]
      exact hfθ)
  have hpair (x y : Lp G 2 outerTorusMeasure) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
    rw [L2.inner_def, L2.inner_def]
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) x y)
  rwa [hpair L T, hpair WU U] at h

section Physical

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Shell[" J "]" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))

/-- If the averaged load defect factors through the localized radial input,
the operator-norm bound costs no chart-count factor. -/
theorem sum_norm_sq_joinedWave_load_defect_le {ι : Type*}
    (I : Finset ι) {J : ℝ} (hJ : 0 < J) (y : ι → UnitSphere)
    (χ : ι → UnitSphere × ℝ → ℝ) (hχ : ∀ i, Measurable (χ i))
    (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea J).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (Pi : Shell[J] →L[ℂ] Shell[J]) (hPi : ‖Pi‖ ≤ 1)
    (R : ι → Op) {d : ℝ} (hR : ∀ i ∈ I, ‖R i‖ ≤ d)
    (U : Shell[J]) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hJ (y i)) (χ i) (hχ i) (hχb i)
    ∑ i ∈ I, ‖R i (B i (Pi U))‖ ^ 2 ≤ d ^ 2 * ‖U‖ ^ 2 := by
  intro B
  have hU : ‖Pi U‖ ≤ ‖U‖ := by simpa only [one_mul] using Pi.le_of_opNorm_le hPi U
  calc
    _ ≤ ∑ i ∈ I, d ^ 2 * ‖B i (Pi U)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((R i).le_of_opNorm_le (hR i hi) _) 2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (by simpa only [one_mul] using
        sum_norm_sq_l2ShellWaveChart_le I hJ y χ hχ hχb hk (Pi U) :
        ∑ i ∈ I, ‖B i (Pi U)‖ ^ 2 ≤ ‖Pi U‖ ^ 2).trans
          (pow_le_pow_left₀ (norm_nonneg _) hU 2)

/-- Section 5.3, Lemma 5.5: the corrected physical chart bounds combine with the chart-load defect
and integrate over the phase torus. The two output fields are represented by the compressed chart
operators. -/
theorem abs_re_inner_integrated_physicalShellWave_add_le {ι : Type*}
    (I : Finset ι) {J : ℝ} (hJ : 0 < J) (y : ι → UnitSphere)
    (χ : ι → UnitSphere × ℝ → ℝ) (hχ : ∀ i, Measurable (χ i))
    (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea J).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A W : OuterTorus → ι → Op) (Pi : Shell[J] →L[ℂ] Shell[J])
    (hPi : ∀ v w, ⟪Pi v, w⟫_ℂ = ⟪v, Pi w⟫_ℂ) (hPin : ‖Pi‖ ≤ 1)
    (L T WU U : Lp Shell[J] 2 outerTorusMeasure)
    (v e : OuterTorus → ι → L²) (jet : ι → C(OuterTorus, ℝ))
    {σ b r d : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (Ω : ℝ × ℝ) (flux : C(OuterTorus, ℝ))
    (hflux : ∀ θ, HasDerivAt (fun t => flux (θ + outerPhaseShift Ω t)) (∑ i ∈ I, jet i θ) 0) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hJ (y i)) (χ i) (hχ i) (hχb i)
    (∀ᵐ θ ∂outerTorusMeasure, T θ = Pi (chartOperatorSum I B (A θ) (Pi (U θ))) ∧
      WU θ = Pi (chartOperatorSum I B (W θ) (Pi (U θ)))) →
    (∀ᵐ θ ∂outerTorusMeasure,
      (∀ i ∈ I, ‖A θ i‖ ≤ b) ∧ (∑ i ∈ I, ‖e θ i‖ ^ 2 ≤ d ^ 2 * ‖U θ‖ ^ 2) ∧
      (∀ i ∈ I, B i (Pi (L θ)) = v θ i + e θ i) ∧
      (∀ i ∈ I, |(⟪v θ i, A θ i (B i (Pi (U θ)))⟫_ℂ).re +
        σ * (⟪W θ i (B i (Pi (U θ))), B i (Pi (U θ))⟫_ℂ).re - jet i θ / 2| ≤
        r * ‖B i (Pi (U θ))‖ ^ 2)) →
    |(⟪L, T⟫_ℂ).re + σ * (⟪WU, U⟫_ℂ).re| ≤ (r + b * d) * ‖U‖ ^ 2 := by
  intro B hout hchart
  let D : C(OuterTorus, ℝ) := ⟨fun θ => ∑ i ∈ I, jet i θ,
    continuous_finsetSum _ fun i _ => (jet i).continuous⟩
  apply abs_re_inner_add_le_of_ae_outerPhase_sub_flux L T WU U Ω flux D hflux
  filter_upwards [hout, hchart] with θ hθ hc
  obtain ⟨hA, he, hload, hlocal⟩ := hc
  rw [hθ.1, hθ.2]
  exact abs_re_inner_averaged_physicalShellWave_sub_phaseFlux_le I hJ y χ hχ hχb hk
    (A θ) (W θ) Pi hPi hPin (L θ) (U θ) (v θ) (e θ) (fun i => jet i θ)
    hb hr hd hA he hload hlocal

end Physical

/-- A power-size radial and wave remainder can be absorbed in the budget of (5.40) with the cone
count chosen before the slow constants. -/
theorem eventually_joinedWave_power_budgets (m : ℕ) (Cwave : ℝ) :
    ∃ Nmin : ℕ, 1 ≤ Nmin ∧ ∀ N ≥ Nmin, ∀ (C R Q p : ℝ), 0 < p →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        0 < ε ∧ ε ≤ 1 ∧ 1 ≤ radialCut ε ∧
        outerZeroOrderBudget ε (ε ^ (3 / 64 : ℝ)) (radialCut ε) C Cwave
          (R * ε ^ p) (Q * ε ^ (7 / 8 : ℝ)) m N ≤ 1 / 16 := by
  obtain ⟨Nmin, hmin, hN⟩ := eventually_joined_base_budgets m Cwave
  refine ⟨Nmin, hmin, fun N hNM C R Q p hp => ?_⟩
  have ht (B s : ℝ) (hs : 0 < s) : Tendsto (fun ε : ℝ => B * ε ^ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hs.ne', mul_zero] using
      (((Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul B)
  filter_upwards [hN N hNM C 0 0 1 _ _ zero_lt_one (ht R p hp)
    (ht Q (7 / 8 : ℝ) (by norm_num))] with ε hε
  exact ⟨hε.1, hε.2.1, hε.2.2.1, hε.2.2.2.1⟩

section Native

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Section 5.4, (5.40): transfer the corrected signed phase estimate to an isometrically resolved
native shell, then use its compressed radial average. The fibre input is at the averaged load and
field. In particular this lemma does not assert that zero extension commutes with derivatives. -/
theorem abs_inner_joinedShellAverage_wave_le_of_ae_outerPhase_sub_flux
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (P : Hx →ₗᵢ[ℝ] Lp G 2 outerTorusMeasure) (S₀ W : Hx →L[ℝ] Hx)
    (L U : Hx) {ε C r : ℝ} {j m N : ℕ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hr : 0 ≤ r) (hj : j ≤ m)
    (Ω : ℝ × ℝ) (e d : C(OuterTorus, ℝ))
    (hd : ∀ θ, HasDerivAt (fun t => e (θ + outerPhaseShift Ω t)) (d θ) 0) :
    let avg := joinedShellAverage a b S τ
    (∀ᵐ θ ∂outerTorusMeasure,
      |(⟪P (avg L) θ, P (S₀ (avg U)) θ⟫_ℂ).re + ((j : ℝ) + 1 / 2) *
        (⟪P (W (avg U)) θ, P (avg U) θ⟫_ℂ).re - d θ / 2| ≤
        (C * |(j : ℝ) + 1 / 2| / Real.sqrt N + r) * ‖P (avg U) θ‖ ^ 2) →
    |⟪L, ε • joinedPairingMultiplier avg S₀ U⟫_ℝ +
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W U, U⟫_ℝ| ≤
      ε * (C * (m + 1) / Real.sqrt N + r) * ‖U‖ ^ 2 := by
  intro avg hf
  apply abs_inner_joinedShellAverage_wave_le hε hC hr hj
  have h := abs_re_inner_add_le_of_ae_outerPhase_sub_flux _ _ _ _ Ω e d hd hf
  have hP (u v : Hx) : (⟪P u, P v⟫_ℂ).re = ⟪u, v⟫_ℝ := by
    let instJoinedIntegratedWaveLpRealInner : InnerProductSpace ℝ (Lp G 2 outerTorusMeasure) :=
      InnerProductSpace.rclikeToReal ℂ _
    exact P.inner_map_map u v
  simpa only [hP, P.norm_map] using h

/-- Section 5.4, (5.40), from the phase-resolved wave test. The local strong Green inequality and
the non-wave costs are the inputs of `joined_basic_B_of_integrated_wave_test`; the wave cost is
derived here and uses the same compressed average in the two tests. -/
theorem joined_basic_B_of_phaseResolved_wave_test
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (P : Hx →ₗᵢ[ℝ] Lp G 2 outerTorusMeasure) (S₀ W : Hx →L[ℝ] Hx)
    {U V F MV X L R Q J E hx : Hx}
    {ε lam K B C Cwave rRadial rWave A Ib pb Cb Sb : ℝ} {j m N : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hr : 0 ≤ rRadial) (hrw : 0 ≤ rWave) (hj : j ≤ m)
    (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb) (hSb : 0 ≤ Sb)
    (hF : ‖F‖ ≤ (4 * K / ε) * ‖U‖) (hM : ‖MV‖ ≤ 5 * lam * ‖V‖)
    (hX : X = L + R + (-(ε * B)) • U) (heq : hx = X + (Q + J) + E)
    (hbase : ⟪X, U + (MV + (ε * lam) • F)⟫_ℝ - pb ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
      (lam / K / 5) * ‖V‖ ^ 2 + (lam / 8) * A ^ 2))
    (hEta : |⟪Q, MV⟫_ℝ| ≤ C * ε * lam * ‖U‖ ^ 2 + C * ε * (ε * lam / K) * ‖U‖ * ‖V‖)
    (hMass : |⟪Q, (ε * lam) • F⟫_ℝ| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2)
    (hJ : |⟪J, MV + (ε * lam) • F⟫_ℝ| ≤
      C * ε * lam * ‖U‖ * ‖V‖ + C * ε ^ 2 * lam * ‖U‖ * ‖F‖)
    (hDamp : |B| * ‖S₀‖ ≤ C)
    (hbudget : outerZeroOrderBudget ε lam K C Cwave rRadial rWave m N ≤ 1 / 16)
    (Ω : ℝ × ℝ) (e d : C(OuterTorus, ℝ))
    (hd : ∀ θ, HasDerivAt (fun t => e (θ + outerPhaseShift Ω t)) (d θ) 0) :
    let avg := joinedShellAverage a b S τ
    let T := ε • joinedPairingMultiplier avg S₀ U
    let WU := joinedPairingMultiplier avg W U
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2)
    let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
    (∀ᵐ θ ∂outerTorusMeasure,
      |(⟪P (avg L) θ, P (S₀ (avg U)) θ⟫_ℂ).re + ((j : ℝ) + 1 / 2) *
        (⟪P (W (avg U)) θ, P (avg U) θ⟫_ℂ).re - d θ / 2| ≤
        (Cwave * |(j : ℝ) + 1 / 2| / Real.sqrt N + rWave) * ‖P (avg U) θ‖ ^ 2) →
    (|⟪Q + J, U⟫_ℝ - ε * ((j : ℝ) + 1 / 2) * ⟪WU, U⟫_ℝ| ≤ ε * rRadial * ‖U‖ ^ 2) →
    (|⟪R + (Q + J), T⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2) →
    (|⟪E, U + (MV + (ε * lam) • F) + T⟫_ℝ| ≤ E₀ / 32) →
    (|pb| ≤ Cb * Sb * ℬ) →
    ε * ℬ ≤ ((1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖) * ‖hx‖ + Cb * Sb) / (1 / 32) := by
  intro avg T WU E₀ ℬ hf hRad hDiv hErr hBall
  have hw := abs_inner_joinedShellAverage_wave_le_of_ae_outerPhase_sub_flux (τ := τ)
    P S₀ W L U hε.le hCwave hrw hj Ω e d hd hf
  exact joined_basic_B_of_integrated_wave_test (τ := τ) S₀ W
    hε hε₁ hlam hK hC hCwave hr hrw hIb hCb hSb hF hM hX heq hbase hEta hMass hJ
    hDamp hbudget hw hRad hDiv hErr hBall

end Native

end NLW

