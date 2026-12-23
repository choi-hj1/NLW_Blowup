module

public import NLW.Scalar.HighQuadraticTransport
public import NLW.Scalar.HighSignedReconstruction
public import NLW.Scalar.HighGraphTransportLimit
import NLW.Scalar.LowWeylDiagonal
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fourier amplitudes for the high Riccati tests

The compact spatial perturbation and spatially constant exterior are
represented with a common shift measure. The forcing cutoff is inserted
on the output side of the midpoint quantization.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The physical Riccati test with the metric correction glued across the
relative magnitudes eight and nine. Here `k = H * λ` and `k / N = l`. -/
@[expose] noncomputable def highRiccatiTest (other : Bool) (a : ℝ) (V : ℂ → ℂ)
    (N θ k Q : ℝ) : Mat :=
  Q • highQuadraticMetric other
    (wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ) (k / N)

/-- The combined physical fast error, formed before spatial Fourier transformation. -/
@[expose] noncomputable def highRiccatiFastDefect (other : Bool) (a : ℝ)
    (V : ℂ → ℂ) (H θ k Q : ℝ) : Mat :=
  Q • (H⁻¹ • riccatiFrozenMetricError other a V k θ)

/-- The compactified metric test at the infinite radius uses the coordinate projection. -/
@[expose] noncomputable def highRiccatiTestAtInfinity (other : Bool) (Q : ℝ) : Mat :=
  Q • riccatiSignMetric other 0

/-- On the support of the high test the gluing leaves the Riccati matrix unchanged. -/
theorem high_riccati_test_eq_on_high_support
    (other : Bool) (a : ℝ) (V : ℂ → ℂ) (N θ k Q : ℝ)
    (hN : 0 < N) (hk : 10 * N < k) :
    highRiccatiTest other a V N θ k Q =
      Q • riccatiSignMetric other
        (wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ) := by
  rw [highRiccatiTest, high_quadratic_metric_eq_sign]
  exact (le_div_iff₀ hN).2 (by linarith)

/-- A Fourier amplitude for one entry of a matrix symbol with a spatially
constant exterior. The zero shift carries the exterior entry. -/
@[expose] noncomputable def highRiccatiShiftAmplitude
    (f : Space → Space → Mat) (p : Space → Mat) (i j : Fin 2) (z ξ : Space) : ℂ :=
  highSignedShiftAmplitude (fun η ↦ p η i j)
    (fun y η ↦ f y η i j - p η i j) z ξ

/-- Radian Weyl synthesis recovers the full physical entry from its compact
spatial perturbation and exterior atom. -/
theorem weylShiftSymbol_highRiccatiShiftAmplitude
    (f : Space → Space → Mat) (p : Space → Mat) (i j : Fin 2) (y ξ : Space)
    (hd : ContDiff ℝ 8 (fun x ↦ f x ξ i j - p ξ i j))
    (hs : HasCompactSupport (fun x ↦ f x ξ i j - p ξ i j)) :
    Integrable (fun z ↦ highRiccatiShiftAmplitude f p i j z ξ) highSignedShiftMeasure ∧
    weylShiftSymbol highSignedShiftMeasure (highRiccatiShiftAmplitude f p i j) y ξ =
      f y ξ i j := by
  obtain ⟨hi, he⟩ := weylShiftSymbol_highSignedShiftAmplitude
    (a := fun y η ↦ f y η i j - p η i j) (fun η ↦ p η i j) y ξ hd hs
  exact ⟨hi, he.trans (by abel)⟩

/-- At zero shift the amplitude is exactly the exterior entry. -/
theorem high_riccati_shift_amplitude_zero
    (f : Space → Space → Mat) (p : Space → Mat) (i j : Fin 2) (ξ : Space) :
    highRiccatiShiftAmplitude f p i j 0 ξ = p ξ i j := by
  simp [highRiccatiShiftAmplitude, highSignedShiftAmplitude, signedAtomShiftAmplitude,
    japaneseBracket]

/-- If the entry and its exterior vanish at a covector, so does the Fourier
amplitude at every shift. -/
theorem high_riccati_shift_amplitude_eq_zero
    {f : Space → Space → Mat} {p : Space → Mat} {i j : Fin 2} {ξ : Space}
    (hf : ∀ y, f y ξ i j = 0) (hp : p ξ i j = 0) (z : Space) :
    highRiccatiShiftAmplitude f p i j z ξ = 0 := by
  by_cases hz : z = 0
  · rw [hz, high_riccati_shift_amplitude_zero, hp]
  · simp [highRiccatiShiftAmplitude, highSignedShiftAmplitude, signedAtomShiftAmplitude,
      hz, windowSpatialFourier, Real.fourier_eq', hf, hp]

/-- An upper metric comparison converts the high support condition into a
fixed margin for the scaled Euclidean midpoint covector. -/
theorem high_riccati_midpoint_margin {b D H N lam : ℝ} {ξ : Space}
    (hD : 0 < D) (hH : 0 ≤ H) (hlam : lam ≤ D * japaneseBracket ξ)
    (hN : D * (b + 2) ≤ 10 * N) (hk : 10 * N < H * lam) :
    b + 2 ≤ H * japaneseBracket ξ := by
  have h := mul_le_mul_of_nonneg_left hlam hH
  exact (mul_le_mul_iff_right₀ hD).mp (by nlinarith only [hk, hN, h])

/-- The fixed cutoff retains the output above the scaled Euclidean bracket
threshold. -/
@[expose] noncomputable def highRiccatiForcingCutoff (b : ℝ) (H : ℝ → ℝ)
    (x : ℝ × Space) : ℝ :=
  Real.smoothTransition (H x.1 * japaneseBracket x.2 - b)

private theorem measurable_highRiccatiForcingCutoff {b : ℝ} {H : ℝ → ℝ}
    (hH : Measurable H) : Measurable (highRiccatiForcingCutoff b H) :=
  Real.smoothTransition.continuous.measurable.comp
    (((hH.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)).sub_const b)

/-- The discarded output costs one power of the carrier scale, using only the
first shift moment and the fixed support margin. -/
theorem memLp_high_riccati_discarded_output
    {τ : Measure ℝ} {ν : Measure Space} [SFinite τ] [SFinite ν]
    {q : ℝ × Space × Space → ℂ} {u : ℝ × Space → ℂ}
    {A : Space → ℝ} {H : ℝ → ℝ} {b h : ℝ}
    (hh : 0 ≤ h) (hH : ∀ t, 0 ≤ H t ∧ H t ≤ h)
    (hs : ∀ t z ξ, q (t, z, ξ) ≠ 0 → b + 2 ≤ H t * japaneseBracket ξ)
    (hHmeas : Measurable H) (hqm : Measurable q) (hum : Measurable u)
    (hu : MemLp u 2 (τ.prod volume))
    (hA₀ : ∀ z, 0 ≤ A z) (hA : ∀ t z ξ, ‖q (t, z, ξ)‖ ≤ A z)
    (hAm : Measurable A) (hi : Integrable (fun z ↦ A z * ‖z‖) ν) :
    let R := fun x ↦ ((1 - highRiccatiForcingCutoff b H x : ℝ) : ℂ) *
      timeWeylShiftIntegral ν q u x
    MemLp R 2 (τ.prod volume) ∧ lpNorm R 2 (τ.prod volume) ≤
      (h / 2 * ∫ z, A z * ‖z‖ ∂ν) * lpNorm u 2 (τ.prod volume) := by
  let ℓ (x : ℝ × Space) : ℂ := ((1 - highRiccatiForcingCutoff b H x : ℝ) : ℂ)
  have hℓ : ∀ t x, ℓ (t, x) ≠ 0 → H t * japaneseBracket x ≤ b + 1 := by
    intro t x hx
    by_contra! hlt
    have hp : 1 ≤ H t * japaneseBracket x - b := by linarith
    exact hx (by simp only [ℓ, highRiccatiForcingCutoff, Real.smoothTransition.one_of_one_le hp,
      sub_self, Complex.ofReal_zero])
  have hℓm : Measurable ℓ :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.sub (measurable_highRiccatiForcingCutoff (b := b) hHmeas))
  have hℓb (t : ℝ) (x : Space) : ‖ℓ (t, x)‖ ≤ 1 := by
    dsimp only [ℓ, highRiccatiForcingCutoff]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact sub_le_self _ (Real.smoothTransition.nonneg _)
  have he : b + 2 - (b + 1) = 1 := by ring
  simpa only [he, mul_one] using memLp_low_weyl_separated_cutoff
    (by linarith : b + 1 < b + 2) hh hH (fun _ ↦ lipschitzWith_japaneseBracket)
    hℓ hs hℓm hqm hum hu hℓb hA₀ hA hAm hi

/-- Transfer the high cutoff to the forcing in the integrated pairing. The
localized forcing bound enters multiplied by the order-zero test norm. -/
theorem norm_integral_high_riccati_forcing_le
    {τ : Measure ℝ} {ν : Measure Space} [SFinite τ] [SFinite ν]
    {q : ℝ × Space × Space → ℂ} {u F : ℝ × Space → ℂ}
    {A : Space → ℝ} {H : ℝ → ℝ} {b h E : ℝ}
    (hh : 0 ≤ h) (hH : ∀ t, 0 ≤ H t ∧ H t ≤ h)
    (hs : ∀ t z ξ, q (t, z, ξ) ≠ 0 → b + 2 ≤ H t * japaneseBracket ξ)
    (hHmeas : Measurable H) (hqm : Measurable q) (hum : Measurable u)
    (hu : MemLp u 2 (τ.prod volume)) (hF : MemLp F 2 (τ.prod volume))
    (hA₀ : ∀ z, 0 ≤ A z) (hA : ∀ t z ξ, ‖q (t, z, ξ)‖ ≤ A z)
    (hAm : Measurable A) (hi₀ : Integrable A ν) (hi₁ : Integrable (fun z ↦ A z * ‖z‖) ν)
    (hFE : lpNorm (fun x ↦ (highRiccatiForcingCutoff b H x : ℂ) * F x)
      2 (τ.prod volume) ≤ E) :
    ‖∫ x, F x * conj (timeWeylShiftIntegral ν q u x) ∂(τ.prod volume)‖ ≤
      E * ((∫ z, A z ∂ν) * lpNorm u 2 (τ.prod volume)) +
        lpNorm F 2 (τ.prod volume) *
          ((h / 2 * ∫ z, A z * ‖z‖ ∂ν) * lpNorm u 2 (τ.prod volume)) := by
  have hAc : 0 ≤ ∫ z, A z ∂ν := integral_nonneg hA₀
  have hAi : ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ x, ‖q (t, z, x)‖ ≤
      A z * japaneseBracket x ^ (0 : ℝ) :=
    .of_forall fun t ↦ .of_forall fun z x ↦ by simpa only [Real.rpow_zero, mul_one] using hA t z x
  have hw := memLp_timeWeylShiftIntegral 0 0 hqm hum hAi
    (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using hi₀)
    hAc (by simp) (by simpa only [spatialFourierWeight_zero] using hu)
  simp only [sub_self, spatialFourierWeight_zero] at hw
  obtain ⟨hr, hrb⟩ := memLp_high_riccati_discarded_output hh hH hs hHmeas hqm hum hu hA₀ hA hAm hi₁
  have hm : MemLp (fun x ↦ (highRiccatiForcingCutoff b H x : ℂ) * F x) 2
      (τ.prod volume) := by
    apply hF.mono ((Complex.continuous_ofReal.measurable.comp
      (measurable_highRiccatiForcingCutoff (b := b) hHmeas)).aestronglyMeasurable.mul
      hF.aestronglyMeasurable)
    refine .of_forall fun x ↦ ?_
    change ‖(highRiccatiForcingCutoff b H x : ℂ) * F x‖ ≤ ‖F x‖
    rw [highRiccatiForcingCutoff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  exact (norm_integral_high_quadratic_forcing_le hF hw.1 hm hr).trans
    (add_le_add (mul_le_mul hFE hw.2 lpNorm_nonneg (lpNorm_nonneg.trans hFE))
      (mul_le_mul_of_nonneg_left hrb lpNorm_nonneg))

section LogarithmicJets

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exponential chart turns the scale derivative `k ∂ₖ` into an ordinary
derivative at every order on the domain of the profile. -/
theorem iteratedDeriv_comp_exp_eq_iteratedLogDeriv {f : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) {t : ℝ}
    (ht : Real.exp t ∈ s) :
    iteratedDeriv n (f ∘ Real.exp) t = iteratedLogDeriv n f (Real.exp t) := by
  induction n generalizing t with
  | zero => rw [iteratedDeriv_zero, iteratedLogDeriv_zero]; rfl
  | succ n ih =>
    have he : iteratedDeriv n (f ∘ Real.exp) =ᶠ[𝓝 t]
        iteratedLogDeriv n f ∘ Real.exp := by
      filter_upwards [Real.continuous_exp.continuousAt.preimage_mem_nhds (hs.mem_nhds ht)]
        with u hu using ih hu
    have hd := (contDiffOn_iteratedLogDeriv hs hf n (Real.exp t) ht).contDiffAt (hs.mem_nhds ht)
    rw [iteratedDeriv_succ, he.deriv_eq, iteratedLogDeriv_succ]
    exact ((hd.differentiableAt (by simp)).hasDerivAt.scomp t (Real.hasDerivAt_exp t)).deriv

/-- Local chain-rule bound for logarithmic profile jets. It uses ordinary
jets of the logarithm of the normalized metric length. -/
theorem norm_iteratedFDeriv_log_profile_comp_le {f : ℝ → E} {g : X → ℝ}
    {s : Set ℝ} {x : X} {n : ℕ} {C D : ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g x)
    (hx : Real.exp (g x) ∈ s)
    (hC : ∀ i ≤ n, ‖iteratedLogDeriv i f (Real.exp (g x))‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f (Real.exp (g y))) x‖ ≤ (n.factorial : ℝ) * C * D ^ n := by
  let t := Real.exp ⁻¹' s
  have ht : IsOpen t := hs.preimage Real.continuous_exp
  have hfg : ContDiffOn ℝ ∞ (f ∘ Real.exp) t :=
    hf.comp Real.contDiff_exp.contDiffOn (fun _ hy ↦ hy)
  obtain ⟨U, hU, hxU, hgu⟩ := hg.contDiffOn' (show (n : ℕ∞ω) ≤ ∞ by simp) (by simp)
  have hgu' : ContDiffOn ℝ n g U :=
    hgu.mono (fun y hy ↦ ⟨mem_insert_of_mem _ (mem_univ y), hy⟩)
  let W := U ∩ (g ⁻¹' t)
  have hW : IsOpen W := hgu'.continuousOn.isOpen_inter_preimage hU ht
  have hxW : x ∈ W := ⟨hxU, hx⟩
  have hcomp : ContDiffAt ℝ n ((f ∘ Real.exp) ∘ g) x :=
    (((hfg (g x) hx).contDiffAt (ht.mem_nhds hx)).comp x hg).of_le (by simp)
  change ‖iteratedFDeriv ℝ n ((f ∘ Real.exp) ∘ g) x‖ ≤ _
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hW.uniqueDiffOn hcomp hxW]
  exact norm_iteratedFDerivWithin_comp_le (hfg.of_le (show (n : ℕ∞ω) ≤ ∞ by simp))
      (hgu'.mono (show W ⊆ U from inter_subset_left)) le_rfl
      ht.uniqueDiffOn hW.uniqueDiffOn (fun _ hy ↦ hy.2) hxW
      (fun i hi ↦ by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv ht.uniqueDiffOn
            (((hfg (g x) hx).contDiffAt (ht.mem_nhds hx)).of_le (by simp)) hx,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          iteratedDeriv_comp_exp_eq_iteratedLogDeriv hs hf i hx]
        exact hC i hi)
      (fun i hi₁ hi₂ ↦ by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hW.uniqueDiffOn (hg.of_le (show (i : ℕ∞ω) ≤ ∞ by simp)) hxW]
        exact hD i hi₁ hi₂)

end LogarithmicJets

/-- Bounds on the unit-frequency chart regain one inverse reference frequency
per covector slot. The phase and spatial directions keep their original norms. -/
theorem norm_high_riccati_mixed_jet_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : TorusRayPhase E → Mat} {R L : ℝ}
    {z : TorusRayPhase E} {j : ℕ} (hR : 0 < R)
    (hF : ContDiffAt ℝ j F (torusRayFiberScale R z))
    (hL : ‖iteratedFDeriv ℝ j (F ∘ torusRayFiberScale R) z‖ ≤ L)
    (w : Fin j → TorusRayPhase E) (fiber : Fin j → Bool)
    (hw : ∀ i, if fiber i then (w i).1 = 0 ∧ (w i).2.1 = 0 else (w i).2.2 = 0) :
    ‖iteratedFDeriv ℝ j F (torusRayFiberScale R z) w‖ ≤
      (∏ i, if fiber i then R⁻¹ else 1) * (L * ∏ i, ‖w i‖) := by
  classical
  let c : ℝ := ∏ i : Fin j, if fiber i then R else 1
  have hc : 0 < c := Finset.prod_pos fun i _ ↦ by split <;> positivity
  have hc' : c⁻¹ = ∏ i : Fin j, if fiber i then R⁻¹ else 1 := by
    rw [show c = ∏ i : Fin j, if fiber i then R else 1 from rfl, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp_all
  have h := ((iteratedFDeriv ℝ j (F ∘ torusRayFiberScale R) z).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hL (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  rw [high_graph_iteratedFDeriv_mixed_weight hF w fiber hw] at h
  change ‖c • iteratedFDeriv ℝ j F (torusRayFiberScale R z) w‖ ≤ _ at h
  rw [norm_smul, Real.norm_of_nonneg hc.le] at h
  rw [← hc', ← div_eq_inv_mul]
  exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using h)

/-- The real-frequency test in reciprocal relative magnitude, with its value
at zero given by the limiting coordinate projection. -/
@[expose] noncomputable def highRiccatiReciprocalTest (other : Bool) (a : ℝ)
    (V : ℂ → ℂ) (N θ : ℝ) (Q : ℝ → ℝ) (r : ℝ) : Mat :=
  if r = 0 then highRiccatiTestAtInfinity other (Q 0)
  else highRiccatiTest other a V N θ (N / r) (Q r)

/-- The high test has the asserted right limit at the infinite radius. -/
theorem tendsto_highRiccatiReciprocalTest
    {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (other : Bool) {N : ℝ} (hN : 0 < N) (θ : ℝ) {Q : ℝ → ℝ}
    (hQ : ContinuousWithinAt Q (Ioi 0) 0) :
    Tendsto (highRiccatiReciprocalTest other a V N θ Q) (𝓝[>] 0)
      (𝓝 (highRiccatiTestAtInfinity other (Q 0))) := by
  let g (r : ℝ) := wienerEval (riccatiSolution a (stripFourierCoeff V) (N / r)) θ
  let P := riccatiSignMetric other 0
  have htop : Tendsto (fun r : ℝ ↦ N / r) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hN
  obtain ⟨C, _, hC⟩ :=
    exists_norm_iteratedLogDeriv_riccati_solution_metric_sub_zero_le ha
      (summable_weighted_stripFourierCoeff ha hV hper) 0
  have hzero : Tendsto (fun r ↦ riccatiSignMetric other (g r) - P) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun r ↦ C * ((N / r)⁻¹) ^ (2 : ℕ))
    · filter_upwards [htop.eventually_gt_atTop (max 1 (4 * Real.sqrt (wienerNorm a
        (stripFourierCoeff V))))] with r hr
      have hb := hC θ (N / r) hr
      rw [inv_pow, ← div_eq_mul_inv]
      cases other
      · exact hb.1
      · exact hb.2
    · simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), mul_zero] using
        ((tendsto_inv_atTop_zero.comp htop).pow 2).const_mul C
  have hmetric : Tendsto (fun r ↦ riccatiSignMetric other (g r)) (𝓝[>] 0) (𝓝 P) := by
    simpa only [sub_add_cancel, zero_add] using hzero.add (tendsto_const_nhds (x := P))
  apply (hQ.tendsto.smul hmetric).congr'
  filter_upwards [self_mem_nhdsWithin, htop.eventually_gt_atTop (10 * N)] with r hr hk
  rw [highRiccatiReciprocalTest, ite_eq_right (mem_Ioi.mp hr).ne',
    high_riccati_test_eq_on_high_support other a V N θ (N / r) (Q r) hN hk]

/-- The first shift moment is finite for the same measure that carries the
Riccati amplitudes and their exterior atoms. -/
theorem integrable_norm_highSignedShiftMeasure :
    Integrable (fun z : Space ↦ ‖z‖) highSignedShiftMeasure := by
  apply integrable_highSignedShiftMeasure_moment.mono'
    continuous_norm.aestronglyMeasurable
  refine .of_forall fun z ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hJ := one_le_japaneseBracket z
  have hJ₂ : 1 ≤ 2 * japaneseBracket z := by linarith
  exact (norm_le_japaneseBracket z).trans ((by linarith : japaneseBracket z ≤
    2 * japaneseBracket z).trans (by
    rw [weylPairMoment]
    nth_rw 1 [← Real.rpow_one (2 * japaneseBracket z)]
    exact Real.rpow_le_rpow_of_exponent_le hJ₂ (by norm_num)))

/-- Uniform mixed spatial and covector bounds on a compact perturbation and
its exterior pass to the physical Riccati amplitude. A common small factor
in the physical estimates stays linear in all three Weyl coefficients. -/
theorem exists_high_riccati_shift_amplitude_bounds {K : Set Space} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Space → Space → Mat} {p : Space → Mat} {L : ℝ} (i j : Fin 2),
      0 ≤ L →
      (let a : Space → Space → ℂ := fun y ξ ↦ f y ξ i j - p ξ i j
       ContDiff ℝ ∞ (Function.uncurry a) ∧
       (∀ ξ, tsupport (fun y ↦ a y ξ) ⊆ K) ∧
       (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ a x ξ) y‖ ≤ L) ∧
       (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (a x) ξ) y‖ ≤
         L * japaneseBracket ξ ^ (-1 : ℝ)) ∧
       (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (a x)) ξ) y‖ ≤
         L * japaneseBracket ξ ^ (-2 : ℝ))) →
      (let e : Space → ℂ := fun ξ ↦ p ξ i j
       ContDiff ℝ 2 e ∧ (∀ ξ, ‖e ξ‖ ≤ L) ∧
       (∀ ξ, ‖fderiv ℝ e ξ‖ ≤ L * japaneseBracket ξ ^ (-1 : ℝ)) ∧
       (∀ ξ, ‖fderiv ℝ (fderiv ℝ e) ξ‖ ≤ L * japaneseBracket ξ ^ (-2 : ℝ))) →
      ∃ B : WeylAmplitudeBounds (highRiccatiShiftAmplitude f p i j) 0,
        B.C₀ = C * L ∧ B.C₁ = C * L ∧ B.C₂ = C * L := by
  obtain ⟨C, hC, hB⟩ := exists_highSignedShiftAmplitude_bounds hK
  refine ⟨C, hC, ?_⟩
  intro f p L i j hL hcompact hexterior
  obtain ⟨hd, hs, h₀, h₁, h₂⟩ := hcompact
  obtain ⟨he, he₀, he₁, he₂⟩ := hexterior
  exact hB (j := 0) hL hd hs
    (by simpa only [Real.rpow_zero, mul_one] using h₀)
    (by simpa only [zero_sub] using h₁) (by simpa only [zero_sub] using h₂) he
    (by simpa only [Real.rpow_zero, mul_one] using he₀)
    (by simpa only [zero_sub] using he₁) (by simpa only [zero_sub] using he₂)

private theorem norm_riccati_branch_le_half {a : ℝ} {V : ℤ → ℂ}
    (ha : 0 < a) (hV : WienerSummable a V) {k : ℝ}
    (hk : max 1 (4 * Real.sqrt (wienerNorm a V)) < k) (θ : ℝ) :
    ‖wienerEval (riccatiSolution a V k) θ‖ ≤ 1 / 2 := by
  have hv := riccatiSolutionValid_of_sqrt_threshold ha.le hV hk
  calc
    _ ≤ wienerNorm a (riccatiSolution a V k) :=
      norm_wienerEval_le ha.le (riccatiSolution_spec hv).1 θ
    _ ≤ 4 * wienerNorm a V / k ^ 2 := wienerNorm_riccatiSolution_le a V k
    _ ≤ 1 / 2 := (div_le_iff₀ (pow_pos hv.2.2.1 2)).2 (by linarith only [hv.2.2.2])

private theorem contDiffOn_riccati_gap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {g : X → ℂ} (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x ↦ 1 - ‖g x‖ ^ 2) s := by
  have hs : (fun x ↦ ‖g x‖ ^ 2) = fun x ↦ inner ℝ (g x) (g x) :=
    funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
  rw [show (fun x ↦ 1 - ‖g x‖ ^ 2) = (fun _ ↦ (1 : ℝ)) -
      (fun x ↦ ‖g x‖ ^ 2) from rfl, hs]
  exact contDiffOn_const.sub (hg.inner ℝ hg)

/-- At a fixed angle the actual Riccati metric is smooth above the explicit
contraction threshold. -/
theorem contDiffOn_high_riccati_metric {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (other : Bool) (θ : ℝ) :
    ContDiffOn ℝ ∞ (fun k ↦ riccatiSignMetric other
      (wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ))
      (Ioi (max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))))) := by
  let s := Ioi (max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))))
  let g (k : ℝ) := wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ
  have hsum := summable_weighted_stripFourierCoeff ha hV hper
  have hg : ContDiffOn ℝ ∞ g s := by
    simpa only [iteratedDeriv_zero] using contDiffOn_iteratedDeriv_wienerEval_riccatiSolution ha hsum 0 θ
  have hconj : ContDiffOn ℝ ∞ (fun k ↦ conj (g k)) s :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hg
  have hne k (hk : k ∈ s) : 1 - ‖g k‖ ^ 2 ≠ 0 := by
    have h := norm_riccati_branch_le_half ha hsum hk θ
    exact (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).2 (by linarith))).ne'
  have hi := (contDiffOn_riccati_gap hg).inv hne
  have hm : ContDiffOn ℝ ∞ (fun k ↦ riccatiMetric (g k)) s := by
    unfold riccatiMetric
    refine hi.smul (contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_)
    fin_cases i <;> fin_cases j
    · exact contDiffOn_const
    · exact hconj.neg
    · exact hg.neg
    · exact hg.mul hconj
  cases other
  · exact hm
  · exact hm.sub contDiffOn_const

/-- The exact combined fast profile is smooth in the scale on the contraction
region, by its differential identity with the analytic angle residual. -/
theorem contDiffOn_high_riccati_fast_profile {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) (other : Bool) (H θ : ℝ) :
    ContDiffOn ℝ ∞ (fun k ↦ H⁻¹ • riccatiFrozenMetricError other a V k θ)
      (Ioi (max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))))) := by
  let s := Ioi (max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))))
  let g (k : ℝ) := wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ
  let r (k : ℝ) := riccatiAnalyticAngleResidual a V k θ
  have hsum := summable_weighted_stripFourierCoeff ha hV hper
  have hg : ContDiffOn ℝ ∞ g s := by
    simpa only [iteratedDeriv_zero] using contDiffOn_iteratedDeriv_wienerEval_riccatiSolution ha hsum 0 θ
  have hr : ContDiffOn ℝ ∞ r s :=
    (contDiffOn_and_exists_norm_iteratedLogDeriv_riccatiAnalyticAngleResidual_le ha hV hper hreal).1 θ
  have hgc : ContDiffOn ℝ ∞ (fun k ↦ conj (g k)) s :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hg
  have hrc : ContDiffOn ℝ ∞ (fun k ↦ conj (r k)) s :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hr
  have hne k (hk : k ∈ s) : 1 - ‖g k‖ ^ 2 ≠ 0 := by
    have h := norm_riccati_branch_le_half ha hsum hk θ
    exact (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).2 (by linarith))).ne'
  have hd := contDiffOn_riccati_gap hg
  have hcoef := (contDiffOn_const (c := (2 : ℝ))).mul
    (Complex.reCLM.contDiff.comp_contDiffOn (hgc.mul hr)) |>.div (hd.pow 2)
      (fun k hk ↦ pow_ne_zero _ (hne k hk))
  have hA : ContDiffOn ℝ ∞ (fun k ↦ (!![0, -conj (r k); -r k,
      r k * conj (g k) + g k * conj (r k)] : Mat)) s := by
    refine contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact contDiffOn_const
    · exact hrc.neg
    · exact hr.neg
    · exact (hr.mul hgc).add (hg.mul hrc)
  have hB : ContDiffOn ℝ ∞ (fun k ↦ (!![1, -conj (g k); -g k, g k * conj (g k)] : Mat)) s := by
    refine contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact contDiffOn_const
    · exact hgc.neg
    · exact hg.neg
    · exact hg.mul hgc
  refine ((contDiffOn_const (c := H⁻¹)).smul (((hd.inv hne).smul hA).add (hcoef.smul hB))).congr ?_
  intro k hk
  rw [riccati_frozen_metric_error_eq_differential ha
    (riccatiSolutionValid_of_sqrt_threshold ha.le hsum hk)]
  rfl

/-- Uniform bounds for a finite list of orders can be chosen with one
constant. The constants in the individual derivative estimates may vary. -/
private theorem exists_uniform_finite_jet_constant (m : ℕ) {ι : Type*}
    {v : ℕ → ι → ℝ} {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : ∀ j, ∃ C ≥ (0 : ℝ), ∀ x, v j x ≤ C * w x) :
    ∃ C ≥ (0 : ℝ), ∀ j ≤ m, ∀ x, v j x ≤ C * w x := by
  classical
  choose c hc hb using h
  refine ⟨∑ j ∈ Finset.range (m + 1), c j, Finset.sum_nonneg (fun j _ ↦ hc j), ?_⟩
  intro j hj x
  exact (hb j x).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := c) (fun l _ ↦ hc l)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) (hw x))

private theorem norm_iteratedFDeriv_smul_le_at
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : X → ℝ} {f : X → E} {x : X}
    (hq : ContDiffAt ℝ ∞ q x) (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ q y • f y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i q x‖ *
        ‖iteratedFDeriv ℝ (n - i) f x‖ := by
  obtain ⟨U, hU, hxU, hqU⟩ := hq.contDiffOn' (show (n : ℕ∞ω) ≤ ∞ by simp) (by simp)
  obtain ⟨V, hV, hxV, hfV⟩ := hf.contDiffOn' (show (n : ℕ∞ω) ≤ ∞ by simp) (by simp)
  have ho := hU.inter hV
  have hx : x ∈ U ∩ V := ⟨hxU, hxV⟩
  have hq' : ContDiffOn ℝ n q (U ∩ V) :=
    hqU.mono (fun y hy ↦ ⟨mem_insert_of_mem _ (mem_univ y), hy.1⟩)
  have hf' : ContDiffOn ℝ n f (U ∩ V) :=
    hfV.mono (fun y hy ↦ ⟨mem_insert_of_mem _ (mem_univ y), hy.2⟩)
  have hb := norm_iteratedFDerivWithin_smul_le hq' hf' ho.uniqueDiffOn hx
    (n := n) le_rfl
  have heq (j : ℕ) := iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn
    (hq.of_le (show (j : ℕ∞ω) ≤ ∞ by simp)) hx
  have heq' (j : ℕ) := iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn
    (hf.of_le (show (j : ℕ∞ω) ≤ ∞ by simp)) hx
  have hmul : ContDiffAt ℝ n (fun y ↦ q y • f y) x := (hq.smul hf).of_le (by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn hmul hx] at hb
  simp_rw [heq, heq'] at hb
  exact hb

/-- A scalar cutoff multiplies a logarithmic profile without losing its
smallness factor. The geometric input consists of jets of the cutoff and
of the logarithm of the frequency in the unit-covector chart. -/
theorem norm_iteratedFDeriv_cutoff_log_profile_le
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g q : X → ℝ} {s : Set ℝ} {x : X} {n : ℕ} {C D B : ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g x)
    (hq : ContDiffAt ℝ ∞ q x) (hx : Real.exp (g x) ∈ s)
    (hC : ∀ i ≤ n, ‖iteratedLogDeriv i f (Real.exp (g x))‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i q x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y ↦ q y • f (Real.exp (g y))) x‖ ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B *
        ((n - i).factorial * D ^ (n - i))) * C := by
  let F := fun y ↦ f (Real.exp (g y))
  have hfg : ContDiffAt ℝ ∞ F x :=
    ((hf _ hx).contDiffAt (hs.mem_nhds hx)).comp x (Real.contDiff_exp.contDiffAt.comp x hg)
  refine (norm_iteratedFDeriv_smul_le_at hq hfg n).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  have hj : n - i ≤ n := Nat.sub_le _ _
  have hc := norm_iteratedFDeriv_log_profile_comp_le hs hf hg hx (n := n - i)
    (fun j hj' ↦ hC j (hj'.trans hj)) (fun j hj' hj'' ↦ hD j hj' (hj''.trans hj))
  calc
    _ ≤ (n.choose i : ℝ) * B * ((n - i).factorial * C * D ^ (n - i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hB i hin) (Nat.cast_nonneg _)) hc
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hB i hin)))
    _ = _ := by ring

/-- Upper comparison of the graph dispersion with the Euclidean Japanese
bracket, using a quadratic-form bound for the metric. -/
theorem high_riccati_metric_length_le {D : ℝ} {g : Space →L[ℝ] Space} {ξ : Space}
    (hD : 1 ≤ D) (hg : inner ℝ (g ξ) ξ ≤ D ^ 2 * ‖ξ‖ ^ 2) :
    Real.sqrt (1 + inner ℝ (g ξ) ξ) ≤ D * japaneseBracket ξ := by
  have hD₂ : 1 ≤ D ^ 2 := one_le_pow₀ hD
  calc
    _ ≤ Real.sqrt (D ^ 2 * (1 + ‖ξ‖ ^ 2)) :=
      Real.sqrt_le_sqrt (by linarith only [hg, hD₂])
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq (zero_le_one.trans hD),
      japaneseBracket]

/-- The Fourier amplitudes of the actual sign tests inherit the same midpoint
margin as the physical tests, including the zero-shift exterior. -/
theorem high_riccati_test_shift_support
    {a b D H N θ : ℝ} {V : ℂ → ℂ} (other : Bool)
    (lam : Space → Space → ℝ) (lam₀ : Space → ℝ)
    (Q : Space → Space → ℝ) (Q₀ : Space → ℝ)
    (hD : 0 < D) (hH : 0 ≤ H) (hN : D * (b + 2) ≤ 10 * N)
    (hl : ∀ y ξ, lam y ξ ≤ D * japaneseBracket ξ)
    (hl₀ : ∀ ξ, lam₀ ξ ≤ D * japaneseBracket ξ)
    (hs : ∀ y ξ, Q y ξ ≠ 0 → 10 * N < H * lam y ξ)
    (hs₀ : ∀ ξ, Q₀ ξ ≠ 0 → 10 * N < H * lam₀ ξ)
    (i j : Fin 2) (z ξ : Space)
    (hz : highRiccatiShiftAmplitude
      (fun y η ↦ highRiccatiTest other a V N θ (H * lam y η) (Q y η))
      (fun η ↦ highRiccatiTest other a V N θ (H * lam₀ η) (Q₀ η)) i j z ξ ≠ 0) :
    b + 2 ≤ H * japaneseBracket ξ := by
  by_contra! h
  have hz₀ y : Q y ξ = 0 := by
    by_contra hq
    exact (not_le_of_gt h) (high_riccati_midpoint_margin hD hH (hl y ξ) hN (hs y ξ hq))
  have hz₁ : Q₀ ξ = 0 := by
    by_contra hq
    exact (not_le_of_gt h) (high_riccati_midpoint_margin hD hH (hl₀ ξ) hN (hs₀ ξ hq))
  exact hz (high_riccati_shift_amplitude_eq_zero
    (fun y ↦ by simp only [highRiccatiTest, hz₀ y, zero_smul, Matrix.zero_apply])
    (by simp only [highRiccatiTest, hz₁, zero_smul, Matrix.zero_apply]) z)

private theorem contDiff_cutoff_log_profile {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q g : X → ℝ} {f : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hq : ContDiff ℝ ∞ q) (hg : ContDiff ℝ ∞ g) (hf : ContDiffOn ℝ ∞ f s)
    (h : ∀ x ∈ tsupport q, Real.exp (g x) ∈ s) :
    ContDiff ℝ ∞ (fun x ↦ q x • f (Real.exp (g x))) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport q
  · exact hq.contDiffAt.smul (((hf _ (h x hx)).contDiffAt (hs.mem_nhds (h x hx))).comp x
      (Real.contDiff_exp.contDiffAt.comp x hg.contDiffAt))
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change q y = 0 at hy
    rw [hy, zero_smul]

/-- The logarithmic frozen estimate gives fixed-order jets of the actual
cutoff fast defect. This holds on the entire covector range represented by
the logarithmic chart. -/
theorem exists_high_riccati_fast_profile_jet_bound
    {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) (m : ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (q g : X → ℝ) (_hq : ContDiff ℝ ∞ q) (_hg : ContDiff ℝ ∞ g)
      (N H θ : ℝ) (other : Bool),
      max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N →
      0 < H → H ≤ 1 → 9 * Real.log (1 / H) ≤ a * (10 * N) →
      (∀ x ∈ tsupport q, 10 * N < Real.exp (g x)) →
      (∀ x ∈ tsupport q, ∀ n ≤ m, ‖iteratedFDeriv ℝ n q x‖ ≤ B) →
      (∀ (x : X), x ∈ tsupport q → ∀ (n : ℕ), 1 ≤ n → n ≤ m → ‖iteratedFDeriv ℝ n g x‖ ≤ D ^ n) →
      ContDiff ℝ ∞ (fun x ↦ highRiccatiFastDefect other a V H θ (Real.exp (g x)) (q x)) ∧
      ∀ n ≤ m, ∀ x,
        ‖iteratedFDeriv ℝ n
          (fun y ↦ highRiccatiFastDefect other a V H θ (Real.exp (g y)) (q y)) x‖ ≤
          C * H ^ (7 / 2 : ℝ) := by
  classical
  choose c hc hb using fun n ↦ exists_high_quadratic_frozen_jet_bound ha hV hper hreal n
  let d (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B *
    ((n - i).factorial * D ^ (n - i))
  let C₀ := ∑ n ∈ Finset.range (m + 1), c n
  let C₁ := ∑ n ∈ Finset.range (m + 1), d n
  have hd n : 0 ≤ d n := Finset.sum_nonneg (fun i _ ↦ by positivity)
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun n _ ↦ hc n)
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg (fun n _ ↦ hd n)
  refine ⟨C₁ * C₀, mul_nonneg hC₁ hC₀, ?_⟩
  intro X _ _ q g hq hg N H θ other hN hH hH₁ hlog hs hqB hgD
  let s := Ioi (max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))))
  let f (k : ℝ) := H⁻¹ • riccatiFrozenMetricError other a V k θ
  have hf : ContDiffOn ℝ ∞ f s := contDiffOn_high_riccati_fast_profile ha hV hper hreal other H θ
  have hks x (hx : x ∈ tsupport q) : Real.exp (g x) ∈ s := hN.trans (hs x hx)
  refine ⟨contDiff_cutoff_log_profile isOpen_Ioi hq hg hf hks, ?_⟩
  intro n hn x
  have hpow := Real.rpow_nonneg hH.le (7 / 2 : ℝ)
  by_cases hx : x ∈ tsupport q
  · have hcn i (hi : i ≤ n) : c i ≤ C₀ :=
      Finset.single_le_sum (f := c) (fun j _ ↦ hc j)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (hi.trans hn)))
    have hfn i (hi : i ≤ n) : ‖iteratedLogDeriv i f (Real.exp (g x))‖ ≤
        C₀ * H ^ (7 / 2 : ℝ) :=
      (hb i (Real.exp (g x)) N H θ other hN (hs x hx) hH hH₁ hlog).trans
        (mul_le_mul_of_nonneg_right (hcn i hi) hpow)
    have hdn : d n ≤ C₁ := Finset.single_le_sum (f := d) (fun i _ ↦ hd i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    exact (norm_iteratedFDeriv_cutoff_log_profile_le isOpen_Ioi hf hg.contDiffAt hq.contDiffAt
      (hks x hx) hfn (fun i hi hi' ↦ hgD x hx i hi (hi'.trans hn))
      (fun i hi ↦ hqB x hx i (hi.trans hn))).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hdn (mul_nonneg hC₀ hpow))
  · have he : (fun y ↦ highRiccatiFastDefect other a V H θ (Real.exp (g y)) (q y))
        =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change q y = 0 at hy
      rw [highRiccatiFastDefect, hy, zero_smul, Pi.zero_apply]
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg hC₁ hC₀) hpow

/-- Spatial Fourier transformation preserves a common small factor in the
spatial jets and the exterior value, at every shift of the weighted measure. -/
theorem exists_high_riccati_shift_amplitude_value_bound {K : Set Space} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Space → Space → Mat} {p : Space → Mat} {L : ℝ} (i j : Fin 2),
      0 ≤ L →
      (∀ ξ, let a := fun y ↦ f y ξ i j - p ξ i j
        ContDiff ℝ ∞ a ∧ tsupport a ⊆ K ∧
          ∀ n ≤ 12, ∀ y, ‖iteratedFDeriv ℝ n a y‖ ≤ L) →
      (∀ ξ, ‖p ξ i j‖ ≤ L) →
      ∀ z ξ, ‖highRiccatiShiftAmplitude f p i j z ξ‖ ≤ C * L := by
  obtain ⟨C, hC, hbound⟩ := exists_highSignedShiftAmplitude_bounds hK
  refine ⟨C, hC, ?_⟩
  intro f p L i j hL ha hp z ξ
  obtain ⟨hd, hs, hb⟩ := ha ξ
  obtain ⟨B, h₀, _, _⟩ := hbound (a := fun y _ ↦ f y ξ i j - p ξ i j)
    (p := fun _ ↦ p ξ i j) (j := 0) hL (hd.comp contDiff_fst)
    (fun _ ↦ hs) (fun n hn y _ ↦ by simpa only [Real.rpow_zero, mul_one] using hb n hn y)
    (fun n hn y η ↦ by
      simp only [fderiv_fun_const, iteratedFDeriv_fun_zero, norm_zero]
      exact mul_nonneg hL (Real.rpow_nonneg (japaneseBracket_pos η).le _))
    (fun n hn y η ↦ by
      simp only [fderiv_fun_const, iteratedFDeriv_fun_zero, norm_zero]
      exact mul_nonneg hL (Real.rpow_nonneg (japaneseBracket_pos η).le _))
    contDiff_const (fun _ ↦ by simpa only [Real.rpow_zero, mul_one] using hp ξ)
    (fun η ↦ by
      simp [fderiv_fun_const]
      exact mul_nonneg hL (Real.rpow_nonneg (japaneseBracket_pos η).le _))
    (fun η ↦ by
      rw [fderiv_fun_const, fderiv_fun_const]
      have hz : ‖(0 : Space →L[ℝ] (Space →L[ℝ] ℂ))‖ = 0 :=
        ContinuousLinearMap.opNorm_zero
      exact hz.le.trans (mul_nonneg hL (Real.rpow_nonneg (japaneseBracket_pos η).le _)))
  have hz := B.norm_le z ξ
  rw [h₀, Real.rpow_zero, mul_one] at hz
  exact hz

private theorem norm_iteratedFDeriv_matrix_entry_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → Mat} {x : X} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (i j : Fin 2) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y i j) x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  let e : Mat →ₗ[ℝ] ℂ := {
    toFun := fun M ↦ M i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have he (M : Mat) : ‖e M‖ ≤ 1 * ‖M‖ := by
    change ‖M i j‖ ≤ 1 * ‖M‖
    simpa only [one_mul] using (Matrix.norm_apply_le_norm M (i := i) (j := j))
  let L := e.mkContinuous 1 he
  have hl : ‖L‖ ≤ 1 := e.mkContinuous_norm_le zero_le_one he
  exact (L.norm_iteratedFDeriv_comp_left hf le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hl)

/-- For the actual combined fast defect the `H ^ (7 / 2)` bound survives
spatial Fourier transformation, including the exterior atom. The geometric
inputs are the spatial cutoff jets and logarithmic metric length jets. -/
theorem exists_high_riccati_fast_amplitude_bound
    {K : Set Space} (hK : IsCompact K) {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ (q g : Space → Space → ℝ) (q₀ g₀ : Space → ℝ)
      (N H θ : ℝ) (other : Bool),
      max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N →
      0 < H → H ≤ 1 → 9 * Real.log (1 / H) ≤ a * (10 * N) →
      (∀ ξ, ContDiff ℝ ∞ (fun y ↦ q y ξ)) →
      (∀ ξ, ContDiff ℝ ∞ (fun y ↦ g y ξ)) →
      (∀ ξ y, y ∉ K → q y ξ = q₀ ξ ∧ g y ξ = g₀ ξ) →
      (∀ ξ y, y ∈ tsupport (fun x ↦ q x ξ) → 10 * N < Real.exp (g y ξ)) →
      (∀ ξ y, y ∈ tsupport (fun x ↦ q x ξ) → ∀ n ≤ 12,
        ‖iteratedFDeriv ℝ n (fun x ↦ q x ξ) y‖ ≤ B) →
      (∀ ξ y, y ∈ tsupport (fun x ↦ q x ξ) → ∀ n, 1 ≤ n → n ≤ 12 →
        ‖iteratedFDeriv ℝ n (fun x ↦ g x ξ) y‖ ≤ D ^ n) →
      ∀ i j z ξ, ‖highRiccatiShiftAmplitude
        (fun y η ↦ highRiccatiFastDefect other a V H θ (Real.exp (g y η)) (q y η))
        (fun η ↦ highRiccatiFastDefect other a V H θ (Real.exp (g₀ η)) (q₀ η)) i j z ξ‖ ≤
        C * H ^ (7 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hb⟩ := exists_high_riccati_fast_profile_jet_bound ha hV hper hreal 12 hB hD
  obtain ⟨C₂, hC₂, hfourier⟩ := exists_high_riccati_shift_amplitude_value_bound hK
  have hcompl : Kᶜ.Nonempty := by
    by_contra h
    exact hK.ne_univ (compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp h))
  obtain ⟨y₀, hy₀⟩ := hcompl
  refine ⟨C₂ * (2 * C₁), mul_nonneg hC₂ (mul_nonneg (by norm_num) hC₁), ?_⟩
  intro q g q₀ g₀ N H θ other hN hH hH₁ hlog hq hg hext hs hqB hgD i j z ξ
  let f (y η : Space) := highRiccatiFastDefect other a V H θ (Real.exp (g y η)) (q y η)
  let p (η : Space) := highRiccatiFastDefect other a V H θ (Real.exp (g₀ η)) (q₀ η)
  have he (y η : Space) (hy : y ∉ K) : f y η = p η := by
    dsimp only [f, p]
    rw [(hext η y hy).1, (hext η y hy).2]
  have hjet η := hb (fun y ↦ q y η) (fun y ↦ g y η) (hq η) (hg η)
    N H θ other hN hH hH₁ hlog (hs η) (hqB η) (hgD η)
  have hentry (n : ℕ) (hn : n ≤ 12) (y η : Space) :
      ‖iteratedFDeriv ℝ n (fun x ↦ f x η i j) y‖ ≤ C₁ * H ^ (7 / 2 : ℝ) :=
    (norm_iteratedFDeriv_matrix_entry_le
      ((hjet η).1.contDiffAt.of_le (by simp)) i j).trans ((hjet η).2 n hn y)
  have hp η : ‖p η i j‖ ≤ C₁ * H ^ (7 / 2 : ℝ) := by
    simpa only [norm_iteratedFDeriv_zero, he y₀ η hy₀] using hentry 0 (by norm_num) y₀ η
  have hL : 0 ≤ 2 * (C₁ * H ^ (7 / 2 : ℝ)) :=
    mul_nonneg (by norm_num) (mul_nonneg hC₁ (Real.rpow_nonneg hH.le _))
  have hhp η : ‖p η i j‖ ≤ 2 * (C₁ * H ^ (7 / 2 : ℝ)) := by
    linarith only [hp η, (norm_nonneg _).trans (hp η)]
  refine (hfourier (f := f) (p := p) i j hL (fun η ↦ ?_) hhp z ξ).trans_eq (by ring)
  have hd : ContDiff ℝ ∞ (fun y ↦ f y η i j) :=
    (contDiff_pi.1 ((contDiff_pi.1 (hjet η).1) i)) j
  refine ⟨hd.sub contDiff_const, closure_minimal (fun y hy ↦ ?_) hK.isClosed, ?_⟩
  · by_contra h
    exact hy (show f y η i j - p η i j = 0 by rw [he y η h, sub_self])
  · intro n hn y
    by_cases h : n = 0
    · subst n
      rw [norm_iteratedFDeriv_zero]
      linarith only [norm_sub_le (f y η i j) (p η i j),
        (by simpa only [norm_iteratedFDeriv_zero] using hentry 0 (by norm_num) y η :
          ‖f y η i j‖ ≤ C₁ * H ^ (7 / 2 : ℝ)), hp η]
    · rw [iteratedFDeriv_sub_const_apply (Nat.one_le_iff_ne_zero.2 h)]
      linarith only [hentry n hn y η, (norm_nonneg _).trans (hentry n hn y η)]

/-- In the normalized covector chart the cutoff sign test differs from its
coordinate projection by an inverse-square jet. The plateau is inactive
throughout a neighborhood of each point strictly above relative magnitude ten. -/
theorem exists_high_riccati_correction_jet_bound
    {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (n : ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {q g : X → ℝ} {x : X} {N θ : ℝ} (other : Bool),
      ContDiffAt ℝ ∞ q x → ContDiffAt ℝ ∞ g x →
      max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N →
      10 * N < Real.exp (g x) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i q x‖ ≤ B) →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i) →
      ‖iteratedFDeriv ℝ n (fun y ↦
        highRiccatiTest other a V N θ (Real.exp (g y)) (q y) -
          highRiccatiTestAtInfinity other (q y)) x‖ ≤ C / (10 * N) ^ 2 := by
  classical
  let cfun (j : ℕ) := exists_high_quadratic_metric_jet_bound ha hV hper 0 j
  choose c hc hb using cfun
  let C₀ := ∑ j ∈ Finset.range (n + 1), c j
  let C₁ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B *
    ((n - i).factorial * D ^ (n - i))
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun j _ ↦ hc j)
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg (fun i _ ↦ by positivity)
  refine ⟨C₁ * C₀, mul_nonneg hC₁ hC₀, ?_⟩
  intro X _ _ q g x N θ other hq hg hN hk hqB hgD
  let s := Ioi (max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))))
  let f (k : ℝ) := riccatiSignMetric other
    (wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ) - riccatiSignMetric other 0
  have hf : ContDiffOn ℝ ∞ f s :=
    (contDiffOn_high_riccati_metric ha hV hper other θ).sub contDiffOn_const
  have hNpos : 0 < N := by
    have h := (le_max_left (1 : ℝ) _).trans_lt hN
    linarith
  have he : (fun y ↦ highRiccatiTest other a V N θ (Real.exp (g y)) (q y) -
        highRiccatiTestAtInfinity other (q y)) =ᶠ[𝓝 x]
      fun y ↦ q y • f (Real.exp (g y)) := by
    have hnear := (Real.continuous_exp.continuousAt.comp hg.continuousAt).preimage_mem_nhds
      (Ioi_mem_nhds hk)
    filter_upwards [hnear] with y hy
    change 10 * N < Real.exp (g y) at hy
    rw [high_riccati_test_eq_on_high_support other a V N θ _ _ hNpos hy,
      highRiccatiTestAtInfinity]
    exact (smul_sub _ _ _).symm
  have hc' j (hj : j ≤ n) : c j ≤ C₀ := Finset.single_le_sum (f := c)
    (fun j _ ↦ hc j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hb' j (hj : j ≤ n) : ‖iteratedLogDeriv j f (Real.exp (g x))‖ ≤ C₀ / (10 * N) ^ 2 := by
    apply le_trans _ (div_le_div_of_nonneg_right (hc' j hj) (sq_nonneg _))
    simpa only [f, iteratedDeriv_zero] using hb j θ (Real.exp (g x)) N other hN hk
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact (norm_iteratedFDeriv_cutoff_log_profile_le isOpen_Ioi hf hg hq
    (hN.trans hk : Real.exp (g x) ∈ s) hb' hgD hqB).trans_eq (by
      change C₁ * (C₀ / (10 * N) ^ 2) = _
      rw [mul_div_assoc])

/-- For a compact set of normalized geometric configurations with smooth
cutoff and logarithmic metric length, the geometric jet constants are
finite. The estimate applies when the reciprocal-scale coordinate is zero. -/
theorem exists_high_riccati_chart_jet_bounds
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : IsCompact K) {q g : X → ℝ}
    (hq : ∀ x ∈ K, ContDiffAt ℝ ∞ q x) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∃ D ≥ (1 : ℝ),
      (∀ x ∈ K, ∀ i ≤ m, ‖iteratedFDeriv ℝ i q x‖ ≤ B) ∧
      (∀ x ∈ K, ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i) := by
  have hbound (f : X → ℝ) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (i : ℕ) :
      ∃ c ≥ (0 : ℝ), ∀ x : K, ‖iteratedFDeriv ℝ i f x‖ ≤ c * 1 := by
    have hcont : ContinuousOn (iteratedFDeriv ℝ i f) K := fun x hx ↦
      ((hf x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hcont
    exact ⟨max c 0, le_max_right _ _, fun x ↦ by
      simpa only [mul_one] using (hc x x.2).trans (le_max_left _ _)⟩
  obtain ⟨B, hB, hB'⟩ := exists_uniform_finite_jet_constant m (fun _ : K ↦ zero_le_one) (hbound q hq)
  obtain ⟨D, _, hD'⟩ := exists_uniform_finite_jet_constant m (fun _ : K ↦ zero_le_one) (hbound g hg)
  refine ⟨B, hB, max D 1, le_max_right _ _, ?_, ?_⟩
  · intro x hx i hi
    simpa only [mul_one] using hB' i hi ⟨x, hx⟩
  · intro x hx i hi hi'
    exact ((by simpa only [mul_one] using hD' i hi' ⟨x, hx⟩ :
      ‖iteratedFDeriv ℝ i g x‖ ≤ D).trans (le_max_left _ _)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (le_max_right D 1) hi)

/-- The metric logarithm used in the unit-covector chart is smooth where the
quadratic form is positive, including at the homogeneous parameter `e = 0`. -/
theorem contDiffAt_high_riccati_chart_log
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : P × (TorusPhase × E) → E →L[ℝ] E} (hb : ContDiff ℝ ∞ b)
    {s : (P × ℝ) × TorusRayPhase E}
    (hs : 0 < s.1.2 + inner ℝ (b (s.1.1, s.2.1, s.2.2.1) s.2.2.2) s.2.2.2) :
    ContDiffAt ℝ ∞ (fun u : (P × ℝ) × TorusRayPhase E ↦
      Real.log (highGraphChartLength b u.1.1 u.1.2 u.2)) s := by
  have hbase : ContDiff ℝ ∞ (fun u : (P × ℝ) × TorusRayPhase E ↦
      (u.1.1, u.2.1, u.2.2.1)) :=
    contDiff_fst.fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)
  have hlength := (contDiff_fst.snd.add
    (((hb.comp hbase).clm_apply contDiff_snd.snd.snd).inner ℝ
      contDiff_snd.snd.snd)).contDiffAt.sqrt hs.ne'
  exact hlength.log (Real.sqrt_pos.2 hs).ne'

/-- The pullback of the physical logarithmic frequency separates the large
constant from the smooth normalized metric length. -/
theorem high_riccati_log_frequency_fiberScale
    {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : P × (TorusPhase × E) → E →L[ℝ] E) (p : P) {H R : ℝ}
    (hH : 0 < H) (hR : 0 < R) (z : TorusRayPhase E)
    (hK : 0 < highGraphChartLength b p (R⁻¹ ^ 2) z) :
    Real.log (H * highGraphChartLength b p 1 (torusRayFiberScale R z)) =
      Real.log (H * R) + Real.log (highGraphChartLength b p (R⁻¹ ^ 2) z) := by
  rw [high_graph_chart_length_mul b p hR z, ← mul_assoc,
    Real.log_mul (mul_pos hH hR).ne' hK.ne']

/-- The ambient mixed jets of the physical correction inherit both the
inverse-square scale and the inverse reference frequency in each covector slot. -/
theorem exists_high_riccati_correction_mixed_jet_bound
    {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (n : ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {q g : TorusRayPhase E → ℝ} {z : TorusRayPhase E} {N θ R : ℝ} (other : Bool),
      0 < R →
      ContDiffAt ℝ ∞ q (torusRayFiberScale R z) →
      ContDiffAt ℝ ∞ g (torusRayFiberScale R z) →
      max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N →
      10 * N < Real.exp (g (torusRayFiberScale R z)) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i (q ∘ torusRayFiberScale R) z‖ ≤ B) →
      (∀ (i : ℕ), 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (g ∘ torusRayFiberScale R) z‖ ≤ D ^ i) →
      let F := fun y ↦ highRiccatiTest other a V N θ (Real.exp (g y)) (q y) -
        highRiccatiTestAtInfinity other (q y)
      ∀ (w : Fin n → TorusRayPhase E) (fiber : Fin n → Bool),
        (∀ i, if fiber i then (w i).1 = 0 ∧ (w i).2.1 = 0 else (w i).2.2 = 0) →
        ‖iteratedFDeriv ℝ n F (torusRayFiberScale R z) w‖ ≤
          (∏ i, if fiber i then R⁻¹ else 1) * ((C / (10 * N) ^ 2) * ∏ i, ‖w i‖) := by
  obtain ⟨C, hC, hb⟩ := exists_high_riccati_correction_jet_bound ha hV hper n hB hD
  refine ⟨C, hC, ?_⟩
  intro E _ _ q g z N θ R other hR hq hg hN hk hqB hgD F w fiber hw
  let x := torusRayFiberScale R z
  have hNpos : 0 < N := by
    have h := (le_max_left (1 : ℝ) _).trans_lt hN
    linarith
  let s := Ioi (max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))))
  let f (k : ℝ) := riccatiSignMetric other
    (wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ) - riccatiSignMetric other 0
  have hf : ContDiffOn ℝ ∞ f s :=
    (contDiffOn_high_riccati_metric ha hV hper other θ).sub contDiffOn_const
  have hx : Real.exp (g x) ∈ s := hN.trans hk
  have hF : ContDiffAt ℝ ∞ F x := by
    apply (hq.smul (((hf _ hx).contDiffAt (isOpen_Ioi.mem_nhds hx)).comp x
      (Real.contDiff_exp.contDiffAt.comp x hg))).congr_of_eventuallyEq
    have hnear := (Real.continuous_exp.continuousAt.comp hg.continuousAt).preimage_mem_nhds
      (Ioi_mem_nhds hk)
    filter_upwards [hnear] with y hy
    change 10 * N < Real.exp (g y) at hy
    dsimp only [F]
    rw [high_riccati_test_eq_on_high_support other a V N θ _ _ hNpos hy,
      highRiccatiTestAtInfinity]
    exact (smul_sub _ _ _).symm
  let L := torusRayFiberScale (E := E) R
  have hL : ContDiffAt ℝ ∞ L z := L.contDiff.contDiffAt
  have hq' := hq.comp z hL
  have hg' := hg.comp z hL
  exact norm_high_riccati_mixed_jet_le hR (hF.of_le (by simp))
    (hb other hq' hg' hN hk hqB hgD) w fiber hw

/-- The first-moment bound and the fixed support gap reduce the integrated
forcing term to bounded unlocalized norms and the left-localized forcing norm. -/
theorem tendsto_integral_high_riccati_forcing
    {τ : Measure ℝ} {ν : Measure Space} [SFinite τ] [SFinite ν]
    {q : ℕ → ℝ × Space × Space → ℂ} {u F : ℕ → ℝ × Space → ℂ}
    {A : Space → ℝ} {H : ℕ → ℝ → ℝ} {b M : ℝ} {h : ℕ → ℝ}
    (h₀ : ∀ n, 0 ≤ h n) (hh : Tendsto h atTop (𝓝 0))
    (hH : ∀ n t, 0 ≤ H n t ∧ H n t ≤ h n)
    (hs : ∀ n t z ξ, q n (t, z, ξ) ≠ 0 → b + 2 ≤ H n t * japaneseBracket ξ)
    (hHmeas : ∀ n, Measurable (H n)) (hqm : ∀ n, Measurable (q n))
    (hum : ∀ n, Measurable (u n)) (hu : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hF : ∀ n, MemLp (F n) 2 (τ.prod volume))
    (huM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M)
    (hFM : ∀ n, lpNorm (F n) 2 (τ.prod volume) ≤ M)
    (hA₀ : ∀ z, 0 ≤ A z) (hA : ∀ n t z ξ, ‖q n (t, z, ξ)‖ ≤ A z)
    (hAm : Measurable A) (hi₀ : Integrable A ν) (hi₁ : Integrable (fun z ↦ A z * ‖z‖) ν)
    (hloc : Tendsto (fun n ↦ lpNorm
      (fun x ↦ (highRiccatiForcingCutoff b (H n) x : ℂ) * F n x) 2 (τ.prod volume))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, F n x * conj (timeWeylShiftIntegral ν (q n) (u n) x)
      ∂(τ.prod volume)) atTop (𝓝 0) := by
  let E n := lpNorm (fun x ↦ (highRiccatiForcingCutoff b (H n) x : ℂ) * F n x)
    2 (τ.prod volume)
  let C₀ := ∫ z, A z ∂ν
  have hC₀ : 0 ≤ C₀ := integral_nonneg hA₀
  have hcut := tendsto_high_quadratic_discarded_forcing_cutoff h₀ hh hH hs hqm hum hu huM
    hHmeas hA₀ hA hAm hi₁
  let R n := lpNorm (fun x ↦ ((1 - highRiccatiForcingCutoff b (H n) x : ℝ) : ℂ) *
    timeWeylShiftIntegral ν (q n) (u n) x) 2 (τ.prod volume)
  have hR : Tendsto R atTop (𝓝 0) := hcut
  apply squeeze_zero_norm (a := fun n ↦ E n * (C₀ * M) + M * R n)
  · intro n
    have hAi : ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ ξ, ‖q n (t, z, ξ)‖ ≤ A z * japaneseBracket ξ ^ (0 : ℝ) :=
      .of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hA n t z ξ
    have hw := memLp_timeWeylShiftIntegral 0 0 (hqm n) (hum n) hAi
      (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using hi₀)
      hC₀ (by simp [C₀]) (by simpa only [spatialFourierWeight_zero] using hu n)
    simp only [sub_self, spatialFourierWeight_zero] at hw
    have hloc_mem : MemLp (fun x ↦ (highRiccatiForcingCutoff b (H n) x : ℂ) * F n x)
        2 (τ.prod volume) := by
      apply (hF n).mono ((Complex.continuous_ofReal.measurable.comp
        (measurable_highRiccatiForcingCutoff (b := b) (hHmeas n))).aestronglyMeasurable.mul
        (hF n).aestronglyMeasurable)
      refine .of_forall fun x ↦ ?_
      change ‖(highRiccatiForcingCutoff b (H n) x : ℂ) * F n x‖ ≤ ‖F n x‖
      rw [highRiccatiForcingCutoff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    have hRmem := (memLp_high_riccati_discarded_output (h₀ n) (hH n) (hs n)
      (hHmeas n) (hqm n) (hum n) (hu n) hA₀ (hA n) hAm hi₁).1
    exact (norm_integral_high_quadratic_forcing_le (hF n) hw.1 hloc_mem hRmem).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (hw.2.trans (mul_le_mul_of_nonneg_left (huM n) hC₀)) lpNorm_nonneg)
        (mul_le_mul_of_nonneg_right (hFM n) lpNorm_nonneg))
  · simpa only [zero_mul, mul_zero, add_zero] using (hloc.mul_const (C₀ * M)).add (hR.const_mul M)

/-- The smooth plateau extends the branch to all real frequency values. The
branch formula is used only where the contraction threshold has been passed. -/
theorem contDiff_high_riccati_glued_metric {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (other : Bool) (θ : ℝ) {N : ℝ} (hN : 0 < N)
    (hthr : max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 8 * N) :
    ContDiff ℝ ∞ (fun k ↦ highRiccatiTest other a V N θ k 1) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k < 8 * N
  · refine (contDiffAt_const (c := riccatiSignMetric other 0)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hk] with u hu
    change u < 8 * N at hu
    rw [highRiccatiTest, one_smul, high_quadratic_metric_eq_projection other _
      ((div_le_iff₀ hN).2 hu.le)]
  · have hk' := hthr.trans_le (le_of_not_gt hk)
    have hg := ((contDiffOn_high_riccati_metric ha hV hper other θ) k hk').contDiffAt
      (Ioi_mem_nhds hk')
    have hcut : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.smoothTransition (u / N - 8)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.div_const N).sub contDiff_const)
    simpa only [highRiccatiTest, one_smul, highQuadraticMetric] using
      (contDiffAt_const.add (hcut.contDiffAt.smul (hg.sub contDiffAt_const)) :
        ContDiffAt ℝ ∞ (fun u ↦ riccatiSignMetric other 0 +
          Real.smoothTransition (u / N - 8) • (riccatiSignMetric other
            (wienerEval (riccatiSolution a (stripFourierCoeff V) u) θ) -
              riccatiSignMetric other 0)) k)

/-- Evaluate the sign test in the inhomogeneous graph metric and the compact
radius used by the high transport equation. -/
@[expose] noncomputable def highRiccatiGraphTest {P E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : P × (TorusPhase × E) → E →L[ℝ] E) (Q : ResolvedRayPhase E → ℝ)
    (other : Bool) (a : ℝ) (V : ℂ → ℂ) (p : P) (H N θ : ℝ)
    (z : TorusRayPhase E) : Mat :=
  highRiccatiTest other a V N θ (H * highGraphChartLength b p 1 z)
    (highGraphChartTest b Q ((p, N / H, 1), z))

/-- The actual physical symbol rescaled to the normalized covector chart. -/
theorem high_riccati_graph_test_fiberScale {P E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : P × (TorusPhase × E) → E →L[ℝ] E) (Q : ResolvedRayPhase E → ℝ)
    (other : Bool) (a : ℝ) (V : ℂ → ℂ) (p : P) {H N R θ : ℝ}
    (hH : 0 < H) (hN : 0 < N) (hR : 0 < R) {z : TorusRayPhase E}
    (hz : z.2.2 ≠ 0)
    (hb : 0 ≤ inner ℝ (b (p, z.1, z.2.1) z.2.2) z.2.2) :
    highRiccatiGraphTest b Q other a V p H N θ (torusRayFiberScale R z) =
      highRiccatiTest other a V N θ (H * R * highGraphChartLength b p (R⁻¹ ^ 2) z)
        (highGraphChartTest b Q ((p, (H / N * R)⁻¹, R⁻¹ ^ 2), z)) := by
  have hscale := high_graph_chart_test_fiberScale b Q p hR (div_pos hH hN) hz hb
  rw [inv_div] at hscale
  rw [highRiccatiGraphTest, high_graph_chart_length_mul b p hR, hscale, mul_assoc]

/-- The Fourier amplitude of the cutoff sign test in the actual metric
frequency and its spatially constant exterior. -/
@[expose] noncomputable def highRiccatiTestAmplitude (other : Bool) (a : ℝ)
    (V : ℂ → ℂ) (H N θ : ℝ) (lam Q : Space → Space → ℝ) (lam₀ Q₀ : Space → ℝ)
    (i j : Fin 2) (z ξ : Space) : ℂ :=
  highRiccatiShiftAmplitude
    (fun y η ↦ highRiccatiTest other a V N θ (H * lam y η) (Q y η))
    (fun η ↦ highRiccatiTest other a V N θ (H * lam₀ η) (Q₀ η)) i j z ξ

/-- The Fourier amplitude synthesizes the actual cutoff sign test at every
finite covector. The physical symbol may have a nonzero exterior. -/
theorem weylShiftSymbol_highRiccatiTestAmplitude
    {K : Set Space} (hK : IsCompact K) {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (other : Bool) {H N θ : ℝ} (hN : 0 < N)
    (hthr : max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 8 * N)
    {lam Q : Space → Space → ℝ} {lam₀ Q₀ : Space → ℝ}
    (hL : ∀ ξ, ContDiff ℝ ∞ (fun y ↦ lam y ξ))
    (hQ : ∀ ξ, ContDiff ℝ ∞ (fun y ↦ Q y ξ))
    (hext : ∀ y ξ, y ∉ K → lam y ξ = lam₀ ξ ∧ Q y ξ = Q₀ ξ)
    (i j : Fin 2) (y ξ : Space) :
    Integrable (fun z ↦ highRiccatiTestAmplitude other a V H N θ lam Q lam₀ Q₀ i j z ξ)
      highSignedShiftMeasure ∧
    weylShiftSymbol highSignedShiftMeasure
      (highRiccatiTestAmplitude other a V H N θ lam Q lam₀ Q₀ i j) y ξ =
        highRiccatiTest other a V N θ (H * lam y ξ) (Q y ξ) i j := by
  let f (y η : Space) := highRiccatiTest other a V N θ (H * lam y η) (Q y η)
  let p (η : Space) := highRiccatiTest other a V N θ (H * lam₀ η) (Q₀ η)
  have hf : ContDiff ℝ ∞ (fun y ↦ f y ξ) := by
    have hm := (contDiff_high_riccati_glued_metric ha hV hper other θ hN hthr).comp
      ((contDiff_const (c := H)).mul (hL ξ))
    have h := (hQ ξ).fun_smul hm
    simpa only [f, Function.comp_apply, highRiccatiTest, one_smul] using h
  have hd : ContDiff ℝ ∞ (fun x ↦ f x ξ i j - p ξ i j) :=
    ((contDiff_pi.1 ((contDiff_pi.1 hf) i)) j).sub contDiff_const
  have hs : tsupport (fun x ↦ f x ξ i j - p ξ i j) ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    by_contra h
    apply hx
    change f x ξ i j - p ξ i j = 0
    dsimp only [f, p]
    rw [(hext x ξ h).1, (hext x ξ h).2, sub_self]
  exact weylShiftSymbol_highRiccatiShiftAmplitude f p i j y ξ
    (hd.of_le (by simp)) (hK.of_isClosed_subset (isClosed_tsupport _) hs)

/-- At infinite radius the Fourier amplitude is the amplitude of the
compactified slow test on its coordinate projection. -/
theorem weylShiftSymbol_highRiccatiTestAtInfinity
    {K : Set Space} (hK : IsCompact K) (other : Bool)
    {Q : Space → Space → ℝ} {Q₀ : Space → ℝ}
    (hQ : ∀ ξ, ContDiff ℝ ∞ (fun y ↦ Q y ξ))
    (hext : ∀ y ξ, y ∉ K → Q y ξ = Q₀ ξ)
    (i j : Fin 2) (y ξ : Space) :
    let A := highRiccatiShiftAmplitude
      (fun x η ↦ highRiccatiTestAtInfinity other (Q x η))
      (fun η ↦ highRiccatiTestAtInfinity other (Q₀ η)) i j
    Integrable (fun z ↦ A z ξ) highSignedShiftMeasure ∧
      weylShiftSymbol highSignedShiftMeasure A y ξ = highRiccatiTestAtInfinity other (Q y ξ) i j := by
  intro A
  let f (x η : Space) := highRiccatiTestAtInfinity other (Q x η)
  let p (η : Space) := highRiccatiTestAtInfinity other (Q₀ η)
  have hd : ContDiff ℝ ∞ (fun x ↦ f x ξ i j - p ξ i j) := by
    simpa only [f, p, highRiccatiTestAtInfinity, Matrix.smul_apply] using
      (((hQ ξ).smul_const (riccatiSignMetric other 0 i j)).sub
        (contDiff_const (c := Q₀ ξ • riccatiSignMetric other 0 i j)))
  have hs : tsupport (fun x ↦ f x ξ i j - p ξ i j) ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    by_contra h
    apply hx
    change f x ξ i j - p ξ i j = 0
    dsimp only [f, p]
    rw [hext x ξ h, sub_self]
  exact weylShiftSymbol_highRiccatiShiftAmplitude f p i j y ξ
    (hd.of_le (by simp)) (hK.of_isClosed_subset (isClosed_tsupport _) hs)

section PartialJets

variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_iteratedFDeriv_affine_le {G : Y → E} (hG : ContDiff ℝ ∞ G)
    (L : X →L[ℝ] Y) (hL : ‖L‖ ≤ 1) (v : Y) (x : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ G (v + L y)) x‖ ≤
      ‖iteratedFDeriv ℝ n G (v + L x)‖ := by
  have htranslate : ContDiff ℝ ∞ (fun y ↦ G (v + y)) :=
    hG.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ n ((fun y ↦ G (v + y)) ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right htranslate x (by simp : (n : ℕ∞ω) ≤ ∞),
    iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hL)

private theorem covector_fderiv_eq_comp_inr {F : X × Y → E} (hF : ContDiff ℝ ∞ F)
    (x : X × Y) :
    fderiv ℝ (fun y ↦ F (x.1, y)) x.2 =
      (fderiv ℝ F x).comp (ContinuousLinearMap.inr ℝ X Y) := by
  have hI : HasFDerivAt (fun y : Y ↦ (x.1, y)) (ContinuousLinearMap.inr ℝ X Y) x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  exact ((hF.differentiable (by simp) x).hasFDerivAt.comp x.2 hI).fderiv

private theorem contDiff_covector_fderiv {F : X × Y → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x : X × Y ↦ fderiv ℝ (fun y ↦ F (x.1, y)) x.2) := by
  let J := ContinuousLinearMap.inr ℝ X Y
  let L := (ContinuousLinearMap.compL ℝ Y (X × Y) E).flip J
  have hd := hF.fderiv_right (m := ∞) (by simp)
  have he : (fun x : X × Y ↦ fderiv ℝ (fun y ↦ F (x.1, y)) x.2) = L ∘ fderiv ℝ F :=
    funext (covector_fderiv_eq_comp_inr hF)
  rw [he]
  exact L.contDiff.comp hd

private theorem norm_iteratedFDeriv_covector_fderiv_le {F : X × Y → E}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : X × Y) :
    ‖iteratedFDeriv ℝ n (fun z : X × Y ↦ fderiv ℝ (fun y ↦ F (z.1, y)) z.2) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) F x‖ := by
  let J := ContinuousLinearMap.inr ℝ X Y
  let L := (ContinuousLinearMap.compL ℝ Y (X × Y) E).flip J
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun A ↦ by
    change ‖A.comp J‖ ≤ 1 * ‖A‖
    have hJ : ‖J‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ X Y
    rw [one_mul]
    exact (A.opNorm_comp_le J).trans (mul_le_of_le_one_right (norm_nonneg A) hJ)
  have he : (fun z : X × Y ↦ fderiv ℝ (fun y ↦ F (z.1, y)) z.2) = L ∘ fderiv ℝ F :=
    funext (covector_fderiv_eq_comp_inr hF)
  rw [he, ← norm_iteratedFDeriv_fderiv]
  exact (L.norm_iteratedFDeriv_comp_left (hF.fderiv_right (m := ∞) (by simp)).contDiffAt
    (by simp)).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

/-- A full ambient jet bounds the spatial jet of the first covector
derivative. The restriction maps have operator norm at most one. -/
theorem norm_iteratedFDeriv_spatial_covector_le {F : X × Y → E} (hF : ContDiff ℝ ∞ F)
    (n : ℕ) (x : X) (ξ : Y) :
    ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (fun η ↦ F (y, η)) ξ) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) F (x, ξ)‖ := by
  let J := ContinuousLinearMap.inl ℝ X Y
  let G := fun z : X × Y ↦ fderiv ℝ (fun η ↦ F (z.1, η)) z.2
  have h := norm_iteratedFDeriv_affine_le (contDiff_covector_fderiv hF)
    J (ContinuousLinearMap.norm_inl_le_one (𝕜 := ℝ) (E := X) (F := Y)) (0, ξ) x n
  have he : (fun y ↦ G ((0, ξ) + J y)) = fun y ↦ fderiv ℝ (fun η ↦ F (y, η)) ξ := by
    funext y
    simp only [G, J, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero]
  change ‖iteratedFDeriv ℝ n (fun y ↦ G ((0, ξ) + J y)) x‖ ≤
    ‖iteratedFDeriv ℝ n G ((0, ξ) + J x)‖ at h
  rw [he] at h
  simp only [J, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] at h
  exact h.trans (norm_iteratedFDeriv_covector_fderiv_le hF n (x, ξ))

/-- A full ambient jet bounds the spatial jet of the second covector
derivative, with the two covector slots counted in the derivative order. -/
theorem norm_iteratedFDeriv_spatial_covector_second_le
    {F : X × Y → E} (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : X) (ξ : Y) :
    ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (fderiv ℝ (fun η ↦ F (y, η))) ξ) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 2) F (x, ξ)‖ := by
  let G := fun z : X × Y ↦ fderiv ℝ (fun η ↦ F (z.1, η)) z.2
  exact (norm_iteratedFDeriv_spatial_covector_le (F := G)
    (contDiff_covector_fderiv hF) n x ξ).trans
      (norm_iteratedFDeriv_covector_fderiv_le hF (n + 1) (x, ξ))

end PartialJets

/-- Norms of the joint normalized jet control the spatial jets of the
physical symbol, its first covector derivative, and its second covector
derivative. Each covector derivative brings one inverse reference scale. -/
theorem high_riccati_physical_slice_jet_bounds
    {F : Space × Space → ℂ} (hF : ContDiff ℝ ∞ F) {R B : ℝ} (hR : 0 < R)
    (n : ℕ) (y ξ : Space)
    (hjet : ∀ (j : ℕ), n ≤ j → j ≤ n + 2 → ‖iteratedFDeriv ℝ j
      (fun x : Space × Space ↦ F (x.1, R • x.2)) (y, ξ)‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun x ↦ F (x, R • ξ)) y‖ ≤ B ∧
    ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fun η ↦ F (x, η)) (R • ξ)) y‖ ≤
      B * R ^ (-1 : ℝ) ∧
    ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (fun η ↦ F (x, η))) (R • ξ)) y‖ ≤
      B * R ^ (-2 : ℝ) := by
  let F₁ (p : Space × Space) := F (p.1, R • p.2)
  have hF₁ : ContDiff ℝ ∞ F₁ :=
    hF.comp (contDiff_fst.prodMk ((contDiff_const (c := R)).fun_smul contDiff_snd))
  let J := ContinuousLinearMap.inl ℝ Space Space
  have hbase := norm_iteratedFDeriv_affine_le hF₁ J
    (ContinuousLinearMap.norm_inl_le_one (𝕜 := ℝ) (E := Space) (F := Space)) (0, ξ) y n
  have hbase' : ‖iteratedFDeriv ℝ n (fun x ↦ F (x, R • ξ)) y‖ ≤ B := by
    have he : (fun x ↦ F₁ ((0, ξ) + J x)) = fun x ↦ F (x, R • ξ) := by
      funext x
      simp only [F₁, J, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero]
    rw [he] at hbase
    exact hbase.trans (by
      simpa only [J, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using
        hjet n le_rfl (Nat.le_add_right _ _))
  let G₁ (x : Space × Space) := fderiv ℝ (fun η ↦ F (x.1, η)) x.2
  let G₂ (x : Space × Space) := fderiv ℝ (fderiv ℝ (fun η ↦ F (x.1, η))) x.2
  have hG₁ : ContDiff ℝ ∞ G₁ := contDiff_covector_fderiv hF
  have hG₂ : ContDiff ℝ ∞ G₂ := contDiff_covector_fderiv hG₁
  have hG₁s : ContDiff ℝ ∞ (fun x ↦ G₁ (x, R • ξ)) :=
    hG₁.comp (contDiff_id.prodMk contDiff_const)
  have hG₂s : ContDiff ℝ ∞ (fun x ↦ G₂ (x, R • ξ)) :=
    hG₂.comp (contDiff_id.prodMk contDiff_const)
  have h₁ x :
      fderiv ℝ (fun η ↦ F₁ (x, η)) = fun η ↦ R • G₁ (x, R • η) :=
    funext fun η ↦ fderiv_comp_smul (f := fun u : Space ↦ F (x, u)) (x := η) R
  have h₂ x : fderiv ℝ (fderiv ℝ (fun η ↦ F₁ (x, η))) ξ = R ^ 2 • G₂ (x, R • ξ) := by
    have hd : DifferentiableAt ℝ (fun z : Space ↦ G₁ (x, R • z)) ξ :=
      (hG₁.comp ((contDiff_const (c := x)).prodMk
        ((contDiff_const (c := R)).fun_smul contDiff_id))).differentiable (by simp) ξ
    rw [h₁ x, fderiv_fun_const_smul hd R,
      fderiv_comp_smul (f := fun z : Space ↦ G₁ (x, z)), smul_smul, pow_two]
  have hd₁ := (norm_iteratedFDeriv_spatial_covector_le hF₁ n y ξ).trans
    (hjet (n + 1) (Nat.le_add_right _ _) (by omega))
  have hd₂ := (norm_iteratedFDeriv_spatial_covector_second_le hF₁ n y ξ).trans
    (hjet (n + 2) (Nat.le_add_right _ _) le_rfl)
  simp_rw [h₁] at hd₁
  simp_rw [h₂] at hd₂
  rw [iteratedFDeriv_const_smul_apply' (hG₁s.of_le (by simp)).contDiffAt,
    norm_smul, Real.norm_of_nonneg hR.le] at hd₁
  rw [iteratedFDeriv_const_smul_apply' (hG₂s.of_le (by simp)).contDiffAt] at hd₂
  refine ⟨hbase', ?_, ?_⟩
  · change ‖iteratedFDeriv ℝ n (fun x ↦ G₁ (x, R • ξ)) y‖ ≤ _
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (le_div_iff₀ hR).2 (by simpa only [mul_comm] using hd₁)
  · change ‖iteratedFDeriv ℝ n (fun x ↦ G₂ (x, R • ξ)) y‖ ≤ _
    rw [show (-2 : ℝ) = -(2 : ℝ) from rfl, Real.rpow_neg hR.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    let T := iteratedFDeriv ℝ n (fun x ↦ G₂ (x, R • ξ)) y
    have hR₂ : 0 < R ^ 2 := pow_pos hR 2
    calc
      ‖T‖ = ‖(R ^ 2)⁻¹ • (R ^ 2 • T)‖ := congrArg norm (inv_smul_smul₀ hR₂.ne' T).symm
      _ ≤ ‖(R ^ 2)⁻¹‖ * ‖R ^ 2 • T‖ := by
        let c : ℝ := (R ^ 2)⁻¹
        let U := R ^ 2 • T
        refine ContinuousMultilinearMap.opNorm_le_bound
          (mul_nonneg (norm_nonneg c) (norm_nonneg U)) fun w ↦ ?_
        change ‖c • U w‖ ≤ (‖c‖ * ‖U‖) * ∏ i, ‖w i‖
        have hc (A : Space →L[ℝ] (Space →L[ℝ] ℂ)) : ‖c • A‖ ≤ ‖c‖ * ‖A‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg c) (norm_nonneg A))
            fun z ↦ ?_
          change ‖c • A z‖ ≤ (‖c‖ * ‖A‖) * ‖z‖
          rw [mul_assoc]
          exact (ContinuousLinearMap.opNorm_smul_le c (A z)).trans
            (mul_le_mul_of_nonneg_left (A.le_opNorm z) (norm_nonneg c))
        rw [mul_assoc]
        exact (hc (U w)).trans (mul_le_mul_of_nonneg_left (U.le_opNorm w) (norm_nonneg c))
      _ ≤ B * (R ^ 2)⁻¹ := by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hR₂.le), mul_comm B]
        exact mul_le_mul_of_nonneg_left hd₂ (inv_nonneg.mpr hR₂.le)

/-- The unit-chart jet bounds pass to the weighted covector coefficients of
the actual Fourier amplitude. The same construction includes an exterior
atom, with its constant-in-space symbol evaluated in the unit chart. -/
theorem exists_high_riccati_shift_bounds_of_normalized_jets
    {K : Set Space} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Space → Space → Mat} {p : Space → Mat} {L : ℝ} (i j : Fin 2),
      0 ≤ L →
      (let a : Space → Space → ℂ := fun y ξ ↦ f y ξ i j - p ξ i j
       ContDiff ℝ ∞ (Function.uncurry a) ∧
       (∀ ξ, tsupport (fun y ↦ a y ξ) ⊆ K) ∧
       ∀ n ≤ 14, ∀ y ξ, ‖iteratedFDeriv ℝ n
         (fun x : Space × Space ↦ a x.1 (japaneseBracket ξ • x.2))
         (y, (japaneseBracket ξ)⁻¹ • ξ)‖ ≤ L) →
      (let e : Space → ℂ := fun ξ ↦ p ξ i j
       ContDiff ℝ ∞ e ∧
       ∀ n ≤ 2, ∀ ξ, ‖iteratedFDeriv ℝ n
         (fun x : Space × Space ↦ e (japaneseBracket ξ • x.2))
         (0, (japaneseBracket ξ)⁻¹ • ξ)‖ ≤ L) →
      ∃ B : WeylAmplitudeBounds (highRiccatiShiftAmplitude f p i j) 0,
        B.C₀ = C * L ∧ B.C₁ = C * L ∧ B.C₂ = C * L := by
  obtain ⟨C, hC, hb⟩ := exists_high_riccati_shift_amplitude_bounds hK
  refine ⟨C, hC, ?_⟩
  intro f p L i j hL hA hE
  let a (y ξ : Space) := f y ξ i j - p ξ i j
  let e (ξ : Space) := p ξ i j
  obtain ⟨ha, hs, hja⟩ := hA
  obtain ⟨he, hje⟩ := hE
  have hcompact (n : ℕ) (hn : n ≤ 12) (y ξ : Space) :=
    high_riccati_physical_slice_jet_bounds (F := Function.uncurry a) ha
      (japaneseBracket_pos ξ) n y ((japaneseBracket ξ)⁻¹ • ξ)
      (fun k _ hk ↦ hja k (by omega) y ξ)
  have hexterior (ξ : Space) :=
    high_riccati_physical_slice_jet_bounds (F := fun z : Space × Space ↦ e z.2)
      (he.comp contDiff_snd) (japaneseBracket_pos ξ) 0 0 ((japaneseBracket ξ)⁻¹ • ξ)
      (fun k _ hk ↦ hje k hk ξ)
  have hcancel (ξ : Space) : japaneseBracket ξ • ((japaneseBracket ξ)⁻¹ • ξ) = ξ :=
    smul_inv_smul₀ (japaneseBracket_pos ξ).ne' ξ
  refine hb i j hL ⟨ha, hs, ?_, ?_, ?_⟩ ⟨he.of_le (by simp), ?_, ?_, ?_⟩
  · intro n hn y ξ
    simpa only [Function.uncurry_apply_pair, hcancel] using (hcompact n hn y ξ).1
  · intro n hn y ξ
    simpa only [Function.uncurry_apply_pair, hcancel] using (hcompact n hn y ξ).2.1
  · intro n hn y ξ
    simpa only [Function.uncurry_apply_pair, hcancel] using (hcompact n hn y ξ).2.2
  · intro ξ
    simpa only [norm_iteratedFDeriv_zero, hcancel] using (hexterior ξ).1
  · intro ξ
    simpa only [norm_iteratedFDeriv_zero, hcancel] using (hexterior ξ).2.1
  · intro ξ
    simpa only [norm_iteratedFDeriv_zero, hcancel] using (hexterior ξ).2.2

/-- The full cutoff sign test has uniform derivatives of every order up to
the chosen finite order in a chart with bounded geometric jets. -/
theorem exists_high_riccati_test_jet_bound
    {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (m : ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {q g : X → ℝ} {S : Set X} {N θ : ℝ} (other : Bool),
      ContDiff ℝ ∞ q → ContDiff ℝ ∞ g →
      max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N →
      (∀ x ∈ tsupport q, 10 * N < Real.exp (g x)) →
      (∀ x ∈ S ∩ tsupport q, ∀ i ≤ m, ‖iteratedFDeriv ℝ i q x‖ ≤ B) →
      (∀ x ∈ S ∩ tsupport q, ∀ (i : ℕ), 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i) →
      ContDiff ℝ ∞ (fun y ↦ highRiccatiTest other a V N θ (Real.exp (g y)) (q y)) ∧
      ∀ n ≤ m, ∀ x ∈ S, ‖iteratedFDeriv ℝ n
        (fun y ↦ highRiccatiTest other a V N θ (Real.exp (g y)) (q y)) x‖ ≤ C := by
  classical
  choose c hc hb using fun n ↦ exists_high_riccati_correction_jet_bound ha hV hper n hB hD
  let C₀ := ∑ n ∈ Finset.range (m + 1), c n
  let K := ‖riccatiSignMetric false 0‖ + ‖riccatiSignMetric true 0‖
  have hK : 0 ≤ K := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun n _ ↦ hc n)
  refine ⟨C₀ + B * K, add_nonneg hC₀ (mul_nonneg hB hK), ?_⟩
  intro X _ _ q g S N θ other hq hg hN hs hqB hgD
  let s := Ioi (max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))))
  let F (y : X) := highRiccatiTest other a V N θ (Real.exp (g y)) (q y)
  let P := riccatiSignMetric other 0
  let G (y : X) := q y • P
  have hN₁ : 1 < 10 * N := (le_max_left _ _).trans_lt hN
  have hNp : 0 < N := by linarith only [hN₁]
  have hf : ContDiffOn ℝ ∞ (fun k ↦ riccatiSignMetric other
      (wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ)) s :=
    contDiffOn_high_riccati_metric ha hV hper other θ
  have hF : ContDiff ℝ ∞ F := by
    have he : F = fun x ↦ q x • riccatiSignMetric other
        (wienerEval (riccatiSolution a (stripFourierCoeff V) (Real.exp (g x))) θ) := by
      funext x
      by_cases hx : x ∈ tsupport q
      · exact high_riccati_test_eq_on_high_support other a V N θ _ _ hNp (hs x hx)
      · have hqx := image_eq_zero_of_notMem_tsupport hx
        simp only [F, highRiccatiTest, hqx, zero_smul]
    rw [he]
    exact contDiff_cutoff_log_profile isOpen_Ioi hq hg hf (fun x hx ↦ hN.trans (hs x hx))
  refine ⟨hF, ?_⟩
  intro n hn x hxS
  change ‖iteratedFDeriv ℝ n F x‖ ≤ C₀ + B * K
  by_cases hx : x ∈ tsupport q
  · have hn₀ : c n ≤ C₀ := Finset.single_le_sum (f := c) (fun j _ ↦ hc j)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    have hFG : ‖iteratedFDeriv ℝ n (fun y ↦ F y - G y) x‖ ≤ C₀ :=
      (hb n other hq.contDiffAt hg.contDiffAt hN (hs x hx)
        (fun i hi ↦ hqB x ⟨hxS, hx⟩ i (hi.trans hn))
        (fun i hi hi' ↦ hgD x ⟨hxS, hx⟩ i hi (hi'.trans hn))).trans
        ((div_le_self (hc n) (one_le_pow₀ hN₁.le)).trans hn₀)
    have hP : ‖P‖ ≤ K := by
      cases other
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    have hG : ContDiff ℝ ∞ G := hq.smul_const P
    have hGB : ‖iteratedFDeriv ℝ n G x‖ ≤ B * K := by
      rw [show G = fun y ↦ q y • P from rfl,
        iteratedFDeriv_smul_const_apply (hq.contDiffAt.of_le (by simp))]
      refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hB hK) ?_
      intro w
      change ‖iteratedFDeriv ℝ n q x w • P‖ ≤ (B * K) * ∏ i, ‖w i‖
      rw [norm_smul]
      have hqw := ((iteratedFDeriv ℝ n q x).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hqB x ⟨hxS, hx⟩ n hn)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      exact (mul_le_mul hqw hP (norm_nonneg _) (mul_nonneg hB
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq (by ring)
    have he : F = fun y ↦ (F y - G y) + G y := funext fun y ↦ (sub_add_cancel _ _).symm
    rw [he]
    change ‖iteratedFDeriv ℝ n ((fun y ↦ F y - G y) + G) x‖ ≤ _
    rw [iteratedFDeriv_add_apply ((hF.sub hG).contDiffAt.of_le (by simp))
      (hG.contDiffAt.of_le (by simp))]
    exact (norm_add_le _ _).trans (add_le_add hFG hGB)
  · have he : F =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change q y = 0 at hy
      simp only [F, highRiccatiTest, hy, zero_smul, Pi.zero_apply]
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact add_nonneg hC₀ (mul_nonneg hB hK)

/-- The actual cutoff sign-test amplitude has uniform weighted Weyl
coefficients when the unit-chart jets of the slow test and logarithmic
metric frequency are bounded. The exterior is recovered using the same
bounds at any spatial point outside the compact perturbation. -/
theorem exists_high_riccati_test_amplitude_bounds
    {K : Set Space} (hK : IsCompact K) {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {q g : Space × Space → ℝ} {q₀ g₀ : Space → ℝ} {N θ : ℝ}
      (other : Bool) (i j : Fin 2),
      ContDiff ℝ ∞ q → ContDiff ℝ ∞ g →
      max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N →
      (∀ x ∈ tsupport q, 10 * N < Real.exp (g x)) →
      (∀ y ξ, y ∉ K → q (y, ξ) = q₀ ξ ∧ g (y, ξ) = g₀ ξ) →
      (∀ y ξ, let R := japaneseBracket ξ
        let x := (y, R⁻¹ • ξ)
        (y, ξ) ∈ tsupport q →
        (∀ n ≤ 14, ‖iteratedFDeriv ℝ n (fun z : Space × Space ↦ q (z.1, R • z.2)) x‖ ≤ B) ∧
        (∀ (n : ℕ), 1 ≤ n → n ≤ 14 →
          ‖iteratedFDeriv ℝ n (fun z : Space × Space ↦ g (z.1, R • z.2)) x‖ ≤ D ^ n)) →
      ∃ U : WeylAmplitudeBounds
        (highRiccatiTestAmplitude other a V 1 N θ
          (fun y ξ ↦ Real.exp (g (y, ξ))) (fun y ξ ↦ q (y, ξ))
          (fun ξ ↦ Real.exp (g₀ ξ)) q₀ i j) 0,
        U.C₀ = C ∧ U.C₁ = C ∧ U.C₂ = C := by
  obtain ⟨C₁, hC₁, hb⟩ := exists_high_riccati_test_jet_bound ha hV hper 14 hB hD
  obtain ⟨C₂, hC₂, hfourier⟩ := exists_high_riccati_shift_bounds_of_normalized_jets hK
  have hcompl : Kᶜ.Nonempty := by
    by_contra h
    exact hK.ne_univ (compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp h))
  obtain ⟨y₀, hy₀⟩ := hcompl
  refine ⟨C₂ * (2 * C₁), mul_nonneg hC₂ (mul_nonneg (by norm_num) hC₁), ?_⟩
  intro q g q₀ g₀ N θ other i j hq hg hN hs hext hgeo
  let F (x : Space × Space) := highRiccatiTest other a V N θ (Real.exp (g x)) (q x)
  let P (ξ : Space) := highRiccatiTest other a V N θ (Real.exp (g₀ ξ)) (q₀ ξ)
  have he (y ξ : Space) (hy : y ∉ K) : F (y, ξ) = P ξ := by
    dsimp only [F, P]
    rw [(hext y ξ hy).1, (hext y ξ hy).2]
  have hF : ContDiff ℝ ∞ F :=
    (hb (S := ∅) other hq hg hN hs (by simp) (by simp)).1
  have hP : ContDiff ℝ ∞ P := by
    have h := hF.comp ((contDiff_const (c := y₀)).prodMk contDiff_id)
    exact (show (fun ξ ↦ F (y₀, ξ)) = P from funext fun ξ ↦ he y₀ ξ hy₀) ▸ h
  have hPentry : ContDiff ℝ ∞ (fun ξ ↦ P ξ i j) :=
    (contDiff_pi.1 ((contDiff_pi.1 hP) i)) j
  have hFentry : ContDiff ℝ ∞ (fun x ↦ F x i j) :=
    (contDiff_pi.1 ((contDiff_pi.1 hF) i)) j
  let J (R : ℝ) : (Space × Space) →L[ℝ] (Space × Space) :=
    (ContinuousLinearMap.id ℝ Space).prodMap (R • ContinuousLinearMap.id ℝ Space)
  have hJ R (x : Space × Space) : J R x = (x.1, R • x.2) := rfl
  have hjoint (n : ℕ) (hn : n ≤ 14) (y ξ : Space) :
      let R := japaneseBracket ξ
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ F (x.1, R • x.2) i j)
        (y, R⁻¹ • ξ)‖ ≤ C₁ := by
    intro R
    let x : Space × Space := (y, R⁻¹ • ξ)
    have hR : 0 < R := japaneseBracket_pos ξ
    have hx : J R x = (y, ξ) := by
      rw [hJ]
      exact Prod.ext rfl (smul_inv_smul₀ hR.ne' ξ)
    have hsub := tsupport_comp_subset_preimage q (J R).continuous
    have hqs : ∀ z ∈ tsupport (q ∘ J R), 10 * N < Real.exp ((g ∘ J R) z) :=
      fun z hz ↦ hs _ (hsub hz)
    have hgeom z (hz : z ∈ ({x} : Set (Space × Space)) ∩ tsupport (q ∘ J R)) :
        (∀ n ≤ 14, ‖iteratedFDeriv ℝ n (q ∘ J R) z‖ ≤ B) ∧
        (∀ (n : ℕ), 1 ≤ n → n ≤ 14 → ‖iteratedFDeriv ℝ n (g ∘ J R) z‖ ≤ D ^ n) := by
      have hz' : z = x := hz.1
      subst z
      have hmem := hsub hz.2
      change J R x ∈ tsupport q at hmem
      rw [show J R x = (y, ξ) from hx] at hmem
      exact hgeo y ξ hmem
    have hs' := hb (S := {x}) (θ := θ) other (hq.comp (J R).contDiff) (hg.comp (J R).contDiff)
      hN hqs (fun z hz ↦ (hgeom z hz).1) (fun z hz ↦ (hgeom z hz).2)
    exact (norm_iteratedFDeriv_matrix_entry_le
      (hs'.1.contDiffAt.of_le (by simp)) i j).trans (hs'.2 n hn x (mem_singleton x))
  have hpe (n : ℕ) (hn : n ≤ 14) (y ξ : Space) :
      let R := japaneseBracket ξ
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ P (R • x.2) i j)
        (y, R⁻¹ • ξ)‖ ≤ C₁ := by
    intro R
    let E : (Space × Space) →L[ℝ] (Space × Space) :=
      ContinuousLinearMap.inr ℝ Space Space ∘L ContinuousLinearMap.snd ℝ Space Space
    have hE : ‖E‖ ≤ 1 := E.opNorm_le_bound zero_le_one fun x ↦ by
      change ‖((0 : Space), x.2)‖ ≤ 1 * ‖x‖
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul]
      exact norm_snd_le x
    have hh := norm_iteratedFDeriv_affine_le
      (hFentry.comp (J R).contDiff) E hE (y₀, 0) (y, R⁻¹ • ξ) n
    have hf₀ : (fun x : Space × Space ↦ F (J R ((y₀, 0) + E x)) i j) =
        fun x ↦ P (R • x.2) i j := by
      funext x
      change F (y₀ + 0, R • (0 + x.2)) i j = _
      rw [add_zero, zero_add, he y₀ _ hy₀]
    change ‖iteratedFDeriv ℝ n (fun x ↦ F (J R ((y₀, 0) + E x)) i j)
      (y, R⁻¹ • ξ)‖ ≤ _ at hh
    rw [hf₀] at hh
    exact hh.trans (by
      change ‖iteratedFDeriv ℝ n (fun x ↦ F (x.1, R • x.2) i j)
        (y₀ + 0, 0 + R⁻¹ • ξ)‖ ≤ C₁
      rw [add_zero, zero_add]
      exact hjoint n hn y₀ ξ)
  let f (y ξ : Space) := F (y, ξ)
  have hdiff : ContDiff ℝ ∞ (Function.uncurry fun y ξ ↦ f y ξ i j - P ξ i j) :=
    hFentry.sub (hPentry.comp contDiff_snd)
  have hsupp ξ : tsupport (fun y ↦ f y ξ i j - P ξ i j) ⊆ K := by
    refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
    by_contra h
    exact hy (show F (y, ξ) i j - P ξ i j = 0 by rw [he y ξ h, sub_self])
  have hAc (n : ℕ) (hn : n ≤ 14) (y ξ : Space) :
      let R := japaneseBracket ξ
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦
        f x.1 (R • x.2) i j - P (R • x.2) i j) (y, R⁻¹ • ξ)‖ ≤ 2 * C₁ := by
    intro R
    have hf' := hFentry.comp (J R).contDiff
    have hp' := hPentry.comp
      (((contDiff_const (c := R)).fun_smul contDiff_snd) :
        ContDiff ℝ ∞ (fun x : Space × Space ↦ R • x.2))
    have hD := iteratedFDeriv_sub_apply (i := n)
      (x := (y, R⁻¹ • ξ)) (hf'.contDiffAt.of_le (by simp)) (hp'.contDiffAt.of_le (by simp))
    change ‖iteratedFDeriv ℝ n
      (((fun x ↦ F x i j) ∘ J R) - ((fun z ↦ P z i j) ∘ fun x : Space × Space ↦ R • x.2))
      (y, R⁻¹ • ξ)‖ ≤ _
    rw [hD]
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    change ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ F (x.1, R • x.2) i j)
      (y, R⁻¹ • ξ)‖ +
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ P (R • x.2) i j)
        (y, R⁻¹ • ξ)‖ ≤ C₁ + C₁
    exact add_le_add (hjoint n hn y ξ) (hpe n hn y ξ)
  have hEx (n : ℕ) (hn : n ≤ 2) (ξ : Space) :
      let R := japaneseBracket ξ
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ P (R • x.2) i j)
        (0, R⁻¹ • ξ)‖ ≤ 2 * C₁ :=
    (hpe n (hn.trans (by norm_num)) 0 ξ).trans (by linarith only [hC₁])
  have hamp : highRiccatiTestAmplitude other a V 1 N θ
      (fun y ξ ↦ Real.exp (g (y, ξ))) (fun y ξ ↦ q (y, ξ))
      (fun ξ ↦ Real.exp (g₀ ξ)) q₀ i j = highRiccatiShiftAmplitude f P i j := by
    unfold highRiccatiTestAmplitude
    simp only [one_mul, f, F, P]
  exact (congrArg (fun u : Space → Space → ℂ ↦
    ∃ U : WeylAmplitudeBounds u 0, U.C₀ = C₂ * (2 * C₁) ∧
      U.C₁ = C₂ * (2 * C₁) ∧ U.C₂ = C₂ * (2 * C₁)) hamp).mpr
      (hfourier (f := f) (p := P) (L := 2 * C₁) i j (mul_nonneg (by norm_num) hC₁)
        ⟨hdiff, hsupp, hAc⟩ ⟨hPentry, hEx⟩)

end NLW
