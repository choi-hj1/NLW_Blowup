module

public import NLW.Acoustic.LogBandBracketEstimate
public import NLW.Acoustic.LogBandCommutatorRemainder

/-! # Retained drift and separated errors for logarithmic-band tests -/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "FT" => ℝ × Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "e₃" => EuclideanSpace.basisFun (Fin 3) ℝ

private def logBandCoordinate (i : Fin 3) : Space →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i

private theorem hasFDerivAt_logBandDriftHamiltonian
    {B : Fin 3 → Space → ℝ} {y z : Space} (hB : ∀ i, DifferentiableAt ℝ (B i) y) :
    HasFDerivAt (Function.uncurry (logBandDriftHamiltonian B))
      (Complex.ofRealCLM.comp (∑ i,
        (z i • ((fderiv ℝ (B i) y).comp (ContinuousLinearMap.fst ℝ Space Space)) +
        B i y • ((logBandCoordinate i).comp (ContinuousLinearMap.snd ℝ Space Space))))) (y, z) := by
  apply Complex.ofRealCLM.hasFDerivAt.comp (y, z)
  have h (i : Fin 3) : HasFDerivAt (fun p : Space × Space ↦ B i p.1 * p.2 i)
      (z i • ((fderiv ℝ (B i) y).comp (ContinuousLinearMap.fst ℝ Space Space)) +
        B i y • ((logBandCoordinate i).comp (ContinuousLinearMap.snd ℝ Space Space))) (y, z) := by
    rw [add_comm]
    exact ((hB i).hasFDerivAt.comp (y, z) (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt).mul
      ((logBandCoordinate i).comp (ContinuousLinearMap.snd ℝ Space Space)).hasFDerivAt
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ h i

/-- For (8.30): on the plateau the first ordered drift products differ by twice `i` times the
Hamilton derivative of the test. The formula uses physical base derivatives and derivatives in the
scaled covector. -/
theorem logBand_retained_drift_ordered_sub_eq
    {B : Fin 3 → Space → ℝ} {χ : Space → ℝ} {q : Space → Space → Mat}
    {U : Set Space} {c : ℝ} (hc : 0 < c) (hB : ∀ i, Differentiable ℝ (B i))
    (hs : ∀ y z, q y z ≠ 0 → z ∈ U)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    (y z : Space) (i j : Fin 2) :
    let Q := Function.uncurry (fun x ζ ↦ q x ζ i j)
    let d := logBandRetainedDrift B χ
    narrowWindowOrderedBracket d q y z i j - narrowWindowOrderedBracket q d y z i j =
      (2 * Complex.I) * ∑ k : Fin 3,
        ((B k y : ℂ) * fderiv ℝ Q (y, z) (e₃ k, 0) -
          ((∑ l : Fin 3, z l * fderiv ℝ (B l) y (e₃ k) : ℝ) : ℂ) *
            fderiv ℝ Q (y, z) (0, e₃ k)) := by
  intro Q d
  have hd (p : Space × Space) :=
    hasFDerivAt_logBandDriftHamiltonian (z := p.2) (fun k ↦ hB k p.1)
  obtain ⟨hl, hr⟩ := logBand_retained_drift_brackets hc
    (fun p ↦ (hd p).differentiableAt) hs hsep
  have hx (k : Fin 3) :
      fderiv ℝ (Function.uncurry (logBandDriftHamiltonian B)) (y, z) (e₃ k, 0) =
        ((∑ l : Fin 3, z l * fderiv ℝ (B l) y (e₃ k) : ℝ) : ℂ) := by
    rw [(hd (y, z)).fderiv]
    simp [smul_eq_mul]
  have hz (k : Fin 3) :
      fderiv ℝ (Function.uncurry (logBandDriftHamiltonian B)) (y, z) (0, e₃ k) =
        (B k y : ℂ) := by
    rw [(hd (y, z)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      sum_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      map_zero, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, zero_add]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp [logBandCoordinate, EuclideanSpace.basisFun_apply]
    · intro l _ hl
      simp [logBandCoordinate, EuclideanSpace.basisFun_apply, hl]
    · simp
  dsimp only [d]
  rw [hl, hr]
  simp only [Matrix.smul_apply, smul_eq_mul, logBandDriftHamilton,
    narrowWindowScalarOrderedBracket, narrowWindowCovectorJet, narrowWindowSpatialJet, hx, hz, Q]
  ring

local notation "μ[" τ "]" => Measure.prod τ (volume : Measure Space)

/-- In a pairing as in (8.21), with the ramp of the formal proof: isolate the differentiations of
the cutoff and of the ramp that are not estimated by the potential and cutoff-velocity bounds. The
subtraction is from the full commutator on the original test. -/
theorem physicalLevelOperator_ramped_commutator_split
    {r A R lo hi c b : ℝ} {H : ℝ → ℝ} {B : Fin 3 → FT → ℝ}
    {g : Fin 3 → Fin 3 → FT → ℝ} {w V : FT → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hc : 0 < c) (hell : ∀ (z : FT) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hV : ContDiff ℝ ∞ V) (z : FT) :
    let P := physicalLevelOperator B g V b
    let P₀ := physicalLevelOperator B g 0 b
    let Q := levelMidpointHighCutoff r H g lo hi
    let θ := levelRamp A R
    let e := levelPhysicalCoordinates
    let k₁ := physicalLevelWeylKernel (levelMidpointDiagonal r)
      (levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi))
    P (fun x ↦ θ x.1 * Q w x) z - θ z.1 * Q (P w) z =
      (θ z.1 * (P₀ (Q w) z - Q (P₀ w) z) +
        (2 * deriv θ z.1) * (-physicalLevelKernelTest k₁ w z +
          (∑ j, scalarSkewDirection (scalarSpatialDirection j) (B j ∘ e) (Q w ∘ e) (e.symm z)) +
          b * Q w z) + deriv (deriv θ) z.1 * Q w z) +
      (2 * deriv θ z.1) * Q (physicalLevelTimeDerivative w) z -
      θ z.1 * (Q (V * w) z - V z * Q w z) := by
  intro P P₀ Q θ e k₁
  have h₁ := physicalLevelOperator_ramped_potential_difference (r := r) (A := A) (R := R)
    (b := b) hH hHp hg hc hell hlo hhi hB hw hwc hV (contDiff_const (c := (0 : ℝ))) z
  dsimp only at h₁
  change (P (fun x ↦ θ x.1 * Q w x) z - θ z.1 * Q (P w) z) -
      (P₀ (fun x ↦ θ x.1 * Q w x) z - θ z.1 * Q (P₀ w) z) =
      -θ z.1 * (Q ((V - 0) * w) z - (V z - 0) * Q w z) at h₁
  simp only [sub_zero] at h₁
  have h₂ := physicalLevelOperator_ramped_midpoint_commutator (r := r) (A := A) (R := R)
    (V := (0 : FT → ℝ)) (b := b) hH hHp hg hc hell hlo hhi hw hwc hB z
  dsimp only at h₂
  dsimp only [P, P₀, Q, θ, e, k₁] at h₁ ⊢
  linear_combination h₁ + h₂

private theorem logBand_sq_add_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (_hg : MemLp g 2 μ) :
    lpNorm (f + g) 2 μ ^ 2 ≤ 2 * (lpNorm f 2 μ ^ 2 + lpNorm g 2 μ ^ 2) := by
  refine (pow_le_pow_left₀ lpNorm_nonneg (lpNorm_add_le hf (by norm_num) (g := g)) 2).trans ?_
  nlinarith only [sq_nonneg (lpNorm f 2 μ - lpNorm g 2 μ)]

/-- In a pairing as in (8.21), with the ramp of the formal proof: the potential and
differentiated-input ramp terms of `physicalLevelOperator_ramped_commutator_split`, together, have
inverse-length squared norm. The velocity on the right is the actual midpoint cutoff of the time
derivative; it is not replaced by a spatial bracket norm. -/
theorem exists_levelMidpoint_ramp_velocity_sub_potential_sq_le_inv_length
    {lo hi c D L : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hD : 0 ≤ D) (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {τ : Measure ℝ} [IsFiniteMeasureOnCompacts τ]
      {h N r A R radius : ℝ} {H : ℝ → ℝ} {T : Set ℝ} {x₀ : Space}
      {g : Fin 3 → Fin 3 → FT → ℝ} {w V : FT → ℝ},
      0 < h → 0 < N → N ≤ Real.log (1 / h) → 0 < r → 0 < R → N ≤ R ^ 2 → IsCompact T →
      (∀ᵐ a ∂τ, H a ≤ h) → ContDiff ℝ ∞ H → (∀ a, 0 < H a) →
      (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : FT) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      (∀ᵐ a ∂τ, ∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ᵐ a ∂τ, ∀ x y : Space, |V (a, x) - V (a, y)| ≤ L * ‖x - y‖) →
      ContDiff ℝ ∞ w → HasCompactSupport w → ContDiff ℝ ∞ V →
      tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius →
      let Q := levelMidpointHighCutoff r H g lo hi
      let v := Q (physicalLevelTimeDerivative w)
      let f := fun z ↦ (((2 * deriv (levelRamp A R) z.1) * v z -
        levelRamp A R z.1 * (Q (V * w) z - V z * Q w z) : ℝ) : ℂ)
      MemLp f 2 μ[τ] ∧ lpNorm f 2 μ[τ] ^ 2 ≤ C / N *
        (lpNorm v 2 μ[τ] ^ 2 + lpNorm (fun z ↦ (w z : ℂ)) 2 μ[τ] ^ 2) := by
  obtain ⟨C₁, hC₁, hvel⟩ := exists_levelMidpoint_ramp_velocity_sq_le_inv_length
  obtain ⟨C₂, hC₂, hpot⟩ := exists_levelMidpoint_potential_commutator_sq_le_inv_length hlo hhi hc hD hL
  refine ⟨2 * (C₁ + C₂), by positivity, ?_⟩
  intro τ _ h N r A R rad H T x₀ g w V hh hN hNlog hr hR hNR hT hsmall hH hHp hg hell
    hgb hLip hw hwc hV hs Q v f
  have hw₂ : MemLp (fun z ↦ (w z : ℂ)) 2 μ[τ] :=
    (Complex.continuous_ofReal.comp hw.continuous).memLp_of_hasCompactSupport
      (hwc.comp_left rfl)
  obtain ⟨_, hv, hvn⟩ := hvel (τ := τ) (A := A) hr hR hN hNR hT hH hHp hg hc hell hlo hhi hw hwc hs
  let u := fun z : FT ↦ (2 * deriv (levelRamp A R) z.1) * v z
  let u' := fun z ↦ (u z : ℂ)
  have hu' : MemLp u' 2 μ[τ] := hv.congr_norm
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    (.of_forall fun _ ↦ (Complex.norm_real _).symm)
  have hun : lpNorm u' 2 μ[τ] = lpNorm u 2 μ[τ] := by
    rw [← lpNorm_norm hu'.aestronglyMeasurable, ← lpNorm_norm hv.aestronglyMeasurable]
    congr 1
    exact funext fun _ ↦ Complex.norm_real _
  obtain ⟨hp, hpn⟩ := hpot (r := r) hh hN hNlog hsmall hH hHp hg hell hgb hLip hw hwc hV hw₂
  let p := fun z : FT ↦ ((Q (V * w) z - V z * Q w z : ℝ) : ℂ)
  let p' := fun z : FT ↦ -(levelRamp A R z.1 : ℂ) * p z
  have hm : AEStronglyMeasurable p' μ[τ] :=
    (((Complex.continuous_ofReal.comp (contDiff_levelRamp A R).continuous).neg.measurable.comp
      measurable_fst).aestronglyMeasurable.mul hp.aestronglyMeasurable)
  have hb (z : FT) : ‖p' z‖ ≤ ‖p z‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    unfold levelRamp
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  have hp' : MemLp p' 2 μ[τ] := hp.mono hm (.of_forall hb)
  have hpn' := (lpNorm_mono_real hp.norm hb).trans_eq (lpNorm_norm hp.aestronglyMeasurable 2)
  have he : f = u' + p' := by
    funext z
    simp only [f, u', u, p', p, Pi.add_apply, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [he]
  refine ⟨hu'.add hp', (logBand_sq_add_bound hu' hp').trans ?_⟩
  rw [hun]
  have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (a := C₁) hC₂) hN.le) (sq_nonneg (lpNorm v 2 μ[τ]))
  have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left (a := C₂) hC₁) hN.le) (sq_nonneg (lpNorm (fun z ↦ (w z : ℂ)) 2 μ[τ]))
  calc
    _ ≤ 2 * ((C₁ / N) * lpNorm v 2 μ[τ] ^ 2 +
      (C₂ / N) * lpNorm (fun z ↦ (w z : ℂ)) 2 μ[τ] ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hvn
          ((pow_le_pow_left₀ lpNorm_nonneg hpn' 2).trans hpn)) (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

local notation "νs" => highSignedShiftMeasure

/-- For the proof of (8.14): the reciprocal term of the signed difference and the two ordered
products of the discarded drift can be estimated together on the actual graph carrier. No estimate
on the transport velocity in terms of the original residual is used here. -/
theorem exists_graph_join_logBand_rapid_add_divided_drift_tail_le
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a c R Q A M K S : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    ∃ C ≥ (0 : ℝ), ∀ (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
      (w : ScalarCoordinates 3 → ℂ) {h : ℝ}, 0 < h → ∀ (δ : ℝ) (V : ℝ → ℝ) (plus : Bool),
      ContDiff ℝ ∞ w → HasCompactSupport w → Measurable V → ContDiff ℝ ∞ B →
      (∀ i j, Measurable (b i j)) →
      (∀ t z ξ, ‖graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false z ξ‖ ≤
        M * japaneseBracket ξ) →
      ∀ {s : Set ℝ} {N D : ℝ}, MeasurableSet s → 1 ≤ N → 0 ≤ D →
      let H := carrierScale h δ
      (∀ t ∈ s, (H t ^ 2)⁻¹ ≤ D) →
      ∀ {q qd d : ℝ → Space → Space → ℂ} {χ : ℝ → Space → ℝ} {U : ℝ → Set Space},
      (∀ t ∉ s, q t = 0) → (∀ t z ξ, H t * japaneseBracket ξ < N → q t z ξ = 0) →
      (∀ t z ξ, star (q t (-z) ξ) = q t z ξ) →
      (∀ (f : ℝ → Space → Space → ℂ), f ∈ ({q, qd, d} : Set _) →
        Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2)) →
      Measurable (fun z : FT ↦ χ z.1 z.2) →
      ∀ (hq : ∀ t, WeylAmplitudeBounds (q t) 0),
      (∀ t, (hq t).C₀ ≤ K ∧ (hq t).C₁ ≤ K) →
      let p (t : ℝ) (z ξ : Space) := ((V t / 2 : ℝ) : ℂ) *
        graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) true z ξ
      ∀ (hp : ∀ t, WeylAmplitudeBounds (p t) (-1)),
      (∀ t, (hp t).C₀ ≤ S ∧ (hp t).C₁ ≤ S) →
      let τ := (volume : Measure ℝ).restrict s
      (∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ 1 ∧ N ≤ Real.log (1 / H t) ∧
        (∀ z, χ t z ∈ Icc (0 : ℝ) 1) ∧
        (∀ l x, ‖qd t l x‖ ≤ Q * H t ^ (-(1 / 100 : ℝ))) ∧
        (∀ l x, ‖d t l x‖ ≤ A * (1 + ‖H t • x‖)) ∧
        (∀ l x, qd t l x ≠ 0 → H t • x ∈ U t) ∧
        (∀ z ∈ U t, ‖z‖ ≤ R * (1 + Real.log (1 / H t) / a)) ∧
        (∀ z ∈ U t, ∀ v, χ t v ≠ 1 → c ≤ ‖z - v‖)) →
      let u := graphJoinPhysicalMixedMode b B w h δ plus
      let Z := graphJoinPhysicalMixedMode b B w h δ true + graphJoinPhysicalMixedMode b B w h δ false
      let F (x : FT) := weylFourierOp νs
        (graphJoinRapidReciprocalAmplitude (fun i j y ↦ b i j (x.1, y)) (H x.1) (V x.1))
        (fun ξ ↦ Z (x.1, ξ)) x.2
      let e (t : ℝ) := weylPairIntegral μ ν
        (fun p y ↦ weylComposeAmplitude (qd t)
          (fun l x ↦ ((1 - χ t (H t • x) : ℝ) : ℂ) * d t l x) p.1 p.2 y) (fun x ↦ u (t, x))
      let f (t : ℝ) := (2 * (H t)⁻¹) * (∫ x, ⟪u (t, x), e t x⟫_ℂ).re
      let v := scalarTransport (fun i p ↦ B (levelPhysicalCoordinates p) i) w
      |2 * (graphJoinMidpointPairing νs q F Z).im + ∫ t, f t ∂τ| ≤
        C / N * (adjointBracketNorm w ^ 2 + scalarL2Norm v ^ 2) := by
  obtain ⟨C₁, hC₁, hrapid⟩ := exists_abs_graph_join_physical_logBand_rapid_le hM hK hS
  obtain ⟨C₂, hC₂, htail⟩ := exists_graph_join_signed_divided_drift_tail_le ha hc hR hQ hA hM hμ hν
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro b B w h hh δ V plus hw hwc hVm hB hb hbM s N D hs hN hD H hHD
    q qd d χ U hqs hband hqr hm hχ hq hqK p hp hpS τ hdata u Z F e f v
  have h₁ := hrapid b B w hh δ V hw hwc hVm hb hbM hs hN hD hHD hqs hband
    (hm q (by simp)) hqr hq hqK hp hpS
  have h₂ := htail b B w h δ plus hb hB hbM hw hwc
    (zero_lt_one.trans_le hN) hχ (hm qd (by simp)) (hm d (by simp)) hdata
  change |2 * (graphJoinMidpointPairing νs q F Z).im| ≤ C₁ / N * adjointBracketNorm w ^ 2 at h₁
  have h₂' : |∫ t, f t ∂τ| ≤ C₂ / N * (adjointBracketNorm w ^ 2 + scalarL2Norm v ^ 2) := h₂.2.2
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂').trans ?_)
  calc
    _ ≤ C₁ / N * (adjointBracketNorm w ^ 2 + scalarL2Norm v ^ 2) +
        C₂ / N * (adjointBracketNorm w ^ 2 + scalarL2Norm v ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
        (div_nonneg hC₁ (zero_le_one.trans hN))) le_rfl
    _ = _ := by ring

end NLW
