module

public import NLW.Acoustic.GraphBasicSignedExtraction
public import NLW.Acoustic.GraphJoinClosingArgument
import all NLW.Acoustic.GraphJoinSignedDiagonalBalance

/-! # The basic graph-join balance with the transpose correction

The transpose of the shifted scalar operator contributes a first-order term
in the ramped pairing. Separating this term from the inverse-length errors
is a finite-scale step, distinct from identifying the limiting Weyl currents.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal

namespace NLW

local notation "ST" => ℝ × Space

/-- In a pairing as in (8.21), with the ramp of the formal proof: the retained ramp row paired
against the original test equals the transpose correction in terms of the cutoff of the actual
transport velocity, minus the two separated errors.
-/
theorem integral_graph_basic_retained_add_error_eq_cutoff_transport
    {r A R lo hi κ c radius : ℝ} {H : ℝ → ℝ} {T : Set ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hκ : 0 < κ)
    (hell : ∀ (z : ST) (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hsym : ∀ i j, g i j = g j i) (hV : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius) :
    let Q := levelMidpointHighCutoff r H g lo hi
    let θ := levelRamp A R
    let e := levelPhysicalCoordinates
    let P₀ := physicalLevelOperator B g 0 c
    let k₁ := physicalLevelWeylKernel (levelMidpointDiagonal r)
      (levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi))
    let retained (z : ST) := θ z.1 * (P₀ (Q w) z - Q (P₀ w) z) +
      (2 * deriv θ z.1) * (-physicalLevelKernelTest k₁ w z +
        (∑ j, scalarSkewDirection (scalarSpatialDirection j) (B j ∘ e) (Q w ∘ e) (e.symm z)) +
        c * Q w z) + deriv (deriv θ) z.1 * Q w z
    let error (z : ST) := (2 * deriv θ z.1) * Q (physicalLevelTimeDerivative w) z -
      θ z.1 * (Q (V * w) z - V z * Q w z)
    let S (u : ST → ℝ) (z : ST) := θ z.1 * Q u z
    let D := graphBasicPhysicalTransport B
    ((∫ z, (retained z + error z) * w z) = -(4 * c) * (∫ z, S (D w) z * w z)) ∧
    ((∫ z, (retained z + error z) * w z) =
      (2 * c) * ∫ z, (D (S w) z - S (D w) z) * w z) := by
  intro Q θ e P₀ k₁ retained error S D
  have h := integral_physicalLevelOperator_ramped_commutator_split
    (A := A) (R := R) (b := c) hr hT hH hHp hg hκ hell hlo hhi hB hsym hV hw hwc hws
  have ht := (integral_ramped_transport_eq_cutoff_velocity_and_commutator
    (A := A) (R := R) hr hT hH hHp hg hκ hell hlo hhi hB hw hwc hws)
  change (∫ z, (retained z + error z) * w z) = (4 * c) *
    (∫ z, D (S w) z * w z) at h
  change (∫ z, D (S w) z * w z) = -(∫ z, S (D w) z * w z) ∧
    (∫ z, (D (S w) z - S (D w) z) * w z) = 2 * (∫ z, D (S w) z * w z) at ht
  constructor
  · rw [h, ht.1, mul_neg, neg_mul]
  · rw [h, ht.2]; ring

/-- The separated logarithmic ramp errors have vanishing pairing for a
bounded cutoff time velocity and a bounded displacement. This step needs
neither a bound for the uncut velocity nor identification of a Weyl row. -/
theorem tendsto_graph_basic_ramp_error_pairing
    {τ : Measure ℝ} [IsFiniteMeasureOnCompacts τ]
    {lo hi κ D L r radius : ℝ} (hr : 0 < r) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hκ : 0 < κ) (hD : 0 ≤ D) (hL : 0 ≤ L)
    {h N A R : ℕ → ℝ} {T : ℕ → Set ℝ} {x₀ : Space} {H : ℕ → ℝ → ℝ}
    {g : ℕ → Fin 3 → Fin 3 → ST → ℝ} {w V : ℕ → ST → ℝ}
    (hh : ∀ n, 0 < h n) (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    (hNlog : ∀ n, N n ≤ Real.log (1 / h n)) (hR : ∀ n, 0 < R n)
    (hNR : ∀ n, N n ≤ R n ^ 2) (hT : ∀ n, IsCompact (T n))
    (hsmall : ∀ n, ∀ᵐ a ∂τ, H n a ≤ h n)
    (hH : ∀ n, ContDiff ℝ ∞ (H n)) (hHp : ∀ n a, 0 < H n a)
    (hg : ∀ n i j, ContDiff ℝ ∞ (g n i j))
    (hell : ∀ n (z : ST) (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g n i j z * ξ i * ξ j)
    (hgb : ∀ n, ∀ᵐ a ∂τ, ∀ i j x, |g n i j (a, x)| ≤ D)
    (hLip : ∀ n, ∀ᵐ a ∂τ, ∀ x y : Space,
      |V n (a, x) - V n (a, y)| ≤ L * ‖x - y‖)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (hV : ∀ n, ContDiff ℝ ∞ (V n))
    (hws : ∀ n, tsupport (w n) ⊆ T n ×ˢ Metric.closedBall x₀ radius) :
    let μ := τ.prod (volume : Measure Space)
    let Q n := levelMidpointHighCutoff r (H n) (g n) lo hi
    let v n := Q n (physicalLevelTimeDerivative (w n))
    let W n (z : ST) : ℂ := w n z
    let θ n := levelRamp (A n) (R n)
    let f n (z : ST) : ℂ := (((2 * deriv (θ n) z.1) * v n z -
      θ n z.1 * (Q n (V n * w n) z - V n z * Q n (w n) z) : ℝ) : ℂ)
    (∃ M, ∀ᶠ n in atTop, lpNorm (v n) 2 μ ^ 2 + lpNorm (W n) 2 μ ^ 2 ≤ M) →
    Tendsto (fun n ↦ ∫ z, f n z * W n z ∂μ) atTop (𝓝 0) := by
  intro μ Q v W θ f hM
  obtain ⟨M, hM⟩ := hM
  obtain ⟨C, hC, hb⟩ := exists_levelMidpoint_ramp_velocity_sub_potential_sq_le_inv_length
    hlo hhi hκ hD hL
  have hf (n : ℕ) := hb (τ := τ) (A := A n) (hh n) (hN n) (hNlog n) hr (hR n)
    (hNR n) (hT n) (hsmall n) (hH n) (hHp n) (hg n) (hell n) (hgb n) (hLip n)
    (hw n) (hwc n) (hV n) (hws n)
  have hW (n : ℕ) : MemLp (W n) 2 μ :=
    (Complex.continuous_ofReal.comp (hw n).continuous).memLp_of_hasCompactSupport
      ((hwc n).comp_left rfl)
  apply tendsto_integral_mul_of_lpNorm_sq_le_inv_length (C := C * M) (D := Real.sqrt M)
    (fun n ↦ (hf n).1) hW hNlim
  · filter_upwards [hM] with n hn
    calc
      _ ≤ (C / N n) * M := (hf n).2.trans
        (mul_le_mul_of_nonneg_left hn (div_nonneg hC (hN n).le))
      _ = C * M / N n := by ring
  · filter_upwards [hM] with n hn
    rw [← Real.sqrt_sq (lpNorm_nonneg (f := W n) (p := 2) (μ := μ))]
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans hn)

/-- The strict sign condition in the ray argument (see (7.27)) holds for the basic shift of (2.23)
in the realized large-power range. -/
theorem graph_join_basic_shift_sub_scale_pos {p : ℕ} (hp : 7 ≤ p)
    {δ : ℝ} (hδ : 0 ≤ δ) : 0 < 2 * (graphTrialDensityRate p δ + 100 * δ) - δ := by
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < (p : ℝ) - 1 := by linarith only [hp']
  have ha : 2 / ((p : ℝ) - 1) ≤ 1 / 3 :=
    (div_le_iff₀ hd).2 (by linarith only [hp'])
  unfold graphTrialDensityRate
  nlinarith only [ha, hδ, mul_nonneg (sub_nonneg.mpr ha) hδ]

local notation "ν" => highSignedShiftMeasure
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- Lemma 8.9, signed diagonal balance: isolate the actual shift term from both lower rows before
taking any weak limit. The Hermitian pairing cancels the mixed damping contributions, leaving `-2 *
c` times the signed diagonal current. The rapid term remains a displacement pairing. -/
theorem graph_join_basic_diagonal_difference_with_damping
    {q qt : ℝ → Space → Space → ℂ} {u v Fu Fv Du Dv P Lu Lv : ST → ℂ} (c : ℝ)
    (hν : Measure.map (fun z : Space ↦ -z) ν = ν)
    (hq : ∀ t z ξ, star (q t (-z) ξ) = q t z ξ) :
    let I := graphJoinMidpointPairing ν q
    let J := graphJoinMidpointPairing ν qt
    let Int (a b : ST → ℂ) := Integrable (highPhysicalMidpointKernel id q a b) (Measure.prod ν MST)
    let bu := (-(c : ℂ)) • (u - v)
    let bv := (-(c : ℂ)) • (v - u)
    Int u u → Int v u → Int u v → Int v v → Int Lu u → Int Lv v → Int P u → Int P v →
    (J u u).re + 2 * (I Du u).im - 2 * (I Fu u).im - 2 * (I P u).im +
      2 * (I (Lu + bu) u).re = 0 →
    (J v v).re + 2 * (I Dv v).im + 2 * (I Fv v).im + 2 * (I P v).im +
      2 * (I (Lv + bv) v).re = 0 →
    (J u u).re - (J v v).re +
      2 * ((I Du u).im - (I Dv v).im) - 2 * ((I Fu u).im + (I Fv v).im) +
      2 * ((I Lu u).re - (I Lv v).re) - 2 * c * ((I u u).re - (I v v).re) =
      2 * (I P (u + v)).im := by
  intro I J Int bu bv huu hvu huv hvv hLu hLv hPu hPv hu hv
  have h := graph_join_signed_diagonal_difference q qt u v Fu Fv Du Dv P (Lu + bu) (Lv + bv)
    hPu hPv hu hv
  have hbu : Int bu u := integrable_graph_join_midpoint_smul_left
    (by
      refine (huu.sub hvu).congr (.of_forall fun x ↦ ?_)
      simp only [highPhysicalMidpointKernel, Pi.sub_apply, sub_mul, mul_sub]) _
  have hbv : Int bv v := integrable_graph_join_midpoint_smul_left
    (by
      refine (hvv.sub huv).congr (.of_forall fun x ↦ ?_)
      simp only [highPhysicalMidpointKernel, Pi.sub_apply, sub_mul, mul_sub]) _
  have hd := graph_join_diagonal_difference_damping q u v c hν hq huu hvu huv hvv
  rw [graph_join_midpoint_pairing_add_left hLu hbu, graph_join_midpoint_pairing_add_left hLv hbv,
    Complex.add_re, Complex.add_re] at h
  change 2 * ((I bu u).re - (I bv v).re) = _ at hd
  change (J u u).re - (J v v).re + 2 * ((I Du u).im - (I Dv v).im) -
    2 * ((I Fu u).im + (I Fv v).im) - 2 * (I P (u + v)).im +
    2 * (((I Lu u).re + (I bu u).re) - ((I Lv v).re + (I bv v).re)) = 0 at h
  change _ = -(2 * c) * ((I u u).re - (I v v).re) at hd
  linarith only [h, hd]

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (Metric.closedBall (0 : Space) 1)

/-- Proof of Proposition 8.1, for the basic sequences of Section 8.11: the large-shift face
exclusion criterion also kills the diagonal trace of the basic signed extraction. The ray tubes here
must already satisfy their summed weak stationarity field; this theorem only transfers the resulting
exclusion to the trace. -/
theorem graph_join_basic_trace_eq_zero_of_faces {outer : ℝ}
    {μ : Fin 4 → Measure (Carrier outer)}
    {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hsplit : p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1))
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    {Y : Type*} [MeasurableSpace Y] {s z : Set (Carrier outer)} (hz : MeasurableSet z)
    {gdir : (Carrier outer : Type) → Y} (hg : Measurable gdir)
    {φ : (Carrier outer : Type) → ℝ≥0} (hφz : ∀ x ∈ z, φ x = 1)
    (hlog : logFaceRescaledMeasure (p + m) s gdir φ = 0)
    (hfinite : ∀ x ∈ graphJoinFaceSet outer \ (z ∩ s), x.val.2.2.2.1 = 1 →
      x.val.2.2.2.2 ≠ 0 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ (z ∩ s)] x,
        Nonempty (GraphJoinRayTube outer p m D))
    (hcorner : ∀ x ∈ graphJoinFaceSet outer \ (z ∩ s), x.val.2.2.2.1 = 1 →
      x.val.2.2.2.2 = 0 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ (z ∩ s)] x,
        Nonempty (GraphJoinRayTube outer p m D))
    (hlogFinite : ∀ x ∈ graphJoinFaceSet outer \ (z ∩ s), x.val.2.2.2.2 = 0 →
      x.val.2.2.2.1 ≠ 1 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ (z ∩ s)] x,
        Nonempty (GraphJoinRayTube outer p m D)) :
    μ 0 + μ 1 = 0 := by
  obtain ⟨hp, hm⟩ := graph_join_sign_measures_eq_zero_of_faces hfaces hz hg hφz hlog
    hfinite hcorner hlogFinite
  rw [hp, hm, add_zero] at hsplit
  exact (smul_eq_zero.mp hsplit.symm).resolve_left (by norm_num)

/-- Proof of Proposition 8.1, for the basic sequences of Section 8.11: once the signed diagonal
trace is excluded, the unsigned trace used by `graph_join_basic_bracket_of_trace_measures_eq_zero`
vanishes on any common subsequence. Only the constant-symbol readouts are needed; no uniqueness
theorem for the other three polarization measures is needed. -/
theorem graph_join_basic_unsigned_trace_eq_zero_of_signed_subsequence
    {outer : ℝ} {μ η : Fin 4 → Measure (Carrier outer)}
    [IsFiniteMeasure (η 0)] [IsFiniteMeasure (η 1)]
    (hμ : μ 0 + μ 1 = 0) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {Z Y : ℕ → ST → ℂ} :
    let P (n : ℕ) (u : ST → ℂ) :=
      evaluatedWeylPairing (volume : Measure ℝ) B χ ρ (fun _ ↦ 1) (phase n) (H n) (N n) u
    (∀ j, Tendsto (fun n ↦ P n (weylLpPolarization (Z n) 0 j)) atTop
      (𝓝 ((η j).real univ))) →
    (∀ j, Tendsto (fun n ↦ P (σ n) (weylLpPolarization (Z (σ n)) (Y (σ n)) j)) atTop
      (𝓝 ((μ j).real univ))) →
    η 0 + η 1 = 0 := by
  intro P hη hlim
  have hμ₀ : μ 0 = 0 := by
    apply le_antisymm _ (μ 0).zero_le
    rw [← hμ]
    exact Measure.le_add_right le_rfl
  have h0 := (hη 0).comp hσ.tendsto_atTop
  change Tendsto (fun n ↦ P (σ n) (Z (σ n))) atTop (𝓝 ((η 0).real univ)) at h0
  have h' := hlim 0
  change Tendsto (fun n ↦ P (σ n) (Z (σ n))) atTop (𝓝 ((μ 0).real univ)) at h'
  have hη₀ := tendsto_nhds_unique h0 h'
  rw [hμ₀, measureReal_zero_apply] at hη₀
  have h1 := hη 1
  change Tendsto (fun n ↦ P n 0) atTop (𝓝 ((η 1).real univ)) at h1
  have hP (n : ℕ) : P n 0 = 0 := by
    simp only [P, evaluatedWeylPairing, Pi.zero_apply, map_zero, mul_zero, integral_zero,
      Complex.zero_re]
  simp only [hP] at h1
  have hη₁ := tendsto_nhds_unique h1 tendsto_const_nhds
  have hz₀ := Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (measure_ne_top (η 0) univ)).mp hη₀)
  have hz₁ := Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (measure_ne_top (η 1) univ)).mp hη₁)
  rw [hz₀, hz₁, add_zero]

end NLW
