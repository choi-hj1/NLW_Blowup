module

public import NLW.Acoustic.GraphJoinWave
public import NLW.Acoustic.GraphJoinSelection
public import NLW.Scalar.JoinLocalizedDecay
public import NLW.Scalar.JoinRegularCutoff

import NLW.Scalar.BackwardWaveDistribution
import NLW.Scalar.JoinWaveTestPair
import NLW.Scalar.JoinWaveCutoffVelocity
import NLW.Scalar.JoinFullComparison
import NLW.Scalar.BackwardCapConvergence
import NLW.Scalar.SmoothSchedule

/-! # Localized branches of the regular graph join

The coordinate construction uses the outgoing cutoff estimates. The weak
equations use the closed backward test graph, and the final join uses the
same corrected source for its complementary output, potential, and gain.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set FourierTransform Metric
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "λ₀" => japaneseBracket

section Backward

variable {a h δ γ : ℝ} {A t : ℕ → ℝ}
  (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
  (ha : Real.log h / δ < a)
  {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
  (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))

local notation "U" => backwardWaveWeight h δ γ A t
local notation "Ltest" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha
local notation "Ztest" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha
local notation "Ttest" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha

/-- The decoded displacement and velocity from the closed graph satisfy the
weak time identity and the adjoint wave equation with the decoded input. -/
theorem graphJoin_backward_pairings {G : L[a] →L[ℝ] (L[a] × L[a])}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (Ltest z, (Ztest z, Ttest z)))) = (fun y ↦ G y).graph)
    (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (y : L[a]) {φ : ST → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ Ioi a ×ˢ (univ : Set Space)) :
    let z := backwardDecode U 0 (G y).1
    let dz := backwardDecode U 1 (G y).2
    joinWaveSelectionPairing a φ dz =
      -joinWaveSelectionPairing a (backwardWavePhysicalTimeDerivative φ) z ∧
    joinWaveSelectionPairing a (backwardTestWave B (backwardHalfDivergenceShift B (-b)) d φ) z =
      joinWaveSelectionPairing a φ (backwardDecode U 1 y) := by
  intro z dz
  have htime := backwardWaveMoment_time_of_graph hh hδ ht hA ha b hB hd hgraph y hφ hφc hφsupp
  have hwave := backwardWaveMoment_wave_of_graph hh hδ ht hA ha b hB hd hsym hgraph y hφ hφc hφsupp
  rw [(backwardWaveMoment_eq_integral_decode hh hδ ht hA ha _ _ _ _).2,
    (backwardWaveMoment_eq_integral_decode hh hδ ht hA ha _ _ _ _).2] at htime hwave
  exact ⟨htime, hwave.symm⟩

end Backward

private theorem graphJoin_terminal_weight_lower
    {h δ : ℝ} {A t : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (hAn : ∀ i, 0 ≤ A i)
    (hh : 0 < h) (ht : ∀ i, 0 < t i) (hδ : 0 < δ) {s : ℝ} (htime : 0 ≤ s)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹) :
    h ^ (20 : ℕ) ≤ backwardWaveWeight h δ (100 * δ) A t 0 s *
      sourceScheduleScale h δ s ^ (20 : ℕ) := by
  let e := smoothLevelLimit (100 * δ) (δ / 32) A t s
  have he : 100 * δ * s ≤ e := by
    dsimp only [e]
    rw [← sourceFullExponent_eq_smoothLevelLimit ht hs, sourceFullExponent]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
      (smoothStageIncrement_nonneg_le (ht i) (hAn i) hδ.le htime).1)
  have hpow : sourceScheduleScale h δ s ^ (20 : ℕ) =
      h ^ (20 : ℕ) * Real.exp (-(20 * δ * s)) := by
    rw [sourceScheduleScale, mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have hemp : 1 ≤ Real.exp (e + -(20 * δ * s)) :=
    Real.one_le_exp (by nlinarith only [he, mul_nonneg hδ.le htime])
  have htimeWeight : 1 ≤ sourceTimeWeight (sourceScheduleScale h δ) s :=
    Real.one_le_rpow hL (by norm_num)
  simp only [backwardWaveWeight, zpow_zero, mul_one]
  rw [hpow]
  calc
    _ ≤ h ^ (20 : ℕ) * (sourceTimeWeight (sourceScheduleScale h δ) s * Real.exp (e + -(20 * δ * s))) :=
      le_mul_of_one_le_right (pow_nonneg hh.le _) (one_le_mul_of_one_le_of_one_le htimeWeight hemp)
    _ = _ := by rw [Real.exp_add]; ring

/-- The fourth-order terminal displacement and one-loss velocity estimates
both control three unweighted spatial derivatives on a late tail. -/
theorem graphJoin_backward_order_three
    {a h δ : ℝ} {A t : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (hAn : ∀ i, 0 ≤ A i)
    (hh : 0 < h) (ht : ∀ i, 0 < t i) (hδ : 0 < δ) (ha : 0 ≤ a)
    (hL : ∀ s ∈ Ioi a, 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹)
    {z dz : ST → ℂ} (hz : Measurable z) (hdz : Measurable dz) :
    let H := sourceScheduleScale h δ
    let U := backwardWaveWeight h δ (100 * δ) A t 0
    MemLp (fun x : ST ↦ (U x.1 * d4 (H x.1) (λ₀ x.2)) • z x) 2 (backwardSourceMeasure a) →
    MemLp (fun x : ST ↦ (U x.1 * (d4 (H x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x)
      2 (backwardSourceMeasure a) →
    MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • z x) 2 (backwardSourceMeasure a) ∧
    MemLp (fun x : ST ↦ λ₀ x.2 ^ (3 : ℕ) • dz x) 2 (backwardSourceMeasure a) := by
  intro H U hzLp hdzLp
  have hA : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs
  have hU : Measurable U := measurable_backwardWaveWeight ht hA 0
  have hH : Measurable H :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  let W (x : ST) := U x.1 * H x.1 ^ (20 : ℕ)
  have hW : Measurable W := (hU.comp measurable_fst).mul ((hH.comp measurable_fst).pow_const _)
  have htail : ∀ᵐ x ∂backwardSourceMeasure a, x.1 ∈ Ioi a := by
    rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hlo : ∀ᵐ x ∂backwardSourceMeasure a, h ^ (20 : ℕ) ≤ W x :=
    htail.mono fun x hx ↦
      graphJoin_terminal_weight_lower hs hAn hh ht hδ (ha.trans hx.le) (hL _ hx)
  have hz₃ := memLp_joinWavePhysicalPotential_order_three_of_d4 hH hU hz hzLp
  simp only [zpow_ofNat] at hz₃
  refine ⟨joinWaveSelection_memLp_of_regularWeight hW (pow_pos hh _) hlo hz₃, ?_⟩
  apply joinWaveSelection_memLp_of_regularWeight hW (pow_pos hh _) hlo
  have hbr : Measurable (fun x : ST ↦ λ₀ x.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  refine hdzLp.of_le (hW.smul ((hbr.pow_const (3 : ℕ)).smul hdz)).aestronglyMeasurable ?_
  filter_upwards [hlo, htail] with x hx ht'
  let l := λ₀ x.2
  have hl : 0 < l := japaneseBracket_pos _
  have hU₀ : 0 ≤ U x.1 := by
    change 0 ≤ backwardWaveWeight h δ (100 * δ) A t 0 x.1
    simp only [backwardWaveWeight, zpow_zero, mul_one]
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hL _ ht')) _) (Real.exp_pos _).le
  have hd4 : d4 (H x.1) l = 1 + H x.1 ^ (20 : ℕ) * l ^ (4 : ℕ) := by
    rw [d4, mul_pow, ← pow_mul]
  have hd4' : H x.1 ^ (20 : ℕ) * l ^ (3 : ℕ) ≤ d4 (H x.1) l * l⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hl, hd4, mul_assoc, ← pow_succ]
    exact le_add_of_nonneg_left zero_le_one
  rw [smul_smul, norm_smul, norm_smul]
  change ‖W x * l ^ (3 : ℕ)‖ * ‖dz x‖ ≤ ‖U x.1 * (d4 (H x.1) l * l⁻¹)‖ * ‖dz x‖
  rw [Real.norm_of_nonneg (mul_nonneg ((pow_pos hh 20).le.trans hx) (pow_nonneg hl.le _)),
    Real.norm_of_nonneg (mul_nonneg hU₀ (mul_nonneg (by rw [hd4]; positivity) (inv_nonneg.mpr hl.le)))]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [W, mul_assoc] using mul_le_mul_of_nonneg_left hd4' hU₀) (norm_nonneg _)

/-- The exterior cutoff preserves the weak time equation of the terminal
branch, with the displacement and velocity both decoded from the same
closed backward inverse. -/
theorem graphJoin_localized_backward_time
    {a h δ : ℝ} {A t : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (hAn : ∀ i, 0 ≤ A i)
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : 0 ≤ a) (hlog : Real.log h / δ < a)
    (hL : ∀ s ∈ Ioi a, 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
    {G : L[a] →L[ℝ] (L[a] × L[a])}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht hA hlog z,
        (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA hlog z,
          backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA hlog z)))) =
      (fun y ↦ G y).graph)
    (y : L[a]) (ψ : 𝓢(Space, ℂ)) {φ : ST → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ Ioi a ×ˢ (univ : Set Space)) :
    let U := backwardWaveWeight h δ (100 * δ) A t
    let z := backwardDecode U 0 (G y).1
    let dz := backwardDecode U 1 (G y).2
    joinWaveSelectionPairing a (backwardWavePhysicalTimeDerivative φ) (joinRegularCutoff ψ z) =
      -joinWaveSelectionPairing a φ (joinRegularCutoff ψ dz) := by
  intro U z dz
  have hU (j : ℤ) : Measurable (U j) := measurable_backwardWaveWeight ht hA j
  have hMeas (j : ℤ) (g : L[a]) : Measurable (backwardDecode U j g) :=
    (measurable_backwardTotalWeight (loss := j) fun p _ ↦ hU p.2).inv.smul
      (Lp.stronglyMeasurable g).measurable
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := 100 * δ) (A := A) (t := t) hh hδ hlog
  obtain ⟨hz, hdz, _⟩ := backwardDecode_d4_memLp_and_lpNorm_le (fun p _ ↦ hU p.2) hpos (G y)
  obtain ⟨hz₃, hdz₃⟩ := graphJoin_backward_order_three hs hAn hh ht hδ ha hL
    (hMeas 0 (G y).1) (hMeas 1 (G y).2) hz hdz
  obtain ⟨_, _, he, hleft, hright⟩ := joinWaveCutoffVelocity_weak_test_identity ψ
    (hMeas 0 (G y).1) (hMeas 1 (G y).2) hz₃ hdz₃
    (fun _ hf hfc hfs ↦
      (graphJoin_backward_pairings hh hδ ht hA hlog b hB hd hgraph hsym y hf hfc hfs).1)
    hφ hφc hφsupp
  exact hleft.symm.trans (he.trans (congrArg Neg.neg hright))

section Coordinates

variable {a h δ C : ℝ} {A t K : ℕ → ℝ}
  (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "W" => joinRegularProfile hs t K (100 * δ) h δ (4 * C)
local notation "ℒ" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
local notation "increments" => smoothStageIncrement A t δ
local notation "q" => graphJoinDisplacement (h := h) (δ := δ) (C := C)
  (levels := ℒ) (K := K) (Δ := increments)
local notation "dq" => graphJoinVelocity (h := h) (δ := δ) (C := C)
  (levels := ℒ) (K := K) (Δ := increments)

/-- The zeroth regular profile uses exactly the weight of the displacement
coordinates of the graph selection. -/
theorem graphJoin_displacement_ae_of_regularProfile
    {u : E[a]} {w : ST → ℂ} (hw : u =ᵐ[sourceTailMeasure a] W 0 w) :
    uncurry (q u) =ᵐ[sourceTailMeasure a] w := by
  apply graphJoinDisplacement_ae_eq_of_weighted_rep
  refine hw.trans (Eventually.of_forall fun x ↦ ?_)
  simp only [joinRegularProfile, sourceTemporalWeightedProfile, smoothScheduleWeight,
    thresholdWeightOut, d4, thresholdD4, pow_zero, mul_one, smul_smul]
  rw [mul_comm]

/-- The first regular profile uses the graph velocity weight, including the
reciprocal temporal multiplier. -/
theorem graphJoin_velocity_ae_of_regularProfile (hh : 0 < h)
    {u : E[a]} {w : ST → ℂ} (hw : u =ᵐ[sourceTailMeasure a] W 1 w) :
    uncurry (dq u) =ᵐ[sourceTailMeasure a] w := by
  apply graphJoinVelocity_ae_eq_of_weighted_rep hh
  refine hw.trans (Eventually.of_forall fun x ↦ ?_)
  simp only [joinRegularProfile, sourceTemporalWeightedProfile, smoothScheduleWeight,
    thresholdWeightOut, sourceTemporalMultiplier, d4, thresholdD4, pow_one, smul_smul]
  rw [mul_left_comm, ← mul_assoc]

end Coordinates

section Encoding

variable {a : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Encode an almost-everywhere linear family of Fourier profiles after the
outer spatial cutoff. The weighted cutoff estimate gives continuity. -/
theorem exists_graphJoin_cutoff_encoding
    (ψ : 𝓢(Space, ℂ)) (m : ST → ℝ) (v : X → ST → ℂ)
    (hadd : ∀ u w, v (u + w) =ᵐ[sourceTailMeasure a] v u + v w)
    (hsmul : ∀ (r : ℝ) u, v (r • u) =ᵐ[sourceTailMeasure a] r • v u)
    (hint : ∀ u, ∀ᵐ x ∂sourceTailMeasure a,
      Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * v u (x.1, x.2 - y)))
    (hm : ∀ u, MemLp (m • joinRegularCutoff ψ (v u)) 2 (sourceTailMeasure a))
    {D : ℝ} (hD : ∀ u, lpNorm (m • joinRegularCutoff ψ (v u)) 2 (sourceTailMeasure a) ≤ D * ‖u‖) :
    ∃ T : X →L[ℝ] E[a], ∀ u,
      T u =ᵐ[sourceTailMeasure a] m • joinRegularCutoff ψ (v u) := by
  let f (u : X) := m • joinRegularCutoff ψ (v u)
  let T₀ (u : X) := (hm u).toLp (f u)
  have hrep (u : X) : T₀ u =ᵐ[sourceTailMeasure a] f u := (hm u).coeFn_toLp
  have hcut {g g' : ST → ℂ} (he : g =ᵐ[sourceTailMeasure a] g') :
      joinRegularCutoff ψ g =ᵐ[sourceTailMeasure a] joinRegularCutoff ψ g' :=
    joinOuterCutoff_congr_ae ψ he
  let T : X →ₗ[ℝ] E[a] :=
    { toFun := T₀
      map_add' := fun u w ↦ Lp.ext (by
        filter_upwards [hrep (u + w), hrep u, hrep w, Lp.coeFn_add (T₀ u) (T₀ w),
          hcut (hadd u w), joinRegularCutoff_add_ae ψ (hint u) (hint w)]
          with x hsum hu hw hcoe h₁ h₂
        rw [hcoe, Pi.add_apply, hsum, hu, hw]
        change m x • joinRegularCutoff ψ (v (u + w)) x =
          m x • joinRegularCutoff ψ (v u) x + m x • joinRegularCutoff ψ (v w) x
        rw [h₁, h₂, Pi.add_apply, smul_add])
      map_smul' := fun r u ↦ Lp.ext (by
        filter_upwards [hrep (r • u), hrep u, Lp.coeFn_smul r (T₀ u), hcut (hsmul r u)]
          with x hr hu hcoe h₁
        rw [RingHom.id_apply, hcoe, Pi.smul_apply, hr, hu]
        change m x • joinRegularCutoff ψ (v (r • u)) x = r • (m x • joinRegularCutoff ψ (v u) x)
        rw [h₁, joinRegularCutoff_smul, Pi.smul_apply, smul_comm]) }
  refine ⟨T.mkContinuous D (fun u ↦ ?_), hrep⟩
  change ‖T₀ u‖ ≤ D * ‖u‖
  rw [Lp.norm_def, eLpNorm_congr_ae (hrep u), toReal_eLpNorm]
  exact hD u

end Encoding

/-- Decode the complementary encoded source on the same closed wave graph.
This identifies the forcing in the principal equation with the corrected
source used to compute displacement and velocity. -/
theorem graphJoin_backward_source_pairing
    {a h δ γ : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
    {G : L[a] →L[ℝ] (L[a] × L[a])}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha z,
        (backwardWaveEncodedField (γ := γ) hh hδ ht hA ha z,
          backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha z)))) =
      (fun y ↦ G y).graph)
    (ρ : 𝓢(Space, ℂ)) {y : L[a]} {F' : ST → ℂ}
    (hy : y =ᵐ[backwardSourceMeasure a]
      backwardEncode (backwardWaveWeight h δ γ A t) 1 (joinBackwardSource ρ h δ F'))
    {φ : ST → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ Ioi a ×ˢ (univ : Set Space)) :
    joinWaveSelectionPairing a (backwardTestWave B (backwardHalfDivergenceShift B (-b)) d φ)
      (backwardDecode (backwardWaveWeight h δ γ A t) 0 (G y).1) =
      joinWaveSelectionPairing a φ (joinBackwardSource ρ h δ F') := by
  refine (graphJoin_backward_pairings hh hδ ht hA ha b hB hd hgraph hsym y hφ hφc hφsupp).2.trans ?_
  have hdec := backwardDecode_ae_of_backwardEncode
    (ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := γ) (A := A) (t := t) hh hδ ha) hy
  exact integral_congr_ae (hdec.mono fun x hx ↦
    congrArg (inner ℂ (backwardWaveSpatialFourier φ x)) hx)

section CutoffCoordinates

variable {a h δ C : ℝ} {A t K : ℕ → ℝ}
variable (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "H" => sourceScheduleScale h δ
local notation "U" => backwardWaveWeight h δ (100 * δ) A t
local notation "Out" => joinRegularProfile hs t K (100 * δ) h δ (4 * C)
local notation "ℒ" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
local notation "increments" => smoothStageIncrement A t δ

/-- The uncut pair consists of the low multiplier and the terminal wave.
The velocity includes the time derivative of the low multiplier. -/
@[expose] def graphJoinUncutPair (ρ : 𝓢(Space, ℂ)) (h δ : ℝ) (w dw z dz : ST → ℂ) :
    (ST → ℂ) × (ST → ℂ) :=
  (fun x ↦ joinLowSymbol ρ h δ x * w x + z x,
   fun x ↦ joinLowSymbol ρ h δ x * dw x + joinLowSymbolDt ρ h δ x * w x + dz x)

private theorem graphJoin_decode_add {μ : Measure ST} (V : ℤ → ℝ → ℝ) (j : ℤ)
    (u v : Lp ℂ 2 μ) :
    backwardDecode V j (⇑(u + v : Lp ℂ 2 μ)) =ᵐ[μ]
      backwardDecode V j u + backwardDecode V j v := by
  filter_upwards [Lp.coeFn_add u v] with x hx
  simp only [backwardDecode, hx, Pi.add_apply, smul_add]

private theorem graphJoin_decode_smul {μ : Measure ST} (V : ℤ → ℝ → ℝ) (j : ℤ)
    (r : ℝ) (u : Lp ℂ 2 μ) :
    backwardDecode V j (⇑(r • u : Lp ℂ 2 μ)) =ᵐ[μ] r • backwardDecode V j u := by
  filter_upwards [Lp.coeFn_smul r u] with x hx
  simp only [backwardDecode, hx, Pi.smul_apply, smul_comm r]

private theorem graphJoin_regularProfile_eq_smul (j : ℕ) (u : ST → ℂ) :
    Out j u = (fun x ↦ (Out j (fun _ ↦ (1 : ℂ)) x).re) • u := by
  funext x
  simp only [joinRegularProfile, sourceTemporalWeightedProfile, smul_smul]
  let c := d4 (H x.1) (λ₀ x.2) * (smoothScheduleWeight hs t K (100 * δ) h δ (4 * C) x.1
    (λ₀ x.2) * (sourceTemporalMultiplier h δ x.1 (λ₀ x.2))⁻¹ ^ j)
  change c • u x = (c • (1 : ℂ)).re • u x
  have hc : (c • (1 : ℂ)).re = c := by rw [Complex.real_smul, mul_one, Complex.ofReal_re]
  rw [hc]

/-- The regular cutoff estimate yields continuous displacement and velocity
maps on a fixed tail. Both high profiles are decoded from one backward map,
and both encoder bounds are retained as a joint estimate. -/
theorem exists_graphJoin_maps_of_cutoff_bounds
    (hh : 0 < h) (ρ ψ : 𝓢(Space, ℂ))
    (S : E[a] →L[ℝ] (E[a] × E[a])) (w dw : E[a] → ST → ℂ)
    (hwadd : ∀ F F', w (F + F') =ᵐ[sourceTailMeasure a] w F + w F')
    (hdwadd : ∀ F F', dw (F + F') =ᵐ[sourceTailMeasure a] dw F + dw F')
    (hwsmul : ∀ (r : ℝ) F, w (r • F) =ᵐ[sourceTailMeasure a] r • w F)
    (hdwsmul : ∀ (r : ℝ) F, dw (r • F) =ᵐ[sourceTailMeasure a] r • dw F)
    (M : E[a] → ℝ) (D : ℝ) (hD : ∀ F, M F ≤ D * ‖F‖) :
    let z := fun F : E[a] ↦ backwardDecode U 0 (S F).1
    let dz := fun F : E[a] ↦ backwardDecode U 1 (S F).2
    let v := fun F ↦ graphJoinUncutPair ρ h δ (w F) (dw F) (z F) (dz F)
    (∀ F,
      (∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * (v F).1 (x.1, x.2 - y))) ∧
      (∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * (v F).2 (x.1, x.2 - y))) ∧
      MemLp (Out 0 (joinRegularCutoff ψ (v F).1)) 2 (sourceTailMeasure a) ∧
      MemLp (Out 1 (joinRegularCutoff ψ (v F).2)) 2 (sourceTailMeasure a) ∧
      lpNorm (Out 0 (joinRegularCutoff ψ (v F).1)) 2 (sourceTailMeasure a) +
        lpNorm (Out 1 (joinRegularCutoff ψ (v F).2)) 2 (sourceTailMeasure a) ≤ M F) →
    ∃ Q V : E[a] →L[ℝ] E[a], ∀ F,
      (uncurry (graphJoinDisplacement (h := h) (δ := δ) (C := C)
        (levels := ℒ) (K := K) (Δ := increments) (Q F)) =ᵐ[sourceTailMeasure a]
          joinRegularCutoff ψ (v F).1) ∧
      (uncurry (graphJoinVelocity (h := h) (δ := δ) (C := C)
        (levels := ℒ) (K := K) (Δ := increments) (V F)) =ᵐ[sourceTailMeasure a]
          joinRegularCutoff ψ (v F).2) ∧
      ‖Q F‖ + ‖V F‖ ≤ M F := by
  intro z dz v hb
  have hvadd (F F' : E[a]) :
    (v (F + F')).1 =ᵐ[sourceTailMeasure a] (v F).1 + (v F').1 ∧
    (v (F + F')).2 =ᵐ[sourceTailMeasure a] (v F).2 + (v F').2 := by
    have he : ∀ᵐ x ∂sourceTailMeasure a, (v (F + F')).1 x = ((v F).1 + (v F').1) x ∧
      (v (F + F')).2 x = ((v F).2 + (v F').2) x := by
      filter_upwards [hwadd F F', hdwadd F F',
        graphJoin_decode_add U 0 (S F).1 (S F').1, graphJoin_decode_add U 1 (S F).2 (S F').2]
        with x h₃ h₄ h₅ h₆
      simp only [v, z, dz, map_add, Prod.fst_add, Prod.snd_add, graphJoinUncutPair, h₃, h₄, h₅, h₆]
      simp only [Pi.add_apply, mul_add]
      constructor <;> abel
    exact ⟨he.mono fun _ hx ↦ hx.1, he.mono fun _ hx ↦ hx.2⟩
  have hvsmul (r : ℝ) (F : E[a]) :
    (v (r • F)).1 =ᵐ[sourceTailMeasure a] r • (v F).1 ∧
    (v (r • F)).2 =ᵐ[sourceTailMeasure a] r • (v F).2 := by
    have he : ∀ᵐ x ∂sourceTailMeasure a, (v (r • F)).1 x = (r • (v F).1) x ∧
      (v (r • F)).2 x = (r • (v F).2) x := by
      filter_upwards [hwsmul r F, hdwsmul r F,
        graphJoin_decode_smul U 0 r (S F).1, graphJoin_decode_smul U 1 r (S F).2]
        with x h₃ h₄ h₅ h₆
      simp only [v, z, dz, map_smul, Prod.smul_fst, Prod.smul_snd, graphJoinUncutPair,
        h₃, h₄, h₅, h₆, Pi.smul_apply, mul_smul_comm, smul_add, and_self]
    exact ⟨he.mono fun _ hx ↦ hx.1, he.mono fun _ hx ↦ hx.2⟩
  let m (j : ℕ) (x : ST) := (Out j (fun _ ↦ (1 : ℂ)) x).re
  have hprofile (j : ℕ) (u : ST → ℂ) : Out j u = m j • u :=
    graphJoin_regularProfile_eq_smul hs j u
  obtain ⟨Q, hQ⟩ := exists_graphJoin_cutoff_encoding ψ (m 0) (fun F ↦ (v F).1)
    (fun F F' ↦ (hvadd F F').1) (fun r F ↦ (hvsmul r F).1)
    (fun F ↦ (hb F).1)
    (fun F ↦ hprofile 0 _ ▸ (hb F).2.2.1)
    (fun F ↦ by
      rw [← hprofile]
      exact (le_add_of_nonneg_right lpNorm_nonneg).trans ((hb F).2.2.2.2.trans (hD F)))
  obtain ⟨V, hV⟩ := exists_graphJoin_cutoff_encoding ψ (m 1) (fun F ↦ (v F).2)
    (fun F F' ↦ (hvadd F F').2) (fun r F ↦ (hvsmul r F).2)
    (fun F ↦ (hb F).2.1)
    (fun F ↦ hprofile 1 _ ▸ (hb F).2.2.2.1)
    (fun F ↦ by
      rw [← hprofile]
      exact (le_add_of_nonneg_left lpNorm_nonneg).trans ((hb F).2.2.2.2.trans (hD F)))
  have hQ' (F : E[a]) : Q F =ᵐ[sourceTailMeasure a] Out 0 (joinRegularCutoff ψ (v F).1) :=
    (hQ F).trans (EventuallyEq.of_eq (hprofile 0 _).symm)
  have hV' (F : E[a]) : V F =ᵐ[sourceTailMeasure a] Out 1 (joinRegularCutoff ψ (v F).2) :=
    (hV F).trans (EventuallyEq.of_eq (hprofile 1 _).symm)
  refine ⟨Q, V, fun F ↦ ⟨graphJoin_displacement_ae_of_regularProfile hs (hQ' F),
    graphJoin_velocity_ae_of_regularProfile hs hh (hV' F), ?_⟩⟩
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hQ' F), eLpNorm_congr_ae (hV' F),
    toReal_eLpNorm, toReal_eLpNorm]
  exact (hb F).2.2.2.2


end CutoffCoordinates

/-- The outgoing weighted norm estimate for the actual sum of the two
branches. The cutoff delays and the two constants are uniform in the
postponed schedule and the starting tail. -/
theorem exists_graphJoin_cutoff_bounds {h δ C : ℝ}
    (ρ ψ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ (a₀ C₁ C₂ : ℝ) (delay : ℕ → ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {A t K : ℕ → ℝ} (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
        (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) → (∀ i, 1 ≤ K i) →
        Monotone (fun i ↦ A i - Real.sqrt (A i)) →
        (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
        ∀ a ≥ a₀, ∀ w dw z dz : ST → ℂ,
          let W := sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * C)
          let Out := joinRegularProfile hs t K (100 * δ) h δ (4 * C)
          let T := fun (j : ℕ) (u : ST → ℂ) (x : ST) ↦
            (backwardWaveWeight h δ (100 * δ) A t 0 x.1 *
              (d4 (sourceScheduleScale h δ x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹ ^ j)) • u x
          MemLp (W 0 w) 2 (sourceTailMeasure a) →
          MemLp (W 1 dw) 2 (sourceTailMeasure a) →
          MemLp (T 0 z) 2 (sourceTailMeasure a) →
          MemLp (T 1 dz) 2 (sourceTailMeasure a) →
          let pre := graphJoinUncutPair ρ h δ w dw z dz
          let q := Out 0 (joinRegularCutoff ψ pre.1)
          let dq := Out 1 (joinRegularCutoff ψ pre.2)
          (∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * pre.1 (x.1, x.2 - y))) ∧
          (∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * pre.2 (x.1, x.2 - y))) ∧
          MemLp q 2 (sourceTailMeasure a) ∧ MemLp dq 2 (sourceTailMeasure a) ∧
          lpNorm q 2 (sourceTailMeasure a) + lpNorm dq 2 (sourceTailMeasure a) ≤
            C₂ * (C₁ * (lpNorm (W 0 w) 2 (sourceTailMeasure a) +
              lpNorm (W 1 dw) 2 (sourceTailMeasure a)) +
              (lpNorm (T 0 z) 2 (sourceTailMeasure a) + lpNorm (T 1 dz) 2 (sourceTailMeasure a))) := by
  obtain ⟨C₁, C₂, a₀, delay, h₁, h₂, hcut⟩ :=
    exists_join_regular_cutoff_sum_bound ρ ψ hρ hh hh₁ hδ hC
  refine ⟨a₀, C₁, C₂, delay, h₁, h₂, ?_⟩
  intro A t K hs ht hA hK hmono hdelay a ha w dw z dz W Out T hw hdw hz hdz
  have ha' : ∀ᵐ s ∂ν[a], a₀ ≤ s :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun _ hs ↦ ha.trans (mem_Ioi.mp hs).le
  have hb := hcut (A := A) hs t K (100 * δ) ht hA hK hmono hdelay (ν := ν[a]) ha'
  exact hb w dw z dz hw hdw hz hdz


/-- Once the low and complementary fields have been encoded together, the
actual graph cutoff gives their displacement and product-rule velocity.
The same integrable convolutions are used in the coordinate construction. -/
theorem graphJoin_cutoff_representations
    {a h δ : ℝ} (hh : 0 < h) (ψ ρ : 𝓢(Space, ℂ))
    (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (symbols : JoinWaveTailSymbolBounds ρ h δ a) (w dw z dz : ST → ℂ)
    (hint : ∀ u ∈ ({(fun x ↦ joinLowSymbol ρ h δ x * w x),
        (fun x ↦ joinLowSymbol ρ h δ x * dw x),
        (fun x ↦ joinLowSymbolDt ρ h δ x * w x), z, dz} : Set (ST → ℂ)),
      ∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * u (x.1, x.2 - y))) :
    let cutoff := terminalGraphCutoff_of_joinWaveSymbols ψ hh symbols
    let v := graphJoinUncutPair ρ h δ w dw z dz
    (joinRegularCutoff ψ v.1 =ᵐ[sourceTailMeasure a] fun x ↦
      scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) w x.1 x.2 +
        scalarSpatialCutoffFourier cutoff.χ z x.1 x.2) ∧
    (joinRegularCutoff ψ v.2 =ᵐ[sourceTailMeasure a] fun x ↦
      (scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) dw x.1 x.2 +
        scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.dps y + cutoff.des y) w x.1 x.2) +
        scalarSpatialCutoffFourier cutoff.χ dz x.1 x.2) := by
  intro cutoff v
  let P := fun x ↦ joinLowSymbol ρ h δ x * w x
  let Pd := fun x ↦ joinLowSymbol ρ h δ x * dw x
  let Pt := fun x ↦ joinLowSymbolDt ρ h δ x * w x
  have hPd := hint Pd (by simp [Pd])
  have hPt := hint Pt (by simp [Pt])
  have hI : ∀ᵐ x ∂sourceTailMeasure a, Integrable
      (fun y ↦ 𝓕 (ψ : Space → ℂ) y * (Pd + Pt) (x.1, x.2 - y)) := by
    filter_upwards [hPd, hPt] with x hx hy
    refine (hx.add hy).congr (.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply, mul_add]
  have ht : ∀ᵐ x ∂sourceTailMeasure a, x.1 ∈ Ioi a := by
    rw [sourceTailMeasure]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  refine ⟨?_, ?_⟩
  · filter_upwards [ht, joinRegularCutoff_add_ae ψ (hint P (by simp [P])) (hint z (by simp))]
      with x hx hadd
    have he := (terminalGraphCutoff_joinField_velocity ψ hρeven hρreal hh symbols w dw z dz hx).1
    change joinRegularCutoff ψ (P + z) x = _
    rw [hadd]
    exact he.symm
  · filter_upwards [ht, joinRegularCutoff_add_ae ψ hI (hint dz (by simp)),
      joinRegularCutoff_add_ae ψ hPd hPt] with x hx hadd hadd'
    have he := (terminalGraphCutoff_joinField_velocity ψ hρeven hρreal hh symbols w dw z dz hx).2
    change joinRegularCutoff ψ (Pd + Pt + dz) x = _
    rw [hadd, Pi.add_apply, hadd']
    exact he.symm

/-- Test the corrected sum before the outer cutoff. The principal high
equation follows from the closed graph and the potential pairing follows
from the same fourth-order high estimate used in the source correction. -/
theorem graphJoin_weak_pairing_of_correction
    {a h δ γ : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
    {G : L[a] →L[ℝ] (L[a] × L[a])}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha z,
        (backwardWaveEncodedField (γ := γ) hh hδ ht hA ha z,
          backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha z)))) =
      (fun y ↦ G y).graph)
    (ρ : 𝓢(Space, ℂ)) {y : L[a]} {F F' w comm : ST → ℂ}
    (hy : y =ᵐ[backwardSourceMeasure a]
      backwardEncode (backwardWaveWeight h δ γ A t) 1 (joinBackwardSource ρ h δ F'))
    {χ : Space → ℝ} (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hcoeff : JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    {φ : ST → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ Ioi a ×ˢ (univ : Set Space))
    (hχφ : ∀ q ∈ tsupport φ, χ q.2 = 1) :
    let H := sourceScheduleScale h δ
    let U := backwardWaveWeight h δ γ A t
    let z := backwardDecode U 0 (G y).1
    let k := joinWavePhysicalCoefficient H χ V₀ W₀
    let E := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ)) z
    let P := backwardTestWave B (backwardHalfDivergenceShift B (-b)) d φ
    let Kφ := fun x : ST ↦ k x.1 x.2 * φ x
    let adj := fun q ↦ (χ q.2 : ℂ) * joinWaveSelectionAdjoint B b d H V₀ W₀ φ q
    let pF' := fun q : ST ↦ localizedJoinSymbol ρ h δ q.1 q.2 * F' q
    let qF' := joinBackwardSource ρ h δ F'
    F' =ᵐ[sourceTailMeasure a] (fun x ↦ F x - comm x -
      complexConvolution (𝓕 (k x.1)) (fun ξ ↦ z (x.1, ξ)) x.2) →
    (∀ᵐ s ∂ν[a], Integrable (fun x ↦ φ (s, x)) ∧
      Integrable (fun x ↦ P (s, x)) ∧ Integrable (fun x ↦ Kφ (s, x))) →
    (∀ v ∈ ({pF', qF', comm, E} : Set (ST → ℂ)),
      Integrable (fun x ↦ inner ℂ (backwardWaveSpatialFourier φ x) (v x)) (backwardSourceMeasure a)) →
    Integrable (fun x ↦ inner ℂ (backwardWaveSpatialFourier adj x) (w x)) (backwardSourceMeasure a) →
    Integrable (fun x ↦ inner ℂ (backwardWaveSpatialFourier Kφ x) (z x)) (backwardSourceMeasure a) →
    joinWaveSelectionPairing a adj w = joinWaveSelectionPairing a φ pF' +
      joinWaveSelectionPairing a φ comm →
    joinWaveSelectionPairing a adj (w + z) = joinWaveSelectionPairing a φ F := by
  intro H U z k E P Kφ adj pF' qF' hcorrect hs hI hw hK hlow
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := γ) (A := A) (t := t) hh hδ ha
  have hU (j : ℤ) : Measurable (U j) := measurable_backwardWaveWeight ht hA j
  have hz : Measurable z :=
    (measurable_backwardTotalWeight (loss := 0) fun p _ ↦ hU p.2).inv.smul
      (Lp.stronglyMeasurable (G y).1).measurable
  have hz₄ := (backwardDecode_d4_memLp_and_lpNorm_le (μ := backwardSourceMeasure a)
    (fun p _ ↦ hU p.2) hpos (G y)).1
  have hconv := joinWavePotential_eq_convolution_of_terminal hh hδ ht hA ha hχc
    hD₀ hD₁ hcoeff hz hz₄
  have hc : F' =ᵐ[backwardSourceMeasure a] F - (comm + E) := by
    rw [backwardSourceMeasure_eq_sourceTailMeasure]
    filter_upwards [hcorrect, hconv] with x hx he
    change F' x = F x - (comm x + E x)
    change E x = complexConvolution (𝓕 (k x.1)) (fun ξ ↦ z (x.1, ξ)) x.2 at he
    rw [← sub_sub, he]
    exact hx
  have hH : Measurable H :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hscale (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have htmem : ∀ᵐ s ∂ν[a], s ∈ Ioi a := ae_restrict_mem measurableSet_Ioi
  have hpot := joinWaveSelection_potential_pairing hχc hD₀ hD₁ hcoeff
    ((hU 0).mul (hH.pow_const (20 : ℕ)))
    (htmem.mono fun s hs ↦ ⟨hscale s, sourceScheduleScale_le_one_of_tail hh hδ ha s hs⟩)
    (htmem.mono fun s hs ↦ mul_pos (backwardWaveWeight_pos hh hδ (ha.trans hs)) (pow_pos (hscale s) _))
    hz (memLp_joinWavePhysicalPotential_order_three_of_d4 hH (hU 0) hz hz₄)
    (hs.mono fun _ hx ↦ ⟨hx.1, hx.2.2⟩) (hI E (by simp)) hK
  have hp := contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB (-b)) hd hφ
  have hpc := hasCompactSupport_backwardTestWave B (backwardHalfDivergenceShift B (-b)) d hφc
  have hP := (backwardWaveMoment_eq_integral_decode hh hδ ht hA ha hp hpc
    (loss := 0) (by decide) (γ := γ) (G y).1).1
  exact joinWaveSelection_weak_eq ρ B b d χ V₀ W₀ hχφ F F' comm w z hc
    (hs.mono fun _ hx ↦ hx.2) hI hw hP hK hlow
    (graphJoin_backward_source_pairing hh hδ ht hA ha b hB hd hsym hgraph ρ hy hφ hφc hφsupp)
    hpot.symm

section Graph

variable {p : ℕ} {a a₀ h δ C : ℝ} {A t K : ℕ → ℝ}
variable (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "H" => sourceScheduleScale h δ
local notation "U" => backwardWaveWeight h δ (100 * δ) A t
local notation "ℒ" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
local notation "increments" => smoothStageIncrement A t δ
local notation "f" => sourceFullExponent ℒ increments (fun s ↦ 100 * δ * s)
local notation "Wsrc" => sourcePlusWeight ℒ K increments (fun s ↦ 100 * δ * s) H C
local notation "Wlow" => sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * C)
local notation "Decay" => fun n u ↦ scalarTailDecay H λ₀ n a volume u

/-- The low weighted temporal bounds supply all three low analytic fields of a
regular graph join. In particular, the compact-time velocity field follows
from a global order-minus-one estimate. -/
theorem graphJoin_low_integrability
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 < δ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hcap : ∀ i s, A i - Real.sqrt (A i) ≤ s → K i ≤ Real.log (H s)⁻¹ ^ (1 / 16 : ℝ))
    {w dw : ST → ℂ} (hw : Measurable w) (hdw : Measurable dw)
    (hwL : MemLp (Wlow 0 w) 2 (sourceTailMeasure a))
    (hdwL : MemLp (Wlow 1 dw) 2 (sourceTailMeasure a)) :
    MemLp w 2 (sourceTailMeasure a) ∧
    Decay 0 ({x : ST | (H x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}.indicator w) ∧
    ∀ J : Set ℝ, J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • dw x) 2 ((volume.restrict J).prod volume) :=
  ⟨memLp_join_localized_field hs ht hδ.le ha hw hwL,
    scalar_tail_decay_join_localized_high hs ht hh hδ ha hC hcap hw hwL,
    memLp_join_localized_velocity_on_compact hs ht hh hδ.le ha hdw hdwL⟩

/-- Assemble a source and its branch representatives into the join record. The
test realization identifies the real graph residual with the real part of the
Fourier adjoint residual. The adjoint residual vanishes by the branch equation. -/
def RegularGraphJoin.of_tested_branches
    (graph : RegularGraphTrial h δ a₀)
    (sel : GraphRegularSelection h δ C a₀ ℒ K increments)
    (F F' : E[a]) {ψ ρ : 𝓢(Space, ℂ)} (hh : 0 < h) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hcap : ∀ i s, A i - Real.sqrt (A i) ≤ s → K i ≤ Real.log (H s)⁻¹ ^ (1 / 16 : ℝ))
    (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (symbols : JoinWaveTailSymbolBounds ρ h δ a) (v : ℝ → Space → ℂ)
    (w dw z dz comm : ST → ℂ)
    (hw : Measurable w) (hdw : Measurable dw) (hz : Measurable z) (hdz : Measurable dz)
    (hwL : MemLp (Wlow 0 w) 2 (sourceTailMeasure a))
    (hdwL : MemLp (Wlow 1 dw) 2 (sourceTailMeasure a))
    (hzL : MemLp (fun x : ST ↦ (U 0 x.1 * d4 (H x.1) (λ₀ x.2)) • z x)
      2 (sourceTailMeasure a))
    (hdzL : MemLp (fun x : ST ↦ (U 0 x.1 * (d4 (H x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x)
      2 (sourceTailMeasure a))
    (hcomm : ∀ n : ℕ, 4 ≤ n → Decay n comm)
    (hcorrect : sourceDecode H f Wsrc F' =ᵐ[sourceTailMeasure a] fun x ↦
      sourceDecode H f Wsrc F x - comm x - complexConvolution (v x.1) (fun ξ ↦ z (x.1, ξ)) x.2)
    (hgain : ∀ n : ℕ, 4 ≤ n → Decay n (joinBackwardSource ρ h δ (sourceDecode H f Wsrc F')) →
      Decay (n + 1) z ∧ Decay n dz)
    (hint : ∀ u ∈ ({(fun x ↦ joinLowSymbol ρ h δ x * w x),
        (fun x ↦ joinLowSymbol ρ h δ x * dw x),
        (fun x ↦ joinLowSymbolDt ρ h δ x * w x), z, dz} : Set (ST → ℂ)),
      ∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * u (x.1, x.2 - y)))
    (hq : uncurry (sel.q a F) =ᵐ[sourceTailMeasure a]
      joinRegularCutoff ψ (graphJoinUncutPair ρ h δ w dw z dz).1)
    (hdq : uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a]
      joinRegularCutoff ψ (graphJoinUncutPair ρ h δ w dw z dz).2)
    (φtest adjtest : (ST → ℝ) → ST → ℂ)
    (hrealize : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi a ×ˢ ball (0 : Space) graph.r →
      (∫ x, realSpatialJet (sel.q' a F) [] x * spacetimeBasisPartial 0 φ x) +
        (∫ x, (graphLinearWaveSource p graph.ψ h δ graph.V (realSpatialJet (sel.q a F))
            (realSpatialJet (sel.q' a F)) x +
          (𝓕⁻ (fun ξ ↦ sourceDecode H f Wsrc F (x.1, ξ)) x.2).re) * φ x) =
      (joinWaveSelectionPairing a (φtest φ) (sourceDecode H f Wsrc F) -
        joinWaveSelectionPairing a (adjtest φ) (graphJoinUncutPair ρ h δ w dw z dz).1).re)
    (hpair : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi a ×ˢ ball (0 : Space) graph.r →
      joinWaveSelectionPairing a (adjtest φ) (graphJoinUncutPair ρ h δ w dw z dz).1 =
        joinWaveSelectionPairing a (φtest φ) (sourceDecode H f Wsrc F)) :
    RegularGraphJoin p h δ C a₀ ℒ K increments graph sel (100 * δ) A t a F
      (terminalGraphCutoff_of_joinWaveSymbols ψ hh symbols) v := by
  obtain ⟨hw₂, hwhigh, hdwloc⟩ := graphJoin_low_integrability hs ht hh hδ ha hC hcap hw hdw hwL hdwL
  obtain ⟨hqrep, hdqrep⟩ := graphJoin_cutoff_representations hh ψ ρ hρeven hρreal symbols w dw z dz hint
  refine
    { correctedSource := F'
      w := w
      dw := dw
      z := z
      dz := dz
      comm := comm
      measurable_w := hw
      measurable_dw := hdw
      measurable_z := hz
      measurable_dz := hdz
      memLp_w := hw₂
      high_w := hwhigh
      local_dw := hdwloc
      weighted_z := hzL
      weighted_dz := hdzL
      commutator_decay := hcomm
      corrected_forcing := hcorrect
      backward_gain := ?_
      field_rep := hq.trans hqrep
      derivative_rep := hdq.trans hdqrep
      weak_graph_equation := ?_ }
  · intro n hn hdec
    exact hgain n hn (hdec.congr (terminalGraphCutoff_joinBackwardSource_ae ψ hρeven hρreal hh symbols _))
  · intro φ hφ hφc hφsupp
    have he := hrealize φ hφ hφc hφsupp
    rw [hpair φ hφ hφc hφsupp, sub_self, Complex.zero_re] at he
    exact eq_neg_of_add_eq_zero_left he

end Graph

/-- The two encodings use the same open-tail measure. Transport is the
identity on Fourier representatives almost everywhere. -/
def graphJoinSourceEquiv (a : ℝ) : L[a] ≃L[ℝ] E[a] :=
  (backwardSourceMeasure_eq_sourceTailMeasure a) ▸
    ContinuousLinearEquiv.refl ℝ (L[a])

private theorem graphJoinSourceEquiv_apply_aux {μ ν : Measure ST} (e : μ = ν) (u : Lp ℂ 2 μ) :
    ((e ▸ ContinuousLinearEquiv.refl ℝ (Lp ℂ 2 μ) : Lp ℂ 2 μ ≃L[ℝ] Lp ℂ 2 ν) u : ST → ℂ)
      = u := by
  subst ν
  rfl

/-- A source transported from backward coordinates represents the same
Fourier function on the source tail. -/
theorem graphJoinSourceEquiv_apply_ae {a : ℝ} (u : L[a]) :
    (graphJoinSourceEquiv a u : ST → ℂ) =ᵐ[sourceTailMeasure a] u := by
  exact EventuallyEq.of_eq (graphJoinSourceEquiv_apply_aux (backwardSourceMeasure_eq_sourceTailMeasure a) u)

private theorem graphJoinSourceEquiv_cast_aux {μ ν : Measure ST} (e : μ = ν) (u : Lp ℂ 2 μ) :
    (e ▸ ContinuousLinearEquiv.refl ℝ (Lp ℂ 2 μ) : Lp ℂ 2 μ ≃L[ℝ] Lp ℂ 2 ν) u =
      cast (congrArg (fun m : Measure ST ↦ ↥(Lp ℂ 2 m)) e) u := by
  subst ν
  rfl

/-- The forward measure transport is the cast used in the corrected-source
identity and gain estimates of the late graph wave. -/
theorem graphJoinSourceEquiv_apply_eq_cast {a : ℝ} (u : L[a]) :
    graphJoinSourceEquiv a u = cast
      (congrArg (fun m : Measure ST ↦ ↥(Lp ℂ 2 m)) (backwardSourceMeasure_eq_sourceTailMeasure a)) u :=
  graphJoinSourceEquiv_cast_aux (backwardSourceMeasure_eq_sourceTailMeasure a) u

private theorem graphJoinSourceEquiv_symm_cast_aux {μ ν : Measure ST} (e : μ = ν) (u : Lp ℂ 2 ν) :
    (e ▸ ContinuousLinearEquiv.refl ℝ (Lp ℂ 2 μ) : Lp ℂ 2 μ ≃L[ℝ] Lp ℂ 2 ν).symm u =
      cast (congrArg (fun m : Measure ST ↦ ↥(Lp ℂ 2 m)) e.symm) u := by
  subst ν
  rfl

/-- The inverse measure transport is the cast of the original source used
before applying the Neumann correction. -/
theorem graphJoinSourceEquiv_symm_apply_eq_cast {a : ℝ} (u : E[a]) :
    (graphJoinSourceEquiv a).symm u = cast
      (congrArg (fun m : Measure ST ↦ ↥(Lp ℂ 2 m)) (backwardSourceMeasure_eq_sourceTailMeasure a).symm) u :=
  graphJoinSourceEquiv_symm_cast_aux (backwardSourceMeasure_eq_sourceTailMeasure a) u

/-- The two terminal coordinates come from applying the complementary source
and backward inverse to the Neumann-corrected input. -/
def graphJoinBackwardMap {a : ℝ} (R Q : L[a] →L[ℝ] L[a])
    (G : L[a] →L[ℝ] (L[a] × L[a])) : E[a] →L[ℝ] (E[a] × E[a]) :=
  ((graphJoinSourceEquiv a).toContinuousLinearMap.prodMap
    (graphJoinSourceEquiv a).toContinuousLinearMap).comp
      (G.comp (Q.comp (R.comp (graphJoinSourceEquiv a).symm.toContinuousLinearMap)))

/-- The high coordinate map for the branch encoder uses the same input and
entries of the backward inverse as the correction equation. -/
theorem graphJoinBackwardMap_apply {a : ℝ} (R Q : L[a] →L[ℝ] L[a])
    (G : L[a] →L[ℝ] (L[a] × L[a])) (F : E[a]) :
    let y := Q (R ((graphJoinSourceEquiv a).symm F))
    graphJoinBackwardMap R Q G F =
      (graphJoinSourceEquiv a (G y).1, graphJoinSourceEquiv a (G y).2) := by
  rfl

/-- Decoding the transported pair gives the original high displacement and
velocity on the source tail. -/
theorem graphJoinBackwardMap_decode_ae {a : ℝ} (R Q : L[a] →L[ℝ] L[a])
    (G : L[a] →L[ℝ] (L[a] × L[a])) (U : ℤ → ℝ → ℝ) (F : E[a]) :
    let y := Q (R ((graphJoinSourceEquiv a).symm F))
    backwardDecode U 0 (graphJoinBackwardMap R Q G F).1 =ᵐ[sourceTailMeasure a]
      backwardDecode U 0 (G y).1 ∧
    backwardDecode U 1 (graphJoinBackwardMap R Q G F).2 =ᵐ[sourceTailMeasure a]
      backwardDecode U 1 (G y).2 := by
  intro y
  rw [graphJoinBackwardMap_apply]
  exact ⟨(graphJoinSourceEquiv_apply_ae (G y).1).mono fun x hx ↦
      congrArg (fun v : ℂ ↦ (backwardTotalWeight U 0 x)⁻¹ • v) hx,
    (graphJoinSourceEquiv_apply_ae (G y).2).mono fun x hx ↦
      congrArg (fun v : ℂ ↦ (backwardTotalWeight U 1 x)⁻¹ • v) hx⟩

/-- The cutoff representations built in source coordinates coincide with
those obtained by applying the cutoff to the wave graph outputs directly. -/
theorem graphJoinBackwardMap_cutoff_pair_ae {a h δ : ℝ} (ρ ψ : 𝓢(Space, ℂ))
    (R Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a]))
    (U : ℤ → ℝ → ℝ) (F : E[a]) (w dw : ST → ℂ) :
    let y := Q (R ((graphJoinSourceEquiv a).symm F))
    let v := graphJoinUncutPair ρ h δ w dw
      (backwardDecode U 0 (graphJoinBackwardMap R Q G F).1)
      (backwardDecode U 1 (graphJoinBackwardMap R Q G F).2)
    let v' := graphJoinUncutPair ρ h δ w dw (backwardDecode U 0 (G y).1) (backwardDecode U 1 (G y).2)
    (joinRegularCutoff ψ v.1 =ᵐ[sourceTailMeasure a] joinRegularCutoff ψ v'.1) ∧
    (joinRegularCutoff ψ v.2 =ᵐ[sourceTailMeasure a] joinRegularCutoff ψ v'.2) := by
  intro y v v'
  obtain ⟨hz, hdz⟩ := graphJoinBackwardMap_decode_ae R Q G U F
  constructor
  · apply joinOuterCutoff_congr_ae ψ
    filter_upwards [hz] with x hx
    simp only [v, v', graphJoinUncutPair, y, hx]
  · apply joinOuterCutoff_congr_ae ψ
    filter_upwards [hdz] with x hx
    simp only [v, v', graphJoinUncutPair, y, hx]

section CorrectedJoin

variable {p : ℕ} {a a₀ h δ C : ℝ} {A t K : ℕ → ℝ}
variable (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "H" => sourceScheduleScale h δ
local notation "U" => backwardWaveWeight h δ (100 * δ) A t
local notation "ℒ" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
local notation "increments" => smoothStageIncrement A t δ
local notation "f" => sourceFullExponent ℒ increments (fun s ↦ 100 * δ * s)
local notation "Wsrc" => sourcePlusWeight ℒ K increments (fun s ↦ 100 * δ * s) H C
local notation "Wlow" => sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * C)
local notation "Decay" => fun n u ↦ scalarTailDecay H λ₀ n a volume u

/-- Transport the Neumann correction to the source coordinates and express
the real physical potential as its spatial Fourier convolution. -/
theorem graphJoin_corrected_forcing_ae
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hlog : Real.log h / δ < a)
    {χ : Space → ℝ} (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hcoeff : JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    (F : E[a]) (u : L[a]) {z comm : ST → ℂ} (hz : Measurable z)
    (hz₄ : MemLp (fun x : ST ↦ (U 0 x.1 * d4 (H x.1) (λ₀ x.2)) • z x)
      2 (backwardSourceMeasure a)) :
    let decode := sourceDecode H (smoothLevelLimit (100 * δ) (δ / 32) A t) Wsrc
    let E := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ)) z
    (decode u =ᵐ[backwardSourceMeasure a] decode ((graphJoinSourceEquiv a).symm F) - (comm + E)) →
    sourceDecode H f Wsrc (graphJoinSourceEquiv a u) =ᵐ[sourceTailMeasure a]
      fun x ↦ sourceDecode H f Wsrc F x - comm x -
        complexConvolution (𝓕 (joinWavePhysicalCoefficient H χ V₀ W₀ x.1))
          (fun ξ ↦ z (x.1, ξ)) x.2 := by
  intro decode E he
  have htransport {g g' : ST → ℂ} (hgg' : g =ᵐ[backwardSourceMeasure a] g') :
      g =ᵐ[sourceTailMeasure a] g' :=
    (backwardSourceMeasure_eq_sourceTailMeasure a) ▸ hgg'
  have hu := graphJoinSourceEquiv_apply_ae u
  have hF := graphJoinSourceEquiv_apply_ae ((graphJoinSourceEquiv a).symm F)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hF
  have hE := joinWavePotential_eq_convolution_of_terminal hh hδ ht hA hlog hχc hD₀ hD₁ hcoeff hz hz₄
  have hf : f = smoothLevelLimit (100 * δ) (δ / 32) A t :=
    funext (sourceFullExponent_eq_smoothLevelLimit ht hs (100 * δ) δ)
  rw [hf]
  filter_upwards [htransport he, hu, hF, hE] with x hx hxu hxF hxE
  change E x = complexConvolution (𝓕 (joinWavePhysicalCoefficient H χ V₀ W₀ x.1))
    (fun ξ ↦ z (x.1, ξ)) x.2 at hxE
  simp only [decode, sourceDecode, Pi.sub_apply, Pi.add_apply] at hx ⊢
  rw [hxu, hxF, ← hxE, sub_sub]
  exact hx

/-- A graph join at one source, using the closed backward inverse at the
Neumann-corrected source. The local test realization compares the physical
graph residual with the Fourier adjoint residual. The high principal and
potential test equations are consequences of the encoded wave graph. -/
def RegularGraphJoin.of_wave_correction
    (graph : RegularGraphTrial h δ a₀)
    (sel : GraphRegularSelection h δ C a₀ ℒ K increments) (F : E[a])
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : 0 ≤ a) (hlog : Real.log h / δ < a) (hC : 0 ≤ C)
    (hcap : ∀ i s, A i - Real.sqrt (A i) ≤ s → K i ≤ Real.log (H s)⁻¹ ^ (1 / 16 : ℝ))
    (ψ ρ : 𝓢(Space, ℂ)) (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (symbols : JoinWaveTailSymbolBounds ρ h δ a)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ)
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    {K₀ : Set Space} (hK : IsCompact K₀)
    (hB_out : ∀ s x, x ∉ K₀ → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ K₀ → d i j (s, x) = dbase i j s)
    {aBase M ell : ℝ} (haBase : aBase ≤ a) (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ s ∈ Ioi aBase, ∀ i, ‖Bbase s i‖ ≤ M)
    (hgc : ∀ s ∈ Ioi aBase, ∀ i j, ‖dbase i j s‖ ≤ M ∧ ‖deriv (dbase i j) s‖ ≤ M)
    (hβjet : ∀ s ∈ Ioi aBase, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ M)
    (hgjet : ∀ s ∈ Ioi aBase, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ M)
    (hgdjet : ∀ s ∈ Ioi aBase, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (s, y) (1, 0) - deriv (dbase i j) s) x‖ ≤ M)
    (helliptic : ∀ s ∈ Ioi aBase, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (η i * η j))
    {Jβ Jg : ℕ → ℝ} (hJβ : ∀ n, 0 ≤ Jβ n) (hJg : ∀ n, 0 ≤ Jg n)
    (hβgrow : ∀ s ∈ Ioi aBase, ∀ i n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ Jβ n * H s ^ (-(n : ℝ) / 2))
    (hggrow : ∀ s ∈ Ioi aBase, ∀ i j n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ Jg n * H s ^ (-(n : ℝ) / 2))
    (R Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a]))
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht hA hlog z,
        (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA hlog z,
          backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA hlog z)))) =
      (fun y ↦ G y).graph)
    {χ : Space → ℝ} (hχc : HasCompactSupport χ)
    (hχψ : ∀ x, ψ x = (χ x : ℂ)) (hχΩ : ∀ x ∈ ball (0 : Space) graph.r, χ x = 1)
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hcoeff : JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    (w dw comm : ST → ℂ) (hw : Measurable w) (hdw : Measurable dw)
    (hwL : MemLp (Wlow 0 w) 2 (sourceTailMeasure a))
    (hdwL : MemLp (Wlow 1 dw) 2 (sourceTailMeasure a))
    (hcomm : ∀ n : ℕ, 4 ≤ n → Decay n comm)
    (φtest : (ST → ℝ) → ST → ℂ) :
    let u := R ((graphJoinSourceEquiv a).symm F)
    let F' := graphJoinSourceEquiv a u
    let y := Q u
    let z := backwardDecode U 0 (G y).1
    let dz := backwardDecode U 1 (G y).2
    let v := fun s ↦ 𝓕 (joinWavePhysicalCoefficient H χ V₀ W₀ s)
    let D := sourceDecode H f Wsrc
    let cutAdj := fun φ (x : ST) ↦ ψ x.2 *
      joinWaveSelectionAdjoint B b d H V₀ W₀ (φtest φ) x
    let pre := graphJoinUncutPair ρ h δ w dw z dz
    (∀ g : L[a], Q g =ᵐ[backwardSourceMeasure a] backwardEncode U 1
      (joinBackwardSource ρ h δ (sourceDecode H (smoothLevelLimit (100 * δ) (δ / 32) A t) Wsrc g))) →
    (let decode := sourceDecode H (smoothLevelLimit (100 * δ) (δ / 32) A t) Wsrc
      let E := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
        (fun s x ↦ (W₀ (s, x) : ℂ)) z
      decode u =ᵐ[backwardSourceMeasure a] decode ((graphJoinSourceEquiv a).symm F) - (comm + E)) →
    (∀ q ∈ ({(fun x ↦ joinLowSymbol ρ h δ x * w x), (fun x ↦ joinLowSymbol ρ h δ x * dw x),
        (fun x ↦ joinLowSymbolDt ρ h δ x * w x), z, dz} : Set (ST → ℂ)),
      ∀ᵐ x ∂sourceTailMeasure a, Integrable (fun η ↦ 𝓕 (ψ : Space → ℂ) η * q (x.1, x.2 - η))) →
    (uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff ψ pre.1) →
    (uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff ψ pre.2) →
    (∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi a ×ˢ ball (0 : Space) graph.r →
      let P := backwardTestWave B (backwardHalfDivergenceShift B (-b)) d (φtest φ)
      let Kφ := fun x : ST ↦ joinWavePhysicalCoefficient H χ V₀ W₀ x.1 x.2 * φtest φ x
      let E := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
        (fun s x ↦ (W₀ (s, x) : ℂ)) z
      let pF' := fun x : ST ↦ localizedJoinSymbol ρ h δ x.1 x.2 * D F' x
      ContDiff ℝ ∞ (φtest φ) ∧ HasCompactSupport (φtest φ) ∧
      tsupport (φtest φ) ⊆ Ioi a ×ˢ ball (0 : Space) graph.r ∧
      (∀ᵐ s ∂ν[a], Integrable (fun x ↦ φtest φ (s, x)) ∧
        Integrable (fun x ↦ P (s, x)) ∧ Integrable (fun x ↦ Kφ (s, x))) ∧
      (∀ g ∈ ({pF', joinBackwardSource ρ h δ (D F'), comm, E} : Set (ST → ℂ)),
        Integrable (fun x ↦ inner ℂ (backwardWaveSpatialFourier (φtest φ) x) (g x)) (backwardSourceMeasure a)) ∧
      Integrable (fun x ↦ inner ℂ (backwardWaveSpatialFourier (cutAdj φ) x)
        (joinLowSymbol ρ h δ x * w x)) (backwardSourceMeasure a) ∧
      Integrable (fun x ↦ inner ℂ (backwardWaveSpatialFourier Kφ x) (z x)) (backwardSourceMeasure a) ∧
      joinWaveSelectionPairing a (cutAdj φ) (fun x ↦ joinLowSymbol ρ h δ x * w x) =
        joinWaveSelectionPairing a (φtest φ) pF' + joinWaveSelectionPairing a (φtest φ) comm) →
    (∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi a ×ˢ ball (0 : Space) graph.r →
      (∫ x, realSpatialJet (sel.q' a F) [] x * spacetimeBasisPartial 0 φ x) +
        (∫ x, (graphLinearWaveSource p graph.ψ h δ graph.V (realSpatialJet (sel.q a F))
            (realSpatialJet (sel.q' a F)) x + (𝓕⁻ (fun ξ ↦ D F (x.1, ξ)) x.2).re) * φ x) =
      (joinWaveSelectionPairing a (φtest φ) (D F) -
        joinWaveSelectionPairing a (cutAdj φ) pre.1).re) →
    RegularGraphJoin p h δ C a₀ ℒ K increments graph sel (100 * δ) A t a F
      (terminalGraphCutoff_of_joinWaveSymbols ψ hh symbols) v := by
  intro u F' y z dz v D cutAdj pre hQ hneumann hint hq hdq htests hrealize
  have hU (j : ℤ) : Measurable (U j) := measurable_backwardWaveWeight ht hA j
  have hMeas (j : ℤ) (g : L[a]) : Measurable (backwardDecode U j g) :=
    (measurable_backwardTotalWeight (loss := j) fun p _ ↦ hU p.2).inv.smul
      (Lp.stronglyMeasurable g).measurable
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := 100 * δ) (A := A) (t := t) hh hδ hlog
  obtain ⟨hz, hdz, _⟩ := backwardDecode_d4_memLp_and_lpNorm_le (fun p _ ↦ hU p.2) hpos (G y)
  have htail {g : ST → ℂ} (hg : MemLp g 2 (backwardSourceMeasure a)) :
      MemLp g 2 (sourceTailMeasure a) :=
    hg.mono_measure (le_of_eq (backwardSourceMeasure_eq_sourceTailMeasure a).symm)
  have hcorrect := graphJoin_corrected_forcing_ae hs hh hδ ht hA hlog hχc hD₀ hD₁ hcoeff
    F u (hMeas 0 _) hz hneumann
  have hgain := terminalGraphCutoff_backward_gain_of_physical_jets hB hd Bbase dbase hBbase hdbase
    hK hB_out hd_out hh hδ ht hA haBase hlog b hM hell hβc hgc hβjet hgjet hgdjet hsym helliptic
    hJβ hJg hβgrow hggrow ψ ρ hρeven hρreal symbols Wsrc Q G hgraph hQ hs F' u
    (graphJoinSourceEquiv_apply_ae u).symm
  refine RegularGraphJoin.of_tested_branches hs graph sel F F' hh hδ ht ha hC hcap hρeven hρreal
    symbols v w dw z dz comm hw hdw (hMeas 0 _) (hMeas 1 _) hwL hdwL (htail hz) (htail hdz) hcomm hcorrect
    (fun n hn hd ↦ hgain n hn (hd.congr
      (terminalGraphCutoff_joinBackwardSource_ae ψ hρeven hρreal hh symbols (D F')).symm))
    hint hq hdq
    φtest cutAdj hrealize ?_
  have hy : y =ᵐ[backwardSourceMeasure a] backwardEncode U 1 (joinBackwardSource ρ h δ (D F')) := by
    have hf : f = smoothLevelLimit (100 * δ) (δ / 32) A t :=
      funext (sourceFullExponent_eq_smoothLevelLimit ht hs (100 * δ) δ)
    have he : (F' : ST → ℂ) =ᵐ[backwardSourceMeasure a] u :=
      EventuallyEq.of_eq (graphJoinSourceEquiv_apply_aux (backwardSourceMeasure_eq_sourceTailMeasure a) u)
    refine (hQ u).trans ?_
    filter_upwards [he] with x hx
    simp only [D, hf, backwardEncode, joinBackwardSource, sourceDecode, hx]
  intro φ hφ hφc hφsupp
  obtain ⟨hφ', hφc', hφsupp', hslices, hI, hwtest, hK, hlow⟩ := htests φ hφ hφc hφsupp
  have he := graphJoin_weak_pairing_of_correction hh hδ ht hA hlog b hB hd hsym hgraph ρ hy
    hχc hD₀ hD₁ hcoeff hφ' hφc' (hφsupp'.trans (Set.prod_mono Subset.rfl (subset_univ _)))
    (fun x hx ↦ hχΩ x.2 (hφsupp' hx).2) hcorrect hslices hI
    (by simpa only [cutAdj, hχψ] using hwtest) hK
    (by simpa only [cutAdj, hχψ] using hlow)
  have hpre : (graphJoinUncutPair ρ h δ w dw z dz).1 =
      (fun x ↦ joinLowSymbol ρ h δ x * w x) + z := by
    funext x
    simp only [graphJoinUncutPair, Pi.add_apply]
  change joinWaveSelectionPairing a (cutAdj φ) (graphJoinUncutPair ρ h δ w dw z dz).1 =
    joinWaveSelectionPairing a (φtest φ) (D F)
  rw [hpre]
  simpa only [cutAdj, hχψ] using he

end CorrectedJoin

section Selection

variable {h δ C : ℝ} {A t K : ℕ → ℝ}
variable (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "H" => sourceScheduleScale h δ
local notation "ℒ" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
local notation "increments" => smoothStageIncrement A t δ
local notation "f" => sourceFullExponent ℒ increments (fun s ↦ 100 * δ * s)
local notation "Wsrc" => sourcePlusWeight ℒ K increments (fun s ↦ 100 * δ * s) H C
local notation "q" => (graphJoinDisplacement (h := h) (δ := δ) (C := C)
  (levels := ℒ) (K := K) (Δ := increments))
local notation "dq" => (graphJoinVelocity (h := h) (δ := δ) (C := C)
  (levels := ℒ) (K := K) (Δ := increments))

/-- A late family of encoded joins with local time testing and reflection
compatibility produces a single regular selection for every late tail. The
selection retains both localized profiles supplied by the branch encoder. -/
theorem exists_graphRegularSelection_of_branch_coordinates (a₀ : ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (ha₀ : 0 ≤ a₀)
    (Q V : ∀ a, E[a] →L[ℝ] E[a])
    (w dw : ∀ a, E[a] → ST → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ᶠ a in atTop, ∀ F,
      ‖Q a F‖ + ‖V a F‖ ≤ D * sourceXNorm (sourceTailMeasure a) H f Wsrc F)
    (hQ : ∀ᶠ a in atTop, ∀ F, uncurry (q (Q a F)) =ᵐ[sourceTailMeasure a] w a F)
    (hV : ∀ᶠ a in atTop, ∀ F, uncurry (dq (V a F)) =ᵐ[sourceTailMeasure a] dw a F)
    (hreal : ∀ᶠ a in atTop, ∀ F : E[a], joint_hermitian_ae (sourceTailMeasure a) F →
      joint_hermitian_ae (sourceTailMeasure a) (Q a F))
    (himag : ∀ᶠ a in atTop, ∀ F : E[a], jointConjReflection (ν[a]) F = -F →
      jointConjReflection (ν[a]) (Q a F) = -Q a F)
    (htest : ∀ᶠ a in atTop, ∀ F (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      ∀ (η : Space → ℂ), ContDiff ℝ ∞ η → HasCompactSupport η →
        (∫ x : ST, deriv φ x.1 • inner ℂ (η x.2) (w a F x) ∂sourceTailMeasure a) =
          -(∫ x : ST, φ x.1 • inner ℂ (η x.2) (dw a F x) ∂sourceTailMeasure a)) :
    ∃ b ≥ a₀, ∃ sel : GraphRegularSelection h δ C b ℒ K increments,
      sel.Q = Q ∧ ∀ a ≥ b, ∀ F,
        uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] w a F ∧
        uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] dw a F := by
  have hΔ : ∀ᵐ a ∂ν[a₀], ∀ i ∈ ℒ a, 0 ≤ increments i a := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := a₀))] with a ha i _
    exact (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ.le (ha₀.trans ha.le)).1
  have hweak : ∀ᶠ a in atTop, ∀ F (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      ∀ (η : Space → ℂ), ContDiff ℝ ∞ η → HasCompactSupport η →
        (∫ x : ST, deriv φ x.1 • inner ℂ (η x.2) (q (Q a F) x.1 x.2) ∂sourceTailMeasure a) =
          -(∫ x : ST, φ x.1 • inner ℂ (η x.2) (dq (V a F) x.1 x.2) ∂sourceTailMeasure a) := by
    filter_upwards [hQ, hV, htest] with a hq hdq htime
    intro F φ hφ hφc hφs η hη hηc
    calc
      _ = ∫ x : ST, deriv φ x.1 • inner ℂ (η x.2) (w a F x) ∂sourceTailMeasure a :=
        integral_congr_ae ((hq F).mono fun x hx ↦
          congrArg (fun u : ℂ ↦ deriv φ x.1 • inner ℂ (η x.2) u) hx)
      _ = -(∫ x : ST, φ x.1 • inner ℂ (η x.2) (dw a F x) ∂sourceTailMeasure a) :=
        htime F φ hφ hφc hφs η hη hηc
      _ = _ := congrArg Neg.neg (integral_congr_ae ((hdq F).symm.mono fun x hx ↦
        congrArg (fun u : ℂ ↦ φ x.1 • inner ℂ (η x.2) u) hx))
  obtain ⟨b, hb, sel, hselQ, hsel, hseld, _⟩ :=
    exists_graphRegularSelection_of_encoded_join a₀ hh hh₁ hδ
      (measurable_smoothStageIncrement_active ht hs δ) hΔ Q V D hD hbound hreal himag hweak
  obtain ⟨c, hc⟩ := eventually_atTop.mp (hQ.and hV)
  let e := max b c
  refine ⟨e, hb.trans (le_max_left _ _), sel.rebase (le_max_left b c), hselQ, ?_⟩
  intro a ha F
  obtain ⟨hq, hdq⟩ := hc a ((le_max_right b c).trans ha)
  change uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] w a F ∧
    uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] dw a F
  rw [hsel, hseld]
  exact ⟨hq F, hdq F⟩

end Selection

end NLW
