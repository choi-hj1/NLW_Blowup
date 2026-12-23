module

public import NLW.Acoustic.BaseFamilyOuterLeadingFrame
import all NLW.Acoustic.BaseFamilyOuterLeadingFrame
import all NLW.Acoustic.ShiftedOuterSystemRealization
import NLW.Acoustic.ParameterRange
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The residual along the comparison segment

Section 6.2, (6.9). The coefficients of the difference of two solutions contain the principal tensor
at the actual jet and the average of the differential of the residual over the segment from the
comparison jet. If both velocities are at least `1 / 2` and `α` is small, both have polynomial jets
in the point and all parameters.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff BigOperators Matrix Topology

namespace NLW

local notation "Z" => FiniteAcousticPoint × (ℝ × ℝ × ℝ × ℝ × ℝ)
local notation "PJ" => polynomial_jets
local notation "First" => AcousticOuterFirstJet
local notation "Second" => AcousticOuterSecondJet

private def jetTuple : First × Second →L[ℝ] (Fin 14 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ![q.1.1, q.2 0, q.2 1, q.1.2.1, q.2 2, q.1.2.2.1, q.1.2.2.2, q.2 3, q.2 4,
        q.2 5, q.2 6, q.2 7, q.2 8, q.2 9]
      map_add' := fun u v => by funext i; fin_cases i <;> rfl
      map_smul' := fun c u => by funext i; fin_cases i <;> rfl }

private def jetParameters (q : First) (H : Second) (l κ δ α : ℝ) : AcousticJetParameters :=
  (jetTuple (q, H), l, κ, δ, α)

private theorem residual_eq (q : First) (H : Second) (l κ δ α : ℝ) :
    acousticOuterResidual α l κ δ q H =
      AcousticJetParameters.scaledRhs (jetParameters q H l κ δ α) := rfl

private theorem jetTuple_zero (q : First) (H : Second) : jetTuple (q, H) 0 = q.1 := rfl
private theorem jetTuple_three (q : First) (H : Second) : jetTuple (q, H) 3 = q.2.1 := rfl
private theorem jetTuple_five (q : First) (H : Second) : jetTuple (q, H) 5 = q.2.2.1 := rfl
private theorem jetTuple_six (q : First) (H : Second) : jetTuple (q, H) 6 = q.2.2.2 := rfl

private theorem jetParameters_mem_iff (q : First) (H H' : Second) (l κ δ δ' α : ℝ) :
    jetParameters q H l κ δ α ∈ AcousticJetParameters.nondegenerateDomain ↔
      jetParameters q H' l κ δ' α ∈ AcousticJetParameters.nondegenerateDomain := by
  simp only [AcousticJetParameters.nondegenerateDomain, mem_ofPred_eq, jetParameters,
    ScaledAcousticJet.slope, ScaledAcousticJet.numerator, ScaledAcousticJet.gradSq,
    ScaledAcousticJet.ofTuple, jetTuple_zero, jetTuple_three, jetTuple_five, jetTuple_six]

private theorem norm_jetParameters_le {q : First} {H : Second} {l κ δ α M : ℝ} (hM : 0 ≤ M)
    (hq : ‖q‖ ≤ M) (hH : ‖H‖ ≤ M) (hl : |l| ≤ M) (hκ : |κ| ≤ M) (hδ : |δ| ≤ M) (hα : |α| ≤ M) :
    ‖jetParameters q H l κ δ α‖ ≤ M := by
  refine (AcousticJetParameters.norm_le_iff_coordinate_bounds hM).mpr ⟨fun i => ?_, hl, hκ, hδ, hα⟩
  have h1 := norm_prod_le_iff.mp hq
  have h2 := norm_prod_le_iff.mp h1.2
  have h3 := norm_prod_le_iff.mp h2.2
  have h4 (k : Fin 10) : |H k| ≤ M := (norm_le_pi_norm H k).trans hH
  fin_cases i
  exacts [h1.1, h4 0, h4 1, h2.1, h4 2, h3.1, h3.2, h4 3, h4 4, h4 5, h4 6, h4 7, h4 8, h4 9]

private theorem JetFrame.jetParameters {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U S : Set Y} {B : Y → ℝ} (h : JetFrame U S B) {q : Y → First} {H : Y → Second}
    {l κ δ α : Y → ℝ} (hq : PJ U S B q) (hH : PJ U S B H) (hl : PJ U S B l) (hκ : PJ U S B κ)
    (hδ : PJ U S B δ) (hα : PJ U S B α) :
    PJ U S B (fun y => NLW.jetParameters (q y) (H y) (l y) (κ y) (δ y) (α y)) :=
  h.prod ((h.prod hq hH).clm_comp jetTuple h.isOpen h.subset h.one_le)
    (h.prod hl (h.prod hκ (h.prod hδ hα)))

/-- The scaled right-hand side and its differential along a family of parameters
in the quantitative boxes. -/
private theorem scaledRhs_comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U S : Set Y} {B : Y → ℝ} (h : JetFrame U S B) {P : Y → AcousticJetParameters}
    (hP : PJ U S B P) (hmaps : MapsTo P U AcousticJetParameters.nondegenerateDomain)
    {K : ℝ} {k : ℕ} (hK : 2 ≤ K) (hbox : ∀ y ∈ S, ‖P y‖ ≤ K * B y ^ k ∧ 1 / 2 ≤ |(P y).1 0| ∧
      |(P y).2.2.2.2| ≤ (16 * (K * B y ^ k) ^ 4)⁻¹) :
    PJ U S B (fun y => AcousticJetParameters.scaledRhs (P y)) ∧
      PJ U S B (fun y => fderiv ℝ AcousticJetParameters.scaledRhs (P y)) := by
  have hV := AcousticJetParameters.isOpen_nondegenerateDomain
  have hsm := AcousticJetParameters.contDiffOn_scaledRhs
  have hb (n : ℕ) : polynomial_bound S B
      (fun y => ‖iteratedFDeriv ℝ n AcousticJetParameters.scaledRhs (P y)‖) := by
    obtain ⟨C, N, hC, hN⟩ := AcousticJetParameters.exists_norm_iteratedFDeriv_scaledRhs_le n
    refine polynomial_bound.of_le h.one_le (C * K ^ N) (k * N) fun y hy => ?_
    obtain ⟨h1, h2, h3⟩ := hbox y hy
    have hM : 2 ≤ K * B y ^ k := hK.trans
      (le_mul_of_one_le_right (zero_le_two.trans hK) (one_le_pow₀ (h.one_le y hy)))
    refine (hN (P y) _ (one_le_two.trans hM) h1 (le_trans ?_ h2) h3).trans_eq ?_
    · rw [one_div]
      exact inv_anti₀ two_pos hM
    · rw [mul_pow, ← pow_mul]
      ring
  refine ⟨hP.comp hsm hmaps hb h.isOpen hV h.subset h.one_le, ?_⟩
  refine hP.comp (hsm.fderiv_of_isOpen hV (by simp)) hmaps (fun n => ?_) h.isOpen hV h.subset
    h.one_le
  simpa only [norm_iteratedFDeriv_fderiv] using hb (n + 1)

/-! ## The domain -/

private def pointDomain : Set Z := {z | z.2.1 ≠ 0 ∧ z.1.speed ≠ 0}

private def pointWeight (z : Z) : ℝ := 1 + ‖z‖ + |(z.2.1)⁻¹| + |(z.1.speed)⁻¹|

private theorem continuous_speed : Continuous (fun z : Z => z.1.speed) :=
  continuous_fst.fst.fst.fst.fst.fst

private theorem isOpen_pointDomain : IsOpen pointDomain :=
  (isOpen_ne_fun continuous_snd.fst continuous_const).inter
    (isOpen_ne_fun continuous_speed continuous_const)

private theorem norm_le_pointWeight (z : Z) : ‖z‖ ≤ pointWeight z := by
  have h1 := abs_nonneg (z.2.1)⁻¹
  have h2 := abs_nonneg (z.1.speed)⁻¹
  unfold pointWeight
  linarith only [h1, h2]

private theorem one_le_pointWeight (z : Z) : 1 ≤ pointWeight z := by
  have h0 := norm_nonneg z
  have h1 := abs_nonneg (z.2.1)⁻¹
  have h2 := abs_nonneg (z.1.speed)⁻¹
  unfold pointWeight
  linarith only [h0, h1, h2]

private theorem pointFrame : PointFrame pointDomain pointDomain pointWeight := by
  have h : JetFrame pointDomain pointDomain pointWeight :=
    ⟨isOpen_pointDomain, Subset.rfl, fun z _ => one_le_pointWeight z⟩
  have hid : PJ pointDomain pointDomain pointWeight (fun z : Z => z) :=
    polynomial_jets.of_clm (ContinuousLinearMap.id ℝ Z) h.one_le fun z _ => norm_le_pointWeight z
  refine ⟨h, hid, ?_, ?_⟩
  · refine (h.fst (h.snd hid)).inv (fun z hz => hz.1) ?_ h.isOpen h.subset h.one_le
    refine polynomial_bound.of_le h.one_le 1 1 fun z _ => ?_
    have h0 := norm_nonneg z
    have h2 := abs_nonneg (z.1.speed)⁻¹
    rw [one_mul, pow_one]
    unfold pointWeight
    linarith only [h0, h2]
  · refine (h.fst (h.fst (h.fst (h.fst (h.fst (h.fst hid)))))).inv (fun z hz => hz.2) ?_
      h.isOpen h.subset h.one_le
    refine polynomial_bound.of_le h.one_le 1 1 fun z _ => ?_
    have h0 := norm_nonneg z
    have h1 := abs_nonneg (z.2.1)⁻¹
    rw [one_mul, pow_one]
    unfold pointWeight
    linarith only [h0, h1]

/-- The parameters of the residual on the segment from the comparison jet to the
actual jet. -/
private def segmentParameters (q : Z × ℝ) : AcousticJetParameters :=
  jetParameters (AffineMap.lineMap q.1.1.prevFirst (pointJet q.1) q.2) q.1.1.prevSecond
    q.1.2.2.2.1 q.1.1.height q.1.2.2.2.2.1 q.1.2.2.1

private def segmentDomain : Set (Z × ℝ) :=
  Prod.fst ⁻¹' pointDomain ∩ segmentParameters ⁻¹' AcousticJetParameters.nondegenerateDomain

private def coefficientDomain : Set Z :=
  {z | z ∈ pointDomain ∧ ∀ s ∈ Icc (0 : ℝ) 1, (z, s) ∈ segmentDomain}

/-- The set on which the estimates hold: the velocities at both ends of the
segment are at least `1 / 2` and `α` is small against a power of the size. -/
private def coefficientSet (K : ℝ) (k : ℕ) : Set Z :=
  {z | z ∈ pointDomain ∧ 1 / 2 ≤ z.1.prevFirst.1 ∧ 1 / 2 ≤ (pointJet z).1 ∧
    |z.2.2.1| ≤ (16 * (K * pointWeight z ^ k) ^ 4)⁻¹}

private theorem lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Z → F}
    (hf : PJ pointDomain pointDomain pointWeight f) :
    PJ (Prod.fst ⁻¹' pointDomain) (pointDomain ×ˢ Icc (0 : ℝ) 1)
      (fun q : Z × ℝ => pointWeight q.1) (fun q => f q.1) := by
  have hB : ∀ q ∈ pointDomain ×ˢ Icc (0 : ℝ) 1, 1 ≤ pointWeight q.1 :=
    fun q _ => one_le_pointWeight q.1
  have hfst : PJ (Prod.fst ⁻¹' pointDomain) (pointDomain ×ˢ Icc (0 : ℝ) 1)
      (fun q : Z × ℝ => pointWeight q.1) (fun q => q.1) :=
    polynomial_jets.of_clm (ContinuousLinearMap.fst ℝ Z ℝ) hB fun q hq => by
      refine norm_prod_le_iff.mpr ⟨norm_le_pointWeight q.1, ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hq.2.1]
      exact hq.2.2.trans (one_le_pointWeight q.1)
  refine hfst.comp hf.contDiffOn (fun q hq => hq) (fun n => ?_)
    (isOpen_pointDomain.preimage continuous_fst) isOpen_pointDomain (fun q hq => hq.1) hB
  obtain ⟨C, N, hC, hb⟩ := hf.bound n
  exact ⟨C, N, hC, fun q hq => hb q.1 hq.1⟩

private theorem polynomial_jets_segmentParameters :
    PJ (Prod.fst ⁻¹' pointDomain) (pointDomain ×ˢ Icc (0 : ℝ) 1)
      (fun q : Z × ℝ => pointWeight q.1) segmentParameters := by
  have h : JetFrame (Prod.fst ⁻¹' pointDomain) (pointDomain ×ˢ Icc (0 : ℝ) 1)
      (fun q : Z × ℝ => pointWeight q.1) :=
    ⟨isOpen_pointDomain.preimage continuous_fst, fun q hq => hq.1,
      fun q _ => one_le_pointWeight q.1⟩
  have hs : PJ (Prod.fst ⁻¹' pointDomain) (pointDomain ×ˢ Icc (0 : ℝ) 1)
      (fun q : Z × ℝ => pointWeight q.1) (fun q => q.2) :=
    polynomial_jets.of_clm (ContinuousLinearMap.snd ℝ Z ℝ) h.one_le fun q hq => by
      refine norm_prod_le_iff.mpr ⟨norm_le_pointWeight q.1, ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hq.2.1]
      exact hq.2.2.trans (one_le_pointWeight q.1)
  have hv := lift pointFrame.prevFirst
  have hj := lift pointFrame.jet
  have hline {f g : Z × ℝ → ℝ} (hf : PJ (Prod.fst ⁻¹' pointDomain) (pointDomain ×ˢ Icc (0 : ℝ) 1)
      (fun q : Z × ℝ => pointWeight q.1) f) (hg : PJ (Prod.fst ⁻¹' pointDomain)
      (pointDomain ×ˢ Icc (0 : ℝ) 1) (fun q : Z × ℝ => pointWeight q.1) g) :=
    h.add (h.mul (h.sub (polynomial_jets.const (1 : ℝ)) hs) hf) (h.mul hs hg)
  have hq : PJ (Prod.fst ⁻¹' pointDomain) (pointDomain ×ˢ Icc (0 : ℝ) 1)
      (fun q : Z × ℝ => pointWeight q.1)
      (fun q => (AffineMap.lineMap q.1.1.prevFirst (pointJet q.1) q.2 : First)) := by
    refine h.congr (h.prod (hline (h.fst hv) (h.fst hj)) (h.prod
      (hline (h.fst (h.snd hv)) (h.fst (h.snd hj))) (h.prod
        (hline (h.fst (h.snd (h.snd hv))) (h.fst (h.snd (h.snd hj))))
        (hline (h.snd (h.snd (h.snd hv))) (h.snd (h.snd (h.snd hj))))))) fun q => ?_
    rw [AffineMap.lineMap_apply_module]
    rfl
  exact h.jetParameters hq (lift pointFrame.prevSecond) (lift pointFrame.ell)
    (lift pointFrame.height) (lift pointFrame.damping) (lift pointFrame.alpha)

private theorem isOpen_segmentDomain : IsOpen segmentDomain :=
  polynomial_jets_segmentParameters.contDiffOn.continuousOn.isOpen_inter_preimage
    (isOpen_pointDomain.preimage continuous_fst) AcousticJetParameters.isOpen_nondegenerateDomain

private theorem isOpen_coefficientDomain : IsOpen coefficientDomain := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h : ∀ᶠ w in 𝓝 z, ∀ s ∈ Icc (0 : ℝ) 1, (w, s) ∈ segmentDomain := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    exact isOpen_segmentDomain.mem_nhds (hz.2 s hs)
  filter_upwards [isOpen_pointDomain.mem_nhds hz.1, h] with w h1 h2
  exact ⟨h1, h2⟩

/-- The common size of the residual parameters on the segment. -/
private def SegmentSize (K : ℝ) (k : ℕ) : Prop := ∀ z ∈ pointDomain,
  1 ≤ K * pointWeight z ^ k ∧ pointWeight z ≤ K * pointWeight z ^ k ∧
    ‖pointJet z‖ ≤ K * pointWeight z ^ k ∧ ‖z.1.prevFirst‖ ≤ K * pointWeight z ^ k

private theorem exists_segment_size : ∃ (K : ℝ) (k : ℕ), 2 ≤ K ∧ SegmentSize K k := by
  obtain ⟨C, N, hC, hb⟩ := pointFrame.jet.norm_bound
  refine ⟨C + 1, N + 1, by linarith only [hC], fun z hz => ?_⟩
  have h1 := one_le_pointWeight z
  have h0 : 0 ≤ pointWeight z := zero_le_one.trans h1
  have hp : 1 ≤ pointWeight z ^ N := one_le_pow₀ h1
  have hW : pointWeight z ≤ (C + 1) * pointWeight z ^ (N + 1) := by
    rw [pow_succ]
    have h2 : pointWeight z ≤ pointWeight z ^ N * pointWeight z := le_mul_of_one_le_left h0 hp
    exact h2.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hC]))
  refine ⟨h1.trans hW, hW, (hb z hz).trans ?_, ?_⟩
  · exact mul_le_mul (by linarith only) (pow_le_pow_right₀ h1 (Nat.le_succ N)) (by positivity)
      (by linarith only [hC])
  · have h2 : ‖z.1.prevFirst‖ ≤ ‖z‖ :=
      (norm_fst_le z.1.1.2.1).trans ((norm_fst_le z.1.1.2).trans ((norm_snd_le z.1.1).trans
        ((norm_fst_le z.1).trans (norm_fst_le z))))
    exact h2.trans ((norm_le_pointWeight z).trans hW)

variable {K : ℝ} {k : ℕ}

private theorem parameter_bounds (z : Z) : ‖z.1.prevSecond‖ ≤ pointWeight z ∧
    |z.2.2.2.1| ≤ pointWeight z ∧ |z.1.height| ≤ pointWeight z ∧
    |z.2.2.2.2.1| ≤ pointWeight z ∧ |z.2.2.1| ≤ pointWeight z := by
  have hz := norm_le_pointWeight z
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h3 : ‖z.2.2‖ ≤ ‖z‖ := (norm_snd_le z.2).trans h2
  have h4 : ‖z.2.2.2‖ ≤ ‖z‖ := (norm_snd_le z.2.2).trans h3
  have h5 : ‖z.2.2.2.2‖ ≤ ‖z‖ := (norm_snd_le z.2.2.2).trans h4
  have h6 : ‖z.1.1‖ ≤ ‖z‖ := (norm_fst_le z.1).trans h1
  refine ⟨?_, ((norm_fst_le z.2.2.2).trans h4).trans hz, ?_,
    ((norm_fst_le z.2.2.2.2).trans h5).trans hz, ((norm_fst_le z.2.2).trans h3).trans hz⟩
  · exact (((norm_snd_le z.1.1.2.1).trans ((norm_fst_le z.1.1.2).trans
      (norm_snd_le z.1.1))).trans h6).trans hz
  · exact (((norm_snd_le z.1.1.1.1.1).trans ((norm_fst_le z.1.1.1.1).trans
      ((norm_fst_le z.1.1.1).trans (norm_fst_le z.1.1)))).trans h6).trans hz

private theorem box_of_jet (hsize : SegmentSize K k) {z : Z} (hz : z ∈ coefficientSet K k)
    {q : First} {H : Second} {δ : ℝ} (hq : ‖q‖ ≤ K * pointWeight z ^ k) (hq₁ : 1 / 2 ≤ q.1)
    (hH : ‖H‖ ≤ K * pointWeight z ^ k) (hδ : |δ| ≤ K * pointWeight z ^ k) :
    let P := jetParameters q H z.2.2.2.1 z.1.height δ z.2.2.1
    ‖P‖ ≤ K * pointWeight z ^ k ∧ 1 / 2 ≤ |P.1 0| ∧
      |P.2.2.2.2| ≤ (16 * (K * pointWeight z ^ k) ^ 4)⁻¹ := by
  obtain ⟨h1, h2, _, _⟩ := hsize z hz.1
  obtain ⟨_, hl, hκ, _, hα⟩ := parameter_bounds z
  exact ⟨norm_jetParameters_le (zero_le_one.trans h1) hq hH (hl.trans h2) (hκ.trans h2) hδ
    (hα.trans h2), hq₁.trans (le_abs_self _), hz.2.2.2⟩

private theorem segment_bounds (hsize : SegmentSize K k) {z : Z} (hz : z ∈ coefficientSet K k)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(AffineMap.lineMap z.1.prevFirst (pointJet z) s : First)‖ ≤ K * pointWeight z ^ k ∧
      1 / 2 ≤ (AffineMap.lineMap z.1.prevFirst (pointJet z) s : First).1 := by
  obtain ⟨_, _, h3, h4⟩ := hsize z hz.1
  have hs' : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  rw [AffineMap.lineMap_apply_module]
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs',
      abs_of_nonneg hs.1]
    linarith only [mul_le_mul_of_nonneg_left h4 hs', mul_le_mul_of_nonneg_left h3 hs.1]
  · change 1 / 2 ≤ (1 - s) * z.1.prevFirst.1 + s * (pointJet z).1
    linarith only [mul_le_mul_of_nonneg_left hz.2.1 hs', mul_le_mul_of_nonneg_left hz.2.2.1 hs.1]

private theorem segment_box (hsize : SegmentSize K k) {z : Z} (hz : z ∈ coefficientSet K k)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖segmentParameters (z, s)‖ ≤ K * pointWeight z ^ k ∧
      1 / 2 ≤ |(segmentParameters (z, s)).1 0| ∧
      |(segmentParameters (z, s)).2.2.2.2| ≤ (16 * (K * pointWeight z ^ k) ^ 4)⁻¹ := by
  obtain ⟨hn, hR⟩ := segment_bounds hsize hz hs
  obtain ⟨hH, _, _, hδ, _⟩ := parameter_bounds z
  have h2 := (hsize z hz.1).2.1
  exact box_of_jet hsize hz hn hR (hH.trans h2) (hδ.trans h2)

private theorem coefficientSet_subset (hK : 2 ≤ K) (hsize : SegmentSize K k) :
    coefficientSet K k ⊆ coefficientDomain := by
  intro z hz
  refine ⟨hz.1, fun s hs => ⟨hz.1, ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := segment_box hsize hz hs
  have hM : 2 ≤ K * pointWeight z ^ k := hK.trans
    (le_mul_of_one_le_right (zero_le_two.trans hK) (one_le_pow₀ (one_le_pointWeight z)))
  refine (AcousticJetParameters.reciprocal_denominator_bounds (one_le_two.trans hM) h1
    (le_trans ?_ h2) h3).1
  rw [one_div]
  exact inv_anti₀ two_pos hM

private theorem coefficientFrame (hK : 2 ≤ K) (hsize : SegmentSize K k) :
    PointFrame coefficientDomain (coefficientSet K k) pointWeight :=
  pointFrame.mono isOpen_coefficientDomain (fun _ hz => hz.1) (fun _ hz => hz.1)
    (coefficientSet_subset hK hsize)

/-- The averaged first differential of the residual. -/
private theorem secant_jets (hK : 2 ≤ K) (hsize : SegmentSize K k) :
    PJ coefficientDomain (coefficientSet K k) pointWeight
      (fun z => acousticOuterFirstSecant z.2.2.1 z.2.2.2.1 z.1.height z.2.2.2.2.1 (pointJet z)
        z.1.prevFirst z.1.prevSecond) := by
  have hSU := coefficientSet_subset hK hsize
  have h : JetFrame segmentDomain (coefficientSet K k ×ˢ Icc (0 : ℝ) 1)
      (fun q : Z × ℝ => pointWeight q.1) :=
    ⟨isOpen_segmentDomain, fun q hq => (hSU hq.1).2 q.2 hq.2, fun q _ => one_le_pointWeight q.1⟩
  have hP := polynomial_jets_segmentParameters.mono (U' := segmentDomain)
    (S' := coefficientSet K k ×ˢ Icc (0 : ℝ) 1) (fun q hq => hq.1) (fun q hq => ⟨hq.1.1, hq.2⟩)
  have hD := (scaledRhs_comp h hP (fun q hq => hq.2) (K := K) (k := k) hK
    (fun q hq => segment_box hsize hq.1 hq.2)).2
  let ins : First →L[ℝ] AcousticJetParameters :=
    (jetTuple.comp (ContinuousLinearMap.inl ℝ First Second)).prod 0
  have hI := (hD.clm_comp ((ContinuousLinearMap.compL ℝ First AcousticJetParameters ℝ).flip ins)
    h.isOpen h.subset h.one_le).unit_integral isOpen_segmentDomain isOpen_coefficientDomain
      (fun q hq => hq.1.2 q.2 hq.2) hSU
  refine hI.congr (fun z hz => ?_) isOpen_coefficientDomain hSU
  unfold acousticOuterFirstSecant
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  let P (q : First) : AcousticJetParameters :=
    jetParameters q z.1.prevSecond z.2.2.2.1 z.1.height z.2.2.2.2.1 z.2.2.1
  let q₀ : First := AffineMap.lineMap z.1.prevFirst (pointJet z) s
  have hm : P q₀ ∈ AcousticJetParameters.nondegenerateDomain := (hz.2 s hs).2
  have hd : HasFDerivAt AcousticJetParameters.scaledRhs
      (fderiv ℝ AcousticJetParameters.scaledRhs (P q₀)) (P q₀) :=
    ((AcousticJetParameters.contDiffOn_scaledRhs.contDiffAt
      (AcousticJetParameters.isOpen_nondegenerateDomain.mem_nhds hm)).differentiableAt
        (by simp)).hasFDerivAt
  have hin : HasFDerivAt P ins q₀ :=
    (jetTuple.hasFDerivAt.comp q₀ (hasFDerivAt_prodMk_left q₀ z.1.prevSecond)).prodMk
      (hasFDerivAt_const _ _)
  exact (HasFDerivAt.comp (f := P) (g := AcousticJetParameters.scaledRhs) q₀ hd hin).fderiv

/-- The residual at one end of the segment with any second jet and damping. -/
private theorem residual_jets (hK : 2 ≤ K) (hsize : SegmentSize K k) {q : Z → First}
    {H : Z → Second} {δ : Z → ℝ}
    (hq : PJ coefficientDomain (coefficientSet K k) pointWeight q)
    (hH : PJ coefficientDomain (coefficientSet K k) pointWeight H)
    (hδ : PJ coefficientDomain (coefficientSet K k) pointWeight δ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hqs : ∀ z, q z = AffineMap.lineMap z.1.prevFirst (pointJet z) s)
    (hHb : ∀ z, ‖H z‖ ≤ pointWeight z) (hδb : ∀ z, |δ z| ≤ pointWeight z) :
    PJ coefficientDomain (coefficientSet K k) pointWeight
      (fun z => acousticOuterResidual z.2.2.1 z.2.2.2.1 z.1.height (δ z) (q z) (H z)) := by
  have h := coefficientFrame hK hsize
  refine (scaledRhs_comp h.toJetFrame
    (h.jetParameters hq hH h.ell h.height hδ h.alpha) (fun z hz => ?_) (K := K) (k := k) hK
      (fun z hz => ?_)).1
  · have hm : segmentParameters (z, s) ∈ AcousticJetParameters.nondegenerateDomain :=
      (hz.2 s hs).2
    rw [hqs z]
    exact (jetParameters_mem_iff _ _ _ _ _ _ _ _).mp hm
  · obtain ⟨hn, hR⟩ := segment_bounds hsize hz hs
    have h2 := (hsize z hz.1).2.1
    rw [hqs z]
    exact box_of_jet hsize hz hn hR ((hHb z).trans h2) ((hδb z).trans h2)

private theorem tensor_jets (hK : 2 ≤ K) (hsize : SegmentSize K k) (i j : Fin 4) :
    PJ coefficientDomain (coefficientSet K k) pointWeight
      (fun z => acousticOuterPhysicalTensor z.2.2.1 z.2.2.2.1 z.1.height (pointJet z) i j) := by
  have h := coefficientFrame hK hsize
  have hres (H : Second) (hH : ‖H‖ ≤ 1) := residual_jets hK hsize (q := pointJet)
    (H := fun _ => H) (δ := fun _ => 0) h.jet (polynomial_jets.const H)
    (polynomial_jets.const (0 : ℝ)) (s := 1) (right_mem_Icc.mpr zero_le_one)
    (fun z => (AffineMap.lineMap_apply_one _ _).symm)
    (fun z => hH.trans (one_le_pointWeight z))
    (fun z => by rw [abs_zero]; exact zero_le_one.trans (one_le_pointWeight z))
  have hs (i : Fin 10) : PJ coefficientDomain (coefficientSet K k) pointWeight
      (fun z => acousticOuterSecondSlot z.2.2.1 z.2.2.2.1 z.1.height (pointJet z) i) :=
    h.sub (hres (Pi.single i 1) (by rw [Pi.norm_single, norm_one]))
      (hres 0 (by rw [norm_zero]; exact zero_le_one))
  have h2 (i : Fin 10) := h.mul (polynomial_jets.const (2 : ℝ)) (hs i)
  have hd (i : Fin 10) := h.div (hs i) (g := fun _ => (2 : ℝ)) (polynomial_jets.const (2 : ℝ)⁻¹)
  fin_cases i <;> fin_cases j <;> first
    | exact hs _
    | exact h2 _
    | exact hd _

end NLW
