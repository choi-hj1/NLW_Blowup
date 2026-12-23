module

public import NLW.Acoustic.ShiftedOuterSobolevLimit
public import NLW.Radial.JoinedEnergyClosure
public import NLW.Radial.PhysicalJoinedCore
public import NLW.Acoustic.TorusSphereProjectionSobolev
public import NLW.Acoustic.ShiftedProjectedWordEnergy
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Interior collar traces for the shifted acoustic system

Averaging a first-order field over the collar and integrating its normal
derivative defines a bounded endpoint evaluation on the two derivative slots.
The construction applies to section-valued functions on the entire phase torus
and sphere.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

section Collar

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private instance (a b : ℝ) : IsFiniteMeasure (shellIntervalMeasure a b) := by
  unfold shellIntervalMeasure
  infer_instance

private theorem collarRamp_memLp {a b : ℝ} (hab : a < b) :
    MemLp (fun t : ℝ => (t - a) / (b - a)) 2 (shellIntervalMeasure a b) := by
  refine (memLp_const (1 : ℝ)).of_le
    (((continuous_id.sub continuous_const).div_const _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht.1.le)
    (sub_nonneg.mpr hab.le)), norm_one, div_le_one (sub_pos.mpr hab)]
  exact sub_le_sub_right ht.2 _

private noncomputable def collarOne (a b : ℝ) : Lp ℝ 2 (shellIntervalMeasure a b) :=
  (memLp_const (1 : ℝ)).toLp _

private noncomputable def collarRamp {a b : ℝ} (hab : a < b) :
    Lp ℝ 2 (shellIntervalMeasure a b) :=
  (collarRamp_memLp hab).toLp _

private theorem norm_collarOne {a b : ℝ} (hab : a ≤ b) :
    ‖collarOne a b‖ = Real.sqrt (b - a) := by
  rw [collarOne, Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      aestronglyMeasurable_const]
  simp [shellIntervalMeasure, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal,
    sub_nonneg.mpr hab, Real.sqrt_eq_rpow, one_div]

private theorem norm_collarRamp_le {a b : ℝ} (hab : a < b) :
    ‖collarRamp hab‖ ≤ Real.sqrt (b - a) := by
  rw [← norm_collarOne hab.le]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [MemLp.coeFn_toLp (collarRamp_memLp hab),
    MemLp.coeFn_toLp (memLp_const (μ := shellIntervalMeasure a b) (p := 2) (1 : ℝ)),
    ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with t hr h₁ ht
  change collarRamp hab t = _ at hr
  change collarOne a b t = _ at h₁
  rw [hr, h₁, Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr hab.le)), norm_one,
    div_le_one (sub_pos.mpr hab)]
  exact sub_le_sub_right ht.2 _

private noncomputable def collarIntegral {a b : ℝ} (w : Lp ℝ 2 (shellIntervalMeasure a b)) :
    Lp H 2 (shellIntervalMeasure a b) →L[ℝ] H :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (shellIntervalMeasure a b) 2 2 w

private theorem norm_collarIntegral_le {a b : ℝ} (w : Lp ℝ 2 (shellIntervalMeasure a b))
    (f : Lp H 2 (shellIntervalMeasure a b)) : ‖collarIntegral w f‖ ≤ ‖w‖ * ‖f‖ := by
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).norm_lpPairing_apply_apply_le w f).trans ?_
  have h : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by
      simpa only [one_mul] using
        (ContinuousLinearMap.opNorm_lsmul_apply_le (𝕜 := ℝ) (E := H) c)
  rw [mul_assoc]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg w) (norm_nonneg f))

/-- The right endpoint evaluation obtained by averaging the field and then
integrating the normal derivative from the averaging sections to the endpoint. -/
noncomputable def acousticCollarTrace {a b : ℝ} (hab : a < b) :
    (Lp H 2 (shellIntervalMeasure a b) × Lp H 2 (shellIntervalMeasure a b)) →L[ℝ] H :=
  ((b - a)⁻¹ • collarIntegral (collarOne a b)).comp (ContinuousLinearMap.fst ℝ _ _) +
    (collarIntegral (collarRamp hab)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Cauchy–Schwarz in the collar gives the two length factors in the trace bound. -/
theorem norm_acousticCollarTrace_le {a b : ℝ} (hab : a < b)
    (f g : Lp H 2 (shellIntervalMeasure a b)) :
    ‖acousticCollarTrace hab (f, g)‖ ≤
      (Real.sqrt (b - a))⁻¹ * ‖f‖ + Real.sqrt (b - a) * ‖g‖ := by
  have hlen := sub_pos.mpr hab
  have hscale : (b - a)⁻¹ * Real.sqrt (b - a) = (Real.sqrt (b - a))⁻¹ := by
    calc
      _ = 1 / Real.sqrt (b - a) := (eq_div_iff (Real.sqrt_pos.2 hlen).ne').2 (by
        rw [mul_assoc, Real.mul_self_sqrt hlen.le, inv_mul_cancel₀ hlen.ne'])
      _ = _ := one_div _
  change ‖(b - a)⁻¹ • collarIntegral (collarOne a b) f +
    collarIntegral (collarRamp hab) g‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen), ← hscale, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_collarOne hab.le ▸ norm_collarIntegral_le (collarOne a b) f) (inv_nonneg.mpr hlen.le)
  · exact (norm_collarIntegral_le (collarRamp hab) g).trans
      (mul_le_mul_of_nonneg_right (norm_collarRamp_le hab) (norm_nonneg _))

/-- Integration of the affine weight times the field identifies the averaged
trace with pointwise evaluation on a differentiable field. -/
theorem acousticCollarTrace_eq_of_hasDerivAt {a b : ℝ} (hab : a < b) {F G : ℝ → H}
    (hF : MemLp F 2 (shellIntervalMeasure a b)) (hG : MemLp G 2 (shellIntervalMeasure a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt F (G t) t) (hc : ContinuousOn G (Icc a b)) :
    acousticCollarTrace hab (hF.toLp F, hG.toLp G) = F b := by
  let w : ℝ → ℝ := fun t => (t - a) / (b - a)
  have hw (t : ℝ) : HasDerivAt w (b - a)⁻¹ t := by
    simpa only [one_div] using (((hasDerivAt_id' t).sub_const a).div_const (b - a))
  have hprod (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => w s • F s) (w t • G t + (b - a)⁻¹ • F t) t := by
    rw [uIcc_of_le hab.le] at ht
    exact (hw t).smul (hd t ht)
  have hwc : ContinuousOn w (Icc a b) := fun t _ => (hw t).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun t => w t • G t) volume a b :=
    (hwc.smul hc).intervalIntegrable_of_Icc hab.le
  have hFc : ContinuousOn F (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hj : IntervalIntegrable (fun t => (b - a)⁻¹ • F t) volume a b :=
    (hFc.const_smul _).intervalIntegrable_of_Icc hab.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi.add hj)
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_smul _ F,
    show w b = 1 from div_self (sub_ne_zero.mpr hab.ne'),
    show w a = 0 by simp [w], one_smul, zero_smul, sub_zero] at hFTC
  have hone : collarIntegral (collarOne a b) (hF.toLp F) = ∫ t in a..b, F t := by
    rw [collarIntegral, ContinuousLinearMap.lpPairing_eq_integral,
      intervalIntegral.integral_of_le hab.le]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := shellIntervalMeasure a b) (p := 2)
      (1 : ℝ)), MemLp.coeFn_toLp hF] with t ht hft
    change collarOne a b t = 1 at ht
    change collarOne a b t • hF.toLp F t = F t
    rw [ht, hft, one_smul]
  have hramp : collarIntegral (collarRamp hab) (hG.toLp G) = ∫ t in a..b, w t • G t := by
    rw [collarIntegral, ContinuousLinearMap.lpPairing_eq_integral,
      intervalIntegral.integral_of_le hab.le]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (collarRamp_memLp hab), MemLp.coeFn_toLp hG] with t ht hgt
    change collarRamp hab t = w t at ht
    change collarRamp hab t • hG.toLp G t = w t • G t
    rw [ht, hgt]
  change (b - a)⁻¹ • collarIntegral (collarOne a b) (hF.toLp F) +
    collarIntegral (collarRamp hab) (hG.toLp G) = F b
  rw [hone, hramp, add_comm]
  exact hFTC

/-- The evaluations of the same differentiable approximants converge to the
trace of their two completed collar slots. -/
theorem tendsto_acousticCollarTrace_of_smooth_slots {a b : ℝ} (hab : a < b)
    {ι : Type*} {l : Filter ι} {F G : ι → ℝ → H}
    (hF : ∀ n, MemLp (F n) 2 (shellIntervalMeasure a b))
    (hG : ∀ n, MemLp (G n) 2 (shellIntervalMeasure a b))
    (hd : ∀ n t, t ∈ Icc a b → HasDerivAt (F n) (G n t) t)
    (hc : ∀ n, ContinuousOn (G n) (Icc a b))
    {f g : Lp H 2 (shellIntervalMeasure a b)}
    (hf : Tendsto (fun n => (hF n).toLp (F n)) l (𝓝 f))
    (hg : Tendsto (fun n => (hG n).toLp (G n)) l (𝓝 g)) :
    Tendsto (fun n => F n b) l (𝓝 (acousticCollarTrace hab (f, g))) := by
  have h := ((acousticCollarTrace hab).continuous.tendsto (f, g)).comp (hf.prodMk_nhds hg)
  exact h.congr fun n => acousticCollarTrace_eq_of_hasDerivAt hab (hF n) (hG n) (hd n) (hc n)

end Collar

section Transport

local notation "GraphPoint" => ℝ × ℝ × Space
local notation "LiftPoint" => (ℝ × ℝ) × ℝ × Space

/-- The normalized graph perturbation and its entire first jet can be
read in the outer coordinates on any open overlap. The phase translation
acts on the pair of angles. -/
theorem acoustic_overlap_section_potential_first_jet
    (Ω : ℝ × ℝ) {ε : ℝ} (hε : ε ≠ 0) (γ a : ℝ)
    (x ξ H d rOfκ : ℝ → ℝ) (G : GraphPoint → ℝ) (F : LiftPoint → ℝ)
    (Θ : ℝ × ℝ) (r : ℝ) (q : GraphPoint)
    (hx : ∀ᶠ z in 𝓝 q, x (ξ (rOfκ z.2.1)) = rOfκ z.2.1) :
    let B := fun z => (acousticOverlapTrialGraph Ω ε γ a (ξ ∘ rOfκ) G
      (acousticOuterFieldToBall Ω ε x H d F) (Θ - (H r / ε) • Ω) 1 z - G z) / (ε / 2)
    let A := fun z : GraphPoint => Real.exp (-γ * (z.1 - a)) *
      ((d (rOfκ z.2.1))⁻¹ * F
        (Θ - (H r / ε) • Ω + ((z.1 - a) / ε) • Ω +
          (H (rOfκ z.2.1) / ε) • Ω, rOfκ z.2.1, z.2.2))
    B q = A q ∧ fderiv ℝ B q = fderiv ℝ A q := by
  intro B A
  have he : B =ᶠ[𝓝 q] A := by
    filter_upwards [hx] with z hz
    dsimp only [B, A]
    rw [acousticOverlapTrialGraph_transport_apply Ω ε γ a x ξ H d rOfκ G F Θ r 1 z hz,
      add_sub_cancel_left, one_mul, mul_assoc, mul_comm (ε / 2),
      mul_div_cancel_right₀ _ (div_ne_zero hε two_ne_zero)]
  exact ⟨he.self_of_nhds, he.fderiv_eq⟩

/-- At the collar section the transported potential has the inverse amplitude
and retains both coordinates of the lifted phase. -/
theorem acoustic_overlap_section_potential
    (Ω : ℝ × ℝ) {ε : ℝ} (hε : ε ≠ 0) (γ a : ℝ)
    (x ξ H d rOfκ : ℝ → ℝ) (G : GraphPoint → ℝ) (F : LiftPoint → ℝ)
    (Θ : ℝ × ℝ) (r κ : ℝ) (y : Space)
    (hr : rOfκ κ = r)
    (hx : ∀ᶠ z : GraphPoint in 𝓝 (a, κ, y), x (ξ (rOfκ z.2.1)) = rOfκ z.2.1) :
    (acousticOverlapTrialGraph Ω ε γ a (ξ ∘ rOfκ) G
      (acousticOuterFieldToBall Ω ε x H d F) (Θ - (H r / ε) • Ω) 1 (a, κ, y) -
        G (a, κ, y)) / (ε / 2) = (d r)⁻¹ * F (Θ, r, y) := by
  have h := (acoustic_overlap_section_potential_first_jet Ω hε γ a x ξ H d rOfκ G F
    Θ r (a, κ, y) hx).1
  simpa only [hr, sub_self, zero_div, zero_smul, add_zero, sub_add_cancel, mul_zero,
    Real.exp_zero, one_mul] using h

/-- Undo the amplitude and re-center the phase at the moving section. On the
uncut overlap this gives the outer-chart potential and all its first jets
as functions of radius, both independent lifted angles, and the sphere point. -/
theorem acoustic_overlap_outer_potential_first_jet
    (Ω : ℝ × ℝ) {ε : ℝ} (hε : ε ≠ 0) (γ a : ℝ)
    (x ξ H d rOfκ κ : ℝ → ℝ) (G : GraphPoint → ℝ) (F : LiftPoint → ℝ)
    (q : LiftPoint)
    (hx : ∀ᶠ z in 𝓝 q, x (ξ z.2.1) = z.2.1)
    (hr : ∀ᶠ z in 𝓝 q, rOfκ (κ z.2.1) = z.2.1)
    (hd : ∀ᶠ z in 𝓝 q, d z.2.1 ≠ 0) :
    let P := fun z : LiftPoint => d z.2.1 *
      ((acousticOverlapTrialGraph Ω ε γ a (ξ ∘ rOfκ) G
        (acousticOuterFieldToBall Ω ε x H d F) (z.1 - (H z.2.1 / ε) • Ω)
        1 (a, κ z.2.1, z.2.2) - G (a, κ z.2.1, z.2.2)) / (ε / 2))
    P q = F q ∧ fderiv ℝ P q = fderiv ℝ F q := by
  intro P
  have he : P =ᶠ[𝓝 q] F := by
    filter_upwards [hx, hr, hd] with z hzx hzr hzd
    have h := acousticOverlapTrialGraph_transport_apply Ω ε γ a x ξ H d rOfκ G F z.1
      z.2.1 1 (a, κ z.2.1, z.2.2) (by simpa only [hzr] using hzx)
    dsimp only [P]
    rw [h, hzr, sub_self, zero_div, zero_smul, add_zero, sub_add_cancel, mul_zero,
      Real.exp_zero, mul_one, one_mul, add_sub_cancel_left, mul_comm (ε / 2),
      mul_div_cancel_right₀ _ (div_ne_zero hε two_ne_zero), ← mul_assoc,
      mul_inv_cancel₀ hzd, one_mul]
  exact ⟨he.self_of_nhds, he.fderiv_eq⟩

end Transport

section SectionFields

local notation "Transverse" => OuterTorus × UnitSphere
local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure

/-- The slots of a smooth shifted graph state in the order used by the
Galerkin mass matrix. The potential is followed by velocity and four
weighted gradients. -/
@[expose] noncomputable def shiftedInteriorState {V : Type*} [Add V] [SMul ℝ V]
    (ε η : ℝ) (h u : V) (p : Fin 4 → V) : Fin 6 → V :=
  Fin.cases h (Fin.cases (u + η • p 0) (fun i => finiteGraphWeight ε i • p i))

/-- Express the six smooth section fields in the ambient Galerkin Hilbert space. -/
@[expose] noncomputable def shiftedInteriorSection (ε η : ℝ)
    (h u : C(Transverse, ℝ)) (p : Fin 4 → C(Transverse, ℝ)) : SectionL2 :=
  WithLp.toLp 2 fun i =>
    ContinuousMap.toLp 2 outerTransverseMeasure ℝ (shiftedInteriorState ε η h u p i)

/-- Section components agree almost everywhere with their smooth representatives. -/
theorem shiftedInteriorSection_apply_ae (ε η : ℝ)
    (h u : C(Transverse, ℝ)) (p : Fin 4 → C(Transverse, ℝ)) (i : Fin 6) :
    shiftedInteriorSection ε η h u p i =ᵐ[outerTransverseMeasure]
      (shiftedInteriorState ε η h u p i : C(Transverse, ℝ)) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) outerTransverseMeasure _

/-- Tangential differentiation of the potential supplies the gradient slots.
The potential evolution supplies the normal first jet of each gradient. -/
theorem shiftedInteriorState_potential_jet {R : Type*} [CommRing R] [Algebra ℝ R]
    (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R) (b u h : R) (ε η : ℝ)
    (ht : Dₜ h = b * u)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R)) :
    let z := shiftedInteriorState ε η h u (fun i => Y i h)
    z 0 = h ∧ z 1 = u + η • Y 0 h ∧
      (∀ i : Fin 4, z i.succ.succ = finiteGraphWeight ε i • Y i h) ∧
      (∀ i, Y i (Y 0 h) = Y 0 (Y i h)) ∧
      (∀ i, Dₜ (Y i h) = b * Y i u + Y i b * u) := by
  intro z
  exact ⟨rfl, rfl, fun _ => rfl, finite_graph_potential_jet Dₜ Y b u h ht htY hY⟩

/-- The smooth Cauchy data of the shell potential. The velocity is obtained
by solving the normal potential equation and the gradient slots are the
phase derivative and the three scaled rotation derivatives. -/
@[expose] noncomputable def shiftedInteriorPotentialState
    (Ω : ℝ × ℝ) (J ε η : ℝ) (b : ℝ → Transverse → ℝ)
    (F : OuterTorus → ℝ → Space → ℝ) (t : ℝ) (y : Transverse) : Fin 6 → ℝ :=
  shiftedInteriorState ε η (F y.1 t y.2)
    (deriv (fun r => F y.1 r y.2) t / b t y)
    (Fin.cases (deriv (fun s => F (y.1 + outerPhaseShift Ω s) t y.2) 0)
      (fun i => scaledAngularWord J [(i, i + 1)] (F y.1 t) y.2))

/-- The smooth shell Cauchy data as a six-component Hilbert-valued
section, with continuous representatives for all its first-jet slots. -/
noncomputable def shiftedInteriorPotentialSection
    (Ω : ℝ × ℝ) (J ε η : ℝ) (b : ℝ → Transverse → ℝ)
    (F : OuterTorus → ℝ → Space → ℝ) (t : ℝ)
    (hc : ∀ i, Continuous (fun y => shiftedInteriorPotentialState Ω J ε η b F t y i)) :
    SectionL2 :=
  WithLp.toLp 2 fun i =>
    ContinuousMap.toLp 2 outerTransverseMeasure ℝ ⟨_, hc i⟩

/-- The smooth shell section represents the actual potential and first jets
in each of the six coordinates. -/
theorem shiftedInteriorPotentialSection_apply_ae
    (Ω : ℝ × ℝ) (J ε η : ℝ) (b : ℝ → Transverse → ℝ)
    (F : OuterTorus → ℝ → Space → ℝ) (t : ℝ)
    (hc : ∀ i, Continuous (fun y => shiftedInteriorPotentialState Ω J ε η b F t y i))
    (i : Fin 6) :
    shiftedInteriorPotentialSection Ω J ε η b F t hc i =ᵐ[outerTransverseMeasure]
      fun y => shiftedInteriorPotentialState Ω J ε η b F t y i :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) outerTransverseMeasure _

/-- The outer-chart potential of a joined interior mode, evaluated on the
two independent angles. Here the radial argument is the shell coordinate. -/
@[expose] noncomputable def PhysicalJoinedDirichletMode.shiftedInteriorPotential
    {ε α a R K J : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {k : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (U : PhysicalJoinedDirichletMode ε α a R K J v c k Ω l Y h g)
    (θ : OuterTorus) (r : ℝ) (y : Space) : ℝ :=
  matchedTorusPair k θ (Y y) (U.shellAmplitude r)

end SectionFields

section CompletedWords

local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure
local notation "InteriorWord" => List (Option Letter)

/-- The squared-sum interior first-jet norm uses words in the tangential
generators and the normal derivative. Here `none` denotes the normal generator. -/
abbrev AcousticInteriorWordSlots (a b : ℝ) (m : ℕ) :=
  PiLp 2 (fun _ : ↥(graphWordsThrough (Option Letter) m) =>
    Lp SectionL2 2 (shellIntervalMeasure a b))

private def collarTangentialIndex {m : ℕ} (w : List Letter) (hw : w.length + 1 ≤ m) :
    ↥(graphWordsThrough (Option Letter) m) :=
  ⟨w.map some, mem_graphWordsThrough.mpr (by simpa only [List.length_map] using
    (Nat.le_of_succ_le hw))⟩

private def collarNormalIndex {m : ℕ} (w : List Letter) (hw : w.length + 1 ≤ m) :
    ↥(graphWordsThrough (Option Letter) m) :=
  ⟨none :: w.map some, mem_graphWordsThrough.mpr
    (by simpa only [List.length_cons, List.length_map] using hw)⟩

/-- Trace of a tangential word. Both slots are read from the same interior
array so the normal slot is the word with one extra normal derivative. -/
noncomputable def acousticInteriorWordTrace {a b : ℝ} (hab : a < b) {m : ℕ}
    (w : List Letter) (hw : w.length + 1 ≤ m) :
    AcousticInteriorWordSlots a b m →L[ℝ] SectionL2 :=
  (acousticCollarTrace hab).comp
    ((PiLp.proj (𝕜 := ℝ) 2 _ (collarTangentialIndex w hw)).prod
      (PiLp.proj (𝕜 := ℝ) 2 _ (collarNormalIndex w hw)))

/-- Every tangential word of length at most `m - 1` for positive `m`
is bounded by the order-`m` interior first-jet norm. -/
theorem norm_acousticInteriorWordTrace_le {a b : ℝ} (hab : a < b) {m : ℕ}
    (w : List Letter) (hw : w.length + 1 ≤ m) (z : AcousticInteriorWordSlots a b m) :
    ‖acousticInteriorWordTrace hab w hw z‖ ≤
      ((Real.sqrt (b - a))⁻¹ + Real.sqrt (b - a)) * ‖z‖ := by
  change ‖acousticCollarTrace hab (z (collarTangentialIndex w hw), z (collarNormalIndex w hw))‖ ≤ _
  refine (norm_acousticCollarTrace_le hab _ _).trans ?_
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (Real.sqrt_nonneg _))

/-- The completed word trace is the limit of the endpoint evaluations of
the very same smooth interior array. -/
theorem tendsto_acousticInteriorWordTrace_of_smooth_slots
    {a b : ℝ} (hab : a < b) {m : ℕ} (w : List Letter) (hw : w.length + 1 ≤ m)
    {ι : Type*} {l : Filter ι}
    (U : ι → InteriorWord → ℝ → SectionL2)
    (hU : ∀ n (j : ↥(graphWordsThrough (Option Letter) m)),
      MemLp (U n j) 2 (shellIntervalMeasure a b))
    (hd : ∀ n t, t ∈ Icc a b →
      HasDerivAt (U n (w.map some)) (U n (none :: w.map some) t) t)
    (hc : ∀ n, ContinuousOn (U n (none :: w.map some)) (Icc a b))
    {z : AcousticInteriorWordSlots a b m}
    (hz : Tendsto (fun n => WithLp.toLp 2
      (fun j : ↥(graphWordsThrough (Option Letter) m) => (hU n j).toLp (U n j))) l (𝓝 z)) :
    Tendsto (fun n => U n (w.map some) b) l (𝓝 (acousticInteriorWordTrace hab w hw z)) := by
  exact tendsto_acousticCollarTrace_of_smooth_slots hab
    (fun n => hU n (collarTangentialIndex w hw)) (fun n => hU n (collarNormalIndex w hw)) hd hc
    (((PiLp.proj (𝕜 := ℝ) 2 _ (collarTangentialIndex w hw)).continuous.tendsto z).comp hz)
    (((PiLp.proj (𝕜 := ℝ) 2 _ (collarNormalIndex w hw)).continuous.tendsto z).comp hz)

/-- The empty word gives the six-component initial value passed to
`exists_shifted_acoustic_galerkin_solution`. -/
noncomputable def shiftedInteriorInitialTrace {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m) :
    AcousticInteriorWordSlots a b m →L[ℝ] SectionL2 :=
  acousticInteriorWordTrace hab [] hm

/-- The finite Galerkin trace is the projection of the completed interior
trace. Increasing the rectangular torus and full spherical cutoffs recovers
all six entries strongly. -/
theorem tendsto_shiftedInteriorInitialTrace_projection
    {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m) (z : AcousticInteriorWordSlots a b m) :
    Tendsto (fun n => (shiftedAcousticTrial n).starProjection (shiftedInteriorInitialTrace hab hm z))
      atTop (𝓝 (shiftedInteriorInitialTrace hab hm z)) :=
  tendsto_shiftedAcousticTrial_starProjection _

/-- The classical collar words act on the six-component section. The two
phase generators act separately and the three rotations use radius `J`. -/
@[expose] noncomputable def acousticInteriorSmoothWord (J : ℝ) (U : ℝ → SectionL2) :
    InteriorWord → ℝ → SectionL2
  | [] => U
  | none :: w => deriv (acousticInteriorSmoothWord J U w)
  | some i :: w => fun t => deriv (fun s => shiftedAcousticPullback
      (shiftedAcousticTangentialPhase i s) (shiftedAcousticTangentialRotation J i s)
      (acousticInteriorSmoothWord J U w t)) 0

/-- For a smooth tangential word, differentiability in the normal variable
identifies its normal derivative with the next interior slot. -/
theorem hasDerivAt_acousticInteriorSmoothWord {J : ℝ} {U : ℝ → SectionL2}
    {w : InteriorWord} {t : ℝ}
    (hd : DifferentiableAt ℝ (acousticInteriorSmoothWord J U w) t) :
    HasDerivAt (acousticInteriorSmoothWord J U w) (acousticInteriorSmoothWord J U (none :: w) t) t :=
  hd.hasDerivAt

/-- The tangential slots of a smooth interior array are the strong words
used by the Galerkin tangential operators. -/
theorem hasShiftedAcousticTangentialWord_acousticInteriorSmoothWord
    {J t : ℝ} {U : ℝ → SectionL2} {m : ℕ} {w : List Letter} (hw : w.length ≤ m)
    (hd : ∀ (i : Letter) (v : List Letter), v.length < m →
      DifferentiableAt ℝ (fun s => shiftedAcousticPullback
        (shiftedAcousticTangentialPhase i s) (shiftedAcousticTangentialRotation J i s)
        (acousticInteriorSmoothWord J U (v.map some) t)) 0) :
    HasShiftedAcousticTangentialWord J w (U t)
      (acousticInteriorSmoothWord J U (w.map some) t) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hlen : w.length < m := hw
    exact ⟨_, ih hlen.le, (hd i w hlen).hasDerivAt⟩

/-- The six initial values from a sequence of smooth interior potentials
converge as soon as their actual collar words converge in the interior norm. -/
theorem tendsto_shiftedInteriorPotentialSection
    {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (Ω : ℝ × ℝ) (J ε η : ℝ) (β : ℝ → (OuterTorus × UnitSphere) → ℝ)
    (F : ℕ → OuterTorus → ℝ → Space → ℝ)
    (hF : ∀ n t i, Continuous (fun y => shiftedInteriorPotentialState Ω J ε η β (F n) t y i)) :
    let U := fun n => acousticInteriorSmoothWord J
      (fun t => shiftedInteriorPotentialSection Ω J ε η β (F n) t (hF n t))
    ∀ (hU : ∀ n (j : ↥(graphWordsThrough (Option Letter) m)),
      MemLp (U n j) 2 (shellIntervalMeasure a b)),
    (∀ n t, t ∈ Icc a b → DifferentiableAt ℝ (U n []) t) →
    (∀ n, ContinuousOn (U n [none]) (Icc a b)) →
    ∀ {z : AcousticInteriorWordSlots a b m},
    Tendsto (fun n => WithLp.toLp 2
      (fun j : ↥(graphWordsThrough (Option Letter) m) => (hU n j).toLp (U n j))) atTop (𝓝 z) →
    Tendsto (fun n => shiftedInteriorPotentialSection Ω J ε η β (F n) b (hF n b))
      atTop (𝓝 (shiftedInteriorInitialTrace hab hm z)) := by
  intro U hU hd hc z hz
  exact tendsto_acousticInteriorWordTrace_of_smooth_slots hab [] hm U hU
    (fun n t ht => hasDerivAt_acousticInteriorSmoothWord (hd n t ht)) hc hz

end CompletedWords

section Compatibility

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Equality of the shifted section data supplies the unweighted gradient
matching used by `finite_graph_eq_gradient_of_compatible_section`. -/
theorem shiftedInteriorState_gradient_of_section_eq {ε η : ℝ} (hε : ε ≠ 0)
    (ev : R →ₐ[ℝ] ℝ) (Y : Fin 4 → Derivation ℝ R R)
    (h u v : R) (p : Fin 4 → R)
    (heq : ∀ k, ev (shiftedInteriorState ε η h u p k) =
      ev (shiftedInteriorState ε η h v (fun i => Y i h) k)) :
    ∀ i, ev (p i) = ev (Y i h) := by
  intro i
  have hi := heq i.succ.succ
  change ev (finiteGraphWeight ε i • p i) = ev (finiteGraphWeight ε i • Y i h) at hi
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hi
  have hw : finiteGraphWeight ε i ≠ 0 := by
    by_cases h : i = 0
    · simpa only [finiteGraphWeight, h, ite_true] using pow_ne_zero 2 hε
    · simpa only [finiteGraphWeight, h, ite_false] using (one_ne_zero : (1 : ℝ) ≠ 0)
  exact mul_left_cancel₀ hw hi

/-- First jets of the potential give the shifted gradient evolution.
The cancellation of the shifted tangential terms uses the compatibility
identity from `finite_graph_potential_jet`. -/
theorem shiftedInteriorState_gradient_equation
    (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h : R) (ε η : ℝ) (ht : Dₜ h = b * u)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R)) :
    let z := shiftedInteriorState ε η h u (fun i => Y i h)
    ∀ i : Fin 4, Dₜ (z i.succ.succ) + η • (b * Y 0 (z i.succ.succ)) -
      b * (finiteGraphWeight ε i • Y i (z 1)) =
      (finiteGraphWeight ε i • Y i b) * u := by
  intro z i
  obtain ⟨hcurl, hnormal⟩ := finite_graph_potential_jet Dₜ Y b u h ht htY hY
  change Dₜ (finiteGraphWeight ε i • Y i h) +
    η • (b * Y 0 (finiteGraphWeight ε i • Y i h)) -
    b * (finiteGraphWeight ε i • Y i (u + η • Y 0 h)) =
    (finiteGraphWeight ε i • Y i b) * u
  simp only [Derivation.map_smul, map_add, hnormal, hcurl, smul_add, mul_add,
    mul_smul_comm, smul_mul_assoc, smul_smul]
  module

end Compatibility

section ProjectedWords

local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure

/-- Each Galerkin derivative of the actual initial value is the projection
of the corresponding completed word trace. Both limits use the same sequence
of smooth arrays. -/
theorem graphTangentialWord_shiftedInteriorInitialTrace
    {a b : ℝ} (hab : a < b) {m : ℕ} (w : List Letter) (hw : w.length + 1 ≤ m)
    (N : ℕ) (J : ℝ) (U : ℕ → List (Option Letter) → ℝ → SectionL2)
    (hU : ∀ n (j : ↥(graphWordsThrough (Option Letter) m)),
      MemLp (U n j) 2 (shellIntervalMeasure a b))
    (hd₀ : ∀ n t, t ∈ Icc a b → HasDerivAt (U n []) (U n [none] t) t)
    (hc₀ : ∀ n, ContinuousOn (U n [none]) (Icc a b))
    (hdw : ∀ n t, t ∈ Icc a b →
      HasDerivAt (U n (w.map some)) (U n (none :: w.map some) t) t)
    (hcw : ∀ n, ContinuousOn (U n (none :: w.map some)) (Icc a b))
    (hword : ∀ n, HasShiftedAcousticTangentialWord J w (U n [] b) (U n (w.map some) b))
    {z : AcousticInteriorWordSlots a b m}
    (hz : Tendsto (fun n => WithLp.toLp 2
      (fun j : ↥(graphWordsThrough (Option Letter) m) => (hU n j).toLp (U n j))) atTop (𝓝 z)) :
    (graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w
      ((shiftedAcousticTrial N).orthogonalProjectionOnto
        (shiftedInteriorInitialTrace hab (Nat.zero_lt_of_lt hw) z)) : SectionL2) =
      (shiftedAcousticTrial N).starProjection (acousticInteriorWordTrace hab w hw z) := by
  let V := shiftedAcousticTrial N
  let A : SectionL2 →L[ℝ] SectionL2 := V.subtypeL.comp
    ((graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w).comp V.orthogonalProjectionOnto)
  have hbase := tendsto_acousticInteriorWordTrace_of_smooth_slots hab [] (Nat.zero_lt_of_lt hw)
    U hU hd₀ hc₀ hz
  have hder := tendsto_acousticInteriorWordTrace_of_smooth_slots hab w hw U hU hdw hcw hz
  have hleft := (A.continuous.tendsto _).comp hbase
  have hright := (V.starProjection.continuous.tendsto _).comp hder
  exact tendsto_nhds_unique hleft (hright.congr fun n =>
    (graphTangentialWord_shiftedAcoustic_initialTrace N (hword n)).symm)

/-- Initialize the shifted Galerkin equations at the right edge of the
interior collar using the six completed first-jet components. -/
theorem exists_shifted_acoustic_galerkin_solution_of_interior
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere)) (N : ℕ)
    {a b c μ : ℝ} (hab : a < b) (hbc : b ≤ c) (hμ : 0 < μ)
    {m : ℕ} (hm : 0 < m) (z : AcousticInteriorWordSlots a b m)
    (Y : Fin 4 → shiftedAcousticTrial N →L[ℝ] SectionL2)
    (Q : ℝ → SectionL2 →L[ℝ] SectionL2) (f : ℝ → SectionL2)
    (hA : ContinuousOn (P.mass (ν := outerTransverseMeasure)) (Icc b c))
    (hS : ∀ k, ContinuousOn (P.flux (ν := outerTransverseMeasure) k) (Icc b c))
    (hQ : ContinuousOn Q (Icc b c)) (hf : ContinuousOn f (Icc b c))
    (hcoer : ∀ t ∈ Icc b c, ∀ u : SectionL2, μ * ‖u‖ ^ 2 ≤ inner ℝ u (P.mass t u)) :
    let V := shiftedAcousticTrial N
    ∃ u v : ℝ → V,
      u b = V.orthogonalProjectionOnto (shiftedInteriorInitialTrace hab hm z) ∧
      ∀ t ∈ Icc b c, HasDerivAt u (v t) t ∧
        V.orthogonalProjectionOnto (P.mass t (v t) + ∑ k, P.flux k t (Y k (u t))) =
          V.orthogonalProjectionOnto (Q t (u t) + f t) :=
  exists_shifted_acoustic_galerkin_solution P N (left_mem_Icc.mpr hbc) hμ Y Q f
    (shiftedInteriorInitialTrace hab hm z) hA hS hQ hf hcoer

end ProjectedWords

section CompatibleContinuation

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommRing R] [Algebra ℝ R]

/-- If the constraint variables of a smooth continuation take the potential
jet values at the initial section, they remain the potential gradient.
Section matching can be supplied in the six shifted coordinates. -/
theorem finite_graph_eq_gradient_of_shiftedInterior_section
    {a T ε η : ℝ} {B L : ℝ≥0}
    (ev : ℝ × E → R →ₐ[ℝ] ℝ)
    (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h : R) (p : Fin 4 → R) (d : Fin 4 → E) (hε : ε ≠ 0)
    (htY : ∀ j, Function.Commute (Dₜ : R → R) (Y j : R → R))
    (hY : ∀ j, Function.Commute (Y j : R → R) (Y 0 : R → R))
    (ht : Dₜ h = b * u)
    (hgradient :
      let v := u + η • p 0
      let q := fun j => finiteGraphWeight ε j • p j
      ∀ j, Dₜ (q j) + η • (b * Y 0 (q j)) - b * (finiteGraphWeight ε j • Y j v) =
        (finiteGraphWeight ε j • Y j b) * u)
    (hb : FiniteConstraintCoefficient a T (d 0) (fun q => ev q b) B L)
    (hc : ContinuousOn (fun q => fderiv ℝ (fun v => ev v b) q (0, d 0))
      (Icc a T ×ˢ (univ : Set E)))
    (hdiff : ∀ (f : R), ∀ t ∈ Icc a T, ∀ x, DifferentiableAt ℝ (fun q => ev q f) (t, x))
    (htime : ∀ (f : R), ∀ t ∈ Icc a T, ∀ x,
      fderiv ℝ (fun q => ev q f) (t, x) (1, 0) = ev (t, x) (Dₜ f))
    (hangle : ∀ (f : R), ∀ t ∈ Icc a T, ∀ x,
      fderiv ℝ (fun q => ev q f) (t, x) (0, d 0) = ev (t, x) (Y 0 f))
    (r s : Icc a T) (hrs : (r : ℝ) ≤ s)
    (htraceDeriv : ∀ (f : R) x j,
      fderiv ℝ (fun q => ev q f) (r, x) (0, d j) = ev (r, x) (Y j f))
    (htrace : ∀ x k, ev (r, x) (shiftedInteriorState ε η h u p k) =
      ev (r, x) (shiftedInteriorState ε η h u (fun i => Y i h) k))
    (i : Fin 4) (x : E) : ev (s, x) (p i) = ev (s, x) (Y i h) :=
  finite_graph_eq_gradient_of_compatible_section ev Dₜ Y b u h p d hε htY hY ht
    hgradient hb hc hdiff htime hangle r s hrs htraceDeriv
    (fun j x => shiftedInteriorState_gradient_of_section_eq hε (ev (r, x)) Y h u u p
      (htrace x) j) i x

end CompatibleContinuation

end NLW
