module

public import NLW.Scalar.LiftControlField
public import NLW.Scalar.MixedExclusion
import NLW.Scalar.CommonControl
import NLW.Scalar.LiftedPairs

/-! # Trajectories and exclusion for sign-separated stationarity

Two measures with distinct controls are pushed forward to the canonical sign graphs.
The ambient velocity uses the clamped height factor, and the time-circle component
recovers one control for both the state and action equations.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive or negative graph for the canonical smooth separation height. -/
@[expose] noncomputable def signLiftGraph (k : E → ℝ) (s : Bool) (x : E) : E × ℝ :=
  signLift id k signLiftHeight (if s then 1 else -1) x

/-- The compact state set used for the two lifted measures, when the original state
set is compact and the separator is continuous. -/
@[expose] noncomputable def signLiftStateSet (k : E → ℝ) (K : Set E) : Set (E × ℝ) :=
  signLiftGraph k true '' K ∪ signLiftGraph k false '' K

/-- The canonical graphs have the regularity of the separator up to smoothness. -/
theorem contDiff_signLiftGraph {n : ℕ∞ω} (hn : n ≤ ∞) {k : E → ℝ}
    (hk : ContDiff ℝ n k) (s : Bool) : ContDiff ℝ n (signLiftGraph k s) :=
  contDiff_signLift _ contDiff_id hk (contDiff_signLiftHeight.of_le hn)

omit [NormedSpace ℝ E] in
/-- The union of the two canonical graph images of a compact set is compact. -/
theorem isCompact_signLiftStateSet {k : E → ℝ} {K : Set E}
    (hk : Continuous k) (hK : IsCompact K) : IsCompact (signLiftStateSet k K) :=
  (hK.image (continuous_id.prodMk (continuous_const.mul
    (contDiff_signLiftHeight.continuous.comp hk)))).union
    (hK.image (continuous_id.prodMk (continuous_const.mul
      (contDiff_signLiftHeight.continuous.comp hk))))

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
private theorem measurableEmbedding_signLiftGraph {k : E → ℝ}
    (hk : Continuous k) (s : Bool) : MeasurableEmbedding (signLiftGraph k s) := by
  let z (x : E) := (if s then (1 : ℝ) else -1) * signLiftHeight (k x)
  have h : Continuous z :=
    continuous_const.mul (contDiff_signLiftHeight.continuous.comp hk)
  apply (isEmbedding_graph h).measurableEmbedding
  have hrange : range (fun x ↦ (x, z x)) = {p | z p.1 = p.2} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hp
      exact ⟨p.1, Prod.ext rfl hp⟩
  rw [hrange]
  exact (isClosed_eq (h.comp continuous_fst) continuous_snd).measurableSet

private theorem integral_control_pairing_congr_ae
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    {μ : Measure X} (A : X → ℝ →ᵃ[ℝ] (X × ℝ)) (f : X → ℝ)
    {u w : X → ℝ} (huw : u =ᵐ[μ] w) :
    (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ) =
      ∫ x, fderiv ℝ f x (A x (w x)).1 + (A x (w x)).2 * f x ∂μ :=
  integral_congr_ae (huw.mono fun x hx ↦ by dsimp only; rw [hx])

variable [FiniteDimensional ℝ E]
variable {μ : Bool → Measure E} [∀ s, IsFiniteMeasure (μ s)]
variable {K : Set E} {a b : ℝ} {k : E → ℝ} {u : Bool → E → ℝ}
variable {A : E → ℝ →ᵃ[ℝ] (E × ℝ)}

section Stationarity

variable (hK : IsCompact K) (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
  (hu : ∀ s, AEMeasurable (u s) (μ s)) (hub : ∀ s, ∀ᵐ x ∂μ s, u s x ∈ Icc a b)
  (hk : ContDiff ℝ ∞ k) (hA : Continuous (fun p : E × ℝ ↦ A p.1 p.2))
  (hglobal : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
    (∫ x, fderiv ℝ f x (A x (u true x)).1 + (A x (u true x)).2 * f x ∂μ true) +
    (∫ x, fderiv ℝ f x (A x (u false x)).1 + (A x (u false x)).2 * f x ∂μ false) = 0)
  (hsep : ∀ (s : Bool) (f : E → ℝ), ContDiff ℝ ∞ f → tsupport f ⊆ {x | 0 < k x} →
    (∫ x, fderiv ℝ f x (A x (u s x)).1 + (A x (u s x)).2 * f x ∂μ s) = 0)

include hK hμ hu hub hk hA hglobal hsep

/-- Global stationarity and the separate identities on positive separator values
give summed ambient weak stationarity for the actual clamped field on the two
canonical graph measures. Each copy retains its own control. -/
theorem integral_liftControlField_signLift_add_eq_zero
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    let P (s : Bool) (y : E × ℝ) := liftControlField k signLiftHeight A y (u s y.1)
    (∫ y, fderiv ℝ f y (P true y).1 + (P true y).2 * f y
      ∂(μ true).map (signLiftGraph k true)) +
    (∫ y, fderiv ℝ f y (P false y).1 + (P false y).2 * f y
      ∂(μ false).map (signLiftGraph k false)) = 0 := by
  let w (s : Bool) := (hu s).mk (u s)
  have hw (s : Bool) : Measurable (w s) := (hu s).measurable_mk
  have huw (s : Bool) : u s =ᵐ[μ s] w s := (hu s).ae_eq_mk
  have hwb (s : Bool) : ∀ᵐ x ∂μ s, w s x ∈ Icc a b := by
    filter_upwards [hub s, huw s] with x hx heq
    exact heq ▸ hx
  have hlift_eq (s : Bool) :
      (fun y : E × ℝ ↦ u s y.1) =ᵐ[(μ s).map (signLiftGraph k s)]
        fun y ↦ w s y.1 :=
    (measurableEmbedding_signLiftGraph hk.continuous s).ae_map_iff.mpr (huw s)
  dsimp only
  rw [integral_control_pairing_congr_ae _ f (hlift_eq true),
    integral_control_pairing_congr_ae _ f (hlift_eq false)]
  have hn : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hk₁ := hk.of_le hn
  have hg₁ := contDiff_signLiftHeight.of_le hn
  let Z (s : Bool) (x : E) := (A x (w s x)).1
  let q (s : Bool) (x : E) := (A x (w s x)).2
  have hZw (s : Bool) : Measurable (fun x ↦ A x (w s x)) :=
    hA.measurable.comp (measurable_id.prodMk (hw s))
  have hzero : ∀ t ≤ 0, signLiftHeight t = 0 :=
    fun _ ht ↦ signLiftHeight_eq_zero_of_nonpos ht
  have hpos : ∀ t > 0, 0 < signLiftHeight t := fun _ ht ↦ signLiftHeight_pos ht
  have hpair := ae_liftControlField_signLift_apply (μ := μ) (A := A) (v := w)
    (Z := Z) (q := q) hk₁ hg₁ hzero hpos (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  refine integral_stationaryIntegrand_signLift_control_add_eq_zero hn hK hμ
    (fun s ↦ (hZw s).fst) (fun s ↦ (hZw s).snd) hw hwb hk contDiff_signLiftHeight hzero
    (continuous_liftControlField hk₁ hg₁ hzero hpos hA) hpair ?_ ?_ hf
  · intro d hd
    simp only [stationaryIntegrand]
    rw [← integral_control_pairing_congr_ae A d (huw true),
      ← integral_control_pairing_congr_ae A d (huw false)]
    exact hglobal d hd
  · intro s d hd hsupport
    change (∫ x, fderiv ℝ d x (A x (w s x)).1 + (A x (w s x)).2 * d x ∂μ s) = 0
    rw [← integral_control_pairing_congr_ae A d (huw s)]
    exact hsep s d hd hsupport

variable {S : Set ((E × ℝ) × ℝ)} {Ω : ℝ} {phase velocity : E → ℝ × ℝ}
variable (hS : IsCompact S)
  (hallowed : ∀ s, ∀ᵐ x ∂μ s, u s x ∈ controlInterval S (signLiftGraph k s x))
  (hΩ : Ω ≠ 0) (hphase : Continuous phase) (hvelocity : Continuous velocity)
  (hcircle : ∀ y v, v ∈ controlInterval S y →
    (phase y.1).1 ^ 2 + (phase y.1).2 ^ 2 = 1)
  (hcomponent : ∀ y v, v ∈ controlInterval S y →
    velocity (A y.1 v).1 = (-Ω * v * (phase y.1).2, Ω * v * (phase y.1).1))

include hS hallowed hΩ hphase hvelocity hcircle hcomponent

/-- A nonzero sum yields a complete controlled trajectory on the two lifted graphs.
The trajectory uses the clamped ambient field, has a common measurable control
for state and action, and has nonpositive oriented upper rates at both ends. -/
theorem exists_controlled_trajectory_of_sign_stationarity (hne : μ true + μ false ≠ 0) :
    let A' := liftControlField k signLiftHeight A
    ∃ (L : ℝ≥0) (y : ℝ → E × ℝ) (I v : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (y t, I t)) ∧ MapsTo y univ (signLiftStateSet k K) ∧
      Measurable v ∧ I 0 = 0 ∧
      (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ (y t, I t)) a b) ∧
      (∀ j : ℤ, I j ≤ Real.log (16 * (1 + |(j : ℝ)|) ^ 2)) ∧
      (∀ᵐ t ∂volume, v t ∈ controlInterval S (y t) ∧
        HasDerivAt y (A' (y t) (v t)).1 t ∧ HasDerivAt I (A' (y t) (v t)).2 t) ∧
      (∀ a b, IntervalIntegrable (fun s ↦ (A' (y s) (v s)).2) volume a b ∧
        I b - I a = ∫ s in a..b, (A' (y s) (v s)).2) ∧
      limsup (fun t ↦ (∫ s in 0..t, (A' (y s) (v s)).2) / t) atTop ≤ 0 ∧
      limsup (fun t ↦ (∫ s in 0..(-t), (A' (y s) (v s)).2) / t) atTop ≤ 0 := by
  intro A'
  let ν (s : Bool) := (μ s).map (signLiftGraph k s)
  have he (s : Bool) := measurableEmbedding_signLiftGraph hk.continuous s
  have hu' (s : Bool) : AEMeasurable (fun y : E × ℝ ↦ u s y.1) (ν s) :=
    (he s).aemeasurable_map_iff.mpr (hu s)
  have hν (s : Bool) : ∀ᵐ y ∂ν s, y ∈ signLiftStateSet k K ∧
      u s y.1 ∈ controlInterval S y := by
    apply (he s).ae_map_iff.mpr
    filter_upwards [hμ s, hallowed s] with x hx hv
    refine ⟨?_, hv⟩
    cases s
    · exact Or.inr (mem_image_of_mem _ hx)
    · exact Or.inl (mem_image_of_mem _ hx)
  have hne' : ν true + ν false ≠ 0 := by
    intro hsum
    apply hne
    have ht : ν true = 0 :=
      le_antisymm ((Measure.le_add_right le_rfl).trans_eq hsum) (ν true).zero_le
    have hf : ν false = 0 :=
      le_antisymm ((Measure.le_add_left le_rfl).trans_eq hsum) (ν false).zero_le
    rw [(Measure.map_eq_zero_iff (he true).measurable.aemeasurable).mp ht,
      (Measure.map_eq_zero_iff (he false).measurable.aemeasurable).mp hf, add_zero]
  have hA' : Continuous (fun p : (E × ℝ) × ℝ ↦ A' p.1 p.2) :=
    continuous_liftControlField (hk.of_le (by simp)) (contDiff_signLiftHeight.of_le (by simp))
      (fun _ ht ↦ signLiftHeight_eq_zero_of_nonpos ht) (fun _ ht ↦ signLiftHeight_pos ht) hA
  obtain ⟨B, hB, hleft⟩ := exists_continuous_control_inverse_of_circle
    (S := S) (A := A') hΩ (hphase.comp continuous_fst) (hvelocity.comp continuous_fst)
    hcircle (by
      intro y v hv
      change velocity (liftControlField k signLiftHeight A y v).1.1 = _
      rw [liftControlField_apply]
      exact hcomponent y v hv)
  exact exists_controlled_trajectory_of_summed_ambient_weak_stationarity
    (isCompact_signLiftStateSet hk.continuous hK) hS hA' hB.continuousOn hleft
    (hu' true) (hu' false) (hν true) (hν false)
    (fun _ hf ↦ integral_liftControlField_signLift_add_eq_zero hK hμ hu hub hk hA hglobal hsep hf)
    hne'

/-- If every complete admissible lifted trajectory has positive oriented upper
growth at one end, both original measures vanish. -/
theorem measures_eq_zero_of_sign_stationarity
    (hgrowth :
      let A' := liftControlField k signLiftHeight A
      ∀ (L : ℝ≥0) (y : ℝ → E × ℝ) (I v : ℝ → ℝ),
        LipschitzWith L (fun t ↦ (y t, I t)) → MapsTo y univ (signLiftStateSet k K) →
        Measurable v → I 0 = 0 →
        (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ (y t, I t)) a b) →
        (∀ᵐ t ∂volume, v t ∈ controlInterval S (y t) ∧
          HasDerivAt y (A' (y t) (v t)).1 t ∧ HasDerivAt I (A' (y t) (v t)).2 t) →
        (∀ a b, IntervalIntegrable (fun s ↦ (A' (y s) (v s)).2) volume a b ∧
          I b - I a = ∫ s in a..b, (A' (y s) (v s)).2) →
        0 < limsup (fun t ↦ (∫ s in 0..t, (A' (y s) (v s)).2) / t) atTop ∨
        0 < limsup (fun t ↦ (∫ s in 0..(-t), (A' (y s) (v s)).2) / t) atTop) :
    μ true = 0 ∧ μ false = 0 := by
  have hsum : μ true + μ false = 0 := by
    by_contra hne
    obtain ⟨L, y, I, v, hlip, hy, hv, hI, hac, _, hderiv, hint, hforward, hbackward⟩ :=
      exists_controlled_trajectory_of_sign_stationarity hK hμ hu hub hk hA hglobal hsep
        hS hallowed hΩ hphase hvelocity hcircle hcomponent hne
    exact (hgrowth L y I v hlip hy hv hI hac hderiv hint).elim
      (not_lt_of_ge hforward) (not_lt_of_ge hbackward)
  exact ⟨le_antisymm ((Measure.le_add_right le_rfl).trans_eq hsum) (μ true).zero_le,
    le_antisymm ((Measure.le_add_left le_rfl).trans_eq hsum) (μ false).zero_le⟩

end Stationarity

end NLW
