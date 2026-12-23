module

public import NLW.Scalar.CommonControl
public import NLW.Scalar.MeasureTrajectory
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Exclusion of stationary measures by action growth

A finite nonzero stationary measure for a compact scalar-control graph yields a
complete controlled path with nonpositive upper linear action rates at both ends.
A continuous left inverse on the affine image recovers one measurable control for
the state velocity and action rate. The rates use the oriented time integral of
that common control's action coefficient.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace NLW

variable {n : ℕ} {K : Set (Fin n → ℝ)} {S : Set ((Fin n → ℝ) × ℝ)}
variable {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
variable {B : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) → ℝ}
variable {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {u : (Fin n → ℝ) → ℝ}

/-- A finite nonzero measure satisfying ambient weak stationarity for a common
scalar control generates a complete Lipschitz state–action path in the filled
control intervals. Its action equals the oriented rate integral from time zero,
has a logarithmic upper bound at signed integers, and has nonpositive upper
linear rates in both directions. -/
theorem exists_controlled_trajectory_of_ambient_weak_stationarity
    (hμne : μ ≠ 0) (hK : IsCompact K) (hS : IsCompact S)
    (hA : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ A p.1 p.2))
    (hB : ContinuousOn B (controlIntervalImageGraph S A))
    (hleft : ∀ x v, v ∈ controlInterval S x → B (x, A x v) = v)
    (hu : AEMeasurable u μ)
    (hμ : ∀ᵐ x ∂μ, x ∈ K ∧ u x ∈ controlInterval S x)
    (hweak : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ) = 0) :
    ∃ (L : ℝ≥0) (X : ℝ → (Fin n → ℝ)) (I v : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (X t, I t)) ∧ MapsTo X univ K ∧
      Measurable v ∧ I 0 = 0 ∧
      (∀ k : ℤ, I k ≤ Real.log (16 * (1 + |(k : ℝ)|) ^ 2)) ∧
      (∀ᵐ t ∂volume, v t ∈ controlInterval S (X t) ∧
        HasDerivAt X (A (X t) (v t)).1 t ∧ HasDerivAt I (A (X t) (v t)).2 t) ∧
      (∀ a b, IntervalIntegrable (fun s ↦ (A (X s) (v s)).2) volume a b ∧
        I b - I a = ∫ s in a..b, (A (X s) (v s)).2) ∧
      limsup (fun t ↦ (∫ s in 0..t, (A (X s) (v s)).2) / t) atTop ≤ 0 ∧
      limsup (fun t ↦ (∫ s in 0..(-t), (A (X s) (v s)).2) / t) atTop ≤ 0 := by
  let : NeZero μ := ⟨hμne⟩
  let ν : Measure (Fin n → ℝ) := (μ univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ((μ univ)⁻¹ • μ))
  let F (x : Fin n → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
    {w | (x, w) ∈ controlIntervalImageGraph S A}
  have hgraph : IsCompact {p : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) |
      p.1 ∈ K ∧ p.2 ∈ F p.1} := by
    rw [show {p : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) | p.1 ∈ K ∧ p.2 ∈ F p.1} =
      controlIntervalImageGraph S A ∩ Prod.fst ⁻¹' K from Set.ext fun _ ↦ and_comm]
    exact (isCompact_controlIntervalImageGraph hS hA.continuousOn).inter_right
      (hK.isClosed.preimage continuous_fst)
  have hμF : ∀ᵐ x ∂ν, x ∈ K ∧ A x (u x) ∈ F x :=
    Measure.ae_smul_measure (hμ.mono fun x hx ↦
      ⟨hx.1, ⟨(x, u x), hx.2, rfl⟩⟩) _
  have hAu : AEMeasurable (fun x ↦ A x (u x)) μ :=
    hA.measurable.comp_aemeasurable (measurable_id.aemeasurable.prodMk hu)
  have hweakν (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
      (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂ν) = 0 := by
    simp only [ν, integral_smul_measure, hweak f hf, smul_zero]
  obtain ⟨L, X, I, hlip, hX, hI₀, hlog, hdiff, hforward, hbackward⟩ :=
    exists_trajectory_of_ambient_weak_stationarity hK hgraph
      (fun x _ ↦ convex_controlIntervalImageGraph_fiber A x) hμF
      (hAu.fst.aestronglyMeasurable.smul_measure (μ univ)⁻¹)
      (hAu.snd.aestronglyMeasurable.smul_measure (μ univ)⁻¹) hweakν
  have hincl : ∀ᵐ t ∂volume,
      (X t, deriv (fun s ↦ (X s, I s)) t) ∈ controlIntervalImageGraph S A := by
    filter_upwards [hdiff] with t ht
    obtain ⟨w, hw, hderiv⟩ := ht
    rw [hderiv.deriv]
    exact hw
  obtain ⟨v, hv, _, hcontrolled, hintegral⟩ :=
    exists_measurable_common_control hA hlip hincl hB hleft
  have haction (b : ℝ) : I b = ∫ s in 0..b, (A (X s) (v s)).2 := by
    simpa only [hI₀, sub_zero] using (hintegral 0 b).2
  refine ⟨L, X, I, v, hlip, hX, hv, hI₀, hlog, hcontrolled, hintegral, ?_, ?_⟩
  · simpa only [← haction] using hforward
  · simpa only [← haction] using hbackward

/-- A compactly concentrated finite stationary measure is zero if every complete
Lipschitz path satisfying the affine controlled equations has positive upper
linear action growth on at least one end. The backward action is the oriented
integral from zero to `-t`, divided by the positive time parameter `t`. -/
theorem measure_eq_zero_of_positive_upper_action_rate
    (hK : IsCompact K) (hS : IsCompact S)
    (hA : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ A p.1 p.2))
    (hB : ContinuousOn B (controlIntervalImageGraph S A))
    (hleft : ∀ x v, v ∈ controlInterval S x → B (x, A x v) = v)
    (hu : AEMeasurable u μ)
    (hμ : ∀ᵐ x ∂μ, x ∈ K ∧ u x ∈ controlInterval S x)
    (hweak : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ) = 0)
    (hgrowth : ∀ (L : ℝ≥0) (X : ℝ → (Fin n → ℝ)) (I v : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (X t, I t)) → MapsTo X univ K → Measurable v →
      I 0 = 0 →
      (∀ᵐ t ∂volume, v t ∈ controlInterval S (X t) ∧
        HasDerivAt X (A (X t) (v t)).1 t ∧ HasDerivAt I (A (X t) (v t)).2 t) →
      0 < limsup (fun t ↦ (∫ s in 0..t, (A (X s) (v s)).2) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (A (X s) (v s)).2) / t) atTop) :
    μ = 0 := by
  by_contra hμne
  obtain ⟨L, X, I, v, hlip, hX, hv, hI₀, _, hcontrolled, _, hforward, hbackward⟩ :=
    exists_controlled_trajectory_of_ambient_weak_stationarity hμne hK hS hA hB hleft hu hμ hweak
  exact (hgrowth L X I v hlip hX hv hI₀ hcontrolled).elim
    (not_lt_of_ge hforward) (not_lt_of_ge hbackward)

end NLW
