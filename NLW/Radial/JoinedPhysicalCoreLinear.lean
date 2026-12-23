module

public import NLW.Radial.JoinedPhysicalCompletion
public import NLW.Radial.JoinedEnergyInverse

import all NLW.Radial.JoinedPhysicalCompletion
import all NLW.Radial.JoinedEnergyClosure
import all NLW.Radial.PhysicalJoinedCore
import NLW.Angular.MixedLaplacian
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Linear realization of the joined physical source core -/

public section

open Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace NLW

private theorem toLp_eq_sum_smul {ι X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X}
    (s : Finset ι) (w : ι → ℝ) {F : X → E} {f : ι → X → E}
    (hF : MemLp F 2 μ) (hf : ∀ i, MemLp (f i) 2 μ)
    (he : ∀ x, F x = ∑ i ∈ s, w i • f i x) :
    hF.toLp F = ∑ i ∈ s, w i • (hf i).toLp (f i) := by
  apply Lp.ext
  have h₀ := Lp.coeFn_fun_finsetSum s (fun i => w i • (hf i).toLp (f i))
  have h₁ := (Filter.eventually_all_finset s).2 (fun i _ =>
    (Lp.coeFn_smul (w i) ((hf i).toLp (f i))).trans
      ((MemLp.coeFn_toLp (hf i)).fun_comp (w i • ·)))
  filter_upwards [MemLp.coeFn_toLp hF, h₀, h₁] with x hx hs hi
  exact hx.trans ((he x).trans (hs.trans (Finset.sum_congr rfl hi)).symm)

private theorem pair_real_mul (m : ℤ × ℤ) (θ : OuterTorus) (y : ℝ) (t : ℝ) (u : ℂ) :
    matchedTorusPair m θ y ((t : ℂ) * u) = t * matchedTorusPair m θ y u := by
  simp only [matchedTorusPair]
  rw [show ballTimeCharacter m θ * ((t : ℂ) * u) =
    (t : ℂ) * (ballTimeCharacter m θ * u) by ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem rotation_real_mul {Y : Space → ℝ} (hY : ContDiff ℝ ∞ Y)
    (S t : ℝ) (y : Space) :
    outerRotationGradient S (fun u => t * Y u) y = t • outerRotationGradient S Y y := by
  apply PiLp.ext
  intro ij
  simp only [outerRotationGradient, PiLp.smul_apply, PiLp.toLp_apply,
    scaledAngularWord_const_mul S t [ij] hY, smul_eq_mul]
  ring

private theorem ballVector_sum_smul {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → ℝ) (S : ℝ) (m : ι → ℤ × ℤ) (Y : ι → Space → ℝ)
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (P J V : ι → ℝ → ℂ)
    (z : ℝ × (OuterTorus × UnitSphere)) :
    joinedBallModalEnergyVector s S m Y
        (fun i x => (w i : ℂ) * P i x) (fun i x => (w i : ℂ) * J i x)
        (fun i x => (w i : ℂ) * V i x) z =
      ∑ i ∈ s, w i • joinedBallModalEnergyVector {i} S m Y P J V z := by
  have htrace (A : ι → ℝ → ℂ) (y : Space) :
      joinedModalTrace s m Y (fun i x => (w i : ℂ) * A i x) z.1 z.2.1 y =
        ∑ i ∈ s, w i * matchedTorusPair (m i) z.2.1 (Y i y) (A i z.1) := by
    simp only [joinedModalTrace, pair_real_mul]
  have hgrad : outerRotationGradient 1
        (joinedModalTrace s m Y (fun i x => (w i : ℂ) * P i x) z.1 z.2.1) z.2.2 =
      ∑ i ∈ s, w i • outerRotationGradient 1
        (fun y => matchedTorusPair (m i) z.2.1 (Y i y) (P i z.1)) z.2.2 := by
    have hsmooth (i : ι) : ContDiff ℝ ∞
        (fun y => matchedTorusPair (m i) z.2.1 (Y i y) (P i z.1)) :=
      (hY i).mul contDiff_const
    rw [show joinedModalTrace s m Y (fun i x => (w i : ℂ) * P i x) z.1 z.2.1 =
      (fun y => ∑ i ∈ s, w i * matchedTorusPair (m i) z.2.1 (Y i y) (P i z.1))
      from funext (htrace P)]
    rw [outerRotationGradient_finset_sum s 1 (fun i _ => contDiff_const.mul (hsmooth i)) z.2.2]
    simp only [rotation_real_mul (hsmooth _)]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change _ = (WithLp.fstL 2 ℝ _ _) (∑ i ∈ s, _)
    rw [map_sum]
    apply PiLp.ext
    intro j
    change _ = (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j) (∑ i ∈ s, _)
    rw [map_sum]
    have hscalar (A : ι → ℝ → ℂ) :
        S⁻¹ * (Real.sinh z.1 *
          joinedModalTrace s m Y (fun i x => (w i : ℂ) * A i x) z.1 z.2.1 z.2.2) =
        ∑ i ∈ s, w i * (S⁻¹ * (Real.sinh z.1 *
          joinedModalTrace {i} m Y A z.1 z.2.1 z.2.2)) := by
      rw [htrace, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [joinedModalTrace, Finset.sum_singleton]
        ring
    fin_cases j
    · exact hscalar J
    · exact hscalar V
    · exact hscalar P
  · change _ = (WithLp.sndL 2 ℝ _ _) (∑ i ∈ s, _)
    rw [map_sum]
    change (joinedBallModalEnergyVector s S m Y (fun i x => (w i : ℂ) * P i x)
      (fun i x => (w i : ℂ) * J i x) (fun i x => (w i : ℂ) * V i x) z).snd = _
    simp only [joinedBallModalEnergyVector, WithLp.sndL_apply, WithLp.smul_snd, WithLp.toLp_snd,
      hgrad, Finset.smul_sum, smul_comm (w _)]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [show joinedModalTrace {i} m Y P z.1 z.2.1 =
        (fun y => matchedTorusPair (m i) z.2.1 (Y i y) (P i z.1)) by
          funext y
          simp only [joinedModalTrace, Finset.sum_singleton]])

/-- Real finite superposition on a free module of labeled separated modes. -/
noncomputable def joinedModalSuperposition {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ι → E) : (ι →₀ ℝ) →ₗ[ℝ] E :=
  Finsupp.lsum ℝ fun i => (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (u i)

/-- A single labeled mode is realized by its given field. -/
@[simp] theorem joinedModalSuperposition_single {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ι → E) (i : ι) (t : ℝ) :
    joinedModalSuperposition u (Finsupp.single i t) = t • u i :=
  Finsupp.lsum_single _ _ _ _

/-- A bound by the source seminorm identifies all representations of the same source. -/
theorem joinedModalSuperposition_eq_of_source_eq {ι S E : Type*}
    [SeminormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → S) (u : ι → E) {C : ℝ}
    (h : ∀ w, ‖joinedModalSuperposition u w‖ ≤ C * ‖joinedModalSuperposition f w‖)
    {w z : ι →₀ ℝ} (he : joinedModalSuperposition f w = joinedModalSuperposition f z) :
    joinedModalSuperposition u w = joinedModalSuperposition u z := by
  have hz := h (w - z)
  rw [map_sub, map_sub, he, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hz
  exact hz

/-- The energy of a finite superposition defines a bounded real-linear
map on the range of the source map. Its value is independent of the
chosen finite source representation. -/
theorem exists_joinedModalSuperposition_on_range {ι S E : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → S) (u : ι → E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ w, ‖joinedModalSuperposition u w‖ ≤ C * ‖joinedModalSuperposition f w‖) :
    ∃ F : LinearMap.range (joinedModalSuperposition f) →L[ℝ] E,
      ‖F‖ ≤ C ∧ ∀ w, F ⟨joinedModalSuperposition f w, ⟨w, rfl⟩⟩ =
        joinedModalSuperposition u w := by
  let F := (joinedModalSuperposition u).compLeftInverse (joinedModalSuperposition f)
  have hagree (w : ι →₀ ℝ) :
      F ⟨joinedModalSuperposition f w, ⟨w, rfl⟩⟩ = joinedModalSuperposition u w :=
    LinearMap.compLeftInverse_apply_of_bdd _ _ ⟨C, hbound⟩ w _ rfl
  refine ⟨F, F.opNorm_le_bound hC ?_, hagree⟩
  rintro ⟨x, w, rfl⟩
  rw [hagree]
  exact hbound w

/-- Equality of continuous linear tests on individual modes survives finite
superposition and completion, with the same operator norm bound. -/
theorem exists_joinedModalSuperpositionInverse {ι S E H T Q : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ι → S) (u : ι → E)
    (test : T → E →L[ℝ] ℝ) (trace : E →L[ℝ] H)
    (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → S →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ w, ‖joinedModalSuperposition u w‖ ≤ C * ‖joinedModalSuperposition f w‖)
    (hdense : DenseRange (joinedModalSuperposition f))
    (htest : ∀ i t, test t (u i) = 0) (htrace : ∀ i, trace (u i) = 0)
    (heq : ∀ i q, lhs q (u i) = rhs q (f i)) :
    ∃ G : S →L[ℝ] joinedDirichletEnergy test trace,
      ‖G‖ ≤ C ∧ (∀ i, (G (f i) : E) = u i) ∧
      (∀ w, (G (joinedModalSuperposition f w) : E) = joinedModalSuperposition u w) ∧
      ∀ g q, lhs q (G g : E) = rhs q g := by
  have hmap (w : ι →₀ ℝ) :
      joinedModalSuperposition u w = ∑ i ∈ w.support, w i • u i := rfl
  have hmap' (w : ι →₀ ℝ) :
      joinedModalSuperposition f w = ∑ i ∈ w.support, w i • f i := rfl
  have hdir (w : ι →₀ ℝ) :
      joinedModalSuperposition u w ∈ joinedDirichletEnergy test trace := by
    rw [mem_joinedDirichletEnergy, hmap]
    exact ⟨fun t => by simp only [map_sum, map_smul, htest, smul_zero, Finset.sum_const_zero],
      by simp only [map_sum, map_smul, htrace, smul_zero, Finset.sum_const_zero]⟩
  have hweak' (w : ι →₀ ℝ) (q : Q) :
      lhs q (joinedModalSuperposition u w) = rhs q (joinedModalSuperposition f w) := by
    simp only [hmap, hmap', map_sum, map_smul, heq]
  obtain ⟨G, hG, hagree, hweak⟩ := exists_joinedEnergyInverse_of_denseRange
    (joinedModalSuperposition f) (joinedModalSuperposition u) test trace lhs rhs
    hC hbound hdense hdir hweak'
  refine ⟨G, hG, ?_, hagree, hweak⟩
  intro i
  simpa only [joinedModalSuperposition_single, one_smul] using hagree (Finsupp.single i 1)

private theorem source_sum_smul {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) {R a b : ℝ} (S : ℝ)
    (m : ι → ℤ × ℤ) (Y : ι → Space → ℝ) (u g : ι → ℝ → ℂ)
    (hY : ∀ i, Continuous (Y i)) (hu : ∀ i, ContinuousOn (u i) (Icc 0 R))
    (hg : ∀ i, ContinuousOn (g i) (Icc a b)) :
    joinedPhysicalModalSource s S m Y (fun i x => (w i : ℂ) * u i x)
        (fun i x => (w i : ℂ) * g i x) (fun i _ => hY i)
        (fun i _ => (hu i).const_mul _) (fun i _ => (hg i).const_mul _) =
      ∑ i ∈ s, w i • joinedPhysicalModalSource {i} S m Y u g
        (fun j _ => hY j) (fun j _ => hu j) (fun j _ => hg j) := by
  let F : JoinedL2Source R a b S 1 1 :=
    joinedPhysicalModalSource s S m Y (fun i x => (w i : ℂ) * u i x)
      (fun i x => (w i : ℂ) * g i x) (fun i _ => hY i)
      (fun i _ => (hu i).const_mul _) (fun i _ => (hg i).const_mul _)
  let f (i : ι) : JoinedL2Source R a b S 1 1 :=
    joinedPhysicalModalSource {i} S m Y u g (fun j _ => hY j) (fun j _ => hu j) (fun j _ => hg j)
  change F = ∑ i ∈ s, w i • f i
  let p := WithLp.fstL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R 1)) (Lp ℝ 2 (shellForcingMeasure a b S 1))
  let q := WithLp.sndL 1 ℝ (Lp ℝ 2 (ballForcingMeasure R 1)) (Lp ℝ 2 (shellForcingMeasure a b S 1))
  apply WithLp.ofLp_injective 1
  apply Prod.ext
  · change p F = p (∑ i ∈ s, w i • f i)
    rw [map_sum]
    simp only [map_smul, p, F, f, joinedPhysicalModalSource, WithLp.fstL_apply, WithLp.toLp_fst]
    simp only [← (ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ).map_smul, ← map_sum]
    congr 1
    ext z
    simp only [joinedModalTrace, sum_apply, smul_apply,
      ContinuousMap.coe_mk, Finset.sum_singleton, pair_real_mul, smul_eq_mul]
  · change q F = q (∑ i ∈ s, w i • f i)
    rw [map_sum]
    simp only [map_smul, q, F, f, joinedPhysicalModalSource, WithLp.sndL_apply, WithLp.toLp_snd]
    simp only [← (ContinuousMap.toLp 2 (shellForcingMeasure a b S 1) ℝ).map_smul, ← map_sum]
    congr 1
    ext z
    simp only [joinedModalTrace, sum_apply, smul_apply,
      ContinuousMap.coe_mk, Finset.sum_singleton, pair_real_mul, smul_eq_mul]

section Slots

variable {ι : Type*} {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
  {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
  {h g : ι → ℝ → ℂ}
  (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
  (hY : ∀ i, ContDiff ℝ ∞ (Y i))

local notation "P[" ff "]" => (fun i (x : ℝ) => (x : ℂ) ^ l i *
  PhysicalJoinedDirichletMode.ballAmplitude (ff i) x)
local notation "J[" ff "]" => (fun i (x : ℝ) => (l i : ℂ) * (x : ℂ) ^ (l i - 1) *
  PhysicalJoinedDirichletMode.ballAmplitude (ff i) x +
    (x : ℂ) ^ l i * PhysicalJoinedDirichletMode.ballSlope (ff i) x)
local notation "V[" ff "]" => (fun i x => Complex.I * (matchedBallFrequency (m i) Ω ε : ℂ) * P[ff] i x)
local notation "X[" ff "]" => (fun i => PhysicalJoinedDirichletMode.shellAmplitude (ff i))
local notation "U[" ff "]" => (fun i x => PhysicalJoinedDirichletMode.shellFlux (ff i) x /
  (OuterCoefficients.P c x : ℂ))
local notation "W[" ff "]" => (fun i x =>
  Complex.I * ((ε * matchedBallFrequency (m i) Ω ε : ℝ) : ℂ) * X[ff] i x)
local notation "B[" ff "]" => (fun s => joinedBallModalEnergyVector s S m Y P[ff] J[ff] V[ff])
local notation "T[" hy "]" => (fun s A x => ∑ i ∈ s,
  joinedShellModalSlice S (m i) (ContDiff.continuous (hy i)) (A i x))
local notation "G[" hy "," ff "]" => (fun s x => ∑ i ∈ s,
  joinedShellModalGradient S (m i) (hy i) (X[ff] i x))
local notation "μ" => (Measure.prod (Measure.restrict volume (Ioc 0 R))
  (joinedAngularArea S • outerTransverseMeasure))
local notation "τ" => (shellIntervalMeasure a (OuterCoefficients.xc c))

private theorem physical_slots_memLp (s : Finset ι) (hR : 0 < R) (ha : a < c.xc)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0) :
    MemLp (B[f] s) 2 μ ∧ MemLp (T[hY] s X[f]) 2 τ ∧ MemLp (T[hY] s U[f]) 2 τ ∧
      MemLp (T[hY] s W[f]) 2 τ ∧ MemLp (G[hY,f] s) 2 τ := by
  obtain ⟨hb, hx, hu, hw, hg, _, _⟩ := exists_joinedPhysicalModalL2Data s f hR hY ha
    (fun x hx => (hP x hx).1.continuousAt.continuousWithinAt) hP
  exact ⟨hb, hx, hu, hw, hg⟩

/-- The five physical (L^2) slots of a finite family of matched modes. -/
noncomputable def joinedPhysicalFiniteEnergy (s : Finset ι) (hR : 0 < R) (ha : a < c.xc)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0) :
    JoinedPhysicalModalL2 R a c.xc S := by
  let H := physical_slots_memLp f hY s hR ha hP
  let b := H.1.toLp _
  let x := H.2.1.toLp _
  let u := H.2.2.1.toLp _
  let w := H.2.2.2.1.toLp _
  let j := H.2.2.2.2.toLp _
  exact WithLp.toLp 2 (b, WithLp.toLp 2 (!₂[x, u, w], j))

/-- Finite matched physical energy data have zero exterior trace. -/
theorem joinedPhysicalFiniteEnergy_trace (s : Finset ι) (hR : 0 < R) (ha : a < c.xc)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0) :
    joinedPhysicalModalTrace ha (joinedPhysicalFiniteEnergy f hY s hR ha hP) = 0 := by
  obtain ⟨hb, hx, hu, hw, hg, ht, _⟩ := exists_joinedPhysicalModalL2Data s f hR hY ha
    (fun x hx => (hP x hx).1.continuousAt.continuousWithinAt) hP
  exact ht

/-- The physical energy slots commute with finite real superposition of the
regular Dirichlet modes. -/
theorem joinedPhysicalFiniteEnergy_sum_smul [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (hR : 0 < R) (ha : a < c.xc)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hs : ∀ i, IsSolidHarmonic (l i) (Y i))
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R)) (he : ∀ i, Function.Even (h i)) :
    let fw := fun i => (f i).const_mul (w i : ℂ) hR hv ho hden hA (hs i) (hh i) (he i)
      ha (fun x hx => (hP x hx).2)
    joinedPhysicalFiniteEnergy fw hY s hR ha hP =
      ∑ i ∈ s, w i • joinedPhysicalFiniteEnergy f hY {i} hR ha hP := by
  intro fw
  have hp : P[fw] = fun i x => (w i : ℂ) * P[f] i x := by
    funext i x
    change (x : ℂ) ^ l i * ((w i : ℂ) * (f i).ballAmplitude x) = _
    dsimp only
    ring
  have hj : J[fw] = fun i x => (w i : ℂ) * J[f] i x := by
    funext i x
    change (l i : ℂ) * (x : ℂ) ^ (l i - 1) * ((w i : ℂ) * (f i).ballAmplitude x) +
      (x : ℂ) ^ l i * ((w i : ℂ) * (f i).ballSlope x) = _
    dsimp only
    ring
  have hv' : V[fw] = fun i x => (w i : ℂ) * V[f] i x := by
    funext i x
    calc
      _ = Complex.I * (matchedBallFrequency (m i) Ω ε : ℂ) * ((w i : ℂ) * P[f] i x) :=
        congrArg (fun z => Complex.I * (matchedBallFrequency (m i) Ω ε : ℂ) * z)
          (congrFun (congrFun hp i) x)
      _ = _ := by dsimp only; ring
  have hx : X[fw] = fun i x => (w i : ℂ) * X[f] i x := rfl
  have hu : U[fw] = fun i x => (w i : ℂ) * U[f] i x := by
    funext i x
    exact mul_div_assoc _ _ _
  have hw : W[fw] = fun i x => (w i : ℂ) * W[f] i x := by
    funext i x
    calc
      _ = Complex.I * ((ε * matchedBallFrequency (m i) Ω ε : ℝ) : ℂ) *
          ((w i : ℂ) * X[f] i x) :=
        congrArg (fun z => Complex.I * ((ε * matchedBallFrequency (m i) Ω ε : ℝ) : ℂ) * z)
          (congrFun (congrFun hx i) x)
      _ = _ := by dsimp only; ring
  let HF := physical_slots_memLp fw hY s hR ha hP
  let Hi (i : ι) := physical_slots_memLp f hY {i} hR ha hP
  have hb := toLp_eq_sum_smul s w HF.1 (fun i => (Hi i).1) (fun z => by
    simp only [hp, hj, hv']
    exact ballVector_sum_smul s w S m Y hY P[f] J[f] V[f] z)
  have hslice (p : ι → ℝ → ℂ) (x : ℝ) :
      T[hY] s (fun i y => (w i : ℂ) * p i y) x = ∑ i ∈ s, w i • T[hY] {i} p x := by
    simp only [Finset.sum_singleton, ← Complex.real_smul, map_smul]
  have hX := toLp_eq_sum_smul s w HF.2.1 (fun i => (Hi i).2.1) (fun x => by
    rw [hx]
    exact hslice X[f] x)
  have hU := toLp_eq_sum_smul s w HF.2.2.1 (fun i => (Hi i).2.2.1) (fun x => by
    rw [hu]
    exact hslice U[f] x)
  have hW := toLp_eq_sum_smul s w HF.2.2.2.1 (fun i => (Hi i).2.2.2.1) (fun x => by
    rw [hw]
    exact hslice W[f] x)
  have hG := toLp_eq_sum_smul s w HF.2.2.2.2 (fun i => (Hi i).2.2.2.2) (fun x => by
    simp only [Finset.sum_singleton]
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg (joinedShellModalGradient S (m i) (hY i))
      (congrFun (congrFun hx i) x)).trans
      ((joinedShellModalGradient S (m i) (hY i)).map_smul (w i) (X[f] i x)))
  let EF := joinedPhysicalFiniteEnergy fw hY s hR ha hP
  let Ei (i : ι) := joinedPhysicalFiniteEnergy f hY {i} hR ha hP
  change EF = ∑ i ∈ s, w i • Ei i
  let b := WithLp.fstL 2 ℝ (JoinedPhysicalBallL2 R S)
    (WithLp 2 (PiLp 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a c.xc S) ×
      JoinedPhysicalShellGradientL2 a c.xc S))
  let sh := WithLp.sndL 2 ℝ (JoinedPhysicalBallL2 R S)
    (WithLp 2 (PiLp 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a c.xc S) ×
      JoinedPhysicalShellGradientL2 a c.xc S))
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change b EF = b (∑ i ∈ s, w i • Ei i)
    rw [map_sum]
    simp only [map_smul]
    exact hb
  · change sh EF = sh (∑ i ∈ s, w i • Ei i)
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply PiLp.ext
      intro j
      let p := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a c.xc S) j).comp
        ((WithLp.fstL 2 ℝ _ (JoinedPhysicalShellGradientL2 a c.xc S)).comp sh)
      change p EF = p (∑ i ∈ s, w i • Ei i)
      rw [map_sum]
      simp only [map_smul]
      fin_cases j
      · exact hX
      · exact hU
      · exact hW
    · let p := (WithLp.sndL 2 ℝ (PiLp 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a c.xc S))
        (JoinedPhysicalShellGradientL2 a c.xc S)).comp sh
      change p EF = p (∑ i ∈ s, w i • Ei i)
      rw [map_sum]
      simp only [map_smul]
      exact hG

end Slots

/-- The physical source represented by one separated shooting mode. -/
noncomputable def joinedPhysicalModeSource {ι : Type*} [DecidableEq ι] {α R a b S : ℝ}
    {v : ℝ → ℝ} (m : ι → ℤ × ℤ) (l : ι → ℕ) (Y : ι → Space → ℝ)
    (h g : ι → ℝ → ℂ) (hY : ∀ i, Continuous (Y i))
    (hA : ContinuousOn (fun x => (radialA α (v x) : ℂ)) (Icc 0 R))
    (hh : ∀ i, ContinuousOn (h i) (Icc 0 R)) (hg : ∀ i, ContinuousOn (g i) (Icc a b))
    (i : ι) : JoinedL2Source R a b S 1 1 :=
  joinedPhysicalModalSource {i} S m Y
    (fun j x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l j * h j x) g
    (fun j _ => hY j)
    (fun j _ => (hA.mul (Complex.continuous_ofReal.pow _).continuousOn).mul (hh j))
    (fun j _ => hg j)


private theorem source_map {ι κ : Type*} (s : Finset ι) (e : ι ↪ κ) {R a b : ℝ} (S : ℝ)
    (m : κ → ℤ × ℤ) (Y : κ → Space → ℝ) (u g : κ → ℝ → ℂ)
    (hY : ∀ i, Continuous (Y i)) (hu : ∀ i, ContinuousOn (u i) (Icc 0 R))
    (hg : ∀ i, ContinuousOn (g i) (Icc a b)) :
    joinedPhysicalModalSource (s.map e) S m Y u g
        (fun i _ => hY i) (fun i _ => hu i) (fun i _ => hg i) =
      joinedPhysicalModalSource s S (m ∘ e) (Y ∘ e) (u ∘ e) (g ∘ e)
        (fun i _ => hY (e i)) (fun i _ => hu (e i)) (fun i _ => hg (e i)) := by
  unfold joinedPhysicalModalSource
  apply congrArg (WithLp.toLp 1)
  refine Prod.ext (congrArg (ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ) ?_)
    (congrArg (ContinuousMap.toLp 2 (shellForcingMeasure a b S 1) ℝ) ?_)
  · ext z
    simp only [ContinuousMap.coe_mk, joinedModalTrace, Finset.sum_map, Function.comp_apply]
  · ext z
    simp only [ContinuousMap.coe_mk, joinedModalTrace, Finset.sum_map, Function.comp_apply]

/-- The labeled shooting modes in the two supports of each separated source pair. -/
abbrev JoinedSeparatedModeIndex (R a b : ℝ) :=
  Σ p : (BallForcingMode R →₀ ℂ) × (ShellForcingMode a b →₀ ℂ),
    ↑p.1.support ⊕ ↑p.2.support

namespace JoinedSeparatedModeIndex

variable {R a b : ℝ}

/-- The torus frequency of a labeled shooting mode. -/
@[expose] def frequency (i : JoinedSeparatedModeIndex R a b) : ℤ × ℤ :=
  i.2.elim (fun j => j.val.frequency) (fun j => j.val.frequency)

/-- The degree of the solid harmonic of a labeled shooting mode. -/
@[expose] def degree (i : JoinedSeparatedModeIndex R a b) : ℕ :=
  i.2.elim (fun j => j.val.degree) (fun j => j.val.degree)

/-- The ambient solid harmonic of a labeled shooting mode. -/
@[expose] def harmonic (i : JoinedSeparatedModeIndex R a b) : Space → ℝ :=
  i.2.elim (fun j => j.val.harmonic) (fun j => j.val.harmonic)

/-- The divided ball forcing of a labeled shooting mode. -/
@[expose] noncomputable def ball (i : JoinedSeparatedModeIndex R a b) : ℝ → ℂ :=
  i.2.elim (fun j r => (i.1.1 j.val / 2) * j.val.divided r) (fun _ => 0)

/-- The shell forcing of a labeled shooting mode. -/
@[expose] noncomputable def shell (i : JoinedSeparatedModeIndex R a b) : ℝ → ℂ :=
  i.2.elim (fun _ => 0) (fun j x => (i.1.2 j.val / 2) * j.val.radial x)

/-- Each label carries a solid harmonic of its specified degree. -/
theorem isSolidHarmonic (i : JoinedSeparatedModeIndex R a b) :
    IsSolidHarmonic i.degree i.harmonic := by
  rcases i with ⟨p, j | j⟩
  · exact j.val.isSolidHarmonic
  · exact j.val.isSolidHarmonic

/-- The divided ball forcing is smooth and even on the shooting interval. -/
theorem ball_smooth_even (i : JoinedSeparatedModeIndex R a b) :
    ContDiffOn ℝ ∞ i.ball (Icc (-R) R) ∧ Function.Even i.ball := by
  rcases i with ⟨p, j | j⟩
  · exact ⟨contDiffOn_const.mul j.val.smooth_divided,
      fun x => congrArg ((p.1 j.val / 2) * ·) (j.val.even_divided x)⟩
  · exact ⟨contDiffOn_const, fun _ => rfl⟩

/-- The shell forcing is continuous in the shell coordinate. -/
theorem shell_continuous (i : JoinedSeparatedModeIndex R a b) : Continuous i.shell := by
  rcases i with ⟨p, j | j⟩
  · exact continuous_const
  · exact j.val.smooth_radial.continuous.const_mul _

end JoinedSeparatedModeIndex

open JoinedSeparatedModeIndex (frequency degree harmonic ball shell)

/-- The span of the actual singleton shooting sources contains the dense
unweighted separated core. -/
theorem denseRange_joinedPhysicalModeSource
    {α R a b S : ℝ} {v : ℝ → ℝ} (hR : 0 < R) (hv : ContDiff ℝ ∞ v)
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc 0 R, radialA α (v x) ≠ 0)
    [DecidableEq (JoinedSeparatedModeIndex R a b)] :
    let hApr := (contDiffOn_ballForcing_radialA (α := α) hv hden).continuousOn
    let source := joinedPhysicalModeSource (ι := JoinedSeparatedModeIndex R a b)
      (a := a) (b := b) (S := S) frequency degree harmonic ball shell
      (fun i => i.isSolidHarmonic.contDiff.continuous) hApr
      (fun i => i.ball_smooth_even.1.continuousOn.mono
        (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩))
      (fun i => i.shell_continuous.continuousOn)
    DenseRange (joinedModalSuperposition source) := by
  classical
  intro hApr source
  apply (denseRange_unweighted_joinedSeparatedSourceLinear (a := a) (b := b) (S := S)
      (α := α) hv hden hA).mono
  rintro z ⟨w, rfl⟩
  change joinedSeparatedSourceLinear (S := S) 1 1 hApr w ∈ _
  rw [joinedSeparatedSourceLinear, Finsupp.lsum_apply]
  apply Submodule.sum_mem (LinearMap.range (joinedModalSuperposition source))
  intro p _
  change w p • joinedSeparatedSource 1 1 hApr p.1 p.2 ∈ _
  apply Submodule.smul_mem (LinearMap.range (joinedModalSuperposition source))
  let e : (↑p.1.support ⊕ ↑p.2.support) ↪ JoinedSeparatedModeIndex R a b :=
    ⟨fun i => ⟨p, i⟩, fun _ _ hij =>
      sigma_mk_injective (β := fun p : (BallForcingMode R →₀ ℂ) × (ShellForcingMode a b →₀ ℂ) =>
        ↑p.1.support ⊕ ↑p.2.support) (i := p) hij⟩
  let s := (Finset.univ : Finset (↑p.1.support ⊕ ↑p.2.support)).map e
  let u (i : JoinedSeparatedModeIndex R a b) (x : ℝ) :=
    (radialA α (v x) : ℂ) * (x : ℂ) ^ i.degree * i.ball x
  have hY (i : JoinedSeparatedModeIndex R a b) := i.isSolidHarmonic.contDiff.continuous
  have hu (i : JoinedSeparatedModeIndex R a b) : ContinuousOn (u i) (Icc 0 R) :=
    (hApr.mul (Complex.continuous_ofReal.pow _).continuousOn).mul
      (i.ball_smooth_even.1.continuousOn.mono
        (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩))
  have hg (i : JoinedSeparatedModeIndex R a b) : ContinuousOn i.shell (Icc a b) :=
    i.shell_continuous.continuousOn
  refine ⟨∑ i ∈ s, Finsupp.single i 1, ?_⟩
  rw [map_sum]
  simp only [joinedModalSuperposition_single, one_smul]
  have hsum := source_sum_smul s (fun _ => 1) S frequency harmonic u shell hY hu hg
  simp only [Complex.ofReal_one, one_mul, one_smul] at hsum
  change (∑ i ∈ s, joinedPhysicalModalSource {i} S frequency harmonic u shell
    (fun j _ => hY j) (fun j _ => hu j) (fun j _ => hg j)) = _
  rw [← hsum]
  have hm := source_map (a := a) (b := b) Finset.univ e S frequency harmonic u shell hY hu hg
  change joinedPhysicalModalSource s S frequency harmonic u shell
    (fun j _ => hY j) (fun j _ => hu j) (fun j _ => hg j) = _
  rw [hm]
  obtain ⟨hY', hu', hg', hEq⟩ := joinedPhysicalModalSource_separated (S := S) hApr p.1 p.2
  rw [← hEq]
  unfold joinedPhysicalModalSource
  apply congrArg (WithLp.toLp 1)
  refine Prod.ext (congrArg (ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ) ?_) rfl
  ext z
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | inl j => rfl
  | inr j =>
    change matchedTorusPair j.val.frequency z.1.2 (j.val.harmonic z.2)
      ((radialA α (v z.1.1) : ℂ) * (z.1.1 : ℂ) ^ j.val.degree * 0) = _
    rw [mul_zero]
    rfl

section PhysicalShooting

variable {ε ℓ α a rc T L : ℝ} {v ξ d H : ℝ → ℝ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "R" => ξ rc
local notation "K" => radialCut ε
local notation "A" => (fun y => radialA α (v y))
local notation "Rstar" => radialOuterRadius ε ℓ α
local notation "κ" => radialKappa α (ε ^ 2 * ℓ)
local notation "χ" => (fun y => (κ y - 1) / ε)

/-- Simultaneously select individual matched shoots on the fixed index
set of the separated core. The index set is independent of the finite
coefficient vector used in the energy estimate. -/
theorem nonempty_joinedPhysicalSeparatedModeFamily (Ω : ℝ × ℝ)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hscale : α * (ε ^ 2 * ℓ) * K < 1) (hK : 1 / 2 ≤ K)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1) (hξc : R = radialXi α (ε ^ 2 * ℓ) K)
    (hc : rc ∈ Ioo 0 T) (hL : 0 < L)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hvp : ∀ y, 0 < y → 0 < v y ∧ v y < 1 - α)
    (hξ : ContDiff ℝ 1 ξ) (hξ₀ : ξ 0 = 0) (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hξL : MapsTo ξ (Icc 0 rc) (Ioo (-L) L))
    (hden : ∀ y ∈ Icc (-L) L, 1 - v y ^ 2 ≠ 0)
    (hA : ∀ y ∈ Icc (-L) L, A y ≠ 0)
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A (ξ r)) r)
    (hode : ∀ r ∈ Ioo 0 T, A (ξ r) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (ha : a < (c).xc)
    (hcoeff : ∀ x ∈ Icc a (c).xc, ContDiffAt ℝ ∞ (c).P x ∧ ContDiffAt ℝ ∞ (c).b x ∧
      ContDiffAt ℝ ∞ (c).q x ∧ 0 < (c).P x ∧ 0 ≤ (c).b x)
    (hd₀ : d R = 1) (hH₀ : H R = 0)
    (hd : HasDerivWithinAt d (radialConjugationLogRate α R / A R) (Icc (-R) R) R)
    (hH : HasDerivWithinAt H (radialConjugationShiftRate α (v R) / A R) (Icc (-R) R) R)
    {outer : Set ℝ} (houter : outer ⊆ Ici R)
    (homap : MapsTo χ outer (Icc a (c).xc)) :
    Nonempty (∀ i : JoinedSeparatedModeIndex R a (c).xc,
      PhysicalJoinedDirichletMode ε α a R K Rstar v c
        i.frequency Ω i.degree i.harmonic i.ball i.shell) := by
  apply Classical.nonempty_pi.mpr
  rintro ⟨⟨cb, cx⟩, i⟩
  obtain ⟨⟨ub⟩, ⟨ux⟩⟩ := exists_physical_joined_separated_modes Ω cb cx
    hε hℓ hα hα₁ hscale hK hξ₁ hξc hc hL hv ho hvp hξ hξ₀ hξpos
    hξL hden hA hdenClock hclock hode ha hcoeff hd₀ hH₀ hd hH houter homap
  cases i with
  | inl j => exact ⟨ub j⟩
  | inr j => exact ⟨ux j⟩

end PhysicalShooting

/-- The explicit unweighted estimate for separated shoots extends their
linear realization to all physical sources with the same bound. The
completed field has zero trace, and every supplied common-chart identity
on the individual modes holds throughout the completion. -/
theorem exists_joinedPhysicalSeparatedCoreInverse :
    ∀ {α a R Rstar rc T : ℝ} {v ξ q : ℝ → ℝ} {c : OuterCoefficients}
    [DecidableEq (JoinedSeparatedModeIndex R a c.xc)] {Ω : ℝ × ℝ},
    ∃ D : ℝ, 0 ≤ D ∧
    let ι := JoinedSeparatedModeIndex R a c.xc
    let m : ι → ℤ × ℤ := frequency
    let l : ι → ℕ := degree
    let Y : ι → Space → ℝ := harmonic
    let h : ι → ℝ → ℂ := ball
    let g : ι → ℝ → ℂ := shell
    ∀ (f : ∀ i, PhysicalJoinedDirichletMode c.eps α a R c.K Rstar v c (m i) Ω (l i) (Y i) (h i) (g i))
    (_hε : 0 < c.eps)
    (_hα : 0 < α) (hR : 0 < R) (_hc : rc ∈ Ioo 0 T)
    (hv : ContDiff ℝ ∞ v) (_ho : Function.Odd v)
    (_hξ : ContDiff ℝ ∞ ξ) (_hξ₀ : ξ 0 = 0) (_hξc : ξ rc = R)
    (_hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (_hmono : StrictMonoOn ξ (Icc 0 rc))
    (_hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R))
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (_hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (_hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (_hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (_hode : ∀ r ∈ Ioo 0 T, radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (_hqs : ContDiff ℝ ∞ q)
    (_hq : ∀ u ∈ Ioc 0 rc,
      q u = (1 - radialA α (v (ξ u))) * Real.coth (ξ u) +
        radialA α (v (ξ u)) - radialConjugationB α)
    (ha : a < c.xc)
    (hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0)
    (hPs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.P x)
    (_hbs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.b x)
    (_hcs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.q x)
    (_hPclock : c.P c.xc = c.K * radialA α (v R))
    (_hRstar : 0 < Rstar)
    (_ystar : UnitSphere) {gap c₀ a₀ Cρ Lψ : ℝ} {ψ γ₀ : ℝ → ℝ}
    (_hψs : ContDiff ℝ ∞ ψ) (_hγs : ContDiff ℝ ∞ γ₀),
    let hY : ∀ i : ι, IsSolidHarmonic (l i) (Y i) := fun i => i.isSolidHarmonic
    let hh : ∀ i : ι, ContDiffOn ℝ ∞ (h i) (Icc (-R) R) := fun i => i.ball_smooth_even.1
    let hgS : ∀ i : ι, ContinuousOn (g i) (Icc a c.xc) := fun i => i.shell_continuous.continuousOn
    let ε := c.eps
    let A := fun r => radialA α (v (ξ r))
    let b := localizedBallCoefficients α ξ A
    let d := joinedRegularAmplitude rc ξ q
    c.eps ≤ 1 / 2 → 4 ≤ Real.log c.eps⁻¹ →
    c.lam = c.eps ^ (3 / 64 : ℝ) → c.K = c.eps ^ (-1 / 32 : ℝ) →
    c.lam * c.K ≤ 1 / 250 → c.xc - a ≤ 4 * c.K / c.eps →
    (9 / 10 ≤ c.k ∧ c.k ≤ 11 / 10) → (9 / 10 ≤ c.B ∧ c.B ≤ 11 / 10) →
    (∀ x ∈ Icc a c.xc, 9 / 10 ≤ c.b x ∧ c.b x ≤ 11 / 10) →
    (∀ x ∈ Icc a c.xc, 0 ≤ c.P x ∧ c.P x ≤ c.K / 10) →
    (∀ x ∈ Icc a c.xc, |deriv c.P x| ≤ c.eps / 10) →
    (∀ x ∈ Icc a c.xc, |deriv c.b x| ≤ c.eps * c.lam / 10) →
    0 < gap → gap ≤ c.eps * c.lam / (20 * c.K) →
    (∀ x ∈ Icc a c.xc,
      |deriv c.q x| / 2 + c.eps * c.lam * |c.q x| + c.eps * c.lam * gap / 6 ≤
        c.eps ^ 3 / (160 * c.K ^ 2)) →
    b.s = c.k → b.B = c.B →
    (b.C rc * Rstar ^ 2 * c.eps ^ 2 / c.P c.xc = c.b c.xc) →
    (c.q c.xc = c.eps ^ 2 * b.Q rc / (4 * c.P c.xc)) →
    α ≤ ε ^ 5 / 100 → 0 < c₀ → c₀ * ε ^ 2 ≤ c.P c.xc →
    2 ≤ ξ rc →
    (∀ r, HasDerivAt ξ (A r) r) → (∀ r, 0 < A r) →
    (∀ r ∈ Ioc 0 rc, A r ≤ 1 ∧ deriv A r ≤ 0 ∧ |deriv A r| ≤ Lψ) →
    (∀ r ∈ Ioc 0 rc, ξ r ≤ 1 / 2 → 1 / 2 ≤ A r) →
    0 < a₀ → (∀ r ∈ Ioc 0 rc, a₀ * ε ^ 2 ≤ A r) →
    Monotone ψ → (∀ x, ψ x ∈ Icc (0 : ℝ) 1) →
    (∀ x ≤ 1, ψ x = 0) → (∀ x ≥ 2, ψ x = 1) →
    1 ≤ Lψ → (∀ x, |deriv ψ x| ≤ Lψ) →
    (∀ x, |deriv (deriv ψ) x| ≤ Lψ) →
    Antitone γ₀ → γ₀ 0 = 2 * b.B →
    (∀ x, 1 / 2 ≤ ξ x → γ₀ x = (2 - ε ^ 3) * A x + ε ^ 5) →
    (∀ r ∈ Ioc 0 rc, -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc →
      1 ≤ ξ r ∧ ξ rc - ξ r ≤ 1 ∧
      -3 ≤ deriv A r / A r - 2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ∧
      2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ≤ 3) →
    0 < Cρ →
    (∀ r ∈ Ioc 0 rc,
      let W := Rstar ^ 2 * radialWeight (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2) rc
        (fun _ => 0) γ₀ r * d r ^ 2 / Real.sinh (ξ r) ^ 2
      |v (ξ r)| ≤ 1 ∧ 1 ≤ Cρ / (c.lam * c.K) * W ∧ W ≤ Cρ * (c.lam * c.K)) →
    4 * (24 * Real.exp 1) ^ 2 * ε ^ 2 ≤ 1 / 32 →
    (24 * Real.exp 1) * (2 * c₀)⁻¹ * ε ^ 2 ≤ 1 / 5 →
    D * (2 * c₀)⁻¹ * ε ≤ 1 / 20 →
    let hP := fun x (hx : x ∈ Icc a c.xc) => ⟨(hPs x hx).differentiableAt_one, hP₀ x hx⟩
    let energy := fun i => joinedPhysicalFiniteEnergy f (fun i => (hY i).contDiff) {i} hR ha hP
    let source := joinedPhysicalModeSource (S := Rstar) m l Y h g
      (fun i => (hY i).contDiff.continuous)
      (contDiffOn_ballForcing_radialA (α := α) hv hden).continuousOn
      (fun i => (hh i).continuousOn.mono
        (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)) hgS
    let C := 32 + Real.exp 2 + a₀⁻¹ + Cρ
    let L := 32 * Cρ * √3 * (9 * (2 * c₀)⁻¹ + 1) * C ^ 3
    let M := (64 * C ^ 3 + 14) * (8 * (L + 2)) * ε ^ (-51 : ℝ)
    let E := JoinedPhysicalModalL2 R a c.xc Rstar
    let Src := JoinedL2Source R a c.xc Rstar 1 1
    let trace := joinedPhysicalModalTrace (R := R) (S := Rstar) ha
    (∀ w, ‖joinedModalSuperposition energy w‖ ≤ M * ‖joinedModalSuperposition source w‖) ∧
    (∃ F : LinearMap.range (joinedModalSuperposition source) →L[ℝ] E,
      ‖F‖ ≤ M ∧ ∀ w, F ⟨joinedModalSuperposition source w, ⟨w, rfl⟩⟩ =
        joinedModalSuperposition energy w) ∧
    ∀ {J Q : Type*} (test : J → E →L[ℝ] ℝ)
      (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ),
      (∀ i j, test j (energy i) = 0) →
      (∀ i q, lhs q (energy i) = rhs q (source i)) →
      ∃ G : Src →L[ℝ] joinedDirichletEnergy test trace,
        ‖G‖ ≤ M ∧
        (∀ w, (G (joinedModalSuperposition source w) : E) = joinedModalSuperposition energy w) ∧
        ∀ z q, lhs q (G z : E) = rhs q z := by
  intro α a R Rstar rc T v ξ q c inst Ω
  obtain ⟨D, hD, hEstimate⟩ := physicalJoinedModal_energy_le (ι := JoinedSeparatedModeIndex R a c.xc)
  refine ⟨D, hD, ?_⟩
  rintro ι m l Y h g f hε hα hR hc hv ho hξ hξ₀ hξc
    hξpos hmono hmap hden hA hdenClock hclock hode hqs hq ha hP₀ hPs hbs hcs hPclock hRstar
    ystar gap c₀ a₀ Cρ Lψ ψ γ₀ hψs hγs hY hh hgS ε A b d
    hε₂ hlog hlam hK hsmall hlength hk hBmatch hbb hPP hP' hb' hgap hgap' hqbulk
    hsk hBc hCb hQc hαsmall hc₀ hPc hξtwo hclockAll hApos hAb hcenter ha₀ hAlow
    hψmono hψrange hψzero hψone hLψ hψL hψ₂L hγmono hγzero hγtail hstrip hCρ hweight
    hsmallPot hsmallZ hsmallD hP energy source C L M E Src trace
  have hM : 0 ≤ M := by dsimp [M, L, C]; positivity
  have he (i : ι) : Function.Even (h i) := i.ball_smooth_even.2
  have hbound (w : ι →₀ ℝ) :
      ‖joinedModalSuperposition energy w‖ ≤ M * ‖joinedModalSuperposition source w‖ := by
    let fw := fun i => (f i).const_mul (w i : ℂ) hR hv ho hden hA (hY i) (hh i) (he i) ha hP₀
    have hh' (i : ι) : ContDiffOn ℝ ∞ (fun x => (w i : ℂ) * h i x) (Icc (-R) R) :=
      contDiffOn_const.mul (hh i)
    have hg' (i : ι) : ContinuousOn (fun x => (w i : ℂ) * g i x) (Icc a c.xc) :=
      (hgS i).const_mul _
    obtain ⟨_, hF, hX, hU, hW, hG, _, hnorm⟩ := hEstimate w.support fw hε hY hh'
      hα hR hc hv ho hξ hξ₀ hξc hξpos hmono hmap hden hA hdenClock hclock hode hqs hq ha
      hP₀ hPs hbs hcs hg' hPclock hRstar ystar hψs hγs hε₂ hlog hlam hK hsmall hlength
      hk hBmatch hbb hPP hP' hb' hgap hgap' hqbulk hsk hBc hCb hQc hαsmall hc₀ hPc
      hξtwo hclockAll hApos hAb hcenter ha₀ hAlow hψmono hψrange hψzero hψone hLψ hψL
      hψ₂L hγmono hγzero hγtail hstrip hCρ hweight hsmallPot hsmallZ hsmallD
    have hlin : joinedPhysicalFiniteEnergy fw (fun i => (hY i).contDiff) w.support hR ha hP =
        joinedModalSuperposition energy w :=
      joinedPhysicalFiniteEnergy_sum_smul f (fun i => (hY i).contDiff) w.support w
        hR ha hP hv ho hden hA hY hh he
    let F := fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x
    let Fw := fun i x => (w i : ℂ) * F i x
    have hFbase (i : ι) : ContinuousOn (F i) (Icc 0 R) :=
      ((contDiffOn_ballForcing_radialA (α := α) hv hden).continuousOn.mul
        (Complex.continuous_ofReal.pow _).continuousOn).mul
        ((hh i).continuousOn.mono (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩))
    have hsrc := source_sum_smul w.support w (a := a) (b := c.xc) Rstar m Y F g
      (fun i => (hY i).contDiff.continuous) hFbase hgS
    have hsrcnorm := norm_joinedPhysicalModalSource w.support (a := a) (b := c.xc)
      Rstar m Y Fw (fun i x => (w i : ℂ) * g i x)
      (fun i _ => (hY i).contDiff.continuous) (fun i _ => (hFbase i).const_mul _) (fun i _ => hg' i)
    rw [hsrc] at hsrcnorm
    have hfactor : (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i *
          ((w i : ℂ) * h i x)) = Fw := by
      funext i x
      dsimp [Fw, F]
      ring
    change ‖joinedPhysicalFiniteEnergy fw (fun i => (hY i).contDiff) w.support hR ha hP‖ ≤ _ at hnorm
    rw [hfactor, ← hsrcnorm, hlin] at hnorm
    exact hnorm
  refine ⟨hbound, exists_joinedModalSuperposition_on_range source energy hM hbound, ?_⟩
  intro J Q test lhs rhs htest heq
  have hdense : DenseRange (joinedModalSuperposition source) :=
    denseRange_joinedPhysicalModeSource (S := Rstar) hR hv hden
      (fun x hx => hA x ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)
  obtain ⟨G, hG, _, hagree, hweak⟩ := exists_joinedModalSuperpositionInverse
    source energy test trace lhs rhs hM hbound hdense htest
    (fun i => joinedPhysicalFiniteEnergy_trace f (fun j => (hY j).contDiff) {i} hR ha hP) heq
  exact ⟨G, hG, hagree, hweak⟩

end NLW
