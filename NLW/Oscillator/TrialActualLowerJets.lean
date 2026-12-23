module

public import NLW.Oscillator.TrialResidualJetBudget
public import NLW.Oscillator.TrialAngleRealization
public import NLW.Acoustic.GraphTrialDriftRealization

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Jet bounds for physical trial coefficients

Taylor differentiation in the independent scale is performed on the finite
graph-jet data, before composing with the slow variables.
-/

public section

open Set Finset Filter
open scoped ContDiff Topology

namespace NLW

section Taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coefficient of the scale slice is evaluation of a joint derivative
on the constant tuple of scale directions. -/
theorem trialTaylorCoeff_section_eq_joint {g : F × ℝ → ℝ} {y : F} {k : ℕ}
    (hg : ContDiffAt ℝ k g (y, 0)) :
    trialTaylorCoeff (fun H => g (y, H)) k =
      iteratedFDeriv ℝ k g (y, 0) (fun _ => (0, 1)) / (k.factorial : ℝ) := by
  let L := ContinuousLinearMap.inr ℝ F ℝ
  let b : F × ℝ := (y, 0)
  let G : F × ℝ → ℝ := fun z => g (z + b)
  have hG : ContDiffAt ℝ k G (L 0) := by
    have e : (L 0 : F × ℝ) + b = (y, 0) := by simp [b]
    rw [← e] at hg
    exact hg.comp (L 0) (contDiffAt_id.add contDiffAt_const)
  have he : (fun H => g (y, H)) = G ∘ L := by
    funext H
    simp [G, L, b]
  obtain ⟨S, hS, hm, hGS⟩ := hG.contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ (L 0)), univ_inter] at hGS
  have hpre := hS.preimage L.continuous
  have hcomp := (hG.comp 0 L.contDiff.contDiffAt)
  have hd := L.iteratedFDerivWithin_comp_right hGS hS.uniqueDiffOn hpre.uniqueDiffOn hm
    (i := k) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn hG hm,
    iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn hcomp hm] at hd
  rw [trialTaylorCoeff, he, iteratedDeriv_eq_iteratedFDeriv, hd]
  simp [G, L, b, iteratedFDeriv_comp_add_right]

/-- Slow regularity after Taylor extraction only uses the slow regularity
of the parameter map, even at a single point. -/
theorem contDiffAt_trialTaylorCoeff_comp {m k : ℕ} {g : F × ℝ → ℝ}
    {u : E → F} {x : E} (hg : ContDiffAt ℝ (↑(m + k) : ℕ∞ω) g (u x, 0))
    (hu : ContDiffAt ℝ m u x) :
    ContDiffAt ℝ m (fun y => trialTaylorCoeff (fun H => g (u y, H)) k) x := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => F × ℝ) ℝ
    (fun _ => (0, 1))
  have hh := hg.iteratedFDeriv_right (i := k) (m := (m : ℕ∞ω))
    (by exact_mod_cast (le_rfl : m + k ≤ m + k))
  have hc := ((L.contDiff.contDiffAt.comp (u x, 0) hh).comp x
    (hu.prodMk contDiffAt_const)).div_const (k.factorial : ℝ)
  refine hc.congr_of_eventuallyEq ?_
  have hmap : ContinuousAt (fun y => (u y, (0 : ℝ))) x :=
    hu.continuousAt.prodMk continuousAt_const
  have hn : (↑(m + k) : ℕ∞ω) ≠ ∞ := by
    change ((↑(m + k) : ℕ∞) : ℕ∞ω) ≠ ((⊤ : ℕ∞) : ℕ∞ω)
    exact fun h => ENat.natCast_ne_top _ (WithTop.coe_injective h)
  exact (hmap.eventually (hg.eventually hn)).mono fun y hy =>
    trialTaylorCoeff_section_eq_joint (hy.of_le (by exact_mod_cast Nat.le_add_left k m))

/-- Extracting degree `k` in the scale spends `k` derivatives of the outer
coefficient map. All derivatives of its slow input are of order at most
`m`. Compact containment is only required at scale zero. -/
theorem exists_trialSlowJets_taylor_comp {periods : Set E} {m k : ℕ}
    {g : F × ℝ → ℝ} {u : E → F} {K : Set F} {s : Set (F × ℝ)}
    (hs : IsOpen s) (hK : IsCompact K) (hKs : ∀ y ∈ K, (y, 0) ∈ s)
    (hg : ContDiffOn ℝ (↑(m + k) : ℕ∞ω) g s)
    (hu : ContDiff ℝ m u) (hper : ∀ a ∈ periods, Function.Periodic u a)
    (huK : ∀ x, u x ∈ K)
    {A : ℝ} (hA : 1 ≤ A)
    (hbound : ∀ x i, i ≤ m → ‖iteratedFDeriv ℝ i u x‖ ≤ A) :
    ∃ B ≥ 0, TrialSlowJets periods m
      (fun x => trialTaylorCoeff (fun H => g (u x, H)) k) B := by
  let σ : F → F × ℝ := fun y => (y, 0)
  let t := σ ⁻¹' s
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => F × ℝ) ℝ
    (fun _ => (0, 1))
  let c : F → ℝ := fun y => L (iteratedFDeriv ℝ k g (σ y)) / (k.factorial : ℝ)
  have hσ : ContDiff ℝ m σ := contDiff_id.prodMk contDiff_const
  have ht : IsOpen t := hs.preimage hσ.continuous
  have hKt : K ⊆ t := hKs
  have hc : ContDiffOn ℝ m c t := by
    intro y hy
    have hgy := (hg (σ y) hy).contDiffAt (hs.mem_nhds hy)
    have hd := hgy.iteratedFDeriv_right (i := k) (m := (m : ℕ∞ω))
      (by exact_mod_cast (le_rfl : m + k ≤ m + k))
    exact (((L.contDiff.contDiffAt.comp (σ y) hd).comp y hσ.contDiffAt).div_const _).contDiffWithinAt
  have he : (fun x => trialTaylorCoeff (fun H => g (u x, H)) k) = c ∘ u := by
    funext x
    have hx := hKs _ (huK x)
    apply trialTaylorCoeff_section_eq_joint
    exact ((hg _ hx).contDiffAt (hs.mem_nhds hx)).of_le (by
      exact_mod_cast (Nat.le_add_left k m))
  rw [he]
  have hb (i : Fin (m + 1)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ K, ‖iteratedFDerivWithin ℝ i.val c t y‖ ≤ C := by
    have hci := (hc.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt) ht.uniqueDiffOn).norm
    obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (hci.mono hKt)).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun y hy => (hC ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  choose C hC hCbound using hb
  let M := ∑ i, C i
  have hM : 0 ≤ M := sum_nonneg fun i _ => hC i
  have hu' : range u ⊆ t := fun _ ⟨x, hx⟩ => hx ▸ hKt (huK x)
  refine ⟨(m.factorial : ℝ) * M * A ^ m, by positivity,
    contDiffOn_univ.mp (hc.comp hu.contDiffOn fun x _ => hu' (mem_range_self x)),
    fun a ha x => congrArg c (hper a ha x), ?_⟩
  intro x i hi
  have h := norm_iteratedFDeriv_comp_le' hu' ht.uniqueDiffOn hc hu
    (by exact_mod_cast hi) x (C := M) (D := A)
    (fun j hj => (hCbound ⟨j, by omega⟩ (u x) (huK x)).trans
      (single_le_sum (fun l _ => hC l) (mem_univ _)))
    (fun j hj hj' => (hbound x j (hj'.trans hi)).trans (le_self_pow₀ hA (by omega)))
  refine h.trans (mul_le_mul ?_ (pow_le_pow_right₀ hA hi) (by positivity) (by positivity))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hM

end Taylor

section Graph

local notation "ST" => ℝ × Space
local notation "A" => ST → ℝ → ℝ
local notation "rate" => (fun i : Fin 4 => Prod.fst (spacetimeBasisDirection i))

/-- The chart direction on a profile of degree `q`, including its clock shift. -/
@[expose] noncomputable def graphTrialDegreeCoordinate (δ : ℝ) (q : ℕ) (i : Fin 4) :
    A →ₗ[ℚ] A :=
  graphTrialCoordinateDerivative i -
    LinearMap.mulLeft ℚ (fun _ _ => (q : ℝ) * δ * rate i)

/-- Evaluation of the shifted coordinate only needs differentiability of the
fixed-angle spacetime slice at the evaluation point. -/
theorem graphTrialDegreeCoordinate_apply (δ : ℝ) (q : ℕ) (i : Fin 4)
    {u : A} {z : ST} {θ : ℝ} (hu : DifferentiableAt ℝ (fun x => u x θ) z) :
    graphTrialDegreeCoordinate δ q i u z θ =
      trialDegreeField δ (rate i) (trialChartDirection i) q (fun x => u x θ) z := by
  simp only [graphTrialDegreeCoordinate, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    Pi.sub_apply, Pi.mul_apply, graphTrialCoordinateDerivative_apply _ hu, trialDegreeField]

/-- The slow wave slot on profiles written with the spacetime argument first. -/
@[expose] noncomputable def graphTrialSlowWaveSTSlot
    (α δ : ℝ) (base : ST → ℝ) (k q : ℕ) (b : Fin k → A) : A →ₗ[ℚ] A :=
  let C := fun θ => trialTaylorOperatorCoeff
    (graphTrialSlowWaveCoeffs α δ (trialGraphPrefix base (fun j z => b j z θ))) k
  let D := graphTrialDegreeCoordinate δ q
  (∑ i : Fin 4, ∑ j : Fin 4,
    (LinearMap.mulLeft ℚ (fun z θ => (C θ).principal z i j)).comp ((D i).comp (D j))) +
  (∑ i : Fin 4, (LinearMap.mulLeft ℚ (fun z θ => (C θ).first z i)).comp (D i)) +
  LinearMap.mulLeft ℚ (fun z θ => (C θ).zeroth z)

/-- The principal, first and zeroth slow-wave terms on their own graph
prefixes. Each of the two ordered derivatives uses the profile degree `q`. -/
theorem graphTrialSlowWaveSTSlot_apply
    (α δ : ℝ) (base : ST → ℝ) {k q : ℕ} (b : Fin k → A)
    {u : A} {z : ST} {θ : ℝ} (hu : ContDiffAt ℝ 2 (fun x => u x θ) z) :
    let C := trialTaylorOperatorCoeff
      (graphTrialSlowWaveCoeffs α δ (trialGraphPrefix base (fun j x => b j x θ))) k
    let D := fun i => trialDegreeField δ (rate i) (trialChartDirection i) q
    graphTrialSlowWaveSTSlot α δ base k q b u z θ =
      (∑ i, ∑ j, C.principal z i j * D i (D j (fun x => u x θ)) z) +
      (∑ i, C.first z i * D i (fun x => u x θ) z) + C.zeroth z * u z θ := by
  let D := fun i => trialDegreeField δ (rate i) (trialChartDirection i) q
  have h₁ (i : Fin 4) :
      (fun x => graphTrialDegreeCoordinate δ q i u x θ) =ᶠ[𝓝 z] D i (fun x => u x θ) :=
    (hu.eventually (by simp)).mono fun x hx =>
      graphTrialDegreeCoordinate_apply δ q i (hx.differentiableAt (by simp))
  have h₂ (i j : Fin 4) : graphTrialDegreeCoordinate δ q i
      (graphTrialDegreeCoordinate δ q j u) z θ =
        D i (D j (fun x => u x θ)) z := by
    have hreg : DifferentiableAt ℝ (D j (fun x => u x θ)) z :=
      ((hu.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply
        (differentiableAt_const _)).sub ((hu.differentiableAt (by simp)).const_mul _)
    rw [graphTrialDegreeCoordinate_apply δ q i (hreg.congr_of_eventuallyEq (h₁ j))]
    change D i (fun x => graphTrialDegreeCoordinate δ q j u x θ) z = _
    simp only [D, trialDegreeField, acousticFieldDeriv, (h₁ j).fderiv_eq (𝕜 := ℝ),
      (h₁ j).eq_of_nhds]
  dsimp only [graphTrialSlowWaveSTSlot]
  simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, Pi.mul_apply, h₂,
    fun i => (h₁ i).eq_of_nhds]
  rfl

/-- Physical coefficient data with the angle realized by differentiation on
differentiable fibers and both slow operators in the same spacetime chart. -/
@[expose] noncomputable def graphTrialAlphaFormalData (α δ : ℝ) (base : ST → ℝ) :=
  graphTrialPhaseFormalData α δ base trialAngleDerivative (graphTrialDriftPrefixSlot δ base)
    (graphTrialSlowWaveSTSlot α δ base)

/-- The degree in the acoustic recursion gives the shift `qδ` in both
ordered derivative slots of the graph variation. -/
theorem graphTrialActualFormalData_shiftedAcoustic_apply
    (α δ : ℝ) (base : ST → ℝ) (q : ℕ) {u : A} {z : ST} {θ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun x => u x θ) z) :
    (graphTrialAlphaFormalData α δ base).shiftedAcoustic q u z θ =
      graphTrialShiftedPhaseLinearization α δ ((q : ℝ) * δ) base (fun x => u x θ) z := by
  exact graphTrialPhaseFormalData_shiftedAcoustic_apply q hu

private theorem chart_derivative_const_angle (i : Fin 4) (P : ℝ → ℝ) :
    graphTrialCoordinateDerivative i (fun _ => P) = 0 := by
  funext z θ
  rw [graphTrialCoordinateDerivative_apply i (differentiableAt_const (P θ))]
  simp [acousticFieldDeriv]

/-- At profile degree zero the physical drift kills every slow-constant
angle profile. -/
theorem graphTrialActualFormalData_drift_zero (α δ : ℝ) (base : ST → ℝ)
    (k : ℕ) (b : Fin k → A) (P : ℝ → ℝ) :
    (graphTrialAlphaFormalData α δ base).drift k 0 b (fun _ => P) = 0 := by
  funext z θ
  change graphTrialDriftPrefixSlot δ base k 0 b (fun _ => P) z θ = 0
  rw [graphTrialDriftPrefixSlot_apply δ base b (differentiableAt_const (P θ))]
  simp [trialDegreeField, acousticFieldDeriv]

/-- On a slow-constant angle profile the degree-zero wave acts by its
physical zeroth-order coefficient at the degree-zero graph. -/
theorem graphTrialActualFormalData_slowWave_zero_const (α δ : ℝ) (base : ST → ℝ)
    (b : Fin 0 → A) (P : ℝ → ℝ) (z : ST) (θ : ℝ) :
    (graphTrialAlphaFormalData α δ base).slowWave 0 0 b (fun _ => P) z θ =
      (graphTrialSlowWaveCoeffs α δ (fun w => base w.1)).zeroth (z, 0) * P θ := by
  change graphTrialSlowWaveSTSlot α δ base 0 0 b (fun _ => P) z θ = _
  have hd (i : Fin 4) : graphTrialDegreeCoordinate δ 0 i (fun _ => P) = 0 := by
    rw [graphTrialDegreeCoordinate, LinearMap.sub_apply, chart_derivative_const_angle]
    funext x t
    simp
  have hp : trialGraphPrefix base (fun j x => b j x θ) = fun w => base w.1 := by
    funext w
    simp [trialGraphPrefix]
  simp only [graphTrialSlowWaveSTSlot, LinearMap.add_apply, Pi.add_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, hd, map_zero,
    Pi.zero_apply, sum_const_zero, zero_add, LinearMap.mulLeft_apply, Pi.mul_apply,
    hp, trialTaylorOperatorCoeff, trialTaylorCoeff, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]

/-- The first nontrivial physical source is exactly the degree-zero normalized
wave on the unit, multiplied by the leading oscillator profile. -/
theorem graphTrialActualFormalData_lowerResidualCoeff_two
    (p : ℕ) (δ : ℝ) (base : ST → ℝ) (f : ℕ → ST → ℝ) (V : ℕ → A) (P v : ℝ → ℝ)
    (hP : ∀ t, HasDerivAt P (v t) t) (hV₀ : V 0 = fun _ => P) (hV₁ : V 1 = 0)
    (z : ST) (θ : ℝ) :
    (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
        (fun j => TrialFormalData.liftSlow (f j)) V 2 z θ =
      (graphTrialSlowWaveCoeffs (2 / ((p : ℝ) - 1)) δ (fun w => base w.1)).zeroth (z, 0) *
        P θ := by
  let α := 2 / ((p : ℝ) - 1)
  let D := graphTrialAlphaFormalData α δ base
  let F : ℕ → A := fun j => if 0 < j ∧ j < 2 - 1 then TrialFormalData.liftSlow (f j) else 0
  let W : ℕ → A := fun j => if j < 2 then V j else 0
  have hW₀ : W 0 = fun _ => P := by simpa [W] using hV₀
  have hW₁ : W 1 = 0 := by simpa [W] using hV₁
  have hW₂ : W 2 = 0 := rfl
  have hF₁ : F 1 = 0 := rfl
  have hangle : D.angle (W 0) = fun _ => v := by
    rw [hW₀]
    funext x t
    exact (trialAngleDerivative_apply ((hP t).differentiableAt)).trans (hP t).deriv
  have hD : D.drift 1 0 (fun i => F (i.val + 1)) (D.angle (W 0)) = 0 := by
    rw [hangle]
    exact graphTrialActualFormalData_drift_zero α δ base _ _ _
  have hL : D.slowWave 0 0 (fun i => F (i.val + 1)) (W 0) =
      W 0 * D.slowWave 0 0 (fun i => F (i.val + 1)) 1 := by
    rw [hW₀]
    funext x t
    have hOne := graphTrialActualFormalData_slowWave_zero_const α δ base
      (fun i => F (i.val + 1)) (fun _ => 1) x t
    change _ = P t * D.slowWave 0 0 (fun i => F (i.val + 1)) (fun _ _ => 1) x t
    rw [hOne, mul_one, mul_comm (P t)]
    exact graphTrialActualFormalData_slowWave_zero_const α δ base _ _ _ _
  change D.residualCoeff p F W 2 z θ = _
  rw [D.residualCoeff_two_of_first_corrections_eq_zero p F W hW₁ hF₁ hD hL,
    hW₂, TrialFormalData.angleLinearization, map_zero, map_zero, mul_zero,
    zero_add, zero_add, hW₀]
  change P θ * D.slowWave 0 0 (fun i => F (i.val + 1)) (fun _ _ => 1) z θ = _
  rw [graphTrialActualFormalData_slowWave_zero_const α δ base _ _ _ _, mul_one, mul_comm]

/-- At degree two the physical lower source has (m) joint derivatives
where the reference graph has (m+3) derivatives and its chart denominators
are nonzero. The leading profile contributes only angle derivatives. -/
theorem contDiffAt_graphTrialActual_lowerResidual_two
    {p m : ℕ} {δ : ℝ} {base : ST → ℝ} {f : ℕ → ST → ℝ} {V : ℕ → A}
    {P v : ℝ → ℝ} {z : ST} {θ : ℝ}
    (hP : ∀ t, HasDerivAt P (v t) t) (hPm : ContDiffAt ℝ m P θ)
    (hV₀ : V 0 = fun _ => P) (hV₁ : V 1 = 0)
    (hbase : ContDiffAt ℝ (↑(m + 3) : ℕ∞ω) base z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (fun w : ST × ℝ => base w.1) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (fun w : ST × ℝ => base w.1) (z, 0) ≠ 0) :
    ContDiffAt ℝ m (Function.uncurry
      ((graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
        (fun j => TrialFormalData.liftSlow (f j)) V 2)) (z, θ) := by
  let α := 2 / ((p : ℝ) - 1)
  let ψ : (ST × ℝ) → ℝ := fun w => base w.1
  let C := (graphTrialSlowWaveCoeffs α δ ψ).zeroth
  have hψ : ContDiffAt ℝ ((m : ℕ∞ω) + 1 + 1 + 1) ψ (z, 0) := by
    push_cast at hbase
    exact hbase.comp (z, 0) contDiffAt_fst
  have hC : ContDiffAt ℝ m C (z, 0) :=
    contDiffAt_graphTrialSlowWaveCoeffs_zeroth_finite hψ hs hm
  have hS : Function.uncurry ((graphTrialAlphaFormalData α δ base).lowerResidualCoeff p
      (fun j => TrialFormalData.liftSlow (f j)) V 2) = fun y => C (y.1, 0) * P y.2 :=
    funext fun y => graphTrialActualFormalData_lowerResidualCoeff_two p δ base f V P v
      hP hV₀ hV₁ y.1 y.2
  rw [hS]
  exact (hC.comp (z, θ) (contDiffAt_fst.prodMk contDiffAt_const)).mul
    (hPm.comp (z, θ) contDiffAt_snd)

/-- Uniform joint jet bound for the actual degree-two source on a compact
slow set and a closed angle period. No corrections enter this source. -/
theorem exists_graphTrialActual_lowerResidual_two_bound
    {p m : ℕ} {δ T : ℝ} {base : ST → ℝ} {f : ℕ → ST → ℝ} {V : ℕ → A}
    {P v : ℝ → ℝ} {K : Set ST}
    (hK : IsCompact K) (hP : ∀ t, HasDerivAt P (v t) t) (hPm : ContDiff ℝ m P)
    (hV₀ : V 0 = fun _ => P) (hV₁ : V 1 = 0)
    (hbase : ∀ z ∈ K, ContDiffAt ℝ (↑(m + 3) : ℕ∞ω) base z)
    (hs : ∀ z ∈ K, 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (fun w : ST × ℝ => base w.1) (z, 0) ≠ 0)
    (hm : ∀ z ∈ K, graphTrialMassSq δ (fun w : ST × ℝ => base w.1) (z, 0) ≠ 0) :
    ∃ B ≥ 0, ∀ z ∈ K, ∀ θ ∈ Icc 0 T, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (Function.uncurry
        ((graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
          (fun j => TrialFormalData.liftSlow (f j)) V 2)) (z, θ)‖ ≤ B := by
  let S := Function.uncurry ((graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p (fun j => TrialFormalData.liftSlow (f j)) V 2)
  let J := K ×ˢ Icc 0 T
  have hJ : IsCompact J := hK.prod isCompact_Icc
  have hS (y : ST × ℝ) (hy : y ∈ J) : ContDiffAt ℝ m S y :=
    contDiffAt_graphTrialActual_lowerResidual_two hP hPm.contDiffAt hV₀ hV₁
      (hbase y.1 hy.1) (hs y.1 hy.1) (hm y.1 hy.1)
  have hb (i : Fin (m + 1)) :
      ∃ B ≥ 0, ∀ y ∈ J, ‖iteratedFDeriv ℝ i.val S y‖ ≤ B := by
    have hc : ContinuousOn (fun y => ‖iteratedFDeriv ℝ i.val S y‖) J := by
      intro y hy
      exact ((hS y hy).continuousAt_iteratedFDeriv (by
        exact_mod_cast Nat.le_of_lt_succ i.isLt)).norm.continuousWithinAt
    obtain ⟨B, hB⟩ := (hJ.image_of_continuousOn hc).bddAbove
    exact ⟨max B 0, le_max_right _ _, fun y hy => (hB ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  choose B hB hb using hb
  refine ⟨∑ i, B i, sum_nonneg (fun i _ => hB i), ?_⟩
  intro z hz θ hθ j hj
  exact (hb ⟨j, by omega⟩ (z, θ) ⟨hz, hθ⟩).trans
    (single_le_sum (fun i _ => hB i) (mem_univ _))

/-- A shifted physical chart derivative spends one joint profile derivative.
The zeroth-order part is multiplication by the scalar `-qδrᵢ`. -/
theorem TrialJointJets.graphTrialDegreeCoordinate
    {periods : Set ST} {T B : ℝ} {m : ℕ} {U : A}
    (hB : 0 ≤ B) (hU : TrialJointJets periods T (m + 1) U B)
    (δ : ℝ) (q : ℕ) (i : Fin 4) :
    TrialJointJets periods T m (NLW.graphTrialDegreeCoordinate δ q i U)
      (‖(spacetimeBasisDirection i, (0 : ℝ))‖ * B +
        2 ^ m * ‖-((q : ℝ) * δ * rate i)‖ * B) := by
  let d : ST × ℝ := (spacetimeBasisDirection i, 0)
  let c : ℝ := -((q : ℝ) * δ * rate i)
  let L : A := fun z θ => fderiv ℝ (Function.uncurry U) (z, θ) d
  have hdiff : Differentiable ℝ (Function.uncurry U) := hU.contDiff.differentiable (by simp)
  have he : NLW.graphTrialDegreeCoordinate δ q i U = L + (fun _ _ => c) * U := by
    funext z θ
    have hslice : Differentiable ℝ (fun x => U x θ) :=
      hdiff.comp (differentiable_id.prodMk (differentiable_const _))
    rw [graphTrialDegreeCoordinate_apply δ q i (hslice z)]
    change fderiv ℝ (fun x => U x θ) z (spacetimeBasisDirection i) -
      (q : ℝ) * δ * rate i * U z θ = L z θ + c * U z θ
    rw [TrialJointJets.slow_derivative_eq hdiff]
    simp only [L, d, c, neg_mul, sub_eq_add_neg]
  rw [he]
  exact (hU.directional d).add
    ((TrialJointJets.const c).mul (norm_nonneg c) hB (hU.of_le (Nat.le_succ m)))

/-- The realized angle derivative spends one joint derivative. Its
agreement with differentiation is used only for the given smooth profile. -/
theorem TrialJointJets.trialAngleDerivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {periods : Set E} {T B : ℝ} {m : ℕ} {U : E → ℝ → ℝ}
    (hU : TrialJointJets periods T (m + 1) U B) :
    TrialJointJets periods T m (NLW.trialAngleDerivative U)
      (‖((0 : E), (1 : ℝ))‖ * B) := by
  have hdiff : Differentiable ℝ (Function.uncurry U) := hU.contDiff.differentiable (by simp)
  have he : NLW.trialAngleDerivative U =
      fun x t => fderiv ℝ (Function.uncurry U) (x, t) (0, 1) := by
    funext x t
    have hslice : Differentiable ℝ (U x) :=
      hdiff.comp ((differentiable_const _).prodMk differentiable_id)
    exact (trialAngleDerivative_apply (hslice t)).trans
      (TrialJointJets.angle_derivative_eq hdiff x t)
  rw [he]
  exact hU.directional (0, 1)

section AcousticJetMap

local notation "FirstState" => ST × ℝ × (Fin 4 → ℝ)
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)

private theorem analyticAt_actualVelocity {s : FirstState} (hs : 1 + s.2.2 0 ≠ 0)
    (v : ST) : AnalyticAt ℝ (trialAcousticVelocity v) s := by
  let w : FirstState → Space := fun t => v.2 + v.1 • t.1.2
  let T : FirstState → ℝ := fun t => Real.exp (-(t.1.1 + t.2.1))
  have h_space : AnalyticAt ℝ (fun t : FirstState => t.1.2) s :=
    analyticAt_snd.comp analyticAt_fst
  have h_time : AnalyticAt ℝ (fun t : FirstState => t.1.1) s :=
    analyticAt_fst.comp analyticAt_fst
  have h_value : AnalyticAt ℝ (fun t : FirstState => t.2.1) s :=
    analyticAt_fst.comp analyticAt_snd
  have hw : AnalyticAt ℝ w s := analyticAt_const.add (analyticAt_const.fun_smul h_space)
  have ht : AnalyticAt ℝ T s := (h_time.add h_value).neg.rexp
  have hp (i : Fin 4) : AnalyticAt ℝ (fun t : FirstState => t.2.2 i) s :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_snd)
  have hb (i : Fin 4) : AnalyticAt ℝ (fun t => boxCoordinates (0, w t) i) s :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).analyticAt _).comp (analyticAt_const.prod hw)
  have ht₀ : T s ≠ 0 := Real.exp_ne_zero _
  exact ((analyticAt_const.sub (Finset.analyticAt_fun_sum _ (fun i _ => (hb i).mul (hp i)))).div
    (ht.mul (analyticAt_const.add (hp 0))) (mul_ne_zero ht₀ hs)).prod ((ht.inv ht₀).fun_smul hw)

private theorem analyticAt_actualTrace {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {w : W} {F : ST → W → ℝ} (hF : ∀ v, AnalyticAt ℝ (F v) w) :
    AnalyticAt ℝ (fun y => graphWaveTrace (fun v => F v y)) w :=
  (hF (1, 0)).sub (Finset.analyticAt_fun_sum _ fun i _ =>
    hF (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

private theorem analyticAt_actualMass {s : FirstState} (hs : 1 + s.2.2 0 ≠ 0) :
    AnalyticAt ℝ trialAcousticMassSq s :=
  analyticAt_actualTrace fun v => (analyticAt_fst.comp (analyticAt_actualVelocity hs v)).pow 2

/-- The physical acoustic coefficient is analytic jointly in its chart
position and ordered graph two-jet on the nonsingular region. -/
theorem analyticAt_graphTrialAcousticJetMap_joint (α δ : ℝ) (w : ST × Jet)
    (hs : 1 + w.2.2.1 0 ≠ 0) (hm : trialAcousticMassSq (w.1, w.2.1, w.2.2.1) ≠ 0) :
    AnalyticAt ℝ (fun y : ST × Jet => graphTrialAcousticJetMap α δ y.1 y.2) w := by
  let S : ST × Jet → FirstState := fun y => (y.1, y.2.1, y.2.2.1)
  let Ξ : ST → ST × Jet → FirstState :=
    fun v y => trialAcousticJetDirection (S y) y.2.2.2 v
  have hS : AnalyticAt ℝ S w :=
    analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)))
  have hΞ (v : ST) : AnalyticAt ℝ (Ξ v) w := by
    apply Finset.analyticAt_fun_sum
    intro i _
    have hC := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).analyticAt _).comp
        ((analyticAt_actualVelocity (s := S w) hs v).comp hS)
    have hp : AnalyticAt ℝ (fun y => (S y).2.2 i) w :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt _).comp
        (analyticAt_snd.comp (analyticAt_snd.comp hS))
    have hK : AnalyticAt ℝ (fun y : ST × Jet => y.2.2.2 i) w :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) i).analyticAt _).comp
        (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
    exact hC.fun_smul (analyticAt_const.prod (hp.prod hK))
  have hM := analyticAt_actualMass (s := S w) hs
  have hMs := hM.comp hS
  have hEval {L : ST × Jet → FirstState →L[ℝ] ℝ} {V : ST × Jet → FirstState}
      (hL : AnalyticAt ℝ L w) (hV : AnalyticAt ℝ V w) :
      AnalyticAt ℝ (fun y => L y (V y)) w :=
    (((ContinuousLinearMap.apply ℝ ℝ (E' := FirstState)).analyticAt_bilinear _).comp₂ hV hL)
  have hAcc (v : ST) := hEval
    ((analyticAt_fst.comp (analyticAt_actualVelocity (s := S w) hs v)).fderiv.comp hS) (hΞ v)
  have hLog (v : ST) := (analyticAt_fst.comp
      ((analyticAt_actualVelocity (s := S w) hs v).comp hS)).mul
    ((hEval (hM.fderiv.comp hS) (hΞ v)).div hMs hm)
  exact (((analyticAt_actualTrace hAcc).add
    (analyticAt_const.mul (analyticAt_actualTrace hLog))).div hMs hm).add analyticAt_const

/-- The joint map giving the normalized physical drift from the chart
position and the first graph jet. -/
@[expose] noncomputable def graphTrialDriftJetMap (i : Fin 4) (s : FirstState) : ℝ :=
  graphWaveTrace (fun v => (trialAcousticVelocity v s).1 *
    boxCoordinates (trialAcousticVelocity v s) i) / trialAcousticMassSq s

/-- The drift coefficient is analytic in the chart position and first jet
where its chart denominators are nonzero. -/
theorem analyticAt_graphTrialDriftJetMap (i : Fin 4) (s : FirstState)
    (hs : 1 + s.2.2 0 ≠ 0) (hm : trialAcousticMassSq s ≠ 0) :
    AnalyticAt ℝ (graphTrialDriftJetMap i) s := by
  have hv (v : ST) := analyticAt_actualVelocity (s := s) hs v
  have hc (v : ST) := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
    boxCoordinates.toContinuousLinearMap).analyticAt _).comp (hv v)
  exact (analyticAt_actualTrace fun v => (analyticAt_fst.comp (hv v)).mul (hc v)).div
    (analyticAt_actualMass hs) hm

private theorem contDiffAt_trialDegreeField_const {m q : ℕ} {u : ST → ℝ}
    {z : ST} (δ r : ℝ) (v : ST) (hu : ContDiffAt ℝ (↑(m + 1) : ℕ∞ω) u z) :
    ContDiffAt ℝ m (trialDegreeField δ r (fun _ => v) q u) z := by
  have hd : ContDiffAt ℝ m (fderiv ℝ u) z := hu.fderiv_right (by
    exact_mod_cast (le_rfl : m + 1 ≤ m + 1))
  have h₀ : ContDiffAt ℝ m u z := hu.of_le (by exact_mod_cast Nat.le_succ m)
  exact (hd.clm_apply contDiffAt_const).sub (contDiffAt_const.mul h₀)

/-- Forming the ordered coefficient jet in the physical chart consumes two
slow derivatives, independently of the coefficient's scale degree. -/
theorem contDiffAt_graphTrialDegreeJet {m q : ℕ} {u : ST → ℝ} {z : ST}
    (δ : ℝ) (hu : ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) u z) :
    ContDiffAt ℝ m (trialDegreeJet δ rate trialChartDirection q u) z := by
  have hU : ContDiffAt ℝ m u z := hu.of_le (by exact_mod_cast (show m ≤ m + 2 by omega))
  have h₁ (i : Fin 4) : ContDiffAt ℝ (↑(m + 1) : ℕ∞ω)
      (trialDegreeField δ (rate i) (trialChartDirection i) q u) z :=
    contDiffAt_trialDegreeField_const δ (rate i) _ hu
  exact hU.prodMk ((contDiffAt_pi.mpr fun i => (h₁ i).of_le
    (by exact_mod_cast Nat.le_succ m)).prodMk
      (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        contDiffAt_trialDegreeField_const δ (rate i) _ (h₁ j)))

/-- A finite array of shifted graph jets assembled at an independent scale. -/
@[expose] noncomputable def graphTrialAcousticJetPath (δ : ℝ) (N : ℕ)
    (u : ℕ → ST → ℝ) (z : ST) (H : ℝ) : Jet :=
  ∑ i : Fin (N + 1), H ^ (i : ℕ) • trialDegreeJet δ rate trialChartDirection i (u i) z

/-- The actual physical lifted two-jet is the polynomial assembled from the
ordered, degree-shifted two-jets of its graph coefficients. -/
theorem graphTrialAcousticJetPath_eq_clockJet (δ : ℝ) (N : ℕ) (u : ℕ → ST → ℝ)
    (z : ST) (H : ℝ) (hu : ∀ i ≤ N, ContDiffAt ℝ 2 (u i) z) :
    graphTrialAcousticJetPath δ N u z H =
      trialClockJet δ rate trialChartDirection (trialGraphPolynomial N u) (z, H) := by
  rw [graphTrialAcousticJetPath, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => H ^ j • trialDegreeJet δ rate trialChartDirection j (u j) z)]
  exact (trialClockJet_polynomial δ rate trialChartDirection N u z H hu
    (fun _ => differentiableAt_const _)).symm

/-- Taylor coefficients of the physical acoustic jet map retain all slow
orders beyond the two derivatives used to form each graph jet. This is
uniform in the degree of scale Taylor extraction. -/
theorem contDiffAt_trialTaylorCoeff_graphTrialAcousticJetPath
    {m k N : ℕ} {u : ℕ → ST → ℝ} {z : ST} (α δ : ℝ)
    (hu : ∀ i ≤ N, ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) (u i) z)
    (hs : 1 + (graphTrialAcousticJetPath δ N u z 0).2.1 0 ≠ 0)
    (hm : trialAcousticMassSq
      (z, (graphTrialAcousticJetPath δ N u z 0).1, (graphTrialAcousticJetPath δ N u z 0).2.1) ≠ 0) :
    ContDiffAt ℝ m (fun x => trialTaylorCoeff (fun H =>
      graphTrialAcousticJetMap α δ x (graphTrialAcousticJetPath δ N u x H)) k) z := by
  let F := ST × (Fin (N + 1) → Jet)
  let v : ST → F := fun x => (x, fun i => trialDegreeJet δ rate trialChartDirection i (u i) x)
  let w : F × ℝ → ST × Jet := fun y => (y.1.1, ∑ i : Fin (N + 1), y.2 ^ (i : ℕ) • y.1.2 i)
  let g : F × ℝ → ℝ := fun y => graphTrialAcousticJetMap α δ (w y).1 (w y).2
  have hv : ContDiffAt ℝ m v z := contDiffAt_id.prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_graphTrialDegreeJet δ (hu i (by omega)))
  have hwi (i : Fin (N + 1)) : AnalyticAt ℝ (fun y : F × ℝ => y.1.2 i) (v z, 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => Jet) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hw : AnalyticAt ℝ w (v z, 0) :=
    (analyticAt_fst.comp analyticAt_fst).prod (Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_snd.pow i.val).fun_smul (hwi i))
  have hg : AnalyticAt ℝ g (v z, 0) :=
    (analyticAt_graphTrialAcousticJetMap_joint α δ (w (v z, 0)) hs hm).comp hw
  exact contDiffAt_trialTaylorCoeff_comp hg.contDiffAt hv

local notation "Point" => ST × ℝ

private theorem actual_spacetime_sum_basis (v : ST) :
    ∑ i : Fin 4, boxCoordinates v i • spacetimeBasisDirection i = v := by
  apply boxCoordinates.injective
  rw [map_sum]
  simp only [map_smul, boxCoordinates_spacetimeBasisDirection]
  ext j
  simp [Pi.single_apply]

/-- The value and first lifted chart derivatives sufficient to evaluate the
inverse Cartesian velocity, mass square, and drift. -/
@[expose] noncomputable def graphTrialActualFirstState (δ : ℝ) (ψ : Point → ℝ)
    (w : Point) : FirstState :=
  (w.1, ψ w, fun i => acousticFieldDeriv (graphTrialBasis δ i) ψ w)

private theorem graphTrialActualFirstState_velocity (δ : ℝ) (ψ : Point → ℝ)
    (w : Point) (v : ST) :
    trialAcousticVelocity v (graphTrialActualFirstState δ ψ w) = (graphTrialVector δ ψ v w).1 := by
  let L : ST →L[ℝ] Point := (ContinuousLinearMap.id ℝ ST).prod
    ((-δ * w.2) • ContinuousLinearMap.fst ℝ ℝ Space)
  have hL (v : ST) : L v = (v, -δ * v.1 * w.2) := by
    change (v, (-δ * w.2) * v.1) = _
    congr 1
    ring
  have he (v : ST) : fderiv ℝ ψ w (L v) =
      ∑ i, boxCoordinates v i * acousticFieldDeriv (graphTrialBasis δ i) ψ w := by
    conv_lhs => rw [← actual_spacetime_sum_basis v]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [hL]
    rfl
  let y := v.2 + v.1 • w.1.2
  have hy := he (0, y)
  rw [hL] at hy
  change fderiv ℝ ψ w ((0, y), -δ * 0 * w.2) = _ at hy
  rw [mul_zero, zero_mul] at hy
  unfold trialAcousticVelocity graphTrialActualFirstState graphTrialVector
  dsimp only
  rw [← show _ = _ from hy, graphTrialBasis, spacetimeBasisDirection_zero]

/-- The physical drift coefficient is computed by the first jet map. -/
theorem graphTrialLiftedDriftCoeff_eq_actualJetMap (δ : ℝ) (ψ : Point → ℝ)
    (i : Fin 4) (w : Point) :
    graphTrialLiftedDriftCoeff δ ψ i w =
      graphTrialDriftJetMap i (graphTrialActualFirstState δ ψ w) := by
  simp only [graphTrialLiftedDriftCoeff, graphTrialDriftJetMap,
    trialAcousticMassSq, graphTrialMassSq, graphTrialActualFirstState_velocity]

/-- The scale polynomial of the first graph jet agrees with the physical
first graph jet of the polynomial graph. -/
theorem graphTrialActualFirstState_polynomial (δ : ℝ) (N : ℕ)
    (u : ℕ → ST → ℝ) (z : ST) (H : ℝ)
    (hu : ∀ j ≤ N, DifferentiableAt ℝ (u j) z) :
    graphTrialActualFirstState δ (trialGraphPolynomial N u) (z, H) =
      (z, ∑ j : Fin (N + 1), H ^ (j : ℕ) •
        (u j z, fun i => trialDegreeField δ (rate i) (trialChartDirection i) j (u j) z)) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [graphTrialActualFirstState, trialGraphPolynomial, Prod.fst_sum, Prod.smul_fst,
      smul_eq_mul]
    exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => H ^ j * u j z) (N + 1)).symm
  · funext i
    simp only [graphTrialActualFirstState, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, graphTrialBasis]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => H ^ j *
      trialDegreeField δ (rate i) (trialChartDirection i) j (u j) z)]
    exact acousticFieldDeriv_trialClockField_polynomial δ (rate i)
      (trialChartDirection i) N u (z, H) hu

/-- Taylor coefficients of the actual normalized drift require only one
extra slow derivative of each graph coefficient, at every scale degree. -/
theorem contDiffAt_trialTaylorCoeff_graphTrialLiftedDrift
    {m k N : ℕ} {u : ℕ → ST → ℝ} {z : ST} (δ : ℝ) (i : Fin 4)
    (hu : ∀ j ≤ N, ContDiffAt ℝ (↑(m + 1) : ℕ∞ω) (u j) z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (trialGraphPolynomial N u) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (trialGraphPolynomial N u) (z, 0) ≠ 0) :
    ContDiffAt ℝ m (fun x => trialTaylorCoeff
      (fun H => graphTrialLiftedDriftCoeff δ (trialGraphPolynomial N u) i (x, H)) k) z := by
  let F := ST × (Fin (N + 1) → ℝ × (Fin 4 → ℝ))
  let v : ST → F := fun x => (x, fun j =>
    (u j x, fun l => trialDegreeField δ (rate l) (trialChartDirection l) j (u j) x))
  let w : F × ℝ → FirstState := fun y => (y.1.1, ∑ j : Fin (N + 1), y.2 ^ (j : ℕ) • y.1.2 j)
  let g : F × ℝ → ℝ := graphTrialDriftJetMap i ∘ w
  have hv : ContDiffAt ℝ m v z := by
    refine contDiffAt_id.prodMk (contDiffAt_pi.mpr fun j => ?_)
    exact ((hu j (by omega)).of_le (by exact_mod_cast Nat.le_succ m)).prodMk
      (contDiffAt_pi.mpr fun l => contDiffAt_trialDegreeField_const δ (rate l) _ (hu j (by omega)))
  have hwj (j : Fin (N + 1)) : AnalyticAt ℝ (fun y : F × ℝ => y.1.2 j) (v z, 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ × (Fin 4 → ℝ)) j).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hw : AnalyticAt ℝ w (v z, 0) :=
    (analyticAt_fst.comp analyticAt_fst).prod (Finset.analyticAt_fun_sum _ fun j _ =>
      (analyticAt_snd.pow j.val).fun_smul (hwj j))
  have hEq {x : ST} (hx : ∀ j ≤ N, DifferentiableAt ℝ (u j) x) (H : ℝ) :
      graphTrialActualFirstState δ (trialGraphPolynomial N u) (x, H) = w (v x, H) :=
    graphTrialActualFirstState_polynomial δ N u x H hx
  have h₀ := hEq (fun j hj => (hu j hj).differentiableAt (by simp)) 0
  have hs' : 1 + (w (v z, 0)).2.2 0 ≠ 0 := by
    rw [← h₀]
    simpa only [graphTrialActualFirstState, graphTrialBasis, spacetimeBasisDirection_zero, mul_one] using hs
  have hm' : trialAcousticMassSq (w (v z, 0)) ≠ 0 := by
    rw [← h₀]
    simpa only [trialAcousticMassSq, graphTrialActualFirstState_velocity, graphTrialMassSq] using hm
  have hg : AnalyticAt ℝ g (v z, 0) := (analyticAt_graphTrialDriftJetMap i _ hs' hm').comp hw
  refine (contDiffAt_trialTaylorCoeff_comp (k := k) hg.contDiffAt hv).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ x in 𝓝 z, ∀ j : Fin (N + 1), ContDiffAt ℝ (↑(m + 1) : ℕ∞ω) (u j) x :=
    Filter.eventually_all.mpr fun j => (hu j (by omega)).eventually (by simp)
  filter_upwards [hnear] with x hx
  apply congrArg (fun a => trialTaylorCoeff a k)
  funext H
  rw [graphTrialLiftedDriftCoeff_eq_actualJetMap, hEq (fun j hj =>
    (hx ⟨j, by omega⟩).differentiableAt (by simp))]
  rfl

local notation "SecondState" => FirstState × (Fin 4 → Fin 4 → ℝ)
local notation "ThirdState" => SecondState × (Fin 4 → Fin 4 → Fin 4 → ℝ)

/-- The regular amplitude as a function of the first graph state. -/
@[expose] noncomputable def actualWaveAmplitude (α δ : ℝ) (s : FirstState) : ℝ :=
  Real.exp (α * (Real.log (trialAcousticMassSq s) / 2 + δ * s.1.1))

/-- The Cartesian direction acting on the first graph state. -/
@[expose] noncomputable def actualDirection₁ (v : ST) (s : SecondState) : FirstState :=
  trialAcousticJetDirection s.1 s.2 v

/-- The Cartesian direction acting on the first and second lifted graph derivatives. -/
@[expose] noncomputable def actualDirection₂ (v : ST) (s : ThirdState) : SecondState :=
  (actualDirection₁ v s.1,
    fun j k => ∑ i, boxCoordinates (trialAcousticVelocity v s.1.1) i * s.2 i j k)

/-- A chart coordinate of the inverse Cartesian direction. -/
@[expose] noncomputable def actualWaveCoord (v : ST) (i : Fin 4) (s : FirstState) : ℝ :=
  boxCoordinates (trialAcousticVelocity v s) i

/-- The first Cartesian derivative of the amplitude as a function of the second graph state. -/
@[expose] noncomputable def actualWaveDAmplitude (α δ : ℝ) (v : ST) (s : SecondState) : ℝ :=
  fderiv ℝ (actualWaveAmplitude α δ) s.1 (actualDirection₁ v s)

/-- The normalized principal wave coefficient as a function of the position
and the first graph jet. -/
@[expose] noncomputable def graphTrialWavePrincipalJetMap (α δ : ℝ) (i j : Fin 4)
    (s : FirstState) : ℝ :=
  graphWaveTrace (fun v => actualWaveAmplitude α δ s * actualWaveCoord v j s *
    actualWaveCoord v i s) / (trialAcousticMassSq s * actualWaveAmplitude α δ s)

/-- The normalized first-order wave coefficient as a function of the
position and the ordered graph two-jet. -/
@[expose] noncomputable def graphTrialWaveFirstJetMap (α δ : ℝ) (i : Fin 4)
    (s : SecondState) : ℝ :=
  graphWaveTrace (fun v => actualWaveAmplitude α δ s.1 *
      fderiv ℝ (actualWaveCoord v i) s.1 (actualDirection₁ v s) +
    2 * actualWaveDAmplitude α δ v s * actualWaveCoord v i s.1) /
      (trialAcousticMassSq s.1 * actualWaveAmplitude α δ s.1)

/-- The normalized zeroth-order wave coefficient uses the ordered third jet
through the second Cartesian derivative of its amplitude. -/
@[expose] noncomputable def graphTrialWaveZerothJetMap (α δ : ℝ) (s : ThirdState) : ℝ :=
  graphWaveTrace (fun v => fderiv ℝ (actualWaveDAmplitude α δ v) s.1 (actualDirection₂ v s)) /
    (trialAcousticMassSq s.1.1 * actualWaveAmplitude α δ s.1.1)

private theorem contDiffAt_actualWaveAmplitude (α δ : ℝ) (s : FirstState)
    (hs : 1 + s.2.2 0 ≠ 0) (hm : trialAcousticMassSq s ≠ 0) :
    ContDiffAt ℝ ∞ (actualWaveAmplitude α δ) s := by
  have hMass : ContDiffAt ℝ ∞ trialAcousticMassSq s :=
    (analyticAt_actualMass hs).contDiffAt
  have ht : ContDiffAt ℝ ∞ (fun t : FirstState => t.1.1) s :=
    contDiffAt_fst.comp s contDiffAt_fst
  exact (contDiffAt_const.mul (((hMass.log hm).div_const _).add
    (contDiffAt_const.mul ht))).exp

private theorem analyticAt_actualWaveCoord (v : ST) (i : Fin 4) (s : FirstState)
    (hs : 1 + s.2.2 0 ≠ 0) :
    AnalyticAt ℝ (actualWaveCoord v i) s :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).analyticAt _).comp (analyticAt_actualVelocity hs v)

private theorem analyticAt_actualDirection₁ (v : ST) (s : SecondState)
    (hs : 1 + s.1.2.2 0 ≠ 0) :
    AnalyticAt ℝ (actualDirection₁ v) s := by
  unfold actualDirection₁ trialAcousticJetDirection
  apply Finset.analyticAt_fun_sum
  intro i _
  have hp : AnalyticAt ℝ (fun t : SecondState => t.1.2.2 i) s :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt _).comp
      (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
  have hK : AnalyticAt ℝ (fun t : SecondState => t.2 i) s :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) i).analyticAt _).comp
      analyticAt_snd
  exact ((analyticAt_actualWaveCoord v i s.1 hs).comp analyticAt_fst).fun_smul
    (analyticAt_const.prod (hp.prod hK))

private theorem analyticAt_actualDirection₂ (v : ST) (s : ThirdState)
    (hs : 1 + s.1.1.2.2 0 ≠ 0) :
    AnalyticAt ℝ (actualDirection₂ v) s := by
  refine ((analyticAt_actualDirection₁ v s.1 hs).comp analyticAt_fst).prod ?_
  apply analyticAt_pi_iff.mpr
  intro j
  apply analyticAt_pi_iff.mpr
  intro k
  apply Finset.analyticAt_fun_sum
  intro i _
  have hpos : AnalyticAt ℝ (fun y : ThirdState => y.1.1) s :=
    analyticAt_fst.comp analyticAt_fst
  have h₁ : AnalyticAt ℝ (fun y : ThirdState => actualWaveCoord v i y.1.1) s :=
    (analyticAt_actualWaveCoord v i s.1.1 hs).comp
      (f := fun y : ThirdState => y.1.1) hpos
  have h₂ : AnalyticAt ℝ (fun y : ThirdState => y.2 i j k) s := by
    let p : (Fin 4 → Fin 4 → Fin 4 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → Fin 4 → ℝ) i))
    exact (p.analyticAt _).comp analyticAt_snd
  exact h₁.mul h₂

private theorem contDiffAt_actualTrace {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {w : W} {F : ST → W → ℝ} (hF : ∀ v, ContDiffAt ℝ ∞ (F v) w) :
    ContDiffAt ℝ ∞ (fun y => graphWaveTrace (fun v => F v y)) w :=
  (hF (1, 0)).sub (ContDiffAt.sum fun i _ =>
    hF (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

private theorem contDiffAt_actualWaveDAmplitude (α δ : ℝ) (v : ST) (s : SecondState)
    (hs : 1 + s.1.2.2 0 ≠ 0) (hm : trialAcousticMassSq s.1 ≠ 0) :
    ContDiffAt ℝ ∞ (actualWaveDAmplitude α δ v) s :=
  (((contDiffAt_actualWaveAmplitude α δ s.1 hs hm).fderiv_right (by simp)).comp
    s contDiffAt_fst).clm_apply (analyticAt_actualDirection₁ v s hs).contDiffAt

/-- Smoothness of the principal coefficient on the physical first jet. -/
theorem contDiffAt_graphTrialWavePrincipalJetMap (α δ : ℝ) (i j : Fin 4) (s : FirstState)
    (hs : 1 + s.2.2 0 ≠ 0) (hm : trialAcousticMassSq s ≠ 0) :
    ContDiffAt ℝ ∞ (graphTrialWavePrincipalJetMap α δ i j) s := by
  have ha := contDiffAt_actualWaveAmplitude α δ s hs hm
  have hb (v : ST) (l : Fin 4) : ContDiffAt ℝ ∞ (actualWaveCoord v l) s :=
    (analyticAt_actualWaveCoord v l s hs).contDiffAt
  exact (contDiffAt_actualTrace fun v => (ha.mul (hb v j)).mul (hb v i)).div
    (((analyticAt_actualMass hs).contDiffAt).mul ha) (mul_ne_zero hm (Real.exp_ne_zero _))

/-- Smoothness of the first-order coefficient on the physical two-jet. -/
theorem contDiffAt_graphTrialWaveFirstJetMap (α δ : ℝ) (i : Fin 4) (s : SecondState)
    (hs : 1 + s.1.2.2 0 ≠ 0) (hm : trialAcousticMassSq s.1 ≠ 0) :
    ContDiffAt ℝ ∞ (graphTrialWaveFirstJetMap α δ i) s := by
  have ha := (contDiffAt_actualWaveAmplitude α δ s.1 hs hm).comp s contDiffAt_fst
  have hb (v : ST) : ContDiffAt ℝ ∞ (actualWaveCoord v i) s.1 :=
    (analyticAt_actualWaveCoord v i s.1 hs).contDiffAt
  have hd (v : ST) := (((hb v).fderiv_right (m := ∞) (by simp)).comp s contDiffAt_fst).clm_apply
    (analyticAt_actualDirection₁ v s hs).contDiffAt
  have hda := fun v => contDiffAt_actualWaveDAmplitude α δ v s hs hm
  exact (contDiffAt_actualTrace fun v => (ha.mul (hd v)).add
    ((contDiffAt_const.mul (hda v)).mul ((hb v).comp s contDiffAt_fst))).div
    ((((analyticAt_actualMass hs).contDiffAt).comp s contDiffAt_fst).mul ha)
    (mul_ne_zero hm (Real.exp_ne_zero _))

/-- Smoothness of the zeroth-order coefficient on the physical third jet. -/
theorem contDiffAt_graphTrialWaveZerothJetMap (α δ : ℝ) (s : ThirdState)
    (hs : 1 + s.1.1.2.2 0 ≠ 0) (hm : trialAcousticMassSq s.1.1 ≠ 0) :
    ContDiffAt ℝ ∞ (graphTrialWaveZerothJetMap α δ) s := by
  have hp : ContDiffAt ℝ ∞ (fun y : ThirdState => y.1.1) s :=
    contDiffAt_fst.comp s contDiffAt_fst
  have ha := (contDiffAt_actualWaveAmplitude α δ s.1.1 hs hm).comp s hp
  have hmass : ContDiffAt ℝ ∞ trialAcousticMassSq s.1.1 :=
    (analyticAt_actualMass hs).contDiffAt
  have hd (v : ST) :=
    ((((contDiffAt_actualWaveDAmplitude α δ v s.1 hs hm).fderiv_right (m := ∞)
      (by simp)).comp s contDiffAt_fst).clm_apply (analyticAt_actualDirection₂ v s hs).contDiffAt)
  have hden : ContDiffAt ℝ ∞ (fun y : ThirdState =>
      trialAcousticMassSq y.1.1 * actualWaveAmplitude α δ y.1.1) s :=
    (hmass.comp (f := fun y : ThirdState => y.1.1) s hp).mul ha
  exact (contDiffAt_actualTrace hd).div hden (mul_ne_zero hm (Real.exp_ne_zero _))

/-- The first graph state with the ordered lifted Hessian adjoined. -/
@[expose] noncomputable def graphTrialActualSecondState (δ : ℝ) (ψ : Point → ℝ)
    (w : Point) : SecondState :=
  (graphTrialActualFirstState δ ψ w,
    fun i j => acousticFieldDeriv (graphTrialBasis δ i)
      (acousticFieldDeriv (graphTrialBasis δ j) ψ) w)

/-- The second graph state with the ordered lifted third derivative adjoined. -/
@[expose] noncomputable def graphTrialActualThirdState (δ : ℝ) (ψ : Point → ℝ)
    (w : Point) : ThirdState :=
  (graphTrialActualSecondState δ ψ w,
    fun i j k => acousticFieldDeriv (graphTrialBasis δ i)
      (acousticFieldDeriv (graphTrialBasis δ j) (acousticFieldDeriv (graphTrialBasis δ k) ψ)) w)

private theorem actual_state_mass (δ : ℝ) (ψ : Point → ℝ) (w : Point) :
    trialAcousticMassSq (graphTrialActualFirstState δ ψ w) = graphTrialMassSq δ ψ w := by
  simp only [trialAcousticMassSq, graphTrialMassSq, graphTrialActualFirstState_velocity]

private theorem actual_state_slope (δ : ℝ) (ψ : Point → ℝ) (w : Point) :
    (graphTrialActualFirstState δ ψ w).2.2 0 =
      acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ w := by
  simp only [graphTrialActualFirstState, graphTrialBasis, spacetimeBasisDirection_zero]

private theorem actual_state_amplitude (α δ : ℝ) (ψ : Point → ℝ) :
    actualWaveAmplitude α δ ∘ graphTrialActualFirstState δ ψ =
      graphTrialRegularAmplitude α δ ψ := by
  funext w
  simp only [Function.comp_apply, actualWaveAmplitude, graphTrialRegularAmplitude, actual_state_mass]
  rfl

private theorem actual_state_coordinate (δ : ℝ) (ψ : Point → ℝ) (v : ST) (i : Fin 4) :
    actualWaveCoord v i ∘ graphTrialActualFirstState δ ψ =
      fun w => boxCoordinates (graphTrialVector δ ψ v w).1 i := by
  funext w
  simp only [Function.comp_apply, actualWaveCoord, graphTrialActualFirstState_velocity]

private theorem contDiffAt_liftedBasis {δ : ℝ} {w : Point} {n : ℕ∞ω} (i : Fin 4) :
    ContDiffAt ℝ n (graphTrialBasis δ i) w :=
  contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_snd)

private theorem contDiffAt_actualField_finite {X : Point → Point} {U : Point → ℝ}
    {w : Point} {n : ℕ∞ω}
    (hX : ContDiffAt ℝ n X w) (hU : ContDiffAt ℝ (n + 1) U w) :
    ContDiffAt ℝ n (acousticFieldDeriv X U) w :=
  (hU.fderiv_right le_rfl).clm_apply hX

private theorem contDiffAt_actualFirstState {δ : ℝ} {ψ : Point → ℝ} {w : Point}
    {n : ℕ∞ω} (hψ : ContDiffAt ℝ (n + 1) ψ w) :
    ContDiffAt ℝ n (graphTrialActualFirstState δ ψ) w :=
  contDiffAt_fst.prodMk ((hψ.of_le le_self_add).prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_actualField_finite (contDiffAt_liftedBasis i) hψ))

private theorem contDiffAt_actualSecondState {δ : ℝ} {ψ : Point → ℝ} {w : Point}
    {n : ℕ∞ω} (hψ : ContDiffAt ℝ (n + 1 + 1) ψ w) :
    ContDiffAt ℝ n (graphTrialActualSecondState δ ψ) w :=
  (contDiffAt_actualFirstState (hψ.of_le le_self_add)).prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      contDiffAt_actualField_finite (contDiffAt_liftedBasis i)
        (contDiffAt_actualField_finite (contDiffAt_liftedBasis j) hψ))

private theorem actualFirstState_fderiv {δ : ℝ} {ψ : Point → ℝ} {w : Point}
    (hψ : ContDiffAt ℝ 2 ψ w) (v : ST) :
    fderiv ℝ (graphTrialActualFirstState δ ψ) w (graphTrialVector δ ψ v w) =
      actualDirection₁ v (graphTrialActualSecondState δ ψ w) := by
  let d := graphTrialBasis δ
  let p := fun i => acousticFieldDeriv (d i) ψ
  have hp (i : Fin 4) : DifferentiableAt ℝ (p i) w :=
    (contDiffAt_actualField_finite (n := 1) (contDiffAt_liftedBasis i) hψ).differentiableAt_one
  have hstate := hasFDerivAt_fst.prodMk
    ((hψ.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hasFDerivAt_pi.mpr fun i => (hp i).hasFDerivAt))
  change fderiv ℝ (fun q => (q.1, ψ q, fun i => p i q)) w _ = _
  rw [hstate.fderiv]
  let X := graphTrialVector δ ψ v
  change ((X w).1, acousticFieldDeriv X ψ w, fun j => acousticFieldDeriv X (p j) w) = _
  unfold actualDirection₁ trialAcousticJetDirection
  simp only [graphTrialActualSecondState, graphTrialActualFirstState_velocity]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sum, Prod.smul_fst]
    exact (actual_spacetime_sum_basis _).symm
  · simp only [Prod.snd_sum, Prod.smul_snd, Prod.fst_sum, Prod.smul_fst, smul_eq_mul,
      graphTrialActualFirstState]
    exact acousticFieldDeriv_graphTrialVector δ ψ ψ v w
  · funext j
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact acousticFieldDeriv_graphTrialVector δ ψ (p j) v w

private theorem actualSecondState_fderiv {δ : ℝ} {ψ : Point → ℝ} {w : Point}
    (hψ : ContDiffAt ℝ 3 ψ w) (v : ST) :
    fderiv ℝ (graphTrialActualSecondState δ ψ) w (graphTrialVector δ ψ v w) =
      actualDirection₂ v (graphTrialActualThirdState δ ψ w) := by
  let d := graphTrialBasis δ
  let p := fun j k => acousticFieldDeriv (d j) (acousticFieldDeriv (d k) ψ)
  have hp (j k : Fin 4) : DifferentiableAt ℝ (p j k) w :=
    (contDiffAt_actualField_finite (n := 1) (contDiffAt_liftedBasis j)
      (contDiffAt_actualField_finite (n := 2) (contDiffAt_liftedBasis k) hψ)).differentiableAt_one
  have hs := (contDiffAt_actualFirstState (δ := δ) (n := 1)
    (hψ.of_le (by norm_num))).differentiableAt_one
  have hstate := hs.hasFDerivAt.prodMk
    (hasFDerivAt_pi.mpr fun j => hasFDerivAt_pi.mpr fun k => (hp j k).hasFDerivAt)
  change fderiv ℝ (fun q => (graphTrialActualFirstState δ ψ q, fun j k => p j k q)) w _ = _
  rw [hstate.fderiv]
  refine Prod.ext (actualFirstState_fderiv (hψ.of_le (by norm_num)) v) ?_
  funext j k
  change acousticFieldDeriv (graphTrialVector δ ψ v) (p j k) w =
    ∑ i, boxCoordinates (trialAcousticVelocity v (graphTrialActualFirstState δ ψ w)) i *
      acousticFieldDeriv (graphTrialBasis δ i) (p j k) w
  rw [graphTrialActualFirstState_velocity]
  exact acousticFieldDeriv_graphTrialVector δ ψ (p j k) v w

/-- The principal coefficient is the advertised explicit first-jet map. -/
theorem graphTrialSlowWave_principal_eq_actualJetMap
    (α δ : ℝ) (ψ : Point → ℝ) (w : Point) (i j : Fin 4) :
    (graphTrialSlowWaveCoeffs α δ ψ).principal w i j =
      graphTrialWavePrincipalJetMap α δ i j (graphTrialActualFirstState δ ψ w) := by
  have ha := congrFun (actual_state_amplitude α δ ψ) w
  have hb (v : ST) (l : Fin 4) := congrFun (actual_state_coordinate δ ψ v l) w
  simp only [graphTrialSlowWaveCoeffs, graphTrialWavePrincipalJetMap, actual_state_mass,
    ← ha, ← hb, Function.comp_apply]

private theorem actual_wave_first_derivative {δ : ℝ} {ψ : Point → ℝ} {w : Point}
    (hψ : ContDiffAt ℝ 2 ψ w) (v : ST) {G : FirstState → ℝ}
    (hG : DifferentiableAt ℝ G (graphTrialActualFirstState δ ψ w)) :
    acousticFieldDeriv (graphTrialVector δ ψ v) (G ∘ graphTrialActualFirstState δ ψ) w =
      fderiv ℝ G (graphTrialActualFirstState δ ψ w)
        (actualDirection₁ v (graphTrialActualSecondState δ ψ w)) := by
  rw [acousticFieldDeriv, fderiv_comp w hG
    (contDiffAt_actualFirstState (n := 1) hψ).differentiableAt_one,
    ContinuousLinearMap.comp_apply, actualFirstState_fderiv hψ]

private theorem actual_wave_dAmplitude {α δ : ℝ} {ψ : Point → ℝ} {w : Point}
    (hψ : ContDiffAt ℝ 2 ψ w)
    (hs : 1 + (graphTrialActualFirstState δ ψ w).2.2 0 ≠ 0)
    (hm : trialAcousticMassSq (graphTrialActualFirstState δ ψ w) ≠ 0) (v : ST) :
    acousticFieldDeriv (graphTrialVector δ ψ v) (graphTrialRegularAmplitude α δ ψ) w =
      actualWaveDAmplitude α δ v (graphTrialActualSecondState δ ψ w) := by
  rw [← actual_state_amplitude]
  exact actual_wave_first_derivative hψ v
    ((contDiffAt_actualWaveAmplitude α δ _ hs hm).differentiableAt (by simp))

/-- The first-order coefficient is the explicit two-jet map wherever the
physical chart is nonsingular. -/
theorem graphTrialSlowWave_first_eq_actualJetMap
    (α δ : ℝ) {ψ : Point → ℝ} {w : Point} (i : Fin 4)
    (hψ : ContDiffAt ℝ 2 ψ w)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ w ≠ 0)
    (hm : graphTrialMassSq δ ψ w ≠ 0) :
    (graphTrialSlowWaveCoeffs α δ ψ).first w i =
      graphTrialWaveFirstJetMap α δ i (graphTrialActualSecondState δ ψ w) := by
  have hs' := hs
  rw [← actual_state_slope] at hs'
  have hm' := hm
  rw [← actual_state_mass] at hm'
  have ha := congrFun (actual_state_amplitude α δ ψ) w
  have hb (v : ST) := congrFun (actual_state_coordinate δ ψ v i) w
  have hdb (v : ST) :
      acousticFieldDeriv (graphTrialVector δ ψ v)
        (fun y => boxCoordinates (graphTrialVector δ ψ v y).1 i) w =
      fderiv ℝ (actualWaveCoord v i) (graphTrialActualFirstState δ ψ w)
        (actualDirection₁ v (graphTrialActualSecondState δ ψ w)) := by
    rw [← actual_state_coordinate]
    exact actual_wave_first_derivative hψ v (analyticAt_actualWaveCoord v i _ hs').differentiableAt
  simp only [graphTrialSlowWaveCoeffs, graphTrialWaveFirstJetMap, graphTrialActualSecondState,
    actual_state_mass, ← ha, ← hb, hdb, actual_wave_dAmplitude hψ hs' hm', Function.comp_apply]

/-- The zeroth-order coefficient is the explicit third-jet map wherever the
physical chart is nonsingular. -/
theorem graphTrialSlowWave_zeroth_eq_actualJetMap
    (α δ : ℝ) {ψ : Point → ℝ} {w : Point}
    (hψ : ContDiffAt ℝ 3 ψ w)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ w ≠ 0)
    (hm : graphTrialMassSq δ ψ w ≠ 0) :
    (graphTrialSlowWaveCoeffs α δ ψ).zeroth w =
      graphTrialWaveZerothJetMap α δ (graphTrialActualThirdState δ ψ w) := by
  let S := graphTrialActualFirstState δ ψ
  let R := graphTrialActualSecondState δ ψ
  have hψ₂ : ContDiffAt ℝ 2 ψ w := hψ.of_le (by norm_num)
  have hs' : 1 + (S w).2.2 0 ≠ 0 := by simpa only [S, actual_state_slope] using hs
  have hm' : trialAcousticMassSq (S w) ≠ 0 := by simpa only [S, actual_state_mass] using hm
  have hSc : ContinuousAt S w := (contDiffAt_actualFirstState (n := 1) hψ₂).continuousAt
  have hsl : ContinuousAt (fun y : Point => 1 + (S y).2.2 0) w :=
    continuousAt_const.add (continuousAt_pi.mp hSc.snd.snd 0)
  have hmc := (analyticAt_actualMass hs').continuousAt.comp hSc
  have hn (v : ST) :
      acousticFieldDeriv (graphTrialVector δ ψ v) (graphTrialRegularAmplitude α δ ψ) =ᶠ[𝓝 w]
        actualWaveDAmplitude α δ v ∘ R := by
    filter_upwards [hψ₂.eventually (by simp), hsl.eventually_ne hs', hmc.eventually_ne hm'] with y hy hsY hmY
    exact actual_wave_dAmplitude hy hsY hmY v
  have ha := congrFun (actual_state_amplitude α δ ψ) w
  have hd (v : ST) :
      acousticFieldDeriv (graphTrialVector δ ψ v)
        (acousticFieldDeriv (graphTrialVector δ ψ v) (graphTrialRegularAmplitude α δ ψ)) w =
      fderiv ℝ (actualWaveDAmplitude α δ v) (R w)
        (actualDirection₂ v (graphTrialActualThirdState δ ψ w)) := by
    rw [acousticFieldDeriv, (hn v).fderiv_eq (𝕜 := ℝ), fderiv_comp w
      ((contDiffAt_actualWaveDAmplitude α δ v (R w) hs' hm').differentiableAt (by simp))
      (contDiffAt_actualSecondState (n := 1) hψ).differentiableAt_one,
      ContinuousLinearMap.comp_apply, actualSecondState_fderiv hψ]
  simp only [graphTrialSlowWaveCoeffs, graphTrialWave, graphTrialWaveZerothJetMap, hd,
    graphTrialActualThirdState, R, graphTrialActualSecondState, actual_state_mass,
    ← ha, Function.comp_apply]

/-- Ordered lifted differentiation in a list of physical chart directions. -/
@[expose] noncomputable def graphTrialLiftedWord (δ : ℝ) : List (Fin 4) → (Point → ℝ) → Point → ℝ
  | [], u => u
  | i :: I, u => acousticFieldDeriv (graphTrialBasis δ i) (graphTrialLiftedWord δ I u)

/-- Ordered slow differentiation of one polynomial degree. Each time
direction carries the same profile-degree shift. -/
@[expose] noncomputable def graphTrialDegreeWord (δ : ℝ) (q : ℕ) :
    List (Fin 4) → (ST → ℝ) → ST → ℝ
  | [], u => u
  | i :: I, u => trialDegreeField δ (rate i) (trialChartDirection i) q
      (graphTrialDegreeWord δ q I u)

/-- Slow regularity of an ordered shifted word uses one derivative per
direction, at every scale degree. -/
theorem contDiffAt_graphTrialDegreeWord (δ : ℝ) (q : ℕ) (I : List (Fin 4))
    {m : ℕ} {u : ST → ℝ} {z : ST}
    (hu : ContDiffAt ℝ (↑(m + I.length) : ℕ∞ω) u z) :
    ContDiffAt ℝ m (graphTrialDegreeWord δ q I u) z := by
  induction I generalizing m with
  | nil => simpa only [List.length_nil, add_zero, graphTrialDegreeWord] using hu
  | cons i I ih =>
    have hu' : ContDiffAt ℝ (↑(m + 1 + I.length) : ℕ∞ω) u z := by
      simpa only [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm m I.length 1] using hu
    exact contDiffAt_trialDegreeField_const δ (rate i) (spacetimeBasisDirection i) (ih hu')

/-- Ordered differentiation of the physical polynomial graph acts
coefficient by coefficient, with no mixing of the scale degrees. -/
theorem graphTrialLiftedWord_polynomial (δ : ℝ) (I : List (Fin 4))
    (N : ℕ) (u : ℕ → ST → ℝ) (w : Point)
    (hu : ∀ j ≤ N, ContDiffAt ℝ (↑I.length : ℕ∞ω) (u j) w.1) :
    graphTrialLiftedWord δ I (trialGraphPolynomial N u) w =
      trialGraphPolynomial N (fun j => graphTrialDegreeWord δ j I (u j)) w := by
  induction I generalizing w with
  | nil => rfl
  | cons i I ih =>
    have hnear : ∀ᶠ x in 𝓝 w.1, ∀ j : Fin (N + 1),
        ContDiffAt ℝ (↑(I.length + 1) : ℕ∞ω) (u j) x :=
      Filter.eventually_all.mpr fun j => (hu j (by omega)).eventually (by simp)
    have hEq : graphTrialLiftedWord δ I (trialGraphPolynomial N u) =ᶠ[𝓝 w]
        trialGraphPolynomial N (fun j => graphTrialDegreeWord δ j I (u j)) :=
      (continuous_fst.continuousAt.eventually hnear).mono fun y hy =>
        ih y (fun j hj => (hy ⟨j, by omega⟩).of_le (by exact_mod_cast Nat.le_succ I.length))
    have hU (j : ℕ) (hj : j ≤ N) :
        DifferentiableAt ℝ (graphTrialDegreeWord δ j I (u j)) w.1 := by
      apply ContDiffAt.differentiableAt_one
      exact contDiffAt_graphTrialDegreeWord δ j I
        (by simpa only [List.length_cons, Nat.add_comm] using hu j hj)
    have hF := acousticFieldDeriv_trialClockField_polynomial δ (rate i) (trialChartDirection i)
      N (fun j => graphTrialDegreeWord δ j I (u j)) w hU
    change acousticFieldDeriv (graphTrialBasis δ i)
        (graphTrialLiftedWord δ I (trialGraphPolynomial N u)) w = _
    rw [acousticFieldDeriv, hEq.fderiv_eq (𝕜 := ℝ)]
    exact hF

local notation "ThirdValue" =>
  (ℝ × (Fin 4 → ℝ)) × (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ)

private noncomputable def actualDegreeThirdValue (δ : ℝ) (j : ℕ) (u : ST → ℝ)
    (x : ST) : ThirdValue :=
  ((u x, fun i => graphTrialDegreeWord δ j [i] u x),
    (fun i l => graphTrialDegreeWord δ j [i, l] u x),
    fun i l r => graphTrialDegreeWord δ j [i, l, r] u x)

private noncomputable def actualPackThirdState (x : ST) (a : ThirdValue) : ThirdState :=
  (((x, a.1), a.2.1), a.2.2)

private noncomputable def actualThirdValuePath (δ : ℝ) (N : ℕ)
    (u : ℕ → ST → ℝ) (x : ST) (H : ℝ) : ThirdValue :=
  ∑ j : Fin (N + 1), H ^ (j : ℕ) • actualDegreeThirdValue δ j (u j) x

private theorem contDiffAt_actualDegreeThirdValue {m j : ℕ} {δ : ℝ}
    {u : ST → ℝ} {z : ST} (hu : ContDiffAt ℝ (↑(m + 3) : ℕ∞ω) u z) :
    ContDiffAt ℝ m (actualDegreeThirdValue δ j u) z := by
  have hword (I : List (Fin 4)) (hI : I.length ≤ 3) :
      ContDiffAt ℝ m (graphTrialDegreeWord δ j I u) z :=
    contDiffAt_graphTrialDegreeWord δ j I (hu.of_le (by exact_mod_cast Nat.add_le_add_left hI m))
  exact ((hword [] (by decide)).prodMk (contDiffAt_pi.mpr fun i => hword [i] (by simp))).prodMk
    ((contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun l => hword [i, l] (by simp)).prodMk
      (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun l => contDiffAt_pi.mpr fun r =>
        hword [i, l, r] (by simp)))

private theorem graphTrialActualThirdState_polynomial {δ : ℝ} {N : ℕ}
    {u : ℕ → ST → ℝ} {x : ST} (H : ℝ)
    (hu : ∀ j ≤ N, ContDiffAt ℝ 3 (u j) x) :
    graphTrialActualThirdState δ (trialGraphPolynomial N u) (x, H) =
      actualPackThirdState x (actualThirdValuePath δ N u x H) := by
  have hw (I : List (Fin 4)) (hI : I.length ≤ 3) :
      graphTrialLiftedWord δ I (trialGraphPolynomial N u) (x, H) =
        ∑ j : Fin (N + 1), H ^ (j : ℕ) * graphTrialDegreeWord δ j I (u j) x := by
    rw [graphTrialLiftedWord_polynomial δ I N u (x, H)
      (fun j hj => (hu j hj).of_le (by exact_mod_cast hI))]
    exact (Fin.sum_univ_eq_sum_range
      (fun j : ℕ => H ^ j * graphTrialDegreeWord δ j I (u j) x) (N + 1)).symm
  have h₀ := hw [] (by decide)
  have h₁ (i : Fin 4) := hw [i] (by simp)
  have h₂ (i j : Fin 4) := hw [i, j] (by simp)
  have h₃ (i j k : Fin 4) := hw [i, j, k] (by simp)
  refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_) ?_
  · simpa only [graphTrialActualThirdState, graphTrialActualSecondState, graphTrialActualFirstState,
      actualPackThirdState, actualThirdValuePath, actualDegreeThirdValue, graphTrialLiftedWord,
      graphTrialDegreeWord, Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using h₀
  · funext i
    simpa only [graphTrialActualThirdState, graphTrialActualSecondState, graphTrialActualFirstState,
      actualPackThirdState, actualThirdValuePath, actualDegreeThirdValue, graphTrialLiftedWord,
      Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h₁ i
  · funext i j
    simpa only [graphTrialActualThirdState, graphTrialActualSecondState,
      actualPackThirdState, actualThirdValuePath, actualDegreeThirdValue, graphTrialLiftedWord,
      Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h₂ i j
  · funext i j k
    simpa only [graphTrialActualThirdState,
      actualPackThirdState, actualThirdValuePath, actualDegreeThirdValue, graphTrialLiftedWord,
      Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h₃ i j k

/-- A smooth map of the physical third jet yields slow jets of every scale
coefficient, using only the three derivatives needed to form the graph jet. -/
theorem contDiffAt_trialTaylorCoeff_graphTrialThirdState
    {m k N : ℕ} {δ : ℝ} {u : ℕ → ST → ℝ} {z : ST}
    {G : ThirdState → ℝ}
    (hu : ∀ j ≤ N, ContDiffAt ℝ (↑(m + 3) : ℕ∞ω) (u j) z)
    (hG : ContDiffAt ℝ ∞ G (graphTrialActualThirdState δ (trialGraphPolynomial N u) (z, 0))) :
    ContDiffAt ℝ m (fun x => trialTaylorCoeff (fun H =>
      G (graphTrialActualThirdState δ (trialGraphPolynomial N u) (x, H))) k) z := by
  let F := ST × (Fin (N + 1) → ThirdValue)
  let v : ST → F := fun x => (x, fun j => actualDegreeThirdValue δ j (u j) x)
  let w : F × ℝ → ThirdState :=
    fun y => actualPackThirdState y.1.1 (∑ j : Fin (N + 1), y.2 ^ (j : ℕ) • y.1.2 j)
  let g : F × ℝ → ℝ := G ∘ w
  have hv : ContDiffAt ℝ m v z := contDiffAt_id.prodMk
    (contDiffAt_pi.mpr fun j => contDiffAt_actualDegreeThirdValue (hu j (by omega)))
  have hloc {x : ST} (hx : ∀ j ≤ N, ContDiffAt ℝ 3 (u j) x) (H : ℝ) :
      graphTrialActualThirdState δ (trialGraphPolynomial N u) (x, H) = w (v x, H) :=
    graphTrialActualThirdState_polynomial H hx
  have h₀ := hloc (fun j hj => (hu j hj).of_le (by exact_mod_cast (show 3 ≤ m + 3 by omega))) 0
  have hwj (j : Fin (N + 1)) : AnalyticAt ℝ (fun y : F × ℝ => y.1.2 j) (v z, 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ThirdValue) j).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hpoly : AnalyticAt ℝ (fun y : F × ℝ => ∑ j : Fin (N + 1), y.2 ^ (j : ℕ) • y.1.2 j)
      (v z, 0) :=
    Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_snd.pow j.val).fun_smul (hwj j)
  have hw : AnalyticAt ℝ w (v z, 0) := by
    have hz : AnalyticAt ℝ (fun y : F × ℝ => y.1.1) (v z, 0) :=
      analyticAt_fst.comp analyticAt_fst
    have h₁ := analyticAt_fst.comp hpoly
    have h₂ := analyticAt_snd.comp (analyticAt_snd.comp hpoly)
    have h₃ := analyticAt_fst.comp (analyticAt_snd.comp hpoly)
    exact ((hz.prod h₁).prod h₃).prod h₂
  rw [h₀] at hG
  have hg : ContDiffAt ℝ (↑(m + k) : ℕ∞ω) g (v z, 0) :=
    (hG.of_le (by simp)).comp (v z, 0) hw.contDiffAt
  refine (contDiffAt_trialTaylorCoeff_comp (k := k) hg hv).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ x in 𝓝 z, ∀ j : Fin (N + 1), ContDiffAt ℝ 3 (u j) x :=
    Filter.eventually_all.mpr fun j => ((hu j (by omega)).of_le (by
      exact_mod_cast (show 3 ≤ m + 3 by omega))).eventually (by simp)
  filter_upwards [hnear] with x hx
  apply congrArg (fun a => trialTaylorCoeff a k)
  funext H
  exact congrArg G (hloc (fun j hj => hx ⟨j, by omega⟩) H)

/-- Every physical slow-wave slot retains `m` slow derivatives from graph
coefficients of class `C^(m+3)`, with no derivative loss depending on its
scale degree. The three coefficients use the actual lifted chart maps. -/
theorem contDiffAt_trialTaylorOperatorCoeff_graphTrialSlowWave
    {m k N : ℕ} {u : ℕ → ST → ℝ} {z : ST} (α δ : ℝ)
    (hu : ∀ j ≤ N, ContDiffAt ℝ (↑(m + 3) : ℕ∞ω) (u j) z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (trialGraphPolynomial N u) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (trialGraphPolynomial N u) (z, 0) ≠ 0) :
    let C := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ (trialGraphPolynomial N u)) k
    (∀ i j, ContDiffAt ℝ m (fun x => C.principal x i j) z) ∧
      (∀ i, ContDiffAt ℝ m (fun x => C.first x i) z) ∧ ContDiffAt ℝ m C.zeroth z := by
  let ψ := trialGraphPolynomial N u
  let W := graphTrialActualThirdState δ ψ
  let s := W (z, 0)
  let S := graphTrialActualFirstState δ ψ
  have hψ : ContDiffAt ℝ 3 ψ (z, 0) :=
    contDiffAt_trialPolynomial_finite N u (fun j hj =>
      (hu j hj).of_le (by exact_mod_cast (show 3 ≤ m + 3 by omega)))
  have hs' : 1 + (S (z, 0)).2.2 0 ≠ 0 := by simpa only [S, actual_state_slope] using hs
  have hm' : trialAcousticMassSq (S (z, 0)) ≠ 0 := by simpa only [S, actual_state_mass] using hm
  have hS : ContinuousAt S (z, 0) :=
    (contDiffAt_actualFirstState (n := 2) hψ).continuousAt
  have hsl : ContinuousAt (fun y : Point => 1 + (S y).2.2 0) (z, 0) :=
    continuousAt_const.add (continuousAt_pi.mp hS.snd.snd 0)
  have hmc := (analyticAt_actualMass hs').continuousAt.comp hS
  have hnear : ∀ᶠ y in 𝓝 (z, (0 : ℝ)), ContDiffAt ℝ 3 ψ y ∧
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ y ≠ 0 ∧
      graphTrialMassSq δ ψ y ≠ 0 := by
    filter_upwards [hψ.eventually (by simp), hsl.eventually_ne hs', hmc.eventually_ne hm'] with y h hy hy'
    exact ⟨h, by simpa only [S, actual_state_slope] using hy,
      by simpa only [Function.comp_apply, S, actual_state_mass] using hy'⟩
  have lift {Q : Point → ℝ} {G : ThirdState → ℝ}
      (hG : ContDiffAt ℝ ∞ G s) (hQ : Q =ᶠ[𝓝 (z, 0)] G ∘ W) :
      ContDiffAt ℝ m (fun x => trialTaylorCoeff (fun H => Q (x, H)) k) z := by
    refine (contDiffAt_trialTaylorCoeff_graphTrialThirdState (k := k) hu hG).congr_of_eventuallyEq ?_
    change ∀ᶠ y in 𝓝 (z, (0 : ℝ)), Q y = G (W y) at hQ
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hQ
    obtain ⟨_, ha, _, hb, hab⟩ := hQ
    filter_upwards [ha] with x hx
    exact trialTaylorCoeff_congr (hb.mono fun H hH => hab hx hH) k
  have hs₁ : 1 + s.1.1.2.2 0 ≠ 0 := hs'
  have hm₁ : trialAcousticMassSq s.1.1 ≠ 0 := hm'
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
  · exact lift ((contDiffAt_graphTrialWavePrincipalJetMap α δ i j s.1.1 hs₁ hm₁).comp s
      (contDiffAt_fst.comp s contDiffAt_fst))
      (Eventually.of_forall fun y => graphTrialSlowWave_principal_eq_actualJetMap α δ ψ y i j)
  · exact lift ((contDiffAt_graphTrialWaveFirstJetMap α δ i s.1 hs₁ hm₁).comp s contDiffAt_fst)
      (hnear.mono fun y hy => graphTrialSlowWave_first_eq_actualJetMap α δ i
        (hy.1.of_le (by norm_num)) hy.2.1 hy.2.2)
  · exact lift (contDiffAt_graphTrialWaveZerothJetMap α δ s hs₁ hm₁)
      (hnear.mono fun y hy => graphTrialSlowWave_zeroth_eq_actualJetMap α δ hy.1 hy.2.1 hy.2.2)

/-- The physical acoustic scale coefficients are `C^m` in the slow
variables from `C^(m+2)` graph coefficients. The scale degree does not
raise the regularity required of the graph. -/
theorem contDiffAt_trialTaylorCoeff_graphTrialPhysicalAcoustic
    {m k N : ℕ} {u : ℕ → ST → ℝ} {z : ST} (α δ : ℝ)
    (hu : ∀ j ≤ N, ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) (u j) z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (trialGraphPolynomial N u) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (trialGraphPolynomial N u) (z, 0) ≠ 0) :
    ContDiffAt ℝ m (fun x => trialTaylorCoeff
      (fun H => graphTrialAcoustic α δ (trialGraphPolynomial N u) (x, H)) k) z := by
  let ψ := trialGraphPolynomial N u
  let S := graphTrialActualFirstState δ ψ
  have hu₂ (j : ℕ) (hj : j ≤ N) : ContDiffAt ℝ 2 (u j) z :=
    (hu j hj).of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega))
  have hψ : ContDiffAt ℝ 2 ψ (z, 0) := contDiffAt_trialPolynomial_finite N u hu₂
  have hs' : 1 + (S (z, 0)).2.2 0 ≠ 0 := by simpa only [S, actual_state_slope] using hs
  have hm' : trialAcousticMassSq (S (z, 0)) ≠ 0 := by simpa only [S, actual_state_mass] using hm
  have hS : ContinuousAt S (z, 0) :=
    (contDiffAt_actualFirstState (n := 1) hψ).continuousAt
  have hsl : ContinuousAt (fun y : Point => 1 + (S y).2.2 0) (z, 0) :=
    continuousAt_const.add (continuousAt_pi.mp hS.snd.snd 0)
  have hmc := (analyticAt_actualMass hs').continuousAt.comp hS
  have he₀ : S (z, 0) = (z, (graphTrialAcousticJetPath δ N u z 0).1,
      (graphTrialAcousticJetPath δ N u z 0).2.1) := by
    rw [graphTrialAcousticJetPath_eq_clockJet δ N u z 0 hu₂]
    rfl
  have hs₀ := hs'
  have hm₀ := hm'
  rw [he₀] at hs₀ hm₀
  apply ContDiffAt.congr_of_eventuallyEq
    (contDiffAt_trialTaylorCoeff_graphTrialAcousticJetPath (k := k) α δ hu hs₀ hm₀)
  have hnear : ∀ᶠ y in 𝓝 (z, (0 : ℝ)), ContDiffAt ℝ 2 ψ y ∧
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ y ≠ 0 ∧
      graphTrialMassSq δ ψ y ≠ 0 := by
    filter_upwards [hψ.eventually (by simp), hsl.eventually_ne hs', hmc.eventually_ne hm'] with y h hy hy'
    exact ⟨h, by simpa only [S, actual_state_slope] using hy,
      by simpa only [Function.comp_apply, S, actual_state_mass] using hy'⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnear
  obtain ⟨_, ha, _, hb, hab⟩ := hnear
  have hu' : ∀ᶠ x in 𝓝 z, ∀ j : Fin (N + 1), ContDiffAt ℝ 2 (u j) x :=
    Filter.eventually_all.mpr fun j => (hu₂ j (by omega)).eventually (by simp)
  filter_upwards [ha, hu'] with x hx hx'
  refine trialTaylorCoeff_congr (hb.mono fun H hH => ?_) k
  obtain ⟨h, hsH, hmH⟩ := hab hx hH
  rw [graphTrialAcoustic_eq_jetMap α δ h hsH hmH,
    graphTrialAcousticJetPath_eq_clockJet δ N u x H (fun j hj => hx' ⟨j, by omega⟩)]

private theorem contDiffAt_trialAngle {m : ℕ} {U : A} {w : ST × ℝ}
    (hU : ContDiffAt ℝ (↑(m + 1) : ℕ∞ω) (Function.uncurry U) w) :
    ContDiffAt ℝ m (fun y : ST × ℝ => deriv (U y.1) y.2) w := by
  let e : ST × ℝ := (0, 1)
  have hd : ContDiffAt ℝ m (fderiv ℝ (Function.uncurry U)) w :=
    hU.fderiv_right (by exact_mod_cast (le_rfl : m + 1 ≤ m + 1))
  refine (hd.clm_apply (contDiffAt_const (c := e))).congr_of_eventuallyEq ?_
  have hn : (↑(m + 1) : ℕ∞ω) ≠ ∞ := by
    change ((↑(m + 1) : ℕ∞) : ℕ∞ω) ≠ ((⊤ : ℕ∞) : ℕ∞ω)
    exact fun h => ENat.natCast_ne_top _ (WithTop.coe_injective h)
  filter_upwards [hU.eventually hn] with y hy
  have hline : HasDerivAt (fun t : ℝ => (y.1, t)) e y.2 :=
    (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2)
  exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y.2 hline).deriv

private theorem contDiffAt_trialSlowField {m q : ℕ} {U : A} {w : ST × ℝ}
    (δ : ℝ) (i : Fin 4)
    (hU : ContDiffAt ℝ (↑(m + 1) : ℕ∞ω) (Function.uncurry U) w) :
    ContDiffAt ℝ m (fun y : ST × ℝ =>
      trialDegreeField δ (rate i) (trialChartDirection i) q (fun x => U x y.2) y.1) w := by
  let e : ST × ℝ := (spacetimeBasisDirection i, 0)
  have hd : ContDiffAt ℝ m (fderiv ℝ (Function.uncurry U)) w :=
    hU.fderiv_right (by exact_mod_cast (le_rfl : m + 1 ≤ m + 1))
  have h₀ : ContDiffAt ℝ m (Function.uncurry U) w :=
    hU.of_le (by exact_mod_cast Nat.le_succ m)
  refine ((hd.clm_apply (contDiffAt_const (c := e))).sub
    ((contDiffAt_const (c := (q : ℝ) * δ * rate i)).mul h₀)).congr_of_eventuallyEq ?_
  have hn : (↑(m + 1) : ℕ∞ω) ≠ ∞ := by
    change ((↑(m + 1) : ℕ∞) : ℕ∞ω) ≠ ((⊤ : ℕ∞) : ℕ∞ω)
    exact fun h => ENat.natCast_ne_top _ (WithTop.coe_injective h)
  filter_upwards [hU.eventually hn] with y hy
  have hline : HasFDerivAt (fun x : ST => (x, y.2)) (ContinuousLinearMap.inl ℝ ST ℝ) y.1 :=
    (hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1)
  have hF := (hy.differentiableAt (by simp)).hasFDerivAt.comp y.1 hline
  change HasFDerivAt (fun x => U x y.2)
    (fderiv ℝ (Function.uncurry U) y ∘L ContinuousLinearMap.inl ℝ ST ℝ) y.1 at hF
  change fderiv ℝ (fun x => U x y.2) y.1 (spacetimeBasisDirection i) -
    (q : ℝ) * δ * rate i * U y.1 y.2 =
    fderiv ℝ (Function.uncurry U) y e - (q : ℝ) * δ * rate i * U y.1 y.2
  rw [hF.fderiv]
  rfl

/-- A concrete acoustic summand uses two slow derivatives of the graph
coefficients and one angle derivative of its profile. -/
theorem contDiffAt_graphTrialAcoustic_term
    {m k N : ℕ} {u : ℕ → ST → ℝ} {w : ST × ℝ} {U : A} (α δ : ℝ)
    (hu : ∀ j ≤ N, ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) (u j) w.1)
    (hU : ContDiffAt ℝ (↑(m + 1) : ℕ∞ω) (Function.uncurry U) w)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (trialGraphPolynomial N u) (w.1, 0) ≠ 0)
    (hm : graphTrialMassSq δ (trialGraphPolynomial N u) (w.1, 0) ≠ 0) :
    ContDiffAt ℝ m (fun y : ST × ℝ => trialTaylorCoeff
      (fun H => graphTrialAcoustic α δ (trialGraphPolynomial N u) (y.1, H)) k *
        deriv (U y.1) y.2) w :=
  (ContDiffAt.comp w (contDiffAt_trialTaylorCoeff_graphTrialPhysicalAcoustic (k := k) α δ hu hs hm)
    contDiffAt_fst).mul (contDiffAt_trialAngle hU)

/-- A concrete drift summand spends one graph derivative and a slow and
an angle derivative of its profile. The clock term uses the profile degree. -/
theorem contDiffAt_graphTrialDrift_term
    {m k q N : ℕ} {u : ℕ → ST → ℝ} {w : ST × ℝ} {U : A} (δ : ℝ) (i : Fin 4)
    (hu : ∀ j ≤ N, ContDiffAt ℝ (↑(m + 1) : ℕ∞ω) (u j) w.1)
    (hU : ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) (Function.uncurry U) w)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (trialGraphPolynomial N u) (w.1, 0) ≠ 0)
    (hm : graphTrialMassSq δ (trialGraphPolynomial N u) (w.1, 0) ≠ 0) :
    ContDiffAt ℝ m (fun y : ST × ℝ => trialTaylorCoeff
      (fun H => graphTrialLiftedDriftCoeff δ (trialGraphPolynomial N u) i (y.1, H)) k *
        trialDegreeField δ (rate i) (trialChartDirection i) q (fun x => deriv (U x) y.2) y.1) w := by
  have hA : ContDiffAt ℝ (↑(m + 1) : ℕ∞ω) (fun y : ST × ℝ => deriv (U y.1) y.2) w :=
    contDiffAt_trialAngle hU
  exact (ContDiffAt.comp w (contDiffAt_trialTaylorCoeff_graphTrialLiftedDrift (k := k) δ i hu hs hm)
      contDiffAt_fst).mul
    (contDiffAt_trialSlowField (q := q) (U := fun x t => deriv (U x) t) δ i hA)

/-- A concrete wave slot is a sum of products. At most three slow graph
derivatives and two slow profile derivatives are used at any pair of scale
degrees. Both ordered derivatives use the same profile degree. -/
theorem contDiffAt_graphTrialWave_terms
    {m k q N : ℕ} {u : ℕ → ST → ℝ} {w : ST × ℝ} {U : A} (α δ : ℝ)
    (hu : ∀ j ≤ N, ContDiffAt ℝ (↑(m + 3) : ℕ∞ω) (u j) w.1)
    (hU : ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) (Function.uncurry U) w)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (trialGraphPolynomial N u) (w.1, 0) ≠ 0)
    (hm : graphTrialMassSq δ (trialGraphPolynomial N u) (w.1, 0) ≠ 0) :
    let C := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ (trialGraphPolynomial N u)) k
    let D := fun i => trialDegreeField δ (rate i) (trialChartDirection i) q
    ContDiffAt ℝ m (fun y : ST × ℝ =>
      (∑ i, ∑ j, C.principal y.1 i j * D i (D j (fun x => U x y.2)) y.1) +
      (∑ i, C.first y.1 i * D i (fun x => U x y.2) y.1) + C.zeroth y.1 * U y.1 y.2) w := by
  obtain ⟨hC₂, hC₁, hC₀⟩ :=
    contDiffAt_trialTaylorOperatorCoeff_graphTrialSlowWave (k := k) α δ hu hs hm
  have h₁ (i : Fin 4) := contDiffAt_trialSlowField (q := q) (U := U) δ i hU
  have h₂ (i j : Fin 4) :=
    contDiffAt_trialSlowField (q := q) (U := fun x t =>
      trialDegreeField δ (rate j) (trialChartDirection j) q (fun y => U y t) x) δ i (h₁ j)
  have h₀ : ContDiffAt ℝ m (Function.uncurry U) w :=
    hU.of_le (by exact_mod_cast (show m ≤ m + 2 by omega))
  refine ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((hC₂ i j).comp w contDiffAt_fst).mul (h₂ i j)).add
      (ContDiffAt.sum fun i _ => ((hC₁ i).comp w contDiffAt_fst).mul
        ((h₁ i).of_le (by exact_mod_cast Nat.le_succ m)))).add
      ((hC₀.comp w contDiffAt_fst).mul h₀)

/-- The physical lower terms at degree `n`, with earlier profiles only.
The supplied graph polynomial represents the earlier phase coefficients.
For the trial recursion its degree-`n-1` phase coefficient is zero. -/
@[expose] noncomputable def graphTrialPhysicalLowerTerms
    (p n N : ℕ) (δ : ℝ) (u : ℕ → ST → ℝ) (V : ℕ → A) (y : ST × ℝ) : ℝ :=
  let α := 2 / ((p : ℝ) - 1)
  let ψ := trialGraphPolynomial N u
  let W : ℕ → A := fun j => if j < n then V j else 0
  let D := fun q i => trialDegreeField δ (rate i) (trialChartDirection i) q
  let B := fun k => trialTaylorCoeff (fun H => graphTrialAcoustic α δ ψ (y.1, H)) k
  let b := fun k i => trialTaylorCoeff (fun H => graphTrialLiftedDriftCoeff δ ψ i (y.1, H)) k
  let C := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ ψ)
  cauchyPowCoeff W p n y.1 y.2 +
    (∑ k ∈ range n,
      let q := n - 1 - k
      2 * (∑ i, b k i * D q i (fun x => deriv (W q x) y.2) y.1) +
        B k * deriv (W q y.1) y.2) +
    (∑ k ∈ range (n - 1),
      let q := n - 2 - k
      (∑ i, ∑ j, (C k).principal y.1 i j * D q i (D q j (fun x => W q x y.2)) y.1) +
        (∑ i, (C k).first y.1 i * D q i (fun x => W q x y.2) y.1) +
        (C k).zeroth y.1 * W q y.1 y.2)

/-- The complete sum of the physical lower terms uses three earlier graph
derivatives and two earlier profile derivatives beyond its output order. -/
theorem contDiffAt_graphTrialPhysicalLowerTerms
    {p n m N : ℕ} {δ : ℝ} {u : ℕ → ST → ℝ} {V : ℕ → A} {w : ST × ℝ}
    (hu : ∀ j ≤ N, ContDiffAt ℝ (↑(m + 3) : ℕ∞ω) (u j) w.1)
    (hV : ∀ j < n, ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) (Function.uncurry (V j)) w)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (trialGraphPolynomial N u) (w.1, 0) ≠ 0)
    (hm : graphTrialMassSq δ (trialGraphPolynomial N u) (w.1, 0) ≠ 0) :
    ContDiffAt ℝ m (graphTrialPhysicalLowerTerms p n N δ u V) w := by
  let W : ℕ → A := fun j => if j < n then V j else 0
  have hW (j : ℕ) : ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) (Function.uncurry (W j)) w := by
    by_cases h : j < n
    · simpa only [W, ite_eq_left h] using hV j h
    · rw [show W j = 0 from ite_eq_right h]
      exact contDiffAt_const
  have hPow (l k : ℕ) : ContDiffAt ℝ m (Function.uncurry (cauchyPowCoeff W l k)) w := by
    induction l generalizing k with
    | zero =>
      rw [cauchyPowCoeff_zero]
      split <;> exact contDiffAt_const
    | succ l ih =>
      rw [cauchyPowCoeff_succ]
      have he : Function.uncurry (∑ j ∈ range (k + 1), W j * cauchyPowCoeff W l (k - j)) =
          fun y : ST × ℝ => ∑ j ∈ range (k + 1),
            W j y.1 y.2 * cauchyPowCoeff W l (k - j) y.1 y.2 := by
        funext y
        simp only [Function.uncurry, Finset.sum_apply, Pi.mul_apply]
      rw [he]
      exact ContDiffAt.sum fun j _ =>
        ((hW j).of_le (by exact_mod_cast (show m ≤ m + 2 by omega))).mul (ih _)
  have hu₁ (j : ℕ) (hj : j ≤ N) : ContDiffAt ℝ (↑(m + 1) : ℕ∞ω) (u j) w.1 :=
    (hu j hj).of_le (by exact_mod_cast (show m + 1 ≤ m + 3 by omega))
  have hu₂ (j : ℕ) (hj : j ≤ N) : ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) (u j) w.1 :=
    (hu j hj).of_le (by exact_mod_cast (show m + 2 ≤ m + 3 by omega))
  let α := 2 / ((p : ℝ) - 1)
  refine ((hPow p n).add (ContDiffAt.sum fun k _ => ?_)).add (ContDiffAt.sum fun k _ => ?_)
  · let q := n - 1 - k
    exact (contDiffAt_const.mul (ContDiffAt.sum fun i _ =>
      contDiffAt_graphTrialDrift_term (k := k) (q := q) δ i hu₁ (hW q) hs hm)).add
      (contDiffAt_graphTrialAcoustic_term (k := k) α δ hu₂
        ((hW q).of_le (by exact_mod_cast Nat.le_succ (m + 1))) hs hm)
  · exact contDiffAt_graphTrialWave_terms (k := k) (q := n - 2 - k) α δ hu
      (hW (n - 2 - k)) hs hm

/-- The complete sum of the physical lower terms has uniformly bounded
joint jets on a compact nonsingular slow region and one closed angle period. -/
theorem exists_graphTrialPhysicalLowerTerms_bound
    {p n m N : ℕ} {δ T : ℝ} {u : ℕ → ST → ℝ} {V : ℕ → A} {K : Set ST}
    (hK : IsCompact K)
    (hu : ∀ x ∈ K, ∀ j ≤ N, ContDiffAt ℝ (↑(m + 3) : ℕ∞ω) (u j) x)
    (hV : ∀ x ∈ K, ∀ θ ∈ Icc 0 T, ∀ j < n,
      ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) (Function.uncurry (V j)) (x, θ))
    (hs : ∀ x ∈ K, 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
      (trialGraphPolynomial N u) (x, 0) ≠ 0)
    (hm : ∀ x ∈ K, graphTrialMassSq δ (trialGraphPolynomial N u) (x, 0) ≠ 0) :
    ∃ B ≥ 0, ∀ x ∈ K, ∀ θ ∈ Icc 0 T, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (graphTrialPhysicalLowerTerms p n N δ u V) (x, θ)‖ ≤ B := by
  let S := graphTrialPhysicalLowerTerms p n N δ u V
  let J := K ×ˢ Icc 0 T
  have hJ : IsCompact J := hK.prod isCompact_Icc
  have hS (y : ST × ℝ) (hy : y ∈ J) : ContDiffAt ℝ m S y :=
    contDiffAt_graphTrialPhysicalLowerTerms (hu y.1 hy.1) (hV y.1 hy.1 y.2 hy.2)
      (hs y.1 hy.1) (hm y.1 hy.1)
  have hb (i : Fin (m + 1)) :
      ∃ B ≥ 0, ∀ y ∈ J, ‖iteratedFDeriv ℝ i.val S y‖ ≤ B := by
    have hc : ContinuousOn (fun y => ‖iteratedFDeriv ℝ i.val S y‖) J := by
      intro y hy
      exact ((hS y hy).continuousAt_iteratedFDeriv (by
        exact_mod_cast Nat.le_of_lt_succ i.isLt)).norm.continuousWithinAt
    obtain ⟨B, hB⟩ := (hJ.image_of_continuousOn hc).bddAbove
    exact ⟨max B 0, le_max_right _ _, fun y hy => (hB ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  choose B hB hb using hb
  refine ⟨∑ i, B i, sum_nonneg (fun i _ => hB i), ?_⟩
  intro x hx θ hθ j hj
  exact (hb ⟨j, by omega⟩ (x, θ) ⟨hx, hθ⟩).trans
    (single_le_sum (fun i _ => hB i) (mem_univ _))

/-- The graph polynomial for the lower residual. Its constant term is the
reference graph and its positive terms are the earlier phase corrections. -/
@[expose] def graphTrialActualLowerGraphCoeff (n : ℕ) (base : ST → ℝ)
    (f : ℕ → ST → ℝ) : ℕ → ST → ℝ
  | 0 => base
  | j + 1 => if j + 1 < n - 1 then f (j + 1) else 0

/-- The explicit physical sum evaluates the actual recursion's lower
coefficient. Slow slices and the angle derivative are matched at the
evaluation germ. -/
theorem graphTrialPhysicalLowerTerms_eq_actualLowerResidual
    {p n : ℕ} (hn : 2 ≤ n) (δ : ℝ) (base : ST → ℝ)
    (f : ℕ → ST → ℝ) (V : ℕ → A) (z : ST) (θ : ℝ)
    (hu : ∀ j ≤ n - 1, ContDiffAt ℝ (↑(n + 2) : ℕ∞ω)
      (graphTrialActualLowerGraphCoeff n base f j) z)
    (hV : ∀ j < n, ContDiffAt ℝ 2 (Function.uncurry (V j)) (z, θ))
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
        (trialGraphPolynomial (n - 1) (graphTrialActualLowerGraphCoeff n base f)) (z, H) ≠ 0 ∧
      graphTrialMassSq δ (trialGraphPolynomial (n - 1) (graphTrialActualLowerGraphCoeff n base f))
        (z, H) ≠ 0)
    (hBase : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (trialGraphPolynomial (n - 1) (graphTrialActualLowerGraphCoeff n base f)) (z, 0) = 0) :
    graphTrialPhysicalLowerTerms p n (n - 1) δ (graphTrialActualLowerGraphCoeff n base f) V (z, θ) =
      (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
        (fun j => TrialFormalData.liftSlow (f j)) V n z θ := by
  let α := 2 / ((p : ℝ) - 1)
  let D := graphTrialAlphaFormalData α δ base
  let u := graphTrialActualLowerGraphCoeff n base f
  let ψ := trialGraphPolynomial (n - 1) u
  let F : ℕ → A := fun j =>
    if 0 < j ∧ j < n - 1 then TrialFormalData.liftSlow (f j) else 0
  let W : ℕ → A := fun j => if j < n then V j else 0
  let L := fun q i => trialDegreeField δ (rate i) (trialChartDirection i) q
  have hF (j : ℕ) (hj : 0 < j) (t : ℝ) : (fun x => F j x t) = u j := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    by_cases h : j + 1 < n - 1
    · simp [F, u, graphTrialActualLowerGraphCoeff, h, TrialFormalData.liftSlow]
    · funext x
      simp [F, u, graphTrialActualLowerGraphCoeff, h]
  have hPhase (t : ℝ) (j : ℕ) : graphTrialPhaseCoefficients base F t j = u j := by
    cases j with
    | zero => rfl
    | succ j => exact hF _ (Nat.succ_pos _) t
  have hPoly : graphTrialPhasePolynomial base F θ (n - 1) = ψ := by
    funext w
    change (∑ j ∈ range (n - 1 + 1), w.2 ^ j * graphTrialPhaseCoefficients base F θ j w.1) =
      ∑ j ∈ range (n - 1 + 1), w.2 ^ j * u j w.1
    simp only [hPhase]
  have hu₂ (j : ℕ) (hj : j ≤ n - 1) : ContDiffAt ℝ 2 (u j) z :=
    (hu j hj).of_le (by exact_mod_cast (show 2 ≤ n + 2 by omega))
  have hAc (k : ℕ) (hk : k < n) :
      trialTaylorCoeff (fun H => graphTrialAcoustic α δ ψ (z, H)) k =
        D.acousticCoeff F k z θ := by
    have h := trialTaylorCoeff_graphTrialActualPhase (α := α) (δ := δ) (ψ₀ := base)
      (angle := trialAngleDerivative) (drift := graphTrialDriftPrefixSlot δ base)
      (slowWave := graphTrialSlowWaveSTSlot α δ base) F z θ (N := n - 1)
      (show k ≤ n - 1 by omega)
      (fun j hj => by rw [hPhase]; exact hu₂ j hj)
      (by rwa [hPoly]) (by rwa [hPoly])
    rwa [hPoly] at h
  have hW (q : ℕ) (hq : q < n) : ContDiffAt ℝ 2 (Function.uncurry (W q)) (z, θ) := by
    simpa only [W, ite_eq_left hq] using hV q hq
  have hAngleEq (q : ℕ) (hq : q < n) :
      (fun x => D.angle (W q) x θ) =ᶠ[𝓝 z] (fun x => deriv (W q x) θ) := by
    have hc : ContinuousAt (fun x : ST => (x, θ)) z :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually ((hW q hq).eventually (by simp))] with x hx
    exact trialAngleDerivative_apply
      (((hx.comp θ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)))
  have hDr (k q : ℕ) (hk : k < n) (hq : q < n) :
      D.drift k q (fun j => F (j.val + 1)) (D.angle (W q)) z θ =
        ∑ i, trialTaylorCoeff (fun H => graphTrialLiftedDriftCoeff δ ψ i (z, H)) k *
          L q i (fun x => deriv (W q x) θ) z := by
    have hUθ : DifferentiableAt ℝ (fun x => deriv (W q x) θ) z :=
      ((contDiffAt_trialAngle (m := 1) (hW q hq)).comp z
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt_one
    have he := hAngleEq q hq
    have hslot := graphTrialPhaseFormalData_drift_apply α δ base trialAngleDerivative
      (graphTrialSlowWaveSTSlot α δ base) F W u z θ k q rfl
        (fun j hj _ => (hF j hj θ).symm) (hUθ.congr_of_eventuallyEq he)
    change graphTrialPhaseEval z θ ((graphTrialAlphaFormalData α δ base).drift k q
      (fun j => F (j.val + 1)) ((graphTrialAlphaFormalData α δ base).angle (W q))) = _ at hslot
    change graphTrialPhaseEval z θ (D.drift k q (fun j => F (j.val + 1)) (D.angle (W q))) = _
    rw [hslot]
    apply sum_congr rfl
    intro i _
    have hpr : trialTaylorCoeff (fun H => graphTrialLiftedDriftCoeff δ
        (trialGraphPolynomial k u) i (z, H)) k =
          trialTaylorCoeff (fun H => graphTrialLiftedDriftCoeff δ ψ i (z, H)) k :=
      (trialTaylorCoeff_graphTrialLiftedDriftCoeff_prefix δ u z i le_rfl (by omega) hu₂
        (mem_of_mem_nhds hNear).1 (mem_of_mem_nhds hNear).2).symm
    change trialTaylorCoeff (fun H => graphTrialLiftedDriftCoeff δ
        (trialGraphPolynomial k u) i (z, H)) k * L q i (fun x => D.angle (W q) x θ) z = _
    rw [hpr]
    simp only [L, trialDegreeField, acousticFieldDeriv, he.fderiv_eq (𝕜 := ℝ), he.eq_of_nhds]
  have hWa (k q : ℕ) (hk : k < n - 1) (hq : q < n) :
      let C := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ ψ) k
      D.slowWave k q (fun j => F (j.val + 1)) (W q) z θ =
        (∑ i, ∑ j, C.principal z i j * L q i (L q j (fun x => W q x θ)) z) +
        (∑ i, C.first z i * L q i (fun x => W q x θ) z) + C.zeroth z * W q z θ := by
    have hslice : ContDiffAt ℝ 2 (fun x => W q x θ) z :=
      (hW q hq).comp z (contDiffAt_id.prodMk contDiffAt_const)
    have hp : trialGraphPrefix base (fun j : Fin k => fun x => F (j.val + 1) x θ) =
        trialGraphPolynomial k u := by
      rw [← trialGraphPrefix_eq_polynomial u k]
      congr 1
      funext j
      exact hF _ (Nat.succ_pos _) θ
    obtain ⟨h₂, h₁, h₀⟩ := trialTaylorOperatorCoeff_graphTrialSlowWave_prefix α δ u z le_rfl
      (show k ≤ n - 1 by omega) (fun j hj => (hu j hj).of_le (by
        push_cast
        exact_mod_cast (show k + 1 + 1 + 1 ≤ n + 2 by omega)))
      (mem_of_mem_nhds hNear).1 (mem_of_mem_nhds hNear).2
    dsimp only
    change graphTrialSlowWaveSTSlot α δ base k q (fun j => F (j.val + 1)) (W q) z θ = _
    rw [graphTrialSlowWaveSTSlot_apply α δ base _ hslice, hp]
    simp only [L, ← h₂, ← h₁, ← h₀, ψ]
  have hWn : W n = 0 := ite_eq_right (lt_irrefl n)
  change graphTrialPhysicalLowerTerms p n (n - 1) δ u V (z, θ) =
    D.residualCoeff p F W n z θ
  rw [TrialFormalData.residualCoeff, hWn, map_zero, map_zero, zero_add]
  have hshift (G : ℕ → A) : layerShift G n = G (n - 1) := by
    cases n with
    | zero => omega
    | succ n => rfl
  have hshift₂ (G : ℕ → A) : layerShift G (n - 1) = G (n - 2) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rfl
  have hsum : n - 1 + 1 = n := by omega
  have hsum' : n - 2 + 1 = n - 1 := by omega
  simp only [graphTrialPhysicalLowerTerms, hshift, hshift₂,
    TrialFormalData.trialSlowCoeff, layerCauchyCoeff, Finset.sum_apply,
    Pi.add_apply, Pi.mul_apply, hsum, hsum']
  congr 1
  · congr 1
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · apply sum_congr rfl
      intro k hk
      rw [hDr k (n - 1 - k) (mem_range.mp hk) (by omega)]
      rfl
    · apply sum_congr rfl
      intro k hk
      have hq : n - 1 - k < n := by omega
      rw [← hAc k (mem_range.mp hk), (hAngleEq (n - 1 - k) hq).eq_of_nhds]
  · apply sum_congr rfl
    intro k hk
    rw [hWa k (n - 2 - k) (mem_range.mp hk) (by omega)]

/-- A compact-chart jet estimate for the actual formal lower residual.
The wave prefix matching uses at most `n+2` graph derivatives, already
covered by the three-derivative reserve when `n+2 ≤ m+3`. -/
theorem exists_graphTrialActual_lowerResidual_bound
    {p n m : ℕ} {δ T : ℝ} {K : Set ST} (hn : 2 ≤ n) (horder : n + 2 ≤ m + 3)
    (hK : IsCompact K) (base : ST → ℝ) (f : ℕ → ST → ℝ) (V : ℕ → A)
    (hu : ∀ x ∈ K, ∀ j ≤ n - 1, ContDiffAt ℝ (↑(m + 3) : ℕ∞ω)
      (graphTrialActualLowerGraphCoeff n base f j) x)
    (hV : ∀ x ∈ K, ∀ θ ∈ Icc 0 T, ∀ j < n,
      ContDiffAt ℝ (↑(m + 2) : ℕ∞ω) (Function.uncurry (V j)) (x, θ))
    (hMargins : ∀ x ∈ K,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
        (trialGraphPolynomial (n - 1) (graphTrialActualLowerGraphCoeff n base f)) (x, 0) ≠ 0 ∧
      graphTrialMassSq δ (trialGraphPolynomial (n - 1) (graphTrialActualLowerGraphCoeff n base f))
        (x, 0) ≠ 0)
    (hBase : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (trialGraphPolynomial (n - 1) (graphTrialActualLowerGraphCoeff n base f)) (y, 0) = 0) :
    ∃ B ≥ 0, ∀ x ∈ K, ∀ θ ∈ Icc 0 T, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (Function.uncurry
        ((graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
          (fun l => TrialFormalData.liftSlow (f l)) V n)) (x, θ)‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := exists_graphTrialPhysicalLowerTerms_bound (p := p) hK hu hV
    (fun x hx => (hMargins x hx).1)
    (fun x hx => (hMargins x hx).2)
  refine ⟨B, hB, fun x hx θ hθ j hj => ?_⟩
  let u := graphTrialActualLowerGraphCoeff n base f
  let ψ := trialGraphPolynomial (n - 1) u
  let S := graphTrialActualFirstState δ ψ
  have hψ : ContDiffAt ℝ 2 ψ (x, 0) := contDiffAt_trialPolynomial_finite (n - 1) u
    (fun l hl => (hu x hx l hl).of_le (by exact_mod_cast (show 2 ≤ m + 3 by omega)))
  have hSc : ContinuousAt S (x, 0) :=
    (contDiffAt_actualFirstState (n := 1) hψ).continuousAt
  have hs : 1 + (S (x, 0)).2.2 0 ≠ 0 := by
    simpa only [S, actual_state_slope] using (hMargins x hx).1
  have hm : trialAcousticMassSq (S (x, 0)) ≠ 0 := by
    simpa only [S, actual_state_mass] using (hMargins x hx).2
  have hsl : ContinuousAt (fun y : Point => 1 + (S y).2.2 0) (x, 0) :=
    continuousAt_const.add (continuousAt_pi.mp hSc.snd.snd 0)
  have hmc := (analyticAt_actualMass hs).continuousAt.comp hSc
  have hMargin : ∀ᶠ y in 𝓝 (x, (0 : ℝ)),
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ y ≠ 0 ∧
        graphTrialMassSq δ ψ y ≠ 0 := by
    filter_upwards [hsl.eventually_ne hs, hmc.eventually_ne hm] with y hsY hmY
    exact ⟨by simpa only [S, actual_state_slope] using hsY,
      by simpa only [Function.comp_apply, S, actual_state_mass] using hmY⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hMargin
  obtain ⟨_, hX, _, hH, hMar⟩ := hMargin
  have hNear' : ∀ᶠ a in 𝓝 x, ∀ᶠ H : ℝ in 𝓝 0,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ (a, H) ≠ 0 ∧
        graphTrialMassSq δ ψ (a, H) ≠ 0 :=
    hX.mono fun _ hA => hH.mono fun _ hB => hMar hA hB
  have hu' : ∀ᶠ a in 𝓝 x, ∀ l : Fin n, ContDiffAt ℝ (↑(n + 2) : ℕ∞ω) (u l) a := by
    apply Filter.eventually_all.mpr
    intro l
    have hfin : (↑(n + 2) : ℕ∞ω) ≠ ∞ := by
      change ((↑(n + 2) : ℕ∞) : ℕ∞ω) ≠ ((⊤ : ℕ∞) : ℕ∞ω)
      exact fun h => ENat.natCast_ne_top _ (WithTop.coe_injective h)
    exact ((hu x hx l (by omega)).of_le (by exact_mod_cast horder)).eventually hfin
  have hV' : ∀ᶠ y : ST × ℝ in 𝓝 (x, θ), ∀ l : Fin n,
      ContDiffAt ℝ 2 (Function.uncurry (V l)) y := by
    apply Filter.eventually_all.mpr
    intro l
    exact ((hV x hx θ hθ l l.isLt).of_le (by
      exact_mod_cast (show 2 ≤ m + 2 by omega))).eventually (by simp)
  have hEq : graphTrialPhysicalLowerTerms p n (n - 1) δ u V
      =ᶠ[𝓝 (x, θ)] Function.uncurry
        ((graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base).lowerResidualCoeff p
          (fun l => TrialFormalData.liftSlow (f l)) V n) := by
    filter_upwards [continuous_fst.continuousAt.eventually hu', hV',
      continuous_fst.continuousAt.eventually hNear',
      continuous_fst.continuousAt.eventually (hBase x hx)] with y hy hVy hmY hBy
    exact graphTrialPhysicalLowerTerms_eq_actualLowerResidual hn δ base f V y.1 y.2
      (fun l hl => hy ⟨l, by omega⟩) (fun l hl => hVy ⟨l, hl⟩) hmY hBy
  rw [← (hEq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hbound x hx θ hθ j hj

end AcousticJetMap

end Graph

end NLW
