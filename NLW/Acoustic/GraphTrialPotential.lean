module

public import NLW.Acoustic.GraphScalarEquation
public import NLW.Acoustic.GraphTrialCoefficientJets
public import NLW.Scalar.AdjointPair
import all NLW.Scalar.AdjointPair
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The zeroth-order term of the graph trial adjoint

The physical amplitude cancels out of the input weight for conjugation by the
full density. The oscillator replacement is factored before taking spatial jets.
-/

public section

namespace NLW

open Set Metric Filter
open scoped BigOperators ContDiff RealInnerProductSpace Topology

local notation "ST" => ℝ × Space

/-- The drift is the time-space block of the mass-normalized inverse metric. -/
@[expose] noncomputable def graphTrialDrift (ψ : ST → ℝ) (i : Fin 3) (z : ST) : ℝ :=
  graphPrincipalCoefficient ψ i.succ 0 z / physicalGraphMass ψ z ^ 2

/-- The spatial matrix in the drift decomposition of the graph metric. -/
@[expose] noncomputable def graphTrialSpatialMatrix (ψ : ST → ℝ) (i j : Fin 3)
    (z : ST) : ℝ :=
  graphTrialDrift ψ i z * graphTrialDrift ψ j z + graphScalarSpatial ψ i j z

/-- The graph chart for the product coordinates of the scalar adjoint. -/
@[expose] noncomputable def graphTrialProductChart : ST ≃L[ℝ] ScalarCoordinates 3 :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))

/-- The graph transport is the half-divergence transport in the product chart. -/
@[expose] noncomputable def graphTrialTransport (ψ u : ST → ℝ) (z : ST) : ℝ :=
  scalarTransport (fun i ↦ graphTrialDrift ψ i ∘ graphTrialProductChart.symm)
    (u ∘ graphTrialProductChart.symm) (graphTrialProductChart z)

/-- The spatial divergence operator from the scalar adjoint in graph coordinates. -/
@[expose] noncomputable def graphTrialDivergence (ψ u : ST → ℝ) (z : ST) : ℝ :=
  scalarDivergenceOperator (fun i j ↦ graphTrialSpatialMatrix ψ i j ∘ graphTrialProductChart.symm)
    (u ∘ graphTrialProductChart.symm) (graphTrialProductChart z)

/-- The spatial divergence term vanishes on the constant test used to recover
the multiplication coefficient. -/
theorem graph_trial_divergence_one (ψ : ST → ℝ) (z : ST) :
    graphTrialDivergence ψ (fun _ ↦ 1) z = 0 := by
  simp [graphTrialDivergence, scalarDivergenceOperator, Function.comp_def,
    show (fun _ : ScalarCoordinates 3 ↦ (0 : ℝ)) = 0 from rfl]

/-- The reciprocal of the mass times the reciprocal square root of the physical
volume Jacobian. This is the amplitude times the inverse square root of the full density. -/
@[expose] noncomputable def graphTrialFullWeight (ψ : ST → ℝ) (z : ST) : ℝ :=
  (physicalGraphMass ψ z *
    Real.sqrt |LinearMap.det (fderiv ℝ (physicalGraphMap ψ) z).toLinearMap|)⁻¹

/-- The amplitude times the inverse square root of the full density reduces
to the graph weight for any positive amplitude. -/
theorem graph_trial_full_weight_eq {ψ : ST → ℝ} {z : ST} {A : ℝ}
    (hA : 0 < A) (hm : 0 < physicalGraphMass ψ z) :
    graphTrialFullWeight ψ z =
      A / Real.sqrt (physicalGraphMass ψ z ^ 2 * A ^ 2 *
        |LinearMap.det (fderiv ℝ (physicalGraphMap ψ) z).toLinearMap|) := by
  rw [graphTrialFullWeight, Real.sqrt_mul (by positivity : 0 ≤ physicalGraphMass ψ z ^ 2 * A ^ 2),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le, Real.sqrt_sq hA.le,
    mul_right_comm (physicalGraphMass ψ z), mul_comm _ A, div_mul_cancel_left₀ hA.ne']

/-- The leading oscillator potential, constant in space at fixed time. -/
@[expose] noncomputable def graphTrialOscillatorPotential (p : ℕ) (H P : ℝ → ℝ)
    (z : ST) : ℝ :=
  (p : ℝ) * P z.1 ^ (p - 1) / H z.1 ^ 2

/-- The graph linearization after conjugation by the square root of the full
density, with the nonlinear potential normalized using the trial amplitude. -/
@[expose] noncomputable def graphTrialFullConjugated (p : ℕ) (ψ V : ST → ℝ)
    (H : ℝ → ℝ) (u : ST → ℝ) (z : ST) : ℝ :=
  graphWaveOperator ψ (fun r ↦ graphTrialFullWeight ψ r * u r) z /
      graphCorrectionDenominator ψ (graphTrialFullWeight ψ) z +
    ((p : ℝ) * V z ^ (p - 1) / H z.1 ^ 2) * u z

/-- For the physical trial amplitude, the normalized graph expression is the
wave linearization with multiplication by the physical trial power. -/
theorem graph_trial_full_conjugated_eq_physical {p : ℕ} (hp : 1 < p) {ψ V : ST → ℝ}
    {h δ : ℝ} (hh : 0 < h) (u : ST → ℝ) (z : ST)
    (hm : 0 < physicalGraphMass ψ z)
    (hJ : LinearMap.det (fderiv ℝ (physicalGraphMap ψ) z).toLinearMap ≠ 0) :
    graphTrialFullConjugated p ψ V (acousticScale h δ) u z =
      (graphWaveOperator ψ (fun r ↦ graphTrialFullWeight ψ r * u r) z +
        (p : ℝ) * (graphTrialAmplitude p ψ h δ z * V z) ^ (p - 1) *
          (graphTrialFullWeight ψ z * u z)) /
        graphCorrectionDenominator ψ (graphTrialFullWeight ψ) z := by
  have hH : 0 < acousticScale h δ z.1 := mul_pos hh (Real.exp_pos _)
  have hd : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hp))
  have hA : graphTrialAmplitude p ψ h δ z ^ (p - 1) =
      (physicalGraphMass ψ z / acousticScale h δ z.1) ^ 2 := by
    rw [graphTrialAmplitude, ← Real.rpow_mul_natCast (div_nonneg hm.le hH.le),
      Nat.cast_sub (Nat.one_le_of_lt hp), Nat.cast_one, div_mul_cancel₀ _ hd]
    exact Real.rpow_natCast _ 2
  have hwt : graphTrialFullWeight ψ z ≠ 0 := inv_ne_zero
    (mul_ne_zero hm.ne' (Real.sqrt_pos.2 (abs_pos.mpr hJ)).ne')
  rw [graphTrialFullConjugated, mul_pow, hA, graphCorrectionDenominator]
  field_simp [hm.ne', hH.ne', hwt]


/-- The zeroth-order remainder in the adjoint formula, evaluated on the
constant function after full-density conjugation. The divergence operator
kills constants and the Lebesgue transpose preserves multiplication. -/
@[expose] noncomputable def graphTrialPotential (p : ℕ) (ψ V : ST → ℝ)
    (H P : ℝ → ℝ) (z : ST) : ℝ :=
  graphTrialFullConjugated p ψ V H (fun _ ↦ 1) z -
    graphTrialTransport ψ (graphTrialTransport ψ (fun _ ↦ 1)) z -
    graphTrialOscillatorPotential p H P z

/-- Evaluation of the full-density-conjugated operator on the constant test
recovers the transport, spatial, oscillator, and remainder terms at zero shift. -/
theorem graph_trial_full_conjugated_one_eq (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ) (z : ST) :
    graphTrialFullConjugated p ψ V H (fun _ ↦ 1) z =
      graphTrialTransport ψ (graphTrialTransport ψ (fun _ ↦ 1)) z +
      graphTrialDivergence ψ (fun _ ↦ 1) z + graphTrialOscillatorPotential p H P z +
      graphTrialPotential p ψ V H P z := by
  rw [graph_trial_divergence_one, graphTrialPotential]
  ring

/-- The difference of powers factors through the trial error divided by the
square of the oscillation scale, including where the profiles coincide. -/
theorem graph_trial_power_difference_factor (p : ℕ) (H V P : ℝ) :
    (V ^ (p - 1) - P ^ (p - 1)) / H ^ 2 =
      ((V - P) / H ^ 2) * ∑ j ∈ Finset.range (p - 1), V ^ j * P ^ (p - 1 - 1 - j) := by
  rw [← geom_sum₂_mul V P (p - 1)]
  ring

/-- The zeroth graph-wave jet gives the geometric contribution, and the
profile error is multiplied by a polynomial in the two profile values. -/
theorem graph_trial_potential_eq (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ) (z : ST) :
    graphTrialPotential p ψ V H P z =
      graphWaveJetZero ψ (graphTrialFullWeight ψ) z /
        graphCorrectionDenominator ψ (graphTrialFullWeight ψ) z -
      graphTrialTransport ψ (graphTrialTransport ψ (fun _ ↦ 1)) z +
      (p : ℝ) * (((V z - P z.1) / H z.1 ^ 2) *
        ∑ j ∈ Finset.range (p - 1), V z ^ j * P z.1 ^ (p - 1 - 1 - j)) := by
  rw [← graph_trial_power_difference_factor]
  simp only [graphTrialPotential, graphTrialFullConjugated, graphTrialOscillatorPotential,
    mul_one, graphWaveJetZero_eq_graphWaveOperator]
  ring


section SpatialBounds

variable {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}

private theorem spatial_congr {f g : ST → ℝ}
    (h : GraphSpatialJets t₀ R ρ N f) (he : EqOn f g (Ioi t₀ ×ˢ ball 0 R)) :
    GraphSpatialJets t₀ R ρ N g := by
  obtain ⟨C, hC, hb⟩ := h.bounds
  have hs a (ha : a > t₀) : EqOn (fun y ↦ f (a, y)) (fun y ↦ g (a, y)) (ball 0 R) :=
    fun y hy ↦ he ⟨ha, hy⟩
  refine ⟨fun a ha ↦ (h.smooth a ha).congr (hs a ha).symm, ⟨C, hC, ?_⟩⟩
  intro n hn a ha x hx
  rw [← iteratedFDerivWithin_of_isOpen _ isOpen_ball hx,
    iteratedFDerivWithin_congr (hs a ha).symm hx,
    iteratedFDerivWithin_of_isOpen _ isOpen_ball hx]
  exact hb n hn a ha x hx

private theorem spatial_time {P : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ a > t₀, |P a| ≤ C) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ P z.1) := by
  refine ⟨fun a _ ↦ (contDiff_const (c := P a)).contDiffOn,
    ⟨fun n ↦ if n = 0 then C else 0, fun n ↦ by change 0 ≤ (if n = 0 then C else 0); split <;> positivity, ?_⟩⟩
  intro n _ a ha x _
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ite_true,
      pow_zero, mul_one] using hP a ha
  | succ n => simp [iteratedFDeriv_const_of_ne]

private theorem spatial_const (c : ℝ) : GraphSpatialJets t₀ R ρ N (fun _ ↦ c) :=
  spatial_time (P := fun _ ↦ c) (abs_nonneg c) (fun _ _ ↦ le_rfl)

private theorem spatial_sum {ι : Type*} (s : Finset ι) {f : ι → ST → ℝ}
    (hf : ∀ i ∈ s, GraphSpatialJets t₀ R ρ N (f i)) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  obtain ⟨C, hC, hbound⟩ : ∃ C : ι → ℕ → ℝ, (∀ i ∈ s, ∀ n, 0 ≤ C i n) ∧
      ∀ i ∈ s, ∀ n : ℕ, (n : WithTop ℕ) ≤ N → ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ n (fun y ↦ f i (a, y)) x‖ ≤ C i n * ρ a ^ n := by
    have hin (i : ι) : ∃ C : ℕ → ℝ, i ∈ s → (∀ n, 0 ≤ C n) ∧
        ∀ n : ℕ, (n : WithTop ℕ) ≤ N → ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
          ‖iteratedFDeriv ℝ n (fun y ↦ f i (a, y)) x‖ ≤ C n * ρ a ^ n := by
      by_cases h : i ∈ s
      · obtain ⟨A, hA, hb⟩ := (hf i h).bounds
        exact ⟨A, fun _ ↦ ⟨hA, hb⟩⟩
      · exact ⟨0, fun hi ↦ (h hi).elim⟩
    choose C h using hin
    exact ⟨C, fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩
  refine ⟨fun a ha ↦ ContDiffOn.sum fun i hi ↦ (hf i hi).smooth a ha,
    ⟨fun n ↦ ∑ i ∈ s, C i n, fun n ↦ Finset.sum_nonneg fun i hi ↦ hC i hi n, ?_⟩⟩
  intro n hn a ha x hx
  have hdiff (i : ι) (hi : i ∈ s) : ContDiffAt ℝ n (fun y ↦ f i (a, y)) x :=
    (((hf i hi).smooth a ha).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply hdiff, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ hbound i hi n hn a ha x hx)

private theorem spatial_mul {f g : ST → ℝ} (hf : GraphSpatialJets t₀ R ρ N f)
    (hg : GraphSpatialJets t₀ R ρ N g) (hρ : ∀ a > t₀, 0 ≤ ρ a) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ f z * g z) := by
  obtain ⟨A, hA, hfA⟩ := hf.bounds
  obtain ⟨B, hB, hgB⟩ := hg.bounds
  let C (n : ℕ) := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)
  refine ⟨fun a ha ↦ (hf.smooth a ha).mul (hg.smooth a ha),
    ⟨C, fun n ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hB _), ?_⟩⟩
  intro n hn a ha x hx
  have h := norm_iteratedFDerivWithin_mul_le (hf.smooth a ha) (hg.smooth a ha)
    isOpen_ball.uniqueDiffOn hx (by simp : (n : ℕ∞ω) ≤ ∞)
  simp only [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx] at h
  refine h.trans ?_
  dsimp only [C]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hfi := hfA i ((WithTop.coe_le_coe.mpr hin).trans hn) a ha x hx
  have hgi := hgB (n - i) ((WithTop.coe_le_coe.mpr (Nat.sub_le n i)).trans hn) a ha x hx
  calc
    _ ≤ (n.choose i : ℝ) * (A i * ρ a ^ i) * (B (n - i) * ρ a ^ (n - i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfi (Nat.cast_nonneg _)) hgi (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (pow_nonneg (hρ a ha) _)))
    _ = (n.choose i : ℝ) * A i * B (n - i) * (ρ a ^ i * ρ a ^ (n - i)) := by ring
    _ = (n.choose i : ℝ) * A i * B (n - i) * ρ a ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hin]

private theorem spatial_sub {f g : ST → ℝ} (hf : GraphSpatialJets t₀ R ρ N f)
    (hg : GraphSpatialJets t₀ R ρ N g) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ f z - g z) := by
  obtain ⟨A, hA, hfA⟩ := hf.bounds
  obtain ⟨B, hB, hgB⟩ := hg.bounds
  refine ⟨fun a ha ↦ (hf.smooth a ha).sub (hg.smooth a ha),
    ⟨fun n ↦ A n + B n, fun n ↦ add_nonneg (hA n) (hB n), ?_⟩⟩
  intro n hn a ha x hx
  have hfAt := (hf.smooth a ha).contDiffAt (isOpen_ball.mem_nhds hx)
  have hgAt := (hg.smooth a ha).contDiffAt (isOpen_ball.mem_nhds hx)
  change ‖iteratedFDeriv ℝ n ((fun y ↦ f (a, y)) - fun y ↦ g (a, y)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hfAt.of_le (by simp)) (hgAt.of_le (by simp)), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hfA n hn a ha x hx) (hgB n hn a ha x hx))

private theorem spatial_pow {f : ST → ℝ} (hf : GraphSpatialJets t₀ R ρ N f)
    (hρ : ∀ a > t₀, 0 ≤ ρ a) (k : ℕ) : GraphSpatialJets t₀ R ρ N (fun z ↦ f z ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (spatial_const (t₀ := t₀) (R := R) (ρ := ρ) (N := N) 1)
  | succ k ih => simpa only [pow_succ] using spatial_mul ih hf hρ

/-- Taking the power difference at a fixed time preserves the spatial cost per
derivative of the trial and the normalized profile error. The leading
oscillation only needs a uniform value bound. -/
theorem graph_trial_power_difference_spatial_jets (p : ℕ) {H P : ℝ → ℝ} {V : ST → ℝ}
    (hρ : ∀ a > t₀, 0 ≤ ρ a) {C : ℝ} (hC : 0 ≤ C) (hP : ∀ a > t₀, |P a| ≤ C)
    (hV : GraphSpatialJets t₀ R ρ N V)
    (herror : GraphSpatialJets t₀ R ρ N (fun z ↦ (V z - P z.1) / H z.1 ^ 2)) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ (p : ℝ) * ((V z ^ (p - 1) - P z.1 ^ (p - 1)) / H z.1 ^ 2)) := by
  have hlead : GraphSpatialJets t₀ R ρ N (fun z ↦ P z.1) := spatial_time hC hP
  have hpoly : GraphSpatialJets t₀ R ρ N
      (fun z ↦ ∑ j ∈ Finset.range (p - 1), V z ^ j * P z.1 ^ (p - 1 - 1 - j)) :=
    spatial_sum _ fun j _ ↦ spatial_mul (spatial_pow hV hρ j) (spatial_pow hlead hρ _) hρ
  exact spatial_congr (spatial_mul (spatial_const (p : ℝ)) (spatial_mul herror hpoly hρ) hρ)
    (fun z _ ↦ by rw [graph_trial_power_difference_factor])

end SpatialBounds


section MixedBounds

variable {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
local notation "Ω" => Set.prod (Ioi t₀) (ball (0 : Space) R)
local notation "∂ᵢ" => spacetimeBasisPartial

private theorem spatial_rpow {f : ST → ℝ} (hf : GraphSpatialJets t₀ R ρ N f)
    (hρ : ∀ a > t₀, 0 ≤ ρ a) (hN : 0 ≤ N) {b : ℝ} (hb : 0 < b)
    (hflo : ∀ z ∈ Ω, b ≤ f z) (e : ℝ) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ f z ^ e) := by
  classical
  obtain ⟨A, hA, hfA⟩ := hf.bounds
  let s := Ioi (0 : ℝ)
  let K := Icc b (A 0)
  let g := fun y : ℝ ↦ y ^ e
  have hg : ContDiffOn ℝ ∞ g s :=
    fun _ hy ↦ (contDiffAt_id.rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt
  have hfs (a : ℝ) (ha : a > t₀) : MapsTo (fun y ↦ f (a, y)) (ball 0 R) K := by
    intro x hx
    have h := hfA 0 hN a ha x hx
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs] at h
    exact ⟨hflo (a, x) ⟨ha, hx⟩, (le_abs_self _).trans h⟩
  have hKs : K ⊆ s := fun _ hy ↦ hb.trans_le hy.1
  have hbnd (i : ℕ) : ∃ B ≥ (0 : ℝ), ∀ y ∈ K, ‖iteratedFDerivWithin ℝ i g s y‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := b) (b := A 0)).bddAbove_image
      ((hg.continuousOn_iteratedFDerivWithin (by simp : (i : ℕ∞ω) ≤ ∞)
        isOpen_Ioi.uniqueDiffOn).norm.mono hKs)
    exact ⟨max 0 B, le_max_left _ _, fun y hy ↦ (hB ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩
  choose B hB hgB using hbnd
  let D (n : ℕ) := 1 + ∑ i ∈ Finset.range (n + 1), A i
  have hD (n : ℕ) : 1 ≤ D n := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hA i)
  let C (n : ℕ) := ∑ i ∈ Finset.range (n + 1), B i
  have hC (n : ℕ) : 0 ≤ C n := Finset.sum_nonneg fun i _ ↦ hB i
  refine ⟨fun a ha ↦ hg.comp (hf.smooth a ha) (fun x hx ↦ hKs (hfs a ha hx)),
    ⟨fun n ↦ n.factorial * C n * D n ^ n, fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC n))
      (pow_nonneg (zero_le_one.trans (hD n)) _), ?_⟩⟩
  intro n hn a ha x hx
  have houter (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i g s (f (a, x))‖ ≤ C n :=
    (hgB i _ (hfs a ha hx)).trans
      (Finset.single_le_sum (fun k _ ↦ hB k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hinner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun y ↦ f (a, y)) (ball 0 R) x‖ ≤ (D n * ρ a) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx, mul_pow]
    refine (hfA i ((WithTop.coe_le_coe.mpr hin).trans hn) a ha x hx).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hρ a ha) _))
    calc
      A i ≤ ∑ k ∈ Finset.range (n + 1), A k :=
        Finset.single_le_sum (fun k _ ↦ hA k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
      _ ≤ D n := le_add_of_nonneg_left zero_le_one
      _ ≤ D n ^ i := by
        simpa only [pow_one] using pow_le_pow_right₀ (hD n) hi
  have h := norm_iteratedFDerivWithin_comp_le hg (hf.smooth a ha)
    (by simp : (n : ℕ∞ω) ≤ ∞) isOpen_Ioi.uniqueDiffOn isOpen_ball.uniqueDiffOn
    (fun y hy ↦ hKs (hfs a ha hy)) hx houter hinner
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx, mul_pow, ← mul_assoc] at h
  exact h

/-- Spatial jets of a jointly smooth graph field after a fixed number of
additional spacetime coordinate derivatives. -/
@[expose] def GraphFixedJets (t₀ R : ℝ) (ρ : ℝ → ℝ) (N : WithTop ℕ) :
    ℕ → (ST → ℝ) → Prop
  | 0, f => ContDiffOn ℝ ∞ f (Ioi t₀ ×ˢ ball 0 R) ∧ GraphSpatialJets t₀ R ρ N f
  | k + 1, f => GraphFixedJets t₀ R ρ N k f ∧
      ∀ i, GraphFixedJets t₀ R ρ N k (spacetimeBasisPartial i f)

private theorem fixed_smooth {k : ℕ} {f : ST → ℝ} (h : GraphFixedJets t₀ R ρ N k f) :
    ContDiffOn ℝ ∞ f Ω := by
  induction k with
  | zero => exact h.1
  | succ _ ih => exact ih h.1

/-- The unshifted spatial jets are included at every additional derivative order. -/
theorem GraphFixedJets.spatial {k : ℕ} {f : ST → ℝ} (h : GraphFixedJets t₀ R ρ N k f) :
    GraphSpatialJets t₀ R ρ N f := by
  induction k with
  | zero => exact h.2
  | succ _ ih => exact ih h.1

private theorem fixed_congr {k : ℕ} {f g : ST → ℝ}
    (h : GraphFixedJets t₀ R ρ N k f) (he : EqOn f g Ω) :
    GraphFixedJets t₀ R ρ N k g := by
  induction k generalizing f g with
  | zero => exact ⟨h.1.congr he.symm, spatial_congr h.2 he⟩
  | succ _ ih =>
    refine ⟨ih h.1 he, fun i ↦ ih (h.2 i) fun z hz ↦ ?_⟩
    have hloc : f =ᶠ[𝓝 z] g := Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_ball).mem_nhds hz) he
    exact congrArg (fun L : ST →L[ℝ] ℝ ↦ L (spacetimeBasisDirection i)) hloc.fderiv_eq

private theorem fixed_const (c : ℝ) (k : ℕ) :
    GraphFixedJets t₀ R ρ N k (fun _ ↦ c) := by
  induction k generalizing c with
  | zero => exact ⟨contDiff_const.contDiffOn, spatial_const c⟩
  | succ _ ih =>
    refine ⟨ih c, fun i ↦ fixed_congr (ih 0) fun z _ ↦ ?_⟩
    simp [spacetimeBasisPartial]

private theorem fixed_sub {k : ℕ} {f g : ST → ℝ}
    (hf : GraphFixedJets t₀ R ρ N k f) (hg : GraphFixedJets t₀ R ρ N k g) :
    GraphFixedJets t₀ R ρ N k (fun z ↦ f z - g z) := by
  induction k generalizing f g with
  | zero => exact ⟨hf.1.sub hg.1, spatial_sub hf.2 hg.2⟩
  | succ _ ih =>
    refine ⟨ih hf.1 hg.1, fun i ↦ fixed_congr (ih (hf.2 i) (hg.2 i)) fun z hz ↦ ?_⟩
    have hnh := (isOpen_Ioi.prod isOpen_ball).mem_nhds hz
    have hf' := ((fixed_smooth hf.1).contDiffAt hnh).differentiableAt (by simp)
    have hg' := ((fixed_smooth hg.1).contDiffAt hnh).differentiableAt (by simp)
    simp only [spacetimeBasisPartial, fderiv_fun_sub hf' hg', sub_apply]

private theorem fixed_add {k : ℕ} {f g : ST → ℝ}
    (hf : GraphFixedJets t₀ R ρ N k f) (hg : GraphFixedJets t₀ R ρ N k g) :
    GraphFixedJets t₀ R ρ N k (fun z ↦ f z + g z) :=
  fixed_congr (fixed_sub hf (fixed_sub (fixed_const 0 k) hg)) fun z _ ↦ by ring

private theorem fixed_mul {k : ℕ} {f g : ST → ℝ} (hρ : ∀ a > t₀, 0 ≤ ρ a)
    (hf : GraphFixedJets t₀ R ρ N k f) (hg : GraphFixedJets t₀ R ρ N k g) :
    GraphFixedJets t₀ R ρ N k (fun z ↦ f z * g z) := by
  induction k generalizing f g with
  | zero => exact ⟨hf.1.mul hg.1, spatial_mul hf.2 hg.2 hρ⟩
  | succ _ ih =>
    refine ⟨ih hf.1 hg.1, fun i ↦ fixed_congr
      (fixed_add (ih hf.1 (hg.2 i)) (ih (hf.2 i) hg.1)) fun z hz ↦ ?_⟩
    have hnh := (isOpen_Ioi.prod isOpen_ball).mem_nhds hz
    have hf' := ((fixed_smooth hf.1).contDiffAt hnh).differentiableAt (by simp)
    have hg' := ((fixed_smooth hg.1).contDiffAt hnh).differentiableAt (by simp)
    simp only [spacetimeBasisPartial, fderiv_fun_mul hf' hg', add_apply, smul_apply, smul_eq_mul]
    ring

private theorem fixed_sum {ι : Type*} {k : ℕ} (s : Finset ι) {f : ι → ST → ℝ}
    (hf : ∀ i ∈ s, GraphFixedJets t₀ R ρ N k (f i)) :
    GraphFixedJets t₀ R ρ N k (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (fixed_const (t₀ := t₀) (R := R) (ρ := ρ) (N := N) 0 k)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact fixed_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem fixed_rpow {k : ℕ} {f : ST → ℝ} (hρ : ∀ a > t₀, 0 ≤ ρ a)
    (hN : 0 ≤ N) {b : ℝ} (hb : 0 < b) (hflo : ∀ z ∈ Ω, b ≤ f z)
    (hf : GraphFixedJets t₀ R ρ N k f) (e : ℝ) :
    GraphFixedJets t₀ R ρ N k (fun z ↦ f z ^ e) := by
  induction k generalizing e with
  | zero =>
    refine ⟨fun z hz ↦ ?_, spatial_rpow hf.2 hρ hN hb hflo e⟩
    exact (((hf.1.contDiffAt ((isOpen_Ioi.prod isOpen_ball).mem_nhds hz)).rpow_const_of_ne
      (ne_of_gt (hb.trans_le (hflo z hz))))).contDiffWithinAt
  | succ k ih =>
    refine ⟨ih hf.1 e, fun i ↦ fixed_congr
      (fixed_mul hρ (fixed_mul hρ (fixed_const e k) (ih hf.1 (e - 1))) (hf.2 i)) fun z hz ↦ ?_⟩
    have hnh := (isOpen_Ioi.prod isOpen_ball).mem_nhds hz
    have hf' := ((fixed_smooth hf.1).contDiffAt hnh).differentiableAt (by simp)
    have he := (Real.hasDerivAt_rpow_const (p := e) (Or.inl (ne_of_gt (hb.trans_le (hflo z hz))))).hasFDerivAt
    change _ = fderiv ℝ ((fun x : ℝ ↦ x ^ e) ∘ f) z (spacetimeBasisDirection i)
    rw [(he.comp z hf'.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, spacetimeBasisPartial]
    ring

end MixedBounds


section SlowWave

local notation "∂ᵢ" => spacetimeBasisPartial

private noncomputable def graphLogTime (ψ : ST → ℝ) (z : ST) : ℝ := z.1 + ψ z

/-- Cartesian graph velocities with the common physical-time singular factor removed. -/
@[expose] noncomputable def graphSlowVelocity (ψ : ST → ℝ) (v z : ST) : ST :=
  let u := v.2 + v.1 • z.2
  ((v.1 - fderiv ℝ ψ z (0, u)) / phaseGraphSlope 1 ψ z, u)

private noncomputable def graphSlowComponent (ψ : ST → ℝ) (v : ST) (i : Fin 4)
    (z : ST) : ℝ := boxCoordinates (graphSlowVelocity ψ v z) i

private noncomputable def graphSlowWeight (ψ : ST → ℝ) (z : ST) : ℝ :=
  (phaseGraphSlope 1 ψ z) ^ (1 / 2 : ℝ) * (physicalGraphRadicand ψ z) ^ (-(1 / 2) : ℝ)

private noncomputable def graphSlowMass (ψ : ST → ℝ) (z : ST) : ℝ :=
  Real.sqrt (physicalGraphRadicand ψ z) / phaseGraphSlope 1 ψ z

private theorem graphPhysicalVector_eq_exp_smul (ψ : ST → ℝ) (v z : ST) :
    graphPhysicalVector ψ v z = Real.exp (graphLogTime ψ z) • graphSlowVelocity ψ v z := by
  simp only [graphPhysicalVector, graphSlowVelocity, graphLogTime, Prod.smul_mk, smul_eq_mul,
    ← Real.exp_neg, div_eq_mul_inv, mul_inv_rev, neg_neg]
  congr 1
  ring

private theorem graphTrialFullWeight_eq_exp_mul {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hr : 0 < physicalGraphRadicand ψ z)
    (hw : 0 < phaseGraphSlope 1 ψ z) :
    graphTrialFullWeight ψ z = Real.exp (graphLogTime ψ z) * graphSlowWeight ψ z := by
  have hw' : 0 < 1 + fderiv ℝ ψ z (1, 0) := by simpa only [phaseGraphSlope, one_mul] using hw
  rw [graphTrialFullWeight, abs_det_fderiv_physicalGraphMap hψ hw']
  rw [show 1 + fderiv ℝ ψ z (1, 0) = phaseGraphSlope 1 ψ z by simp [phaseGraphSlope]]
  rw [Real.sqrt_mul (Real.exp_pos _).le, show Real.sqrt (Real.exp (-4 * (z.1 + ψ z))) =
    Real.exp (-2 * (z.1 + ψ z)) by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
      congr 1
      ring]
  rw [graphSlowWeight, ← Real.sqrt_eq_rpow, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
  unfold physicalGraphMass graphLogTime
  rw [show Real.exp (-2 * (z.1 + ψ z)) =
    (Real.exp (z.1 + ψ z))⁻¹ ^ 2 by
      rw [← Real.exp_neg, pow_two, ← Real.exp_add]
      congr 1
      ring]
  have hws := Real.sq_sqrt hw.le
  field_simp [(Real.exp_pos (z.1 + ψ z)).ne', hw.ne', (Real.sqrt_pos.2 hr).ne',
    (Real.sqrt_pos.2 hw).ne']
  rw [hws]

private theorem basis_eval (L : ST →L[ℝ] ℝ) (v : ST) :
    L v = ∑ i, boxCoordinates v i * L (spacetimeBasisDirection i) := by
  have hv : ∑ i, boxCoordinates v i • spacetimeBasisDirection i = v := by
    apply boxCoordinates.injective
    rw [map_sum]
    simp only [map_smul, boxCoordinates_spacetimeBasisDirection]
    ext j
    simp [Pi.single_apply]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L hv.symm

private noncomputable def graphSlowDerivative (ψ : ST → ℝ) (v : ST) (k : ℝ)
    (f : ST → ℝ) (z : ST) : ℝ :=
  (∑ i, graphSlowComponent ψ v i z * ∂ᵢ i f z) +
    k * (∑ i, graphSlowComponent ψ v i z * ∂ᵢ i (graphLogTime ψ) z) * f z

private theorem graphPhysicalDerivative_exp_mul {ψ f : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hf : DifferentiableAt ℝ f z) (v : ST) (k : ℝ) :
    graphPhysicalDerivative ψ v (fun r ↦ Real.exp (k * graphLogTime ψ r) * f r) z =
      Real.exp ((k + 1) * graphLogTime ψ z) * graphSlowDerivative ψ v k f z := by
  have hs : DifferentiableAt ℝ (graphLogTime ψ) z := differentiableAt_fst.add hψ
  have he := ((hs.hasFDerivAt.const_mul k).exp)
  rw [graphPhysicalDerivative, graphPhysicalVector_eq_exp_smul,
    fderiv_fun_mul he.differentiableAt hf, he.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    map_smul, graphSlowDerivative, spacetimeBasisPartial, graphSlowComponent]
  rw [← basis_eval, ← basis_eval, show (k + 1) * graphLogTime ψ z =
    k * graphLogTime ψ z + graphLogTime ψ z by ring, Real.exp_add]
  ring

private theorem contDiffOn_graphSlowWeight {Ω : Set ST} (hΩ : IsOpen Ω) {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hr : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z) :
    ContDiffOn ℝ ∞ (graphSlowWeight ψ) Ω := by
  intro z hz
  have hψz := hψ.contDiffAt (hΩ.mem_nhds hz)
  exact (((contDiffAt_physical_graph_slope hψz).rpow_const_of_ne (hw z hz).ne').mul
    ((contDiffAt_physicalGraphRadicand hψz).rpow_const_of_ne (hr z hz).ne')).contDiffWithinAt

private theorem graph_wave_zero_eq_slow {Ω : Set ST} (hΩ : IsOpen Ω) {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hr : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hv : ∀ v i, ContDiffOn ℝ ∞ (graphSlowComponent ψ v i) Ω) {z : ST} (hz : z ∈ Ω) :
    graphWaveJetZero ψ (graphTrialFullWeight ψ) z /
        graphCorrectionDenominator ψ (graphTrialFullWeight ψ) z =
      graphWaveTrace (fun v ↦ graphSlowDerivative ψ v 2
        (graphSlowDerivative ψ v 1 (graphSlowWeight ψ)) z) /
        (graphSlowMass ψ z ^ 2 * graphSlowWeight ψ z) := by
  have hK := contDiffOn_graphSlowWeight hΩ hψ hr hw
  have hs : ContDiffOn ℝ ∞ (graphLogTime ψ) Ω := contDiff_fst.contDiffOn.add hψ
  have hpartial {f : ST → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin 4) :
      ContDiffOn ℝ ∞ (∂ᵢ i f) Ω := fun r hmem ↦
    (((hf.contDiffAt (hΩ.mem_nhds hmem)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hinner (v : ST) : ContDiffOn ℝ ∞ (graphSlowDerivative ψ v 1 (graphSlowWeight ψ)) Ω := by
    unfold graphSlowDerivative
    exact (ContDiffOn.sum fun i _ ↦ (hv v i).mul (hpartial hK i)).add
      ((contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ (hv v i).mul (hpartial hs i))).mul hK)
  have hdir (v : ST) :
      graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v (graphTrialFullWeight ψ)) z =
        Real.exp (3 * graphLogTime ψ z) * graphSlowDerivative ψ v 2
          (graphSlowDerivative ψ v 1 (graphSlowWeight ψ)) z := by
    have hloc : graphPhysicalDerivative ψ v (graphTrialFullWeight ψ) =ᶠ[𝓝 z]
        fun r ↦ Real.exp (2 * graphLogTime ψ r) * graphSlowDerivative ψ v 1 (graphSlowWeight ψ) r := by
      filter_upwards [hΩ.mem_nhds hz] with r hmem
      have hrd := (hψ.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)
      have hwt : graphTrialFullWeight ψ =ᶠ[𝓝 r]
          fun u ↦ Real.exp (1 * graphLogTime ψ u) * graphSlowWeight ψ u := by
        filter_upwards [hΩ.mem_nhds hmem] with u hu
        rw [one_mul, graphTrialFullWeight_eq_exp_mul
          ((hψ.contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by simp)) (hr u hu) (hw u hu)]
      unfold graphPhysicalDerivative
      rw [hwt.fderiv_eq]
      change graphPhysicalDerivative ψ v _ r = _
      rw [graphPhysicalDerivative_exp_mul hrd
        ((hK.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp))]
      norm_num
    change fderiv ℝ (graphPhysicalDerivative ψ v (graphTrialFullWeight ψ)) z
      (graphPhysicalVector ψ v z) = _
    rw [hloc.fderiv_eq]
    change graphPhysicalDerivative ψ v _ z = _
    rw [graphPhysicalDerivative_exp_mul ((hψ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
      (((hinner v).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))]
    norm_num
  rw [graphWaveJetZero_eq_graphWaveOperator, graphCorrectionDenominator,
    graphTrialFullWeight_eq_exp_mul ((hψ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
      (hr z hz) (hw z hz)]
  change graphWaveTrace (fun v ↦ graphPhysicalDerivative ψ v
    (graphPhysicalDerivative ψ v (graphTrialFullWeight ψ)) z) / _ = _
  simp_rw [hdir]
  rw [show graphWaveTrace (fun v ↦ Real.exp (3 * graphLogTime ψ z) *
      graphSlowDerivative ψ v 2 (graphSlowDerivative ψ v 1 (graphSlowWeight ψ)) z) =
      Real.exp (3 * graphLogTime ψ z) * graphWaveTrace (fun v ↦
        graphSlowDerivative ψ v 2 (graphSlowDerivative ψ v 1 (graphSlowWeight ψ)) z) from
    map_smul graphWaveTrace _ _]
  change _ / ((Real.exp (graphLogTime ψ z) * graphSlowMass ψ z) ^ 2 *
    (Real.exp (graphLogTime ψ z) * graphSlowWeight ψ z)) = _
  rw [show (Real.exp (graphLogTime ψ z) * graphSlowMass ψ z) ^ 2 *
      (Real.exp (graphLogTime ψ z) * graphSlowWeight ψ z) =
      Real.exp (3 * graphLogTime ψ z) * (graphSlowMass ψ z ^ 2 * graphSlowWeight ψ z) by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul]
    ring, mul_div_mul_left _ _ (Real.exp_pos _).ne']

end SlowWave


section GeometricBounds

variable {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
local notation "Ω" => Set.prod (Ioi t₀) (ball (0 : Space) R)
local notation "∂ᵢ" => spacetimeBasisPartial

private theorem fixed_coordinate (hρ : ∀ a > t₀, 1 ≤ ρ a) (j : Fin 3) (k : ℕ) :
    GraphFixedJets t₀ R ρ N k (fun z : ST ↦ z.2 j) := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj j
  let F : ST →L[ℝ] ℝ := L.comp (ContinuousLinearMap.snd ℝ ℝ Space)
  change GraphFixedJets t₀ R ρ N k F
  induction k with
  | zero =>
    refine ⟨F.contDiff.contDiffOn, fun _ _ ↦ L.contDiff.contDiffOn, ?_⟩
    refine ⟨fun n ↦ if n = 0 then ‖L‖ * max 0 R else ‖L‖,
      fun n ↦ by change 0 ≤ (if n = 0 then ‖L‖ * max 0 R else ‖L‖); split <;> positivity, ?_⟩
    intro n _ a ha x hx
    change ‖iteratedFDeriv ℝ n L x‖ ≤ _
    cases n with
    | zero =>
      simp only [norm_iteratedFDeriv_zero, ite_true, pow_zero, mul_one]
      exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left
        ((mem_ball_zero_iff.mp hx).le.trans (le_max_right 0 R)) (norm_nonneg _))
    | succ n =>
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (L : Space → ℝ) = fun _ ↦ L from
        funext fun x ↦ L.fderiv]
      cases n with
      | zero =>
        simp only [norm_iteratedFDeriv_zero, Nat.zero_add, ite_eq_right Nat.one_ne_zero, pow_one]
        exact le_mul_of_one_le_right (norm_nonneg _) (hρ a ha)
      | succ n =>
        simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero,
          ite_eq_right (Nat.succ_ne_zero _)]
        exact mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (hρ a ha)) _)
  | succ k ih =>
    exact ⟨ih, fun i ↦ fixed_congr (fixed_const (F (spacetimeBasisDirection i)) k)
      fun z _ ↦ by rw [spacetimeBasisPartial, F.fderiv]⟩

private theorem fixed_logTime_partial {k : ℕ} {ψ : ST → ℝ}
    (hψ : GraphFixedJets t₀ R ρ N (k + 1) ψ) (i : Fin 4) :
    GraphFixedJets t₀ R ρ N k (∂ᵢ i (graphLogTime ψ)) := by
  refine fixed_congr (fixed_add (fixed_const (spacetimeBasisDirection i).1 k)
    (hψ.2 i)) fun z hz ↦ ?_
  have hψz := ((fixed_smooth hψ.1).contDiffAt
    ((isOpen_Ioi.prod isOpen_ball).mem_nhds hz)).differentiableAt (by simp)
  change _ = fderiv ℝ (fun z : ST ↦ z.1 + ψ z) z (spacetimeBasisDirection i)
  simp [spacetimeBasisPartial, fderiv_fun_add differentiableAt_fst hψz, fderiv_fst]

private theorem fixed_slope {k : ℕ} {ψ : ST → ℝ} (hψ : GraphFixedJets t₀ R ρ N (k + 1) ψ) :
    GraphFixedJets t₀ R ρ N k (phaseGraphSlope 1 ψ) :=
  fixed_congr (fixed_add (fixed_const 1 k) (hψ.2 0)) fun z _ ↦ by
    simp [phaseGraphSlope, spacetimeBasisPartial]

private theorem fixed_slowComponent {k : ℕ} {ψ : ST → ℝ}
    (hρ : ∀ a > t₀, 1 ≤ ρ a) (hN : 0 ≤ N)
    (hψ : GraphFixedJets t₀ R ρ N (k + 1) ψ) {b : ℝ} (hb : 0 < b)
    (hw : ∀ z ∈ Ω, b ≤ phaseGraphSlope 1 ψ z) (v : ST) (i : Fin 4) :
    GraphFixedJets t₀ R ρ N k (graphSlowComponent ψ v i) := by
  have hρ' a ha := zero_le_one.trans (hρ a ha)
  have hu (j : Fin 3) : GraphFixedJets t₀ R ρ N k (fun z : ST ↦ (v.2 + v.1 • z.2) j) := by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      fixed_add (fixed_const (v.2 j) k)
        (fixed_mul hρ' (fixed_const v.1 k) (fixed_coordinate hρ j k))
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hsum : GraphFixedJets t₀ R ρ N k (fun z : ST ↦
        ∑ j : Fin 3, (v.2 + v.1 • z.2) j * ∂ᵢ j.succ ψ z) :=
      fixed_sum Finset.univ (fun j _ ↦ fixed_mul hρ' (hu j) (hψ.2 j.succ))
    have hinv := fixed_rpow hρ' hN hb hw (fixed_slope hψ) (-1)
    refine fixed_congr (fixed_mul hρ' (fixed_sub (fixed_const v.1 k) hsum) hinv) fun z _ ↦ ?_
    have h := basis_eval (fderiv ℝ ψ z) (0, v.2 + v.1 • z.2)
    rw [Fin.sum_univ_succ] at h
    simp only [boxCoordinates_zero, boxCoordinates_succ, zero_mul, zero_add] at h
    simp only [graphSlowComponent, graphSlowVelocity, boxCoordinates_zero, ← h,
      spacetimeBasisPartial, Real.rpow_neg_one, div_eq_mul_inv]
  · exact fixed_congr (hu j) fun z _ ↦ by
      rw [graphSlowComponent, boxCoordinates_succ, graphSlowVelocity]

private theorem fixed_trace {k : ℕ} {f : ST → ST → ℝ}
    (hf : ∀ v, GraphFixedJets t₀ R ρ N k (f v)) :
    GraphFixedJets t₀ R ρ N k (fun z ↦ graphWaveTrace (fun v ↦ f v z)) :=
  fixed_sub (hf (1, 0)) (fixed_sum Finset.univ fun i _ ↦
    hf (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

private theorem fixed_slowDerivative {k : ℕ} {ψ f : ST → ℝ}
    (hρ : ∀ a > t₀, 0 ≤ ρ a)
    (hv : ∀ v i, GraphFixedJets t₀ R ρ N k (graphSlowComponent ψ v i))
    (hs : ∀ i, GraphFixedJets t₀ R ρ N k (∂ᵢ i (graphLogTime ψ)))
    (hf : GraphFixedJets t₀ R ρ N (k + 1) f) (v : ST) (l : ℝ) :
    GraphFixedJets t₀ R ρ N k (graphSlowDerivative ψ v l f) :=
  fixed_add (fixed_sum Finset.univ fun i _ ↦ fixed_mul hρ (hv v i) (hf.2 i))
    (fixed_mul hρ (fixed_mul hρ (fixed_const l k)
      (fixed_sum Finset.univ fun i _ ↦ fixed_mul hρ (hv v i) (hs i))) hf.1)

private theorem graph_principal_eq_exp_sq_mul_trace (ψ : ST → ℝ) (i j : Fin 4) (z : ST) :
    graphPrincipalCoefficient ψ i j z = Real.exp (graphLogTime ψ z) ^ 2 *
      graphWaveTrace (fun v ↦ graphSlowComponent ψ v i z * graphSlowComponent ψ v j z) := by
  have h (v : ST) (l : Fin 4) :
      graphPhysicalComponent ψ v l z =
        Real.exp (graphLogTime ψ z) * graphSlowComponent ψ v l z := by
    simp only [graphPhysicalComponent, graphPhysicalVector_eq_exp_smul, map_smul,
      Pi.smul_apply, smul_eq_mul, graphSlowComponent]
  rw [← one_mul (graphPrincipalCoefficient ψ i j z),
    ← graph_wave_jet_principal_eq_weight_mul ψ (fun _ ↦ 1) i j z]
  unfold graphWaveJetPrincipal
  rw [one_mul]
  simp_rw [h, show ∀ (c x y : ℝ), (c * x) * (c * y) = c ^ 2 * (x * y) by
    intro c x y; ring]
  exact map_smul graphWaveTrace _ _

private theorem graph_trial_normalized_principal_eq_slow (ψ : ST → ℝ) (i j : Fin 4) (z : ST) :
    graphPrincipalCoefficient ψ i j z / physicalGraphMass ψ z ^ 2 =
      graphWaveTrace (fun v ↦ graphSlowComponent ψ v i z * graphSlowComponent ψ v j z) /
        graphSlowMass ψ z ^ 2 := by
  rw [graph_principal_eq_exp_sq_mul_trace]
  change _ / (Real.exp (graphLogTime ψ z) * graphSlowMass ψ z) ^ 2 = _
  rw [mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (Real.exp_pos _).ne')

private theorem fixed_radicand {k : ℕ} {ψ : ST → ℝ}
    (hρ : ∀ a > t₀, 1 ≤ ρ a) (hN : 0 ≤ N)
    (hψ : GraphFixedJets t₀ R ρ N (k + 1) ψ) {w : ℝ} (hw : 0 < w)
    (hwlo : ∀ z ∈ Ω, w ≤ phaseGraphSlope 1 ψ z)
    (hr : ∀ z ∈ Ω, 0 ≤ physicalGraphRadicand ψ z) :
    GraphFixedJets t₀ R ρ N k (physicalGraphRadicand ψ) := by
  have hρ' a ha := zero_le_one.trans (hρ a ha)
  have hv v := fixed_slowComponent hρ hN hψ hw hwlo v 0
  have hs := fixed_slope hψ
  refine fixed_congr (fixed_mul hρ' (fixed_mul hρ' hs hs)
    (fixed_trace fun v ↦ fixed_mul hρ' (hv v) (hv v))) fun z hz ↦ ?_
  have hdiff := ((fixed_smooth hψ).contDiffAt
    ((isOpen_Ioi.prod isOpen_ball).mem_nhds hz)).differentiableAt (by simp)
  have he := graph_principal_coefficient_time_time_eq_mass_sq hdiff (hr z hz)
  rw [graph_principal_eq_exp_sq_mul_trace] at he
  change _ = (Real.exp (graphLogTime ψ z) * graphSlowMass ψ z) ^ 2 at he
  rw [mul_pow, mul_right_inj' (pow_ne_zero _ (Real.exp_pos _).ne'), graphSlowMass, div_pow,
    Real.sq_sqrt (hr z hz)] at he
  rw [he, ← pow_two]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 (hw.trans_le (hwlo z hz)).ne')

private theorem chart_symm_fderiv {f : ST → ℝ} {z : ST} (hf : DifferentiableAt ℝ f z)
    (d : ScalarCoordinates 3) :
    fderiv ℝ (f ∘ graphTrialProductChart.symm) (graphTrialProductChart z) d =
      fderiv ℝ f z (graphTrialProductChart.symm d) := by
  let e := graphTrialProductChart
  have h' := (hf.hasFDerivAt.comp (e z) (by simpa only [e.symm_apply_apply] using
    (e.symm.hasFDerivAt (x := e z)))).fderiv
  exact congrArg (fun L : ScalarCoordinates 3 →L[ℝ] ℝ ↦ L d) h'

private theorem graph_trial_transport_apply {ψ u : ST → ℝ} {z : ST}
    (hu : DifferentiableAt ℝ u z) (hB : ∀ i, DifferentiableAt ℝ (graphTrialDrift ψ i) z) :
    graphTrialTransport ψ u z =
      ∂ᵢ 0 u z + ∑ i : Fin 3, (graphTrialDrift ψ i z * ∂ᵢ i.succ u z +
        (1 / 2 : ℝ) * ∂ᵢ i.succ (graphTrialDrift ψ i) z * u z) := by
  have htime : graphTrialProductChart.symm (1, 0) = spacetimeBasisDirection 0 := by
    apply graphTrialProductChart.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, spacetimeBasisDirection_zero]
    simp [graphTrialProductChart]
  have hspace (i : Fin 3) :
      graphTrialProductChart.symm (scalarSpatialDirection i) = spacetimeBasisDirection i.succ := by
    rw [scalarSpatialDirection, spacetimeBasisDirection_succ]
    rfl
  have hprod (i : Fin 3) :
      (graphTrialDrift ψ i ∘ graphTrialProductChart.symm) * (u ∘ graphTrialProductChart.symm) =
        (fun r ↦ graphTrialDrift ψ i r * u r) ∘ graphTrialProductChart.symm := rfl
  simp only [graphTrialTransport, scalarTransport, scalarSkewDirection, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [chart_symm_fderiv hu, htime]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hBu : DifferentiableAt ℝ (fun r ↦ graphTrialDrift ψ i r * u r) z := (hB i).mul hu
  rw [hprod, Pi.mul_apply, chart_symm_fderiv hu, chart_symm_fderiv hBu, hspace,
    fderiv_fun_mul (hB i) hu]
  simp only [spacetimeBasisPartial, add_apply, smul_apply, smul_eq_mul, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  ring

private noncomputable def graphTrialHalfDiv (ψ : ST → ℝ) (z : ST) : ℝ :=
  ∑ i : Fin 3, (1 / 2 : ℝ) * ∂ᵢ i.succ (graphTrialDrift ψ i) z

private theorem graph_trial_transport_one_eq {U : Set ST} {ψ : ST → ℝ}
    (hΩ : IsOpen U) (hB : ∀ i, ContDiffOn ℝ ∞ (graphTrialDrift ψ i) U) :
    EqOn (graphTrialTransport ψ (fun _ ↦ 1)) (graphTrialHalfDiv ψ) U := by
  intro z hz
  rw [graph_trial_transport_apply (differentiableAt_const (c := (1 : ℝ)))
    (fun i ↦ ((hB i).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))]
  simp [spacetimeBasisPartial, graphTrialHalfDiv]

end GeometricBounds


section PotentialBounds

variable {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
local notation "Ω" => Set.prod (Ioi t₀) (ball (0 : Space) R)
local notation "∂ᵢ" => spacetimeBasisPartial

private theorem fixed_normalized_principal {k : ℕ} {ψ : ST → ℝ}
    (hρ : ∀ a > t₀, 0 ≤ ρ a) (hN : 0 ≤ N)
    (hv : ∀ v i, GraphFixedJets t₀ R ρ N k (graphSlowComponent ψ v i))
    (hw : GraphFixedJets t₀ R ρ N k (phaseGraphSlope 1 ψ))
    (hr : GraphFixedJets t₀ R ρ N k (physicalGraphRadicand ψ))
    {r : ℝ} (hr₀ : 0 < r)
    (hrl : ∀ z ∈ Ω, r ≤ physicalGraphRadicand ψ z) (i j : Fin 4) :
    GraphFixedJets t₀ R ρ N k
      (fun z ↦ graphPrincipalCoefficient ψ i j z / physicalGraphMass ψ z ^ 2) := by
  refine fixed_congr (fixed_mul hρ
    (fixed_trace fun v ↦ fixed_mul hρ (hv v i) (hv v j))
    (fixed_mul hρ (fixed_mul hρ hw hw) (fixed_rpow hρ hN hr₀ hrl hr (-1)))) fun z hz ↦ ?_
  rw [graph_trial_normalized_principal_eq_slow, graphSlowMass, div_pow,
    Real.sq_sqrt (hr₀.trans_le (hrl z hz)).le, Real.rpow_neg_one,
    div_div_eq_mul_div, div_eq_mul_inv, pow_two]
  ring

/-- The drift and spatial matrix preserve the spatial derivative cost,
including after any fixed number of coordinate derivatives available from the
graph. In particular three slow time derivatives use four additional graph
directions. -/
theorem graph_trial_metric_fixed_jets {k : ℕ} {ψ : ST → ℝ}
    (hρ : ∀ a > t₀, 1 ≤ ρ a) (hN : 0 ≤ N)
    (hψ : GraphFixedJets t₀ R ρ N (k + 1) ψ)
    {w r : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hwlo : ∀ z ∈ Ω, w ≤ phaseGraphSlope 1 ψ z)
    (hrlo : ∀ z ∈ Ω, r ≤ physicalGraphRadicand ψ z) :
    (∀ i, GraphFixedJets t₀ R ρ N k (graphTrialDrift ψ i)) ∧
      (∀ i j, GraphFixedJets t₀ R ρ N k (graphTrialSpatialMatrix ψ i j)) := by
  have hρ' a ha := zero_le_one.trans (hρ a ha)
  have hrad := fixed_radicand hρ hN hψ hw hwlo (fun z hz ↦ (hr.trans_le (hrlo z hz)).le)
  have hn := fixed_normalized_principal hρ' hN (fixed_slowComponent hρ hN hψ hw hwlo)
    (fixed_slope hψ) hrad hr hrlo
  have hB (i : Fin 3) : GraphFixedJets t₀ R ρ N k (graphTrialDrift ψ i) := hn i.succ 0
  refine ⟨hB, fun i j ↦ fixed_congr (fixed_sub (fixed_mul hρ' (hB i) (hB j))
    (hn i.succ j.succ)) fun z _ ↦ ?_⟩
  rw [graphTrialSpatialMatrix, graphScalarSpatial, sub_eq_add_neg]

private theorem graph_trial_transport_square_spatial {ψ : ST → ℝ}
    (hρ : ∀ a > t₀, 0 ≤ ρ a) (hB : ∀ i, GraphFixedJets t₀ R ρ N 2 (graphTrialDrift ψ i)) :
    GraphSpatialJets t₀ R ρ N (graphTrialTransport ψ (graphTrialTransport ψ fun _ ↦ 1)) := by
  have hd : GraphFixedJets t₀ R ρ N 1 (graphTrialHalfDiv ψ) :=
    fixed_sum Finset.univ fun i _ ↦ fixed_mul hρ (fixed_const (1 / 2) 1) ((hB i).2 i.succ)
  have hΩ : IsOpen Ω := isOpen_Ioi.prod isOpen_ball
  have hBs i := fixed_smooth (hB i)
  have he := graph_trial_transport_one_eq hΩ hBs
  have hcongr {f g : ST → ℝ} {z : ST} (hfg : f =ᶠ[𝓝 z] g) :
      graphTrialTransport ψ f z = graphTrialTransport ψ g z := by
    let q := graphTrialProductChart z
    have ht : Tendsto graphTrialProductChart.symm (𝓝 q) (𝓝 z) := by
      have h := graphTrialProductChart.symm.continuous.continuousAt (x := q)
      change Tendsto graphTrialProductChart.symm (𝓝 q) (𝓝 (graphTrialProductChart.symm q)) at h
      simpa only [q, ContinuousLinearEquiv.symm_apply_apply] using h
    have hloc := hfg.comp_tendsto ht
    have hprod (i : Fin 3) :
        (graphTrialDrift ψ i ∘ graphTrialProductChart.symm) • (f ∘ graphTrialProductChart.symm) =ᶠ[𝓝 q]
          (graphTrialDrift ψ i ∘ graphTrialProductChart.symm) • (g ∘ graphTrialProductChart.symm) := by
      filter_upwards [hloc] with y hy
      simp only [Pi.smul_apply', hy]
    simp only [graphTrialTransport, scalarTransport, scalarSkewDirection, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply]
    rw [hloc.fderiv_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.smul_apply']
      rw [hloc.fderiv_eq, (hprod i).fderiv_eq]
  have hD : EqOn (graphTrialTransport ψ (graphTrialTransport ψ (fun _ ↦ 1)))
      (graphTrialTransport ψ (graphTrialHalfDiv ψ)) Ω :=
    fun z hz ↦ hcongr (Filter.mem_of_superset (hΩ.mem_nhds hz) he)
  have hformula : EqOn (graphTrialTransport ψ (graphTrialHalfDiv ψ))
      (fun z ↦ ∂ᵢ 0 (graphTrialHalfDiv ψ) z +
        ∑ i : Fin 3, (graphTrialDrift ψ i z * ∂ᵢ i.succ (graphTrialHalfDiv ψ) z +
          (1 / 2 : ℝ) * ∂ᵢ i.succ (graphTrialDrift ψ i) z * graphTrialHalfDiv ψ z)) Ω :=
    fun z hz ↦ graph_trial_transport_apply
      (((fixed_smooth hd).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
      (fun i ↦ ((hBs i).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
  exact spatial_congr (GraphFixedJets.spatial (fixed_add (hd.2 0)
    (fixed_sum Finset.univ fun i _ ↦ fixed_add
      (fixed_mul hρ (hB i).1.1 (hd.2 i.succ))
      (fixed_mul hρ (fixed_mul hρ (fixed_const (1 / 2) 0) ((hB i).2 i.succ).1) hd.1))))
    (hformula.symm.trans hD.symm)

/-- The spatial derivative cost of the adjoint remainder follows from the
graph jets with at most three additional spacetime directions, the positive
lower bounds on the slope and timelike radicand, and the trial profile jets.
The leading oscillator is evaluated at fixed graph time in every spatial jet. -/
theorem graph_trial_potential_spatial_jets (p : ℕ) {ψ V : ST → ℝ} {H P : ℝ → ℝ}
    (hρ : ∀ a > t₀, 1 ≤ ρ a) (hN : 0 ≤ N)
    (hψ : GraphFixedJets t₀ R ρ N 3 ψ)
    {w r : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hwlo : ∀ z ∈ Ω, w ≤ phaseGraphSlope 1 ψ z)
    (hrlo : ∀ z ∈ Ω, r ≤ physicalGraphRadicand ψ z)
    {C : ℝ} (hC : 0 ≤ C) (hP : ∀ a > t₀, |P a| ≤ C)
    (hV : GraphSpatialJets t₀ R ρ N V)
    (herror : GraphSpatialJets t₀ R ρ N (fun z ↦ (V z - P z.1) / H z.1 ^ 2)) :
    GraphSpatialJets t₀ R ρ N (graphTrialPotential p ψ V H P) := by
  have hρ' a ha := zero_le_one.trans (hρ a ha)
  have hww z hz := hw.trans_le (hwlo z hz)
  have hrr z hz := hr.trans_le (hrlo z hz)
  have hwj := fixed_slope hψ
  have hrad := fixed_radicand hρ hN hψ hw hwlo (fun z hz ↦ (hrr z hz).le)
  have hv v i := fixed_slowComponent hρ hN hψ hw hwlo v i
  have hK : GraphFixedJets t₀ R ρ N 2 (graphSlowWeight ψ) :=
    fixed_mul hρ' (fixed_rpow hρ' hN hw hwlo hwj (1 / 2))
      (fixed_rpow hρ' hN hr hrlo hrad (-(1 / 2)))
  have hinner (v : ST) := fixed_slowDerivative hρ' (fun v i ↦ (hv v i).1)
    (fun i ↦ (fixed_logTime_partial hψ i).1) hK v 1
  have hnum := fixed_trace fun v ↦ fixed_slowDerivative hρ' (fun v i ↦ (hv v i).1.1)
    (fun i ↦ (fixed_logTime_partial hψ i).1.1) (hinner v) v 2
  have hKinv := fixed_mul hρ' (fixed_rpow hρ' hN hw hwlo hwj (-(1 / 2)))
    (fixed_rpow hρ' hN hr hrlo hrad (1 / 2))
  have hmInvSq := fixed_mul hρ' (fixed_mul hρ' hwj hwj) (fixed_rpow hρ' hN hr hrlo hrad (-1))
  have hΩ : IsOpen Ω := isOpen_Ioi.prod isOpen_ball
  have hgeom : GraphSpatialJets t₀ R ρ N (fun z ↦
      graphWaveJetZero ψ (graphTrialFullWeight ψ) z /
        graphCorrectionDenominator ψ (graphTrialFullWeight ψ) z) := by
    refine spatial_congr (GraphFixedJets.spatial (fixed_mul hρ' hnum (fixed_mul hρ'
      hmInvSq.1.1 hKinv.1.1))) fun z hz ↦ ?_
    rw [graph_wave_zero_eq_slow hΩ (fixed_smooth hψ) hrr hww (fun v i ↦ fixed_smooth (hv v i)) hz]
    simp only [graphSlowMass, graphSlowWeight, div_eq_mul_inv, mul_pow,
      Real.sq_sqrt (hrr z hz).le, Real.rpow_neg (hrr z hz).le, Real.rpow_neg (hww z hz).le]
    field_simp [(hww z hz).ne', (hrr z hz).ne',
      (Real.rpow_pos_of_pos (hww z hz) (1 / 2)).ne',
      (Real.rpow_pos_of_pos (hrr z hz) (1 / 2)).ne']
    rw [Real.rpow_one]
    ring
  have htransport := graph_trial_transport_square_spatial hρ'
    (graph_trial_metric_fixed_jets hρ hN hψ hw hr hwlo hrlo).1
  have hpower := graph_trial_power_difference_spatial_jets p hρ' hC hP hV herror
  have hsub := spatial_sub hgeom htransport
  have hadd := spatial_sub hsub (spatial_sub (spatial_const 0) hpower)
  refine spatial_congr hadd fun z _ ↦ ?_
  rw [graph_trial_potential_eq, ← graph_trial_power_difference_factor]
  ring

/-- The two spatial estimates for the actual adjoint remainder. The first holds
through order one hundred. The second holds at every finite order with cost
equal to the inverse square root of the oscillation scale per derivative. -/
theorem graph_trial_potential_spatial_bounds (p : ℕ) {ψ V : ST → ℝ} {H P : ℝ → ℝ}
    (hH : ∀ a > t₀, 0 < H a ∧ H a ≤ 1)
    (hψ₀ : GraphFixedJets t₀ R (fun _ ↦ 1) 100 3 ψ)
    (hψ : GraphFixedJets t₀ R (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ 3 ψ)
    {w r : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hwlo : ∀ z ∈ Ω, w ≤ phaseGraphSlope 1 ψ z)
    (hrlo : ∀ z ∈ Ω, r ≤ physicalGraphRadicand ψ z)
    {C : ℝ} (hC : 0 ≤ C) (hP : ∀ a > t₀, |P a| ≤ C)
    (hV₀ : GraphSpatialJets t₀ R (fun _ ↦ 1) 100 V)
    (herror₀ : GraphSpatialJets t₀ R (fun _ ↦ 1) 100 (fun z ↦ (V z - P z.1) / H z.1 ^ 2))
    (hV : GraphSpatialJets t₀ R (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ V)
    (herror : GraphSpatialJets t₀ R (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (fun z ↦ (V z - P z.1) / H z.1 ^ 2)) :
    (∃ C₀ : ℕ → ℝ, ∀ n ≤ 100, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ n (fun y ↦ graphTrialPotential p ψ V H P (a, y)) x‖ ≤ C₀ n) ∧
    (∃ C₁ : ℕ → ℝ, ∀ n : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ n (fun y ↦ graphTrialPotential p ψ V H P (a, y)) x‖ ≤
        C₁ n * H a ^ (-(n : ℝ) / 2)) := by
  have hρ (a : ℝ) (ha : a > t₀) : 1 ≤ H a ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_zero (H a)]
    exact Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2 (by norm_num)
  obtain ⟨C₀, _, h₀⟩ := (graph_trial_potential_spatial_jets p (fun _ _ ↦ le_rfl)
    (by decide : (0 : WithTop ℕ) ≤ 100) hψ₀ hw hr hwlo hrlo hC hP hV₀ herror₀).bounds
  obtain ⟨C₁, _, h₁⟩ := (graph_trial_potential_spatial_jets p hρ le_top
    hψ hw hr hwlo hrlo hC hP hV herror).bounds
  refine ⟨⟨C₀, fun n hn a ha x hx ↦ ?_⟩, ⟨C₁, fun n a ha x hx ↦ ?_⟩⟩
  · simpa only [one_pow, mul_one] using h₀ n (WithTop.coe_le_coe.mpr hn) a ha x hx
  · have h := h₁ n le_top a ha x hx
    rw [← Real.rpow_mul_natCast (hH a ha).1.le,
      show -(1 / 2 : ℝ) * n = -(n : ℝ) / 2 by ring] at h
    exact h

end PotentialBounds

end NLW
