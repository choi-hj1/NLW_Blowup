module

public import NLW.Scalar.SourceBall
public import NLW.Scalar.HermitianSubspace
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Linear correction in the source norm

The affine correction has a contracting second iterate in weighted L² coordinates.
The estimate on the selected source uses the sum of the two source profile norms.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NLW

section Correction

variable {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}

variable (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
variable (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
variable (E₁ E₂ : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ) {ε₁ ε₂ : ℝ}
variable (h₁ : ∀ u : Lp ℂ 2 μ, sourceXNorm μ H f W (E₁ u) ≤ ε₁ * sourceXNorm μ H f W u)
variable (h₂ : ∀ u : Lp ℂ 2 μ, sourceXNorm μ H f W (E₂ u) ≤ ε₂ * sourceXNorm μ H f W u)
variable (hε : ε₁ + ε₂ ≤ 1 / 2)

include hH hf hW hpos h₁ h₂ hε in
private theorem sourceXNorm_add_errors_le (u : Lp ℂ 2 μ) :
    sourceXNorm μ H f W ((E₁ + E₂) u) ≤ (1 / 2) * sourceXNorm μ H f W u := by
  calc
    sourceXNorm μ H f W ((E₁ + E₂) u) ≤
        sourceXNorm μ H f W (E₁ u) + sourceXNorm μ H f W (E₂ u) :=
      sourceXNorm_add_le hH hf hW hpos _ _
    _ ≤ ε₁ * sourceXNorm μ H f W u + ε₂ * sourceXNorm μ H f W u := add_le_add (h₁ u) (h₂ u)
    _ = (ε₁ + ε₂) * sourceXNorm μ H f W u := (add_mul _ _ _).symm
    _ ≤ (1 / 2) * sourceXNorm μ H f W u := mul_le_mul_of_nonneg_right hε (sourceXNorm_nonneg u)

include hH hf hW hpos h₁ h₂ hε in
private theorem exists_sourceNeumann_point (F : Lp ℂ 2 μ) :
    ∃ u : Lp ℂ 2 μ, u + (E₁ + E₂) u = F ∧
      sourceXNorm μ H f W u ≤ 2 * sourceXNorm μ H f W F ∧
      (∀ v : Lp ℂ 2 μ, v + (E₁ + E₂) v = F → v = u) ∧
      ∀ S : Submodule ℝ (Lp ℂ 2 μ), IsClosed (S : Set (Lp ℂ 2 μ)) →
        MapsTo E₁ S S → MapsTo E₂ S S → F ∈ S → u ∈ S := by
  let E := E₁ + E₂
  let Φ (u : Lp ℂ 2 μ) := F - E u
  have hstep (x y : Lp ℂ 2 μ) :
      sourceXNorm μ H f W (Φ x - Φ y) ≤ (1 / 2) * sourceXNorm μ H f W (y - x) := by
    change sourceXNorm μ H f W ((F - E x) - (F - E y)) ≤ _
    rw [sub_sub_sub_cancel_left, ← E.map_sub]
    exact sourceXNorm_add_errors_le hH hf hW hpos E₁ E₂ h₁ h₂ hε _
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (Φ^[2]) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (Φ (Φ x)) (Φ (Φ y)) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x y
    calc
      dist (Φ (Φ x)) (Φ (Φ y)) ≤ sourceXNorm μ H f W (Φ (Φ x) - Φ (Φ y)) :=
        (sourceXNorm_sub_bounds hH hf hW hpos _ _).1
      _ ≤ (1 / 2) * sourceXNorm μ H f W (Φ y - Φ x) := hstep _ _
      _ ≤ (1 / 2) * ((1 / 2) * sourceXNorm μ H f W (x - y)) :=
        mul_le_mul_of_nonneg_left (hstep _ _) (by norm_num)
      _ ≤ (1 / 2) * ((1 / 2) * (2 * dist x y)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sourceXNorm_sub_bounds hH hf hW hpos x y).2
            (by norm_num)) (by norm_num)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  let u := hcontract.fixedPoint (Φ^[2])
  have hfix : Φ u = u := hcontract.isFixedPt_fixedPoint_iterate
  have heq : u + E u = F := eq_sub_iff_add_eq.mp hfix.symm
  refine ⟨u, heq, ?_, ?_, ?_⟩
  · have hsub : F - u = E u := sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using heq.symm)
    have hdiff : sourceXNorm μ H f W u - sourceXNorm μ H f W F ≤ sourceXNorm μ H f W (F - u) :=
      (abs_sub_le_iff.mp (abs_sub_sourceXNorm_le hH hf hW hpos F u)).2
    rw [hsub] at hdiff
    linarith only [hdiff, sourceXNorm_add_errors_le hH hf hW hpos E₁ E₂ h₁ h₂ hε u]
  · intro v hv
    have hvfix : Φ v = v := (eq_sub_iff_add_eq.mpr hv).symm
    apply hcontract.fixedPoint_unique
    change Φ (Φ v) = v
    exact (congrArg Φ hvfix).trans hvfix
  · intro S hclosed hStable₁ hStable₂ hF
    have hmaps : MapsTo Φ S S := fun {_} hz ↦
      S.sub_mem hF (S.add_mem (hStable₁ hz) (hStable₂ hz))
    have hmem (n : ℕ) : (Φ^[2])^[n] 0 ∈ S := by
      induction n with
      | zero => exact S.zero_mem
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hmaps (hmaps ih)
    exact hclosed.mem_of_tendsto (hcontract.tendsto_iterate_fixedPoint 0)
      (Eventually.of_forall hmem)

include hH hf hW hpos h₁ h₂ hε in
private theorem exists_sourceNeumann_map :
    ∃ R : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ, (∀ F, R F + (E₁ + E₂) (R F) = F) ∧
      (∀ F, sourceXNorm μ H f W (R F) ≤ 2 * sourceXNorm μ H f W F) ∧ ‖R‖ ≤ 4 ∧
      (∀ F u, u + (E₁ + E₂) u = F → u = R F) ∧
      ∀ S : Submodule ℝ (Lp ℂ 2 μ), IsClosed (S : Set (Lp ℂ 2 μ)) →
        MapsTo E₁ S S → MapsTo E₂ S S → MapsTo R S S := by
  classical
  have hex := exists_sourceNeumann_point hH hf hW hpos E₁ E₂ h₁ h₂ hε
  choose R hR hbound huniq hpres using hex
  let A : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ := LinearMap.id + (E₁ + E₂)
  have hright (F : Lp ℂ 2 μ) : A (R F) = F := hR F
  have hunique {F u : Lp ℂ 2 μ} (hu : A u = F) : u = R F := huniq F u hu
  let B : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ :=
    { toFun := R
      map_add' := fun x y ↦ (hunique (by rw [map_add, hright, hright])).symm
      map_smul' := fun c x ↦ (hunique (by rw [map_smul, hright]; rfl)).symm }
  have hB (u : Lp ℂ 2 μ) : ‖B u‖ ≤ 4 * ‖u‖ := calc
    ‖B u‖ ≤ sourceXNorm μ H f W (R u) := (sourceXNorm_bounds hH hf hW hpos _).1
    _ ≤ 2 * sourceXNorm μ H f W u := hbound u
    _ ≤ 2 * (2 * ‖u‖) :=
      mul_le_mul_of_nonneg_left (sourceXNorm_bounds hH hf hW hpos _).2 (by norm_num)
    _ = 4 * ‖u‖ := by ring
  exact ⟨B.mkContinuous 4 hB, hR, hbound, B.mkContinuous_norm_le (by norm_num) hB,
    huniq, fun S hc hs₁ hs₂ _ hz ↦ hpres _ S hc hs₁ hs₂ hz⟩

/-- The bounded real-linear correction when the two source-norm error bounds
sum to at most one half. -/
noncomputable def sourceNeumann : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  Classical.choose (exists_sourceNeumann_map hH hf hW hpos E₁ E₂ h₁ h₂ hε)

local notation "R" => sourceNeumann hH hf hW hpos E₁ E₂ h₁ h₂ hε

/-- The corrected source solves the affine correction equation on the whole space. -/
theorem sourceNeumann_apply_eq_sub (F : Lp ℂ 2 μ) : R F = F - (E₁ + E₂) (R F) :=
  eq_sub_iff_add_eq.mpr
    ((Classical.choose_spec (exists_sourceNeumann_map hH hf hW hpos E₁ E₂ h₁ h₂ hε)).1 F)

/-- Every solution of the correction equation is the selected source. -/
theorem eq_sourceNeumann_of_eq_sub {F u : Lp ℂ 2 μ} (hu : u = F - (E₁ + E₂) u) : u = R F :=
  (Classical.choose_spec (exists_sourceNeumann_map hH hf hW hpos E₁ E₂ h₁ h₂ hε)).2.2.2.1
    F u (eq_sub_iff_add_eq.mp hu)

/-- The correction has bound two in the paper's source norm. -/
theorem sourceXNorm_sourceNeumann_le (F : Lp ℂ 2 μ) :
    sourceXNorm μ H f W (R F) ≤ 2 * sourceXNorm μ H f W F :=
  (Classical.choose_spec (exists_sourceNeumann_map hH hf hW hpos E₁ E₂ h₁ h₂ hε)).2.1 F

/-- The correction has operator norm at most four in the weighted L² coordinates. -/
theorem norm_sourceNeumann_le : ‖R‖ ≤ 4 :=
  (Classical.choose_spec (exists_sourceNeumann_map hH hf hW hpos E₁ E₂ h₁ h₂ hε)).2.2.1

/-- The correction preserves every closed real submodule preserved by both errors. -/
theorem sourceNeumann_mapsTo (S : Submodule ℝ (Lp ℂ 2 μ))
    (hclosed : IsClosed (S : Set (Lp ℂ 2 μ)))
    (hStable₁ : MapsTo E₁ S S) (hStable₂ : MapsTo E₂ S S) : MapsTo R S S :=
  (Classical.choose_spec (exists_sourceNeumann_map hH hf hW hpos E₁ E₂ h₁ h₂ hε)).2.2.2.2
    S hclosed hStable₁ hStable₂

end Correction

section Hermitian

variable {ν : Measure ℝ} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
variable
    (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂ν.prod (volume : Measure Space), 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (E₁ E₂ : Lp ℂ 2 (ν.prod (volume : Measure Space)) →ₗ[ℝ]
      Lp ℂ 2 (ν.prod (volume : Measure Space))) {ε₁ ε₂ : ℝ}
    (h₁ : ∀ u, sourceXNorm (ν.prod volume) H f W (E₁ u) ≤
      ε₁ * sourceXNorm (ν.prod volume) H f W u)
    (h₂ : ∀ u, sourceXNorm (ν.prod volume) H f W (E₂ u) ≤
      ε₂ * sourceXNorm (ν.prod volume) H f W u)
    (hε : ε₁ + ε₂ ≤ 1 / 2)
    (hStable₁ : MapsTo E₁ (jointHermitianSubspace ν) (jointHermitianSubspace ν))
    (hStable₂ : MapsTo E₂ (jointHermitianSubspace ν) (jointHermitianSubspace ν))

include hStable₁ hStable₂ in
/-- If both errors preserve the joint Hermitian subspace, the correction preserves it. -/
theorem sourceNeumann_mapsTo_jointHermitianSubspace :
    MapsTo (sourceNeumann hH hf hW hpos E₁ E₂ h₁ h₂ hε)
      (jointHermitianSubspace ν) (jointHermitianSubspace ν) :=
  sourceNeumann_mapsTo hH hf hW hpos E₁ E₂ h₁ h₂ hε
    (jointHermitianSubspace ν) (isClosed_jointHermitianSubspace ν) hStable₁ hStable₂

include hStable₁ hStable₂ in
/-- With an even frequency weight, decoding the corrected Hermitian coordinate
gives a jointly Hermitian source field. -/
theorem joint_hermitian_ae_sourceDecode_sourceNeumann
    {F : Lp ℂ 2 (ν.prod (volume : Measure Space))} (hF : F ∈ jointHermitianSubspace ν)
    (heven : ∀ᵐ z ∂ν.prod (volume : Measure Space), W (z.1, -z.2) = W z) :
    joint_hermitian_ae (ν.prod volume)
      (sourceDecode H f W (sourceNeumann hH hf hW hpos E₁ E₂ h₁ h₂ hε F)) := by
  have hcorrected := sourceNeumann_mapsTo_jointHermitianSubspace
    hH hf hW hpos E₁ E₂ h₁ h₂ hε hStable₁ hStable₂ hF
  exact ((mem_jointHermitianSubspace_iff _).mp hcorrected).sourceDecode heven

end Hermitian

/-- The sum of the joining and terminal error bounds is eventually strictly below one half. -/
theorem eventually_sourceNeumann_small {L H : ℝ → ℝ}
    (hL : Tendsto L atTop atTop) (hH : Tendsto H atTop (𝓝 0)) (C₁ C₂ : ℝ) :
    ∀ᶠ a in atTop, C₁ * L a ^ (-(3 / 4 : ℝ)) + C₂ * H a ^ (2 : ℕ) < 1 / 2 := by
  have hLzero := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hL
  have hHzero : Tendsto (fun a ↦ H a ^ (2 : ℕ)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hH.pow 2
  have hzero : Tendsto
      (fun a ↦ C₁ * L a ^ (-(3 / 4 : ℝ)) + C₂ * H a ^ (2 : ℕ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      (hLzero.const_mul C₁).add (hHzero.const_mul C₂)
  exact hzero.eventually_lt_const (by norm_num)

/-- The paper scale and its logarithm make the two errors small on a sufficiently late half-line. -/
theorem eventually_sourceNeumann_small_exp_scale {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (C₁ C₂ : ℝ) :
    ∀ᶠ a : ℝ in atTop,
      C₁ * Real.log (1 / (h * Real.exp (-δ * a))) ^ (-(3 / 4 : ℝ)) +
        C₂ * (h * Real.exp (-δ * a)) ^ (2 : ℕ) < 1 / 2 := by
  have hlog (a : ℝ) : Real.log (1 / (h * Real.exp (-δ * a))) = δ * a + (-Real.log h) := by
    rw [Real.log_div one_ne_zero (mul_pos hh (Real.exp_pos _)).ne', Real.log_one,
      Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hL : Tendsto (fun a : ℝ ↦ Real.log (1 / (h * Real.exp (-δ * a)))) atTop atTop := by
    simp_rw [hlog]
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hδ)
  have hH : Tendsto (fun a : ℝ ↦ h * Real.exp (-δ * a)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul h
  exact eventually_sourceNeumann_small hL hH C₁ C₂

end NLW
