module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Smoothing commutators on a dense domain

A density argument for the symmetric systems of Appendix B.2. It uses a common invariant smooth
submodule with its ambient norm. Kernel and coefficient estimates control bounded extension. Strong
approximation of the identity gives convergence first on smooth vectors, then on the whole space and
in time. The spatial results work in real Banach spaces, including real Hilbert spaces.
-/

public section

namespace NLW

open Filter MeasureTheory
open scoped Topology ENNReal

variable {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A uniform operator bound propagates strong convergence to zero from a dense range. -/
theorem tendsto_operator_zero_of_denseRange {S : Type*} {e : S → H} (hd : DenseRange e)
    {l : Filter ι} {T : ι → H →L[ℝ] H} {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ i, ‖T i‖ ≤ C)
    (hcore : ∀ v, Tendsto (fun i ↦ T i (e v)) l (𝓝 0)) :
    ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 0) := by
  intro x
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hC' : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  obtain ⟨v, hv⟩ := Metric.denseRange_iff.mp hd x (ε / 2 / (C + 1))
    (div_pos (half_pos hε) hC')
  filter_upwards [Metric.tendsto_nhds.1 (hcore v) (ε / 2) (half_pos hε)] with i hi
  have hdiff : dist (T i x) (T i (e v)) < ε / 2 := calc
    _ ≤ ‖T i‖ * dist x (e v) := (T i).dist_le_opNorm _ _
    _ ≤ (C + 1) * dist x (e v) :=
      mul_le_mul_of_nonneg_right ((hT i).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg
    _ < ε / 2 := by rw [mul_comm]; exact (lt_div_iff₀ hC').mp hv
  exact (dist_triangle _ (T i (e v)) _).trans_lt (by simpa only [add_halves] using add_lt_add hdiff hi)

section Core

variable (D : Submodule ℝ H)

/-- The continuous extension of the smooth operator (p b - b p) X, when the smooth
submodule is dense and this operator is bounded in the ambient norm. -/
noncomputable def smoothingCommutatorExtension [CompleteSpace H]
    (X p b : D →ₗ[ℝ] D) : H →L[ℝ] H :=
  (D.subtype.comp ((p.comp b - b.comp p).comp X)).extendOfNorm D.subtype

/-- The derivative commutator [X, [p, b]] is [p, [X, b]] on the invariant submodule. -/
theorem smoothing_derivative_commutator (X p b : D →ₗ[ℝ] D)
    (hXp : ∀ v, X (p v) = p (X v)) (v : D) :
    X (p (b v) - b (p v)) - (p (b (X v)) - b (p (X v))) =
      p (X (b v) - b (X v)) - (X (b (p v)) - b (X (p v))) := by
  simp only [map_sub, hXp]
  abel

/-- The derivative commutator [X, [p, b]] has bound M L + L M, where M
bounds the averaging operator and L bounds the coefficient derivative [X, b]. -/
theorem norm_smoothing_derivative_commutator_le (X p b : D →ₗ[ℝ] D)
    (hXp : ∀ v, X (p v) = p (X v)) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hp : ∀ v, ‖p v‖ ≤ M * ‖v‖)
    (hXb : ∀ v, ‖X (b v) - b (X v)‖ ≤ L * ‖v‖) (v : D) :
    ‖X (p (b v) - b (p v)) - (p (b (X v)) - b (p (X v)))‖ ≤
      (M * L + L * M) * ‖v‖ := by
  have hfirst := (hp (X (b v) - b (X v))).trans
    ((mul_le_mul_of_nonneg_left (hXb v) hM).trans_eq (mul_assoc _ _ _).symm)
  have hsecond := (hXb (p v)).trans
    ((mul_le_mul_of_nonneg_left (hp v) hL).trans_eq (mul_assoc _ _ _).symm)
  rw [smoothing_derivative_commutator D X p b hXp v, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hfirst hsecond)

/-- Bounds on X [p, b] and the derivative commutator [X, [p, b]] bound [p, b] X.
The constants bound p, [X, b], and X [p, b], respectively. -/
theorem norm_smoothing_commutator_derivative_le (X p b : D →ₗ[ℝ] D)
    (hXp : ∀ v, X (p v) = p (X v)) {M L A : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hp : ∀ v, ‖p v‖ ≤ M * ‖v‖)
    (hXb : ∀ v, ‖X (b v) - b (X v)‖ ≤ L * ‖v‖)
    (hXpb : ∀ v, ‖X (p (b v) - b (p v))‖ ≤ A * ‖v‖) (v : D) :
    ‖p (b (X v)) - b (p (X v))‖ ≤ (A + (M * L + L * M)) * ‖v‖ := by
  have hcomm := norm_smoothing_derivative_commutator_le D X p b hXp hM hL hp hXb v
  calc
    _ = ‖X (p (b v) - b (p v)) -
        (X (p (b v) - b (p v)) - (p (b (X v)) - b (p (X v))))‖ := by
          rw [sub_sub_cancel]
    _ ≤ (A + (M * L + L * M)) * ‖v‖ := by
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hXpb v) hcomm)

/-- The differentiated averaging kernel bound on [X p, b] and the coefficient derivative
bound give a bound on [p, b] X. -/
theorem norm_smoothing_commutator_right_le (X p b : D →ₗ[ℝ] D)
    (hXp : ∀ v, X (p v) = p (X v)) {M L K : ℝ} (hM : 0 ≤ M)
    (hp : ∀ v, ‖p v‖ ≤ M * ‖v‖)
    (hXb : ∀ v, ‖X (b v) - b (X v)‖ ≤ L * ‖v‖)
    (hkernel : ∀ v, ‖X (p (b v)) - b (X (p v))‖ ≤ K * ‖v‖) (v : D) :
    ‖p (b (X v)) - b (p (X v))‖ ≤ (K + M * L) * ‖v‖ := by
  have heq :
      p (b (X v)) - b (p (X v)) =
        (X (p (b v)) - b (X (p v))) - p (X (b v) - b (X v)) := by
    simp only [hXp, map_sub]
    abel
  rw [heq, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hkernel v)
    ((hp _).trans ((mul_le_mul_of_nonneg_left (hXb v) hM).trans_eq (mul_assoc _ _ _).symm)))

variable [CompleteSpace H]

/-- A bounded extension of the smooth commutator agrees with the ambient operator expression
on smooth vectors. Approximation of the identity implies convergence there, and density
gives strong convergence on the whole space. -/
theorem smoothing_commutator_extension_of_bound (X b : D →ₗ[ℝ] D)
    (p : ι → D →ₗ[ℝ] D) (P : ι → H →L[ℝ] H) (B : H →L[ℝ] H)
    (hd : Dense (D : Set H)) {l : Filter ι}
    (hp : ∀ i v, (p i v : H) = P i (v : H)) (hb : ∀ v, (b v : H) = B (v : H))
    (hP : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ i (v : D), ‖p i (b (X v)) - b (p i (X v))‖ ≤ C * ‖v‖) :
    (∀ i (v : D), smoothingCommutatorExtension D X (p i) b v =
      P i (B (X v : H)) - B (P i (X v : H))) ∧
    (∀ i, ‖smoothingCommutatorExtension D X (p i) b‖ ≤ C) ∧
    (∀ x, Tendsto (fun i ↦ smoothingCommutatorExtension D X (p i) b x) l (𝓝 0)) := by
  have hd' : DenseRange D.subtype := by
    rwa [DenseRange, show Set.range D.subtype = (D : Set H) from Subtype.range_val]
  have hext (i : ι) (v : D) : smoothingCommutatorExtension D X (p i) b v =
      ((p i (b (X v)) - b (p i (X v)) : D) : H) :=
    LinearMap.extendOfNorm_eq hd' ⟨C, hbound i⟩ v
  have hnorm (i : ι) : ‖smoothingCommutatorExtension D X (p i) b‖ ≤ C :=
    LinearMap.opNorm_extendOfNorm_le hd' hC (hbound i)
  have happly (i : ι) (v : D) : smoothingCommutatorExtension D X (p i) b v =
      P i (B (X v : H)) - B (P i (X v : H)) := by
    rw [hext i v]
    simp only [Submodule.coe_sub, hp, hb]
  refine ⟨happly, hnorm, tendsto_operator_zero_of_denseRange hd' hC hnorm ?_⟩
  intro v
  change Tendsto (fun i ↦ smoothingCommutatorExtension D X (p i) b (v : H)) l (𝓝 0)
  simpa only [happly, sub_self, Function.comp_def] using
    (hP (B (X v : H))).sub ((B.continuous.tendsto (X v : H)).comp (hP (X v : H)))

/-- A bound on the differentiated smoothing kernel and a bounded coefficient derivative
yield a uniformly bounded extension of [P, B] X that converges strongly to zero. -/
theorem smoothing_commutator_extension (X b : D →ₗ[ℝ] D)
    (p : ι → D →ₗ[ℝ] D) (P : ι → H →L[ℝ] H) (B : H →L[ℝ] H)
    (hd : Dense (D : Set H)) {l : Filter ι}
    (hp : ∀ i v, (p i v : H) = P i (v : H)) (hb : ∀ v, (b v : H) = B (v : H))
    (hP : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    (hXp : ∀ i v, X (p i v) = p i (X v)) {M L K : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hPnorm : ∀ i v, ‖p i v‖ ≤ M * ‖v‖)
    (hXb : ∀ v, ‖X (b v) - b (X v)‖ ≤ L * ‖v‖)
    (hkernel : ∀ i v, ‖X (p i (b v)) - b (X (p i v))‖ ≤ K * ‖v‖) :
    (∀ i (v : D), smoothingCommutatorExtension D X (p i) b v =
      P i (B (X v : H)) - B (P i (X v : H))) ∧
    (∀ i, ‖smoothingCommutatorExtension D X (p i) b‖ ≤ K + M * L) ∧
    (∀ x, Tendsto (fun i ↦ smoothingCommutatorExtension D X (p i) b x) l (𝓝 0)) :=
  smoothing_commutator_extension_of_bound D X b p P B hd hp hb hP
    (add_nonneg hK (mul_nonneg hM hL)) fun i ↦
      norm_smoothing_commutator_right_le D X (p i) b (hXp i) hM (hPnorm i) hXb (hkernel i)

end Core

section Kernel

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [CompleteSpace H]

/-- A weighted average representing a differentiated smoothing operator has a commutator
bound given by the first absolute kernel moment times the displacement bound for the coefficient. -/
theorem norm_average_commutator_le (R B : H →L[ℝ] H) (U : S → H →L[ℝ] H)
    (k d : S → ℝ) {L : ℝ}
    (havg : ∀ v, R v = ∫ s, k s • U s v ∂ν)
    (hint : ∀ v, Integrable (fun s ↦ k s • U s v) ν)
    (hmoment : Integrable (fun s ↦ ‖k s‖ * d s) ν)
    (hdisplacement : ∀ v, ∀ᵐ s ∂ν, ‖U s (B v) - B (U s v)‖ ≤ d s * L * ‖v‖)
    (v : H) :
    ‖R (B v) - B (R v)‖ ≤ (∫ s, ‖k s‖ * d s ∂ν) * L * ‖v‖ := by
  have hBint := B.integrable_comp (hint v)
  rw [havg (B v), havg v, ← B.integral_comp_comm (hint v), ← integral_sub (hint (B v)) hBint]
  have h := norm_integral_le_of_norm_le ((hmoment.mul_const L).mul_const ‖v‖)
    (f := fun s ↦ k s • U s (B v) - B (k s • U s v)) (by
      filter_upwards [hdisplacement v] with s hs
      rw [map_smul, ← smul_sub, norm_smul]
      exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans_eq
        ((mul_assoc _ _ _).symm.trans (congrArg (· * ‖v‖) (mul_assoc _ _ _).symm)))
  simpa only [integral_mul_const] using h

end Kernel

section Time

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- Almost-everywhere strong convergence and a common operator bound give strong convergence
on square-integrable time-dependent fields. Measurability is required of the evaluated fields. -/
theorem tendsto_Lp_two_of_operator_tendsto_zero {l : Filter ι} [l.IsCountablyGenerated]
    (T : ι → S → H →L[ℝ] H) {v : S → H} (hv : MemLp v 2 ν) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ i, ∀ᵐ t ∂ν, ‖T i t‖ ≤ C)
    (hmeas : ∀ i, AEStronglyMeasurable (fun t ↦ T i t (v t)) ν)
    (hlim : ∀ᵐ t ∂ν, Tendsto (fun i ↦ T i t (v t)) l (𝓝 0)) :
    ∃ hmem : ∀ i, MemLp (fun t ↦ T i t (v t)) 2 ν,
      Tendsto (fun i ↦ (hmem i).toLp (fun t ↦ T i t (v t))) l (𝓝 0) := by
  have hbound (i : ι) : ∀ᵐ t ∂ν, ‖T i t (v t)‖ ≤ C * ‖v t‖ :=
    (hT i).mono fun t ht ↦ ((T i t).le_opNorm (v t)).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  refine ⟨fun i ↦ hv.of_le_mul (hmeas i) (hbound i), ?_⟩
  have hdom : MemLp (fun t ↦ C • v t) 2 ν := hv.const_smul C
  have hnz : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hnt : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hreal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hint : Tendsto (fun i ↦ ∫⁻ t, ‖T i t (v t)‖ₑ ^ (2 : ℝ) ∂ν) l (𝓝 0) := by
    have hfin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hnz hnt hdom.eLpNorm_lt_top
    rw [hreal] at hfin
    suffices Tendsto (fun i ↦ ∫⁻ t, ‖T i t (v t)‖ₑ ^ (2 : ℝ) ∂ν) l
        (𝓝 (∫⁻ _ : S, (0 : ℝ≥0∞) ∂ν)) by simpa only [lintegral_zero] using this
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun t ↦ ‖C • v t‖ₑ ^ (2 : ℝ))
      (Eventually.of_forall fun i ↦ (hmeas i).eNorm.pow_const _) ?_ hfin.ne ?_
    · exact Eventually.of_forall fun i ↦ (hbound i).mono fun t ht ↦
        ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.mpr
          (by simpa only [norm_smul, Real.norm_of_nonneg hC] using ht)) (by norm_num)
    · filter_upwards [hlim] with t ht
      simpa only [Function.comp_def, eNorm_zero, ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 2 by norm_num)] using
        (ENNReal.continuous_rpow_const (y := 2).tendsto _).comp
          ((continuous_eNorm.tendsto (0 : H)).comp ht)
  have hseminorm : Tendsto (fun i ↦ eLpNorm (fun t ↦ T i t (v t)) 2 ν) l (𝓝 0) := by
    simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hnz hnt (hmeas _), hreal]
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr (show (0 : ℝ) < 2 by norm_num))] using
      (ENNReal.continuous_rpow_const (y := 1 / 2).tendsto 0).comp hint
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Lp.norm_toLp]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hseminorm

/-- The commutator extension for time-dependent coefficients converges to zero in time L².
The spatial coefficient and kernel bounds use common constants for almost every time. -/
theorem tendsto_Lp_two_smoothing_commutator [CompleteSpace H]
    (D : Submodule ℝ H) (X : D →ₗ[ℝ] D) (b : S → D →ₗ[ℝ] D)
    (p : ι → D →ₗ[ℝ] D) (P : ι → H →L[ℝ] H) (B : S → H →L[ℝ] H)
    (hd : Dense (D : Set H)) {l : Filter ι} [l.IsCountablyGenerated]
    (hp : ∀ i w, (p i w : H) = P i (w : H))
    (hb : ∀ᵐ t ∂ν, ∀ w, (b t w : H) = B t (w : H))
    (hP : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    (hXp : ∀ i w, X (p i w) = p i (X w)) {M L K : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hPnorm : ∀ i w, ‖p i w‖ ≤ M * ‖w‖)
    (hXb : ∀ᵐ t ∂ν, ∀ w, ‖X (b t w) - b t (X w)‖ ≤ L * ‖w‖)
    (hkernel : ∀ᵐ t ∂ν, ∀ i w, ‖X (p i (b t w)) - b t (X (p i w))‖ ≤ K * ‖w‖)
    {v : S → H} (hv : MemLp v 2 ν)
    (hmeas : ∀ i, AEStronglyMeasurable
      (fun t ↦ smoothingCommutatorExtension D X (p i) (b t) (v t)) ν) :
    ∃ hmem : ∀ i, MemLp (fun t ↦ smoothingCommutatorExtension D X (p i) (b t) (v t)) 2 ν,
      Tendsto (fun i ↦ (hmem i).toLp
        (fun t ↦ smoothingCommutatorExtension D X (p i) (b t) (v t))) l (𝓝 0) := by
  have hspatial : ∀ᵐ t ∂ν,
      (∀ i, ‖smoothingCommutatorExtension D X (p i) (b t)‖ ≤ K + M * L) ∧
      Tendsto (fun i ↦ smoothingCommutatorExtension D X (p i) (b t) (v t)) l (𝓝 0) := by
    filter_upwards [hb, hXb, hkernel] with t hbt hXbt hkt
    obtain ⟨_, hn, ht⟩ := smoothing_commutator_extension D X (b t) p P (B t)
      hd hp hbt hP hXp hM hL hK hPnorm hXbt hkt
    exact ⟨hn, ht (v t)⟩
  exact tendsto_Lp_two_of_operator_tendsto_zero
    (fun i t ↦ smoothingCommutatorExtension D X (p i) (b t)) hv
    (add_nonneg hK (mul_nonneg hM hL)) (fun i ↦ hspatial.mono fun _ ht ↦ ht.1 i)
    hmeas (hspatial.mono fun _ ht ↦ ht.2)

end Time

end NLW
