module

public import NLW.Scalar.RiccatiBranch
public import NLW.Scalar.RiccatiProjector
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic
import NLW.Scalar.RiccatiGapBounds
import NLW.Scalar.RiccatiBilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inverse-square order of the Riccati sign metrics

The diagonal corrections are the reciprocal gap minus one. The off-diagonal
corrections are linear in the branch times the reciprocal gap.
-/

public section

open Set Filter
open scoped ContDiff Topology Matrix ComplexConjugate Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def metricOffDiagonal : ℂ →L[ℝ] Mat :=
  ContinuousLinearMap.pi ![
    ContinuousLinearMap.pi ![0, -Complex.conjCLE.toContinuousLinearMap],
    ContinuousLinearMap.pi ![-ContinuousLinearMap.id ℝ ℂ, 0]]

private theorem metricOffDiagonal_apply (z : ℂ) :
    metricOffDiagonal z = !![0, -conj z; -z, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem norm_metricOffDiagonal_le (z : ℂ) : ‖metricOffDiagonal z‖ ≤ ‖z‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg z)).2 fun i j => ?_
  rw [metricOffDiagonal_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem riccati_metric_sub_zero_eq {z : ℂ} (h : ‖z‖ ≤ 1 / 2) :
    riccatiMetric z - riccatiMetric 0 =
      ((1 - ‖z‖ ^ 2)⁻¹ - 1) • (1 : Mat) + (1 - ‖z‖ ^ 2)⁻¹ • metricOffDiagonal z := by
  have hp : 0 < 1 - ‖z‖ ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg z)).2 (h.trans_lt (by norm_num)))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [riccatiMetric, metricOffDiagonal_apply, Complex.real_smul]
  rw [Complex.mul_conj']
  have hn : (1 - (‖z‖ : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast hp.ne'
  field_simp [hn]
  ring

private theorem riccati_other_metric_sub_zero_eq (z : ℂ) :
    riccatiOtherMetric z - riccatiOtherMetric 0 = riccatiMetric z - riccatiMetric 0 := by
  simp only [riccatiOtherMetric, sub_sub_sub_cancel_right]

private theorem iteratedLogDeriv_metric_eqOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set ℝ} (hs : IsOpen s)
    {f g : ℝ → E} (he : EqOn f g s) (n : ℕ) :
    EqOn (iteratedLogDeriv n f) (iteratedLogDeriv n g) s := by
  induction n with
  | zero => exact he
  | succ n ih =>
    intro k hk
    have hnear : iteratedLogDeriv n f =ᶠ[𝓝 k] iteratedLogDeriv n g :=
      (show ∀ᶠ q in 𝓝 k, q ∈ s from hs.mem_nhds hk).mono fun _ hq => ih hq
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, hnear.deriv_eq]

private theorem iteratedLogDeriv_metric_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set ℝ} (hs : IsOpen s)
    {f g : ℝ → E} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (n : ℕ) :
    EqOn (iteratedLogDeriv n (fun k => f k + g k))
      (fun k => iteratedLogDeriv n f k + iteratedLogDeriv n g k) s := by
  induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k hk
    have hnear : iteratedLogDeriv n (fun q => f q + g q) =ᶠ[𝓝 k]
        fun q => iteratedLogDeriv n f q + iteratedLogDeriv n g q :=
      (show ∀ᶠ q in 𝓝 k, q ∈ s from hs.mem_nhds hk).mono fun _ hq => ih hq
    have hd {u : ℝ → E} (hu : ContDiffOn ℝ ∞ u s) :
        DifferentiableAt ℝ (iteratedLogDeriv n u) k :=
      ((contDiffOn_iteratedLogDeriv hs hu n k hk).contDiffAt
        (hs.mem_nhds hk)).differentiableAt (by simp)
    have hsum := (hd hf).hasDerivAt.fun_add (hd hg).hasDerivAt
    change iteratedLogDeriv (n + 1) (fun q => f q + g q) k =
      iteratedLogDeriv (n + 1) f k + iteratedLogDeriv (n + 1) g k
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, iteratedLogDeriv_succ,
      (hsum.congr_of_eventuallyEq hnear).deriv, smul_add]

/-- Both sign metric corrections have inverse-square logarithmic jets, uniformly over
any family of smoothly varying branches with a half-disk bound and inverse-square jets. -/
theorem exists_norm_iteratedLogDeriv_riccati_metric_sub_zero_le {ι : Type*} {s : Set ℝ}
    (hs : IsOpen s) (hs₁ : s ⊆ Ioi 1) {g : ι → ℝ → ℂ}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) s) (hsmall : ∀ i k, k ∈ s → ‖g i k‖ ≤ 1 / 2)
    (hdecay : ∀ n, ∃ C ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (g i) k‖ ≤ C / k ^ 2) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => riccatiMetric (g i q) - riccatiMetric 0) k‖ ≤ C / k ^ 2 ∧
      ‖iteratedLogDeriv n (fun q => riccatiOtherMetric (g i q) - riccatiOtherMetric 0) k‖ ≤
        C / k ^ 2 := by
  let a (i : ι) (q : ℝ) := (1 - ‖g i q‖ ^ 2)⁻¹
  let d (i : ι) (q : ℝ) := a i q - 1
  let L : ℝ →L[ℝ] Mat := (ContinuousLinearMap.lsmul ℝ ℝ (E := Mat)).flip (1 : Mat)
  have ha (i : ι) : ContDiffOn ℝ ∞ (a i) s := contDiffOn_riccati_gap_inv (hg i) (hsmall i)
  have hd (i : ι) : ContDiffOn ℝ ∞ (d i) s :=
    contDiffOn_riccati_gap_inv_sub_one (hg i) (hsmall i)
  choose A hA hAb using exists_norm_iteratedLogDeriv_riccati_gap_inv_le_const hs hs₁ hg hsmall hdecay
  obtain ⟨D, hD, hDb⟩ :=
    exists_norm_iteratedLogDeriv_riccati_gap_inv_sub_one_le hs hs₁ hg hsmall hdecay n
  choose B hB hBb using hdecay
  let P : ℝ := ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Mat)‖ *
    ∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : ℝ) * A p.1 * B p.2
  have hP : 0 ≤ P := mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA _)) (hB _))
  refine ⟨D + P, add_nonneg hD hP, fun i k hk => ?_⟩
  have hdiag : ‖iteratedLogDeriv n (fun q => L (d i q)) k‖ ≤ D / k ^ 2 := by
    change ‖iteratedLogDeriv n (L ∘ d i) k‖ ≤ _
    erw [iteratedLogDeriv_clm_comp L hs (hd i) n hk]
    have hpow : k ^ 2 ≤ k ^ 4 := by
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (hs₁ hk).le)
    change ‖iteratedLogDeriv n (d i) k • (1 : Mat)‖ ≤ _
    rw [norm_smul, norm_one, mul_one]
    have hkpos : 0 < k := zero_lt_one.trans (hs₁ hk)
    exact (hDb i k hk).trans (div_le_div_of_nonneg_left hD (pow_pos hkpos 2) hpow)
  have hoff (j : ℕ) :
      ‖iteratedLogDeriv j (fun q => metricOffDiagonal (g i q)) k‖ ≤
        B j * (1 / k ^ 2) := by
    change ‖iteratedLogDeriv j (metricOffDiagonal ∘ g i) k‖ ≤ _
    erw [iteratedLogDeriv_clm_comp metricOffDiagonal hs (hg i) j hk]
    exact (norm_metricOffDiagonal_le _).trans (by
      simpa only [mul_one_div] using hBb j i k hk)
  have hoSmooth : ContDiffOn ℝ ∞ (fun q => metricOffDiagonal (g i q)) s :=
    (hg i).continuousLinearMap_comp metricOffDiagonal
  have hdSmooth : ContDiffOn ℝ ∞ (fun q => L (d i q)) s :=
    (hd i).continuousLinearMap_comp L
  have hprod : ‖iteratedLogDeriv n (fun q => a i q • metricOffDiagonal (g i q)) k‖ ≤ P / k ^ 2 := by
    simpa only [ContinuousLinearMap.lsmul_apply, one_mul, mul_one_div] using
      norm_iteratedLogDeriv_bilinear_apply_le (ContinuousLinearMap.lsmul ℝ ℝ (E := Mat))
        hs (ha i) hoSmooth (C := A) (D := B) (w := fun _ => 1) (v := fun q => 1 / q ^ 2)
        (fun j => by simpa only [mul_one] using hAb j i k hk)
        hoff n hk
  have hfirst :
      ‖iteratedLogDeriv n (fun q => riccatiMetric (g i q) - riccatiMetric 0) k‖ ≤
        (D + P) / k ^ 2 := by
    rw [iteratedLogDeriv_metric_eqOn hs (fun q hq => riccati_metric_sub_zero_eq (hsmall i q hq)) n hk]
    change ‖iteratedLogDeriv n
      (fun q => L (d i q) + a i q • metricOffDiagonal (g i q)) k‖ ≤ _
    have hpSmooth : ContDiffOn ℝ ∞ (fun q => a i q • metricOffDiagonal (g i q)) s :=
      (ha i).smul hoSmooth
    rw [iteratedLogDeriv_metric_add hs hdSmooth hpSmooth n hk, add_div]
    exact (norm_add_le _ _).trans (add_le_add hdiag hprod)
  exact ⟨hfirst, by simpa only [riccati_other_metric_sub_zero_eq] using hfirst⟩

section Mixed

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set ℝ} {w v : ℝ → ℝ}

/-- Weighted scale derivatives of a family indexed by the angle. -/
private structure MetricJetBound (s : Set ℝ) (w : ℝ → ℝ) (f : ℝ → ℝ → E) : Prop where
  smooth : ∀ θ, ContDiffOn ℝ ∞ (f θ) s
  bound : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
    ‖iteratedLogDeriv n (f θ) k‖ ≤ C * w k

private theorem MetricJetBound.congr {f g : ℝ → ℝ → E} (hf : MetricJetBound s w f)
    (hs : IsOpen s) (he : ∀ θ, EqOn (f θ) (g θ) s) : MetricJetBound s w g := by
  refine ⟨fun θ => (hf.smooth θ).congr (he θ).symm, fun n => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.bound n
  exact ⟨C, hC, fun θ k hk => by
    rw [← iteratedLogDeriv_metric_eqOn hs (he θ) n hk]
    exact hb θ k hk⟩

private theorem MetricJetBound.mono_weight {f : ℝ → ℝ → E} (hf : MetricJetBound s w f)
    (hle : ∀ k ∈ s, w k ≤ v k) : MetricJetBound s v f := by
  refine ⟨hf.smooth, fun n => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.bound n
  exact ⟨C, hC, fun θ k hk => (hb θ k hk).trans (mul_le_mul_of_nonneg_left (hle k hk) hC)⟩

private theorem MetricJetBound.add {f g : ℝ → ℝ → E} (hf : MetricJetBound s w f)
    (hg : MetricJetBound s w g) (hs : IsOpen s) :
    MetricJetBound s w (fun θ k => f θ k + g θ k) := by
  refine ⟨fun θ => (hf.smooth θ).add (hg.smooth θ), fun n => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.bound n
  obtain ⟨D, hD, hd⟩ := hg.bound n
  refine ⟨C + D, add_nonneg hC hD, fun θ k hk => ?_⟩
  rw [iteratedLogDeriv_metric_add hs (hf.smooth θ) (hg.smooth θ) n hk, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb θ k hk) (hd θ k hk))

private theorem MetricJetBound.map {f : ℝ → ℝ → E} (hf : MetricJetBound s w f)
    (hs : IsOpen s) (L : E →L[ℝ] F) : MetricJetBound s w (fun θ k => L (f θ k)) := by
  refine ⟨fun θ => (hf.smooth θ).continuousLinearMap_comp L, fun n => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.bound n
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, fun θ k hk => ?_⟩
  change ‖iteratedLogDeriv n (L ∘ f θ) k‖ ≤ _
  rw [iteratedLogDeriv_clm_comp L hs (hf.smooth θ) n hk, mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb θ k hk) (norm_nonneg _))

private theorem MetricJetBound.bilinear {f : ℝ → ℝ → E} {g : ℝ → ℝ → F}
    (hf : MetricJetBound s w f) (hg : MetricJetBound s v g) (hs : IsOpen s)
    (L : E →L[ℝ] F →L[ℝ] G) :
    MetricJetBound s (fun k => w k * v k) (fun θ k => L (f θ k) (g θ k)) := by
  refine ⟨fun θ => ((hf.smooth θ).continuousLinearMap_comp L).clm_apply (hg.smooth θ), fun n => ?_⟩
  choose C hC hb using hf.bound
  choose D hD hd using hg.bound
  refine ⟨‖L‖ * ∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : ℝ) * C p.1 * D p.2,
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg L) (Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC _)) (hD _)), fun θ k hk => ?_⟩
  exact norm_iteratedLogDeriv_bilinear_apply_le L hs (hf.smooth θ) (hg.smooth θ)
    (fun j => hb j θ k hk) (fun j => hd j θ k hk) n hk

private noncomputable abbrev metricAngleDeriv (m : ℕ) (f : ℝ → ℝ → E) (θ k : ℝ) : E :=
  iteratedDeriv m (fun t => f t k) θ

private theorem metricAngleDeriv_succ (j : ℕ) (f : ℝ → ℝ → E) :
    metricAngleDeriv (j + 1) f = metricAngleDeriv j (fun θ k => deriv (fun t => f t k) θ) := by
  funext θ k
  exact congrFun (iteratedDeriv_succ' (n := j) (f := fun t => f t k)) θ

private theorem metricAngleDeriv_add {f g : ℝ → ℝ → E} (m : ℕ)
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ (fun t => f t k))
    (hg : ∀ k ∈ s, ContDiff ℝ ∞ (fun t => g t k)) (θ k : ℝ) (hk : k ∈ s) :
    metricAngleDeriv m (fun t q => f t q + g t q) θ k =
      metricAngleDeriv m f θ k + metricAngleDeriv m g θ k :=
  iteratedDeriv_fun_add ((hf k hk).contDiffAt.of_le (by simp))
    ((hg k hk).contDiffAt.of_le (by simp))

private theorem metricAngleDeriv_map {f : ℝ → ℝ → E} (m : ℕ)
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ (fun t => f t k)) (L : E →L[ℝ] F) (θ k : ℝ) (hk : k ∈ s) :
    metricAngleDeriv m (fun t q => L (f t q)) θ k = L (metricAngleDeriv m f θ k) := by
  simp only [metricAngleDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact congrArg (fun B : ℝ [×m]→L[ℝ] F => B fun _ => 1)
    (L.iteratedFDeriv_comp_left ((hf k hk).contDiffAt.of_le (by simp)) (le_refl (m : ℕ∞ω)))

private theorem metricJetBound_angle_bilinear (hs : IsOpen s) (L : E →L[ℝ] F →L[ℝ] G)
    (m : ℕ) {f : ℝ → ℝ → E} {g : ℝ → ℝ → F}
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ (fun θ => f θ k))
    (hg : ∀ k ∈ s, ContDiff ℝ ∞ (fun θ => g θ k))
    (hfJ : ∀ j ≤ m, MetricJetBound s w (metricAngleDeriv j f))
    (hgJ : ∀ j ≤ m, MetricJetBound s v (metricAngleDeriv j g)) :
    MetricJetBound s (fun k => w k * v k) (metricAngleDeriv m (fun θ k => L (f θ k) (g θ k))) := by
  induction m generalizing f g with
  | zero => exact (hfJ 0 le_rfl).bilinear (hgJ 0 le_rfl) hs L
  | succ m ih =>
    let df (θ k : ℝ) := deriv (fun t => f t k) θ
    let dg (θ k : ℝ) := deriv (fun t => g t k) θ
    have hdf k hk : ContDiff ℝ ∞ (fun t => df t k) := (hf k hk).deriv'
    have hdg k hk : ContDiff ℝ ∞ (fun t => dg t k) := (hg k hk).deriv'
    have hf' j (hj : j ≤ m) : MetricJetBound s w (metricAngleDeriv j df) := by
      rw [show df = (fun θ k => deriv (fun t => f t k) θ) from rfl, ← metricAngleDeriv_succ]
      exact hfJ (j + 1) (Nat.succ_le_succ hj)
    have hg' j (hj : j ≤ m) : MetricJetBound s v (metricAngleDeriv j dg) := by
      rw [show dg = (fun θ k => deriv (fun t => g t k) θ) from rfl, ← metricAngleDeriv_succ]
      exact hgJ (j + 1) (Nat.succ_le_succ hj)
    have h₁ := ih hdf hg hf' (fun j hj => hgJ j (Nat.le_succ_of_le hj))
    have h₂ := ih hf hdg (fun j hj => hfJ j (Nat.le_succ_of_le hj)) hg'
    refine (h₁.add h₂ hs).congr hs (fun θ k hk => ?_)
    have hleft : ContDiff ℝ ∞ (fun t => L (df t k) (g t k)) :=
      (L.contDiff.comp (hdf k hk)).clm_apply (hg k hk)
    have hright : ContDiff ℝ ∞ (fun t => L (f t k) (dg t k)) :=
      (L.contDiff.comp (hf k hk)).clm_apply (hdg k hk)
    have hd : deriv (fun t => L (f t k) (g t k)) =
        fun t => L (df t k) (g t k) + L (f t k) (dg t k) := by
      funext t
      have hfₜ := ((hf k hk).differentiable (by simp) t).hasDerivAt
      have hgₜ := ((hg k hk).differentiable (by simp) t).hasDerivAt
      exact ((L.hasFDerivAt.comp_hasDerivAt t hfₜ).clm_apply hgₜ).deriv
    change _ = iteratedDeriv (m + 1) (fun t => L (f t k) (g t k)) θ
    rw [iteratedDeriv_succ', hd]
    exact (metricAngleDeriv_add m (fun _ _ => hleft) (fun _ _ => hright) θ k hk).symm

private theorem metricJetBound_angle_gap_inv (hs : IsOpen s) {p : ℝ → ℝ → ℝ}
    (hp : ∀ k ∈ s, ContDiff ℝ ∞ (fun θ => p θ k))
    (hgap : ∀ θ k, k ∈ s → p θ k < 1)
    (hpJ : ∀ j, MetricJetBound s (fun _ => 1) (metricAngleDeriv j p))
    (hzero : MetricJetBound s (fun _ => 1) (fun θ k => (1 - p θ k)⁻¹)) (m : ℕ) :
    MetricJetBound s (fun _ => 1) (metricAngleDeriv m (fun θ k => (1 - p θ k)⁻¹)) := by
  let a (θ k : ℝ) := (1 - p θ k)⁻¹
  let dp (θ k : ℝ) := deriv (fun t => p t k) θ
  have ha k hk : ContDiff ℝ ∞ (fun θ => a θ k) :=
    (contDiff_const.sub (hp k hk)).inv fun θ => (sub_pos.mpr (hgap θ k hk)).ne'
  have hdp k hk : ContDiff ℝ ∞ (fun θ => dp θ k) := (hp k hk).deriv'
  have hdpJ j : MetricJetBound s (fun _ => 1) (metricAngleDeriv j dp) := by
    rw [show dp = (fun θ k => deriv (fun t => p t k) θ) from rfl, ← metricAngleDeriv_succ]
    exact hpJ (j + 1)
  change MetricJetBound s (fun _ => 1) (metricAngleDeriv m a)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact hzero
    | succ m =>
      have haJ j (hj : j ≤ m) := ih j (Nat.lt_succ_of_le hj)
      have hsq (j : ℕ) (hj : j ≤ m) :
          MetricJetBound s (fun _ => 1) (metricAngleDeriv j (fun θ k => a θ k * a θ k)) := by
        simpa only [mul_one, ContinuousLinearMap.mul_apply'] using
          metricJetBound_angle_bilinear hs (ContinuousLinearMap.mul ℝ ℝ)
            j ha ha (fun l hl => haJ l (hl.trans hj)) (fun l hl => haJ l (hl.trans hj))
      have hsqSmooth k hk : ContDiff ℝ ∞ (fun θ => a θ k * a θ k) :=
        (ha k hk).mul (ha k hk)
      have hb : MetricJetBound s (fun _ => 1)
          (metricAngleDeriv m (fun θ k => a θ k * a θ k * dp θ k)) := by
        simpa only [mul_one, ContinuousLinearMap.mul_apply'] using
          metricJetBound_angle_bilinear hs (ContinuousLinearMap.mul ℝ ℝ)
            m hsqSmooth hdp hsq (fun j _ => hdpJ j)
      refine hb.congr hs (fun θ k hk => ?_)
      have hda : deriv (fun t => a t k) = fun t => a t k * a t k * dp t k := by
        funext t
        have h := (((hp k hk).differentiable (by simp) t).hasDerivAt.const_sub 1).inv
          (sub_pos.mpr (hgap t k hk)).ne'
        change deriv ((fun x => 1 - p x k)⁻¹) t = _
        rw [h.deriv, neg_neg]
        simp only [a, dp, div_eq_mul_inv, ← inv_pow]
        rw [pow_two, mul_comm (deriv (fun θ => p θ k) t)]
      change _ = iteratedDeriv (m + 1) (fun t => a t k) θ
      rw [iteratedDeriv_succ', hda]

end Mixed

private theorem riccati_metric_sub_zero_eq_smul {z : ℂ} (h : ‖z‖ ≤ 1 / 2) :
    riccatiMetric z - riccatiMetric 0 =
      (1 - ‖z‖ ^ 2)⁻¹ • (‖z‖ ^ 2 • (1 : Mat) + metricOffDiagonal z) := by
  have hgap : 1 - ‖z‖ ^ 2 ≠ 0 :=
    (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg z)).2 (h.trans_lt (by norm_num)))).ne'
  have hdiag : (1 - ‖z‖ ^ 2)⁻¹ - 1 = (1 - ‖z‖ ^ 2)⁻¹ * ‖z‖ ^ 2 := by
    field_simp [hgap]
    ring
  rw [riccati_metric_sub_zero_eq h, smul_add, smul_smul, hdiag]

/-- The sign metric corrections inherit inverse-square decay for any fixed number of angle
derivatives followed by any number of logarithmic scale derivatives. -/
theorem exists_norm_iteratedLogDeriv_iteratedDeriv_riccati_metric_sub_zero_le {s : Set ℝ}
    (hs : IsOpen s) (hs₁ : s ⊆ Ioi 1) {g : ℝ → ℝ → ℂ}
    (hangle : ∀ k ∈ s, ContDiff ℝ ∞ (fun θ => g θ k))
    (hscale : ∀ m θ, ContDiffOn ℝ ∞ (fun q => iteratedDeriv m (fun t => g t q) θ) s)
    (hsmall : ∀ θ k, k ∈ s → ‖g θ k‖ ≤ 1 / 2)
    (hdecay : ∀ m n, ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => iteratedDeriv m (fun t => g t q) θ) k‖ ≤ C / k ^ 2)
    (m n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => iteratedDeriv m
        (fun t => riccatiMetric (g t q) - riccatiMetric 0) θ) k‖ ≤ C / k ^ 2 ∧
      ‖iteratedLogDeriv n (fun q => iteratedDeriv m
        (fun t => riccatiOtherMetric (g t q) - riccatiOtherMetric 0) θ) k‖ ≤ C / k ^ 2 := by
  let w (k : ℝ) := 1 / k ^ 2
  let p (θ k : ℝ) := ‖g θ k‖ ^ 2
  let a (θ k : ℝ) := (1 - p θ k)⁻¹
  let L : ℝ →L[ℝ] Mat := (ContinuousLinearMap.lsmul ℝ ℝ (E := Mat)).flip (1 : Mat)
  have hw k (hk : k ∈ s) : w k ≤ 1 :=
    (div_le_iff₀ (pow_pos (zero_lt_one.trans (hs₁ hk)) 2)).2
      (by rw [one_mul]; exact one_le_pow₀ (hs₁ hk).le)
  have hgJ (j : ℕ) : MetricJetBound s w (metricAngleDeriv j g) :=
    ⟨hscale j, fun r => by
      obtain ⟨C, hC, hb⟩ := hdecay j r
      exact ⟨C, hC, fun θ k hk => by
        change ‖iteratedLogDeriv r (fun q => iteratedDeriv j (fun t => g t q) θ) k‖ ≤
          C * (1 / k ^ 2)
        rw [mul_one_div]
        exact hb θ k hk⟩⟩
  have he (θ k : ℝ) : innerSL ℝ (g θ k) (g θ k) = p θ k :=
    (innerSL_apply_apply ℝ _ _).trans (real_inner_self_eq_norm_sq _)
  have hp k (hk : k ∈ s) : ContDiff ℝ ∞ (fun θ => p θ k) := by
    simp only [← he]
    exact ((innerSL ℝ).contDiff.comp (hangle k hk)).clm_apply (hangle k hk)
  have hpJ (j : ℕ) : MetricJetBound s w (metricAngleDeriv j p) := by
    have hb := metricJetBound_angle_bilinear hs (innerSL ℝ) j hangle hangle
      (fun l _ => hgJ l) (fun l _ => hgJ l)
    simp only [he] at hb
    exact hb.mono_weight fun k hk => mul_le_of_le_one_right (div_nonneg zero_le_one (sq_nonneg _)) (hw k hk)
  have hgap θ k (hk : k ∈ s) : p θ k < 1 :=
    (sq_lt_one_iff₀ (norm_nonneg _)).2 ((hsmall θ k hk).trans_lt (by norm_num))
  have ha k (hk : k ∈ s) : ContDiff ℝ ∞ (fun θ => a θ k) :=
    (contDiff_const.sub (hp k hk)).inv fun θ => (sub_pos.mpr (hgap θ k hk)).ne'
  have ha₀ : MetricJetBound s (fun _ => 1) a := by
    have hg₀ (θ : ℝ) : ContDiffOn ℝ ∞ (g θ) s := by
      simpa only [iteratedDeriv_zero] using hscale 0 θ
    have hb : ∀ j, ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
        ‖iteratedLogDeriv j (g θ) k‖ ≤ C / k ^ 2 := by
      simpa only [iteratedDeriv_zero] using hdecay 0
    exact ⟨fun θ => contDiffOn_riccati_gap_inv (hg₀ θ) (hsmall θ),
      by simpa only [a, p, mul_one] using
        exists_norm_iteratedLogDeriv_riccati_gap_inv_le_const hs hs₁ hg₀ hsmall hb⟩
  have haJ (j : ℕ) : MetricJetBound s (fun _ => 1) (metricAngleDeriv j a) :=
    metricJetBound_angle_gap_inv hs hp hgap (fun l => (hpJ l).mono_weight hw) ha₀ j
  let N (θ k : ℝ) := L (p θ k) + metricOffDiagonal (g θ k)
  have hN k (hk : k ∈ s) : ContDiff ℝ ∞ (fun θ => N θ k) :=
    (L.contDiff.comp (hp k hk)).add (metricOffDiagonal.contDiff.comp (hangle k hk))
  have hNJ (j : ℕ) : MetricJetBound s w (metricAngleDeriv j N) := by
    refine (((hpJ j).map hs L).add ((hgJ j).map hs metricOffDiagonal) hs).congr hs (fun θ k hk => ?_)
    change _ = metricAngleDeriv j (fun t q => L (p t q) + metricOffDiagonal (g t q)) θ k
    erw [metricAngleDeriv_add j (fun q hq => L.contDiff.comp (hp q hq))
      (fun q hq => metricOffDiagonal.contDiff.comp (hangle q hq)) θ k hk,
      metricAngleDeriv_map j hp L θ k hk, metricAngleDeriv_map j hangle metricOffDiagonal θ k hk]
  have hb : MetricJetBound s w (metricAngleDeriv m (fun θ k => a θ k • N θ k)) := by
    simpa only [ContinuousLinearMap.lsmul_apply, one_mul] using
      metricJetBound_angle_bilinear hs (ContinuousLinearMap.lsmul ℝ ℝ (E := Mat))
        m ha hN (fun j _ => haJ j) (fun j _ => hNJ j)
  have hmetric := hb.congr hs (g := metricAngleDeriv m (fun θ k =>
    riccatiMetric (g θ k) - riccatiMetric 0)) (fun θ k hk => by
      change iteratedDeriv m (fun t => a t k • N t k) θ = _
      have heq : (fun t => a t k • N t k) = fun t => riccatiMetric (g t k) - riccatiMetric 0 := by
        funext t
        exact (riccati_metric_sub_zero_eq_smul (hsmall t k hk)).symm
      rw [heq])
  obtain ⟨C, hC, hbound⟩ := hmetric.bound n
  refine ⟨C, hC, fun θ k hk => ?_⟩
  have hfirst : ‖iteratedLogDeriv n (fun q => iteratedDeriv m
      (fun t => riccatiMetric (g t q) - riccatiMetric 0) θ) k‖ ≤ C / k ^ 2 := by
    rw [← mul_one_div]
    exact hbound θ k hk
  exact ⟨hfirst, by simpa only [riccati_other_metric_sub_zero_eq] using hfirst⟩

/-- Uniform inverse-square estimates for the two selected sign metrics at every fixed
angle and logarithmic derivative order, above the explicit contraction threshold. -/
theorem exists_norm_iteratedLogDeriv_iteratedDeriv_riccati_solution_metric_sub_zero_le
    {a : ℝ} {V : ℤ → ℂ} (ha : 0 < a) (hV : WienerSummable a V) (m n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ θ k : ℝ, max 1 (4 * Real.sqrt (wienerNorm a V)) < k →
      ‖iteratedLogDeriv n (fun q => iteratedDeriv m
        (fun t => riccatiMetric (wienerEval (riccatiSolution a V q) t) - riccatiMetric 0) θ) k‖ ≤
        C / k ^ 2 ∧
      ‖iteratedLogDeriv n (fun q => iteratedDeriv m
        (fun t => riccatiOtherMetric (wienerEval (riccatiSolution a V q) t) - riccatiOtherMetric 0) θ) k‖ ≤
        C / k ^ 2 := by
  refine exists_norm_iteratedLogDeriv_iteratedDeriv_riccati_metric_sub_zero_le isOpen_Ioi
    (fun _ hk => (le_max_left _ _).trans_lt hk)
    (fun k _ => contDiff_wienerEval ha (wienerSummable_riccatiSolution a V k))
    (contDiffOn_iteratedDeriv_wienerEval_riccatiSolution ha hV) (fun θ k hk => ?_)
    (fun j r => ?_) m n
  · have hkpos : 0 < k := zero_lt_one.trans ((le_max_left _ _).trans_lt hk)
    have hW : 0 ≤ wienerNorm a V := wienerNorm_nonneg _ _
    have hroot : 4 * Real.sqrt (wienerNorm a V) < k := (le_max_right _ _).trans_lt hk
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hroot.le 2
    rw [mul_pow, Real.sq_sqrt hW] at hsq
    calc
      _ ≤ wienerNorm a (riccatiSolution a V k) :=
        norm_wienerEval_le ha.le (wienerSummable_riccatiSolution a V k) θ
      _ ≤ 4 * wienerNorm a V / k ^ 2 := wienerNorm_riccatiSolution_le a V k
      _ ≤ 1 / 2 := (div_le_iff₀ (pow_pos hkpos 2)).2 (by linarith only [hsq, hW])
  · obtain ⟨C, hC, hb⟩ := exists_norm_iteratedLogDeriv_iteratedDeriv_wienerEval_riccatiSolution_le ha hV r
    let D := (j.factorial : ℝ) * (2 / a) ^ j
    exact ⟨D * C, mul_nonneg (by dsimp [D]; positivity) hC, fun θ k hk => by
      simpa only [D, mul_div_assoc] using hb j θ k hk⟩

/-- The two selected sign metrics differ from the coordinate projections by
inverse-square logarithmic jets, with one constant at each order for every angle. -/
theorem exists_norm_iteratedLogDeriv_riccati_solution_metric_sub_zero_le {a : ℝ} {V : ℤ → ℂ}
    (ha : 0 < a) (hV : WienerSummable a V) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ θ k : ℝ, max 1 (4 * Real.sqrt (wienerNorm a V)) < k →
      ‖iteratedLogDeriv n
        (fun q => riccatiMetric (wienerEval (riccatiSolution a V q) θ) - riccatiMetric 0) k‖ ≤
        C / k ^ 2 ∧
      ‖iteratedLogDeriv n
        (fun q => riccatiOtherMetric (wienerEval (riccatiSolution a V q) θ) - riccatiOtherMetric 0) k‖ ≤
        C / k ^ 2 := by
  simpa only [iteratedDeriv_zero] using
    exists_norm_iteratedLogDeriv_iteratedDeriv_riccati_solution_metric_sub_zero_le ha hV 0 n

end NLW
