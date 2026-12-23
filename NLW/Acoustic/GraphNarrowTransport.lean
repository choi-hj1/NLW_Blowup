module

public import NLW.Acoustic.GraphCoefficientTimeExtension
public import NLW.Acoustic.GraphMetricEllipticity
public import NLW.Acoustic.GraphTrialEvaluatedJets
public import NLW.Scalar.NarrowGapSymbolJets

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Slow cotangent transport for the physical graph metric

The graph coefficients are extended by the fixed spatial cutoff and smooth time
extension. The physical frequency includes the positive zeroth-order term from
the scale, and the cotangent velocity includes both drift and scale change.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Matrix

namespace NLW

local notation "ST" => ℝ × Space
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ
local notation "∂ᵢ" => spacetimeBasisPartial

/-- The covector velocity matrix for the drift Hamiltonian in scaled frequency. -/
@[expose] def graphNarrowCovectorMatrix (B : ST → Space) (δ : ℝ) (q : ST) : Mat :=
  fun i j ↦ -∂ᵢ i.succ (fun p ↦ B p j) q - if i = j then δ else 0

/-- Half the Lie-transport coefficient of the inverse spatial metric,
including the rescaling of both covector slots. -/
@[expose] def graphNarrowTransportMatrix (B : ST → Space) (b : ST → Mat)
    (δ : ℝ) (q : ST) : Mat :=
  let b' : Mat := Matrix.of fun i j ↦ ∂ᵢ 0 (fun p ↦ b p i j) q +
    ∑ l : Fin 3, B q l * ∂ᵢ l.succ (fun p ↦ b p i j) q
  let L := graphNarrowCovectorMatrix B δ q
  (1 / 2 : ℝ) • (b' + Lᵀ * b q + b q * L)

private theorem graph_material_deriv {f : ST → ℝ} (q : ST) (v : Space) :
    fderiv ℝ f q (1, v) = ∂ᵢ 0 f q + ∑ i : Fin 3, v i * ∂ᵢ i.succ f q := by
  have hv : ∑ i : Fin 3, v i • EuclideanSpace.single i 1 = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  have he : (1, v) = spacetimeBasisDirection 0 +
      ∑ i : Fin 3, v i • spacetimeBasisDirection i.succ := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, spacetimeBasisDirection_zero,
        spacetimeBasisDirection_succ, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
    · simpa only [Prod.snd_add, Prod.snd_sum, spacetimeBasisDirection_zero,
        spacetimeBasisDirection_succ, Prod.smul_snd, zero_add, PiLp.single] using hv.symm
  rw [he, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, spacetimeBasisPartial]

/-- The slow transport formula on a path with graph drift as its base
velocity and scaled cotangent lift as its frequency velocity. -/
theorem hasDerivAt_graph_narrow_frequency
    {B : ST → Space} {b : ST → Mat} {H : ℝ → ℝ}
    {y : ℝ → Space} {ζ : ℝ → Fin 3 → ℝ} {a δ : ℝ}
    (hH : 0 < H a) (hdH : HasDerivAt H (-δ * H a) a)
    (hy : HasDerivAt y (B (a, y a)) a)
    (hb : ∀ i j, DifferentiableAt ℝ (fun q ↦ b q i j) (a, y a))
    (hζ : ∀ i, HasDerivAt (fun t ↦ ζ t i)
      ((graphNarrowCovectorMatrix B δ (a, y a) *ᵥ ζ a) i) a)
    (hpos : 0 ≤ ∑ i, ∑ j, b (a, y a) i j * ζ a i * ζ a j) :
    let k := narrowGapFrequency (fun t ↦ b (t, y t)) (H a) a (ζ a)
    HasDerivAt (fun t ↦ narrowGapFrequency (fun u ↦ b (u, y u)) (H t) t (ζ t))
      (k * narrowGapQuadraticLogRate (fun x ↦ b (a, x))
        (fun x ↦ graphNarrowTransportMatrix B b δ (a, x)) δ (H a) (y a) (ζ a)) a := by
  have hbase : HasDerivAt (fun t ↦ (t, y t)) (1, B (a, y a)) a :=
    HasDerivAt.prodMk (hasDerivAt_id a) hy
  let b' : Mat := Matrix.of fun i j ↦ ∂ᵢ 0 (fun q ↦ b q i j) (a, y a) +
    ∑ l : Fin 3, B (a, y a) l * ∂ᵢ l.succ (fun q ↦ b q i j) (a, y a)
  have hbd (i j : Fin 3) : HasDerivAt (fun t ↦ b (t, y t) i j) (b' i j) a := by
    simp only [b', Matrix.of_apply]
    rw [← graph_material_deriv]
    exact (hb i j).hasFDerivAt.comp_hasDerivAt a hbase
  simpa only [graphNarrowTransportMatrix, narrowGapFrequency, narrowGapQuadraticLogRate, b'] using
    hasDerivAt_narrowGapFrequency_quadratic_rate hH hdH hbd hζ hpos

/-- Uniform ellipticity of the extended spatial graph matrix in the sup norm
on Fourier covectors, from a timelike graph with bounded spatial slope. -/
theorem exists_graph_global_matrix_narrow_ellipticity
    {t₀ η r R G w d : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ} (hG : 0 ≤ G) (hw : 0 < w) (hd : 0 < d)
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hwlo : ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ q)
    (hdlo : ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ q)
    (hg : ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      ‖gradient (fun x ↦ ψ (q.1, x)) q.2‖ ≤ G) :
    ∃ κ > (0 : ℝ), ∀ q (ζ : Fin 3 → ℝ),
      κ * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, graphGlobalMatrix t₀ η hr hrR ψ i j q * ζ i * ζ j := by
  let ell := w ^ 2 / ((1 + R * G) ^ 2 * (1 + (R + 1) * G) ^ 2)
  have hR : 0 < R := hr.trans hrR
  have hlocal (q : ST) (hq : q ∈ Ioi t₀ ×ˢ ball (0 : Space) R) (ζ : Fin 3 → ℝ) :
      ell * (∑ i, ζ i ^ 2) ≤ ∑ i, ∑ j, graphTrialSpatialMatrix ψ i j q * (ζ i * ζ j) := by
    have hqnorm : ‖q.2‖ ≤ R := (mem_ball_zero_iff.mp hq.2).le
    exact graph_trial_spatial_matrix_elliptic
      ((hψ.contDiffAt ((isOpen_Ioi.prod isOpen_ball).mem_nhds hq)).differentiableAt (by simp))
      (hd.trans_le (hdlo q hq)) hqnorm (hg q hq) hw (hwlo q hq) ζ
  have hκ : 0 < min ell 1 := lt_min (by dsimp [ell]; positivity) zero_lt_one
  refine ⟨min ell 1, hκ, fun q ζ ↦ ?_⟩
  have hsq : ‖ζ‖ ^ 2 ≤ ∑ i, ζ i ^ 2 := by
    have hn : ‖ζ‖ ≤ Real.sqrt (∑ i, ζ i ^ 2) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro i
      rw [Real.norm_eq_abs]
      apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (ζ j))).2
      rw [sq_abs]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (ζ j)) (Finset.mem_univ i)
    exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hn).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (ζ j)))
  refine (mul_le_mul_of_nonneg_left hsq hκ.le).trans ?_
  simpa only [mul_assoc] using graph_global_matrix_elliptic hη hr hrR hlocal q ζ


private theorem global_jets_add {s : ℝ} {N : WithTop ℕ} {f g : ST → ℝ}
    (hf : GraphAdjointGlobalJets s (fun _ ↦ 1) N f)
    (hg : GraphAdjointGlobalJets s (fun _ ↦ 1) N g) :
    GraphAdjointGlobalJets s (fun _ ↦ 1) N (fun q ↦ f q + g q) := by
  obtain ⟨A, hA, hAb⟩ := hf.bounds
  obtain ⟨C, hC, hCb⟩ := hg.bounds
  refine ⟨fun a ha ↦ (hf.smooth a ha).add (hg.smooth a ha),
    ⟨fun n ↦ A n + C n, fun n ↦ add_nonneg (hA n) (hC n), ?_⟩⟩
  intro n hn a ha x
  change ‖iteratedFDeriv ℝ n ((fun y ↦ f (a, y)) + fun y ↦ g (a, y)) x‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hf.smooth a ha).contDiffAt.of_le (by simp))
    ((hg.smooth a ha).contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (by simpa only [one_pow, mul_one] using
    (add_le_add (hAb n hn a ha x) (hCb n hn a ha x)))

private theorem global_jets_mul {s : ℝ} {N : WithTop ℕ} {f g : ST → ℝ}
    (hf : GraphAdjointGlobalJets s (fun _ ↦ 1) N f)
    (hg : GraphAdjointGlobalJets s (fun _ ↦ 1) N g) :
    GraphAdjointGlobalJets s (fun _ ↦ 1) N (fun q ↦ f q * g q) := by
  obtain ⟨A, hA, hAb⟩ := hf.bounds
  obtain ⟨C, hC, hCb⟩ := hg.bounds
  let D (n : ℕ) := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * C (n - i)
  refine ⟨fun a ha ↦ (hf.smooth a ha).mul (hg.smooth a ha),
    ⟨D, fun n ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hC (n - i)), ?_⟩⟩
  intro n hn a ha x
  simp only [one_pow, mul_one, D]
  refine (norm_iteratedFDeriv_mul_le (hf.smooth a ha) (hg.smooth a ha) x (by simp)).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hAi := hAb i ((WithTop.coe_le_coe.mpr hi').trans hn) a ha x
  have hCi := hCb (n - i) ((WithTop.coe_le_coe.mpr (Nat.sub_le n i)).trans hn) a ha x
  simp only [one_pow, mul_one] at hAi hCi
  exact mul_le_mul (mul_le_mul_of_nonneg_left hAi (Nat.cast_nonneg _)) hCi
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA i))

private theorem global_jets_const {s : ℝ} {N : WithTop ℕ} (c : ℝ) :
    GraphAdjointGlobalJets s (fun _ ↦ 1) N (fun _ ↦ c) := by
  refine ⟨fun _ _ ↦ contDiff_const, ⟨fun _ ↦ ‖c‖, fun _ ↦ norm_nonneg _, ?_⟩⟩
  intro n _ a _ x
  cases n with
  | zero => simp
  | succ n => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

private theorem contDiff_graph_partial {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (∂ᵢ i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem graph_partial_comm {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 4) :
    ∂ᵢ i (∂ᵢ j f) = ∂ᵢ j (∂ᵢ i f) := by
  funext q
  let L (k : Fin 4) := ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection k)
  have h (k : Fin 4) : fderiv ℝ (∂ᵢ k f) q =
      (L k).comp (fderiv ℝ (fderiv ℝ f) q) :=
    ((L k).hasFDerivAt.comp q ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q).hasFDerivAt).fderiv
  unfold spacetimeBasisPartial at *
  rw [h j, h i]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private theorem graph_time_jet_smooth {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (graphAdjointTimeJet m f) := by
  induction m with
  | zero => exact hf
  | succ m ih => exact contDiff_graph_partial ih 0

private theorem graph_time_jet_partial {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (i : Fin 4) :
    graphAdjointTimeJet m (∂ᵢ i f) = ∂ᵢ i (graphAdjointTimeJet m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [graphAdjointTimeJet, ih]
    exact graph_partial_comm (graph_time_jet_smooth hf m) 0 i

private theorem global_jets_spatial_partial {s : ℝ} {N : ℕ} {f : ST → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hj : GraphAdjointGlobalJets s (fun _ ↦ 1) ((N + 1 : ℕ) : WithTop ℕ) f) (i : Fin 3) :
    GraphAdjointGlobalJets s (fun _ ↦ 1) N (∂ᵢ i.succ f) := by
  let e : Space := WithLp.toLp 2 (Pi.single i 1)
  have he (a : ℝ) : (fun y ↦ ∂ᵢ i.succ f (a, y)) =
      fun y ↦ fderiv ℝ (fun u ↦ f (a, u)) y e := by
    funext y
    have hp : HasFDerivAt (fun u : Space ↦ (a, u)) ((0 : Space →L[ℝ] ℝ).prod (.id ℝ Space)) y :=
      (hasFDerivAt_const a y).prodMk (hasFDerivAt_id y)
    have hd : HasFDerivAt (fun u : Space ↦ f (a, u)) _ y :=
      (hf.differentiable (by simp) (a, y)).hasFDerivAt.comp y hp
    rw [hd.fderiv]
    simp only [spacetimeBasisPartial, spacetimeBasisDirection_succ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply, e]
  obtain ⟨A, hA, hb⟩ := hj.bounds
  refine ⟨fun a ha ↦ (contDiff_graph_partial hf i.succ).comp (contDiff_const.prodMk contDiff_id),
    ⟨fun n ↦ ‖e‖ * A (n + 1), fun n ↦ mul_nonneg (norm_nonneg _) (hA _), ?_⟩⟩
  intro n hn a ha x
  rw [he, one_pow, mul_one]
  refine (norm_iteratedFDeriv_clm_apply_const
    (((hj.smooth a ha).fderiv_right (m := ∞) (by simp)).contDiffAt) (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_pow, mul_one] using
    (hb (n + 1) (WithTop.coe_le_coe.mpr (Nat.succ_le_succ (WithTop.coe_le_coe.mp hn))) a ha x))
    (norm_nonneg _)


private structure UniformMixedJets (s : ℝ) (N k : ℕ) (f : ST → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  jets : ∀ m ≤ k, GraphAdjointGlobalJets s (fun _ ↦ 1) N (graphAdjointTimeJet m f)

private theorem graph_time_jet_succ_right (f : ST → ℝ) (m : ℕ) :
    graphAdjointTimeJet (m + 1) f = graphAdjointTimeJet m (∂ᵢ 0 f) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (∂ᵢ 0) ih

private theorem graph_time_jet_add {f g : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    graphAdjointTimeJet m (fun q ↦ f q + g q) =
      fun q ↦ graphAdjointTimeJet m f q + graphAdjointTimeJet m g q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [graphAdjointTimeJet, ih]
    funext q
    have hd := (((graph_time_jet_smooth hf m).differentiable (by simp) q).hasFDerivAt.add
      ((graph_time_jet_smooth hg m).differentiable (by simp) q).hasFDerivAt).fderiv
    change fderiv ℝ (graphAdjointTimeJet m f + graphAdjointTimeJet m g) q
      (spacetimeBasisDirection 0) = _
    simp only [spacetimeBasisPartial, hd, add_apply]

private theorem UniformMixedJets.add {s : ℝ} {N k : ℕ} {f g : ST → ℝ}
    (hf : UniformMixedJets s N k f) (hg : UniformMixedJets s N k g) :
    UniformMixedJets s N k (fun q ↦ f q + g q) :=
  ⟨hf.smooth.add hg.smooth, fun m hm ↦ by
    rw [graph_time_jet_add hf.smooth hg.smooth]
    exact global_jets_add (hf.jets m hm) (hg.jets m hm)⟩

private theorem UniformMixedJets.time_partial {s : ℝ} {N k : ℕ} {f : ST → ℝ}
    (hf : UniformMixedJets s N (k + 1) f) : UniformMixedJets s N k (∂ᵢ 0 f) :=
  ⟨contDiff_graph_partial hf.smooth 0, fun m hm ↦ by
    rw [← graph_time_jet_succ_right]
    exact hf.jets (m + 1) (Nat.succ_le_succ hm)⟩

private theorem UniformMixedJets.mono_time {s : ℝ} {N k l : ℕ} {f : ST → ℝ}
    (hf : UniformMixedJets s N k f) (hl : l ≤ k) : UniformMixedJets s N l f :=
  ⟨hf.smooth, fun m hm ↦ hf.jets m (hm.trans hl)⟩

private theorem UniformMixedJets.spatial_partial {s : ℝ} {N k : ℕ} {f : ST → ℝ}
    (hf : UniformMixedJets s (N + 1) k f) (i : Fin 3) :
    UniformMixedJets s N k (∂ᵢ i.succ f) :=
  ⟨contDiff_graph_partial hf.smooth i.succ, fun m hm ↦ by
    rw [graph_time_jet_partial hf.smooth]
    exact global_jets_spatial_partial (graph_time_jet_smooth hf.smooth m) (hf.jets m hm) i⟩

private theorem UniformMixedJets.mono_space {s : ℝ} {N M k : ℕ} {f : ST → ℝ}
    (hf : UniformMixedJets s N k f) (hM : M ≤ N) : UniformMixedJets s M k f := by
  refine ⟨hf.smooth, fun m hm ↦ ?_⟩
  obtain ⟨hs, C, hC, hb⟩ := hf.jets m hm
  exact ⟨hs, C, hC, fun n hn ↦ hb n (hn.trans (WithTop.coe_le_coe.mpr hM))⟩

private theorem UniformMixedJets.mul {s : ℝ} {N k : ℕ} {f g : ST → ℝ}
    (hf : UniformMixedJets s N k f) (hg : UniformMixedJets s N k g) :
    UniformMixedJets s N k (fun q ↦ f q * g q) := by
  induction k generalizing f g with
  | zero =>
    exact ⟨hf.smooth.mul hg.smooth, fun m hm ↦ by
      have he : m = 0 := Nat.eq_zero_of_le_zero hm
      subst m
      exact global_jets_mul (hf.jets 0 le_rfl) (hg.jets 0 le_rfl)⟩
  | succ k ih =>
    refine ⟨hf.smooth.mul hg.smooth, fun m hm ↦ ?_⟩
    cases m with
    | zero => exact global_jets_mul (hf.jets 0 (Nat.zero_le _)) (hg.jets 0 (Nat.zero_le _))
    | succ m =>
      have hprod : ∂ᵢ 0 (fun q ↦ f q * g q) =
          fun q ↦ f q * ∂ᵢ 0 g q + ∂ᵢ 0 f q * g q := by
        funext q
        have h := ((hf.smooth.differentiable (by simp) q).hasFDerivAt.mul
          (hg.smooth.differentiable (by simp) q).hasFDerivAt).fderiv
        change fderiv ℝ (f * g) q (spacetimeBasisDirection 0) = _
        simp only [spacetimeBasisPartial, h, add_apply,
          smul_apply, smul_eq_mul]
        ring
      rw [graph_time_jet_succ_right, hprod]
      have hle := Nat.le_succ k
      exact ((ih (hf.mono_time hle) hg.time_partial).add
        (ih hf.time_partial (hg.mono_time hle))).jets m (Nat.le_of_succ_le_succ hm)

private theorem UniformMixedJets.const (s : ℝ) (N k : ℕ) (c : ℝ) :
    UniformMixedJets s N k (fun _ ↦ c) := by
  have hderiv (v : ℝ) : ∂ᵢ 0 (fun _ ↦ v) = fun _ ↦ 0 := by
    funext q
    simp [spacetimeBasisPartial]
  have hz (m : ℕ) : graphAdjointTimeJet m (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [graph_time_jet_succ_right, hderiv, ih]
  refine ⟨contDiff_const, fun m _ ↦ ?_⟩
  cases m with
  | zero => exact global_jets_const c
  | succ m =>
    rw [graph_time_jet_succ_right, hderiv, hz]
    exact global_jets_const 0

private theorem UniformMixedJets.sum {ι : Type*} {s : ℝ} {N k : ℕ} {f : ι → ST → ℝ}
    (u : Finset ι) (hf : ∀ i ∈ u, UniformMixedJets s N k (f i)) :
    UniformMixedJets s N k (fun q ↦ ∑ i ∈ u, f i q) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using UniformMixedJets.const s N k 0
  | insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))


private theorem narrow_covector_mixed_jets {s : ℝ} {N k : ℕ} {B : ST → Space}
    (hB : ∀ i, UniformMixedJets s (N + 1) k (fun q ↦ B q i))
    (δ : ℝ) (i j : Fin 3) :
    UniformMixedJets s N k (fun q ↦ graphNarrowCovectorMatrix B δ q i j) := by
  simpa only [graphNarrowCovectorMatrix, neg_one_mul, sub_eq_add_neg] using
    ((UniformMixedJets.const s N k (-1)).mul ((hB j).spatial_partial i)).add
      (UniformMixedJets.const s N k (-(if i = j then δ else 0)))

private theorem narrow_transport_mixed_jets {s : ℝ} {N k : ℕ} {B : ST → Space} {b : ST → Mat}
    (hB : ∀ i, UniformMixedJets s (N + 1) (k + 1) (fun q ↦ B q i))
    (hb : ∀ i j, UniformMixedJets s (N + 1) (k + 1) (fun q ↦ b q i j))
    (δ : ℝ) (i j : Fin 3) :
    UniformMixedJets s N k (fun q ↦ graphNarrowTransportMatrix B b δ q i j) := by
  have hB₀ l := (hB l).mono_time (Nat.le_succ k)
  have hb₀ l m := (hb l m).mono_time (Nat.le_succ k)
  have hconv := UniformMixedJets.sum Finset.univ fun l _ ↦
    ((hB₀ l).mono_space (Nat.le_succ N)).mul ((hb₀ i j).spatial_partial l)
  have hleft := UniformMixedJets.sum Finset.univ fun l _ ↦
    (narrow_covector_mixed_jets hB₀ δ l i).mul ((hb₀ l j).mono_space (Nat.le_succ N))
  have hright := UniformMixedJets.sum Finset.univ fun l _ ↦
    ((hb₀ i l).mono_space (Nat.le_succ N)).mul (narrow_covector_mixed_jets hB₀ δ l j)
  have htime := (hb i j).time_partial.mono_space (Nat.le_succ N)
  simpa only [graphNarrowTransportMatrix, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul] using
    (UniformMixedJets.const s N k (1 / 2)).mul (((htime.add hconv).add hleft).add hright)

/-- Joint smoothness and uniform mixed jets of the actual graph metric and its
transported coefficient. The graph metric retains order (N+1) in space and
three in time. Its transported coefficient uses one coefficient derivative,
leaving order (N) in space and two in time. -/
theorem graph_global_narrow_transport_jets {t₀ η r R w d : ℝ} {N : ℕ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) ((N + 1 : ℕ) : WithTop ℕ) 4 ψ)
    (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ q)
    (hdlo : ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ q)
    (δ : ℝ) :
    let B := graphGlobalDrift t₀ η hr hrR ψ
    let b : ST → Mat := fun q i j ↦ graphGlobalMatrix t₀ η hr hrR ψ i j q
    let T := graphNarrowTransportMatrix B b δ
    (∀ i j, ContDiff ℝ ∞ (fun q ↦ b q i j)) ∧
    (∀ i j, ContDiff ℝ ∞ (fun q ↦ T q i j)) ∧
    (∀ i j m, m ≤ 3 → GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1)
      ((N + 1 : ℕ) : WithTop ℕ) (graphAdjointTimeJet m (fun q ↦ b q i j))) ∧
    ∀ i j m, m ≤ 2 → GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) N
      (graphAdjointTimeJet m (fun q ↦ T q i j)) := by
  intro B b T
  have hψs : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R) := hψ.1.1.1.1.1
  obtain ⟨hBs, hbs⟩ := contDiff_graph_global_metric hη hr hrR hψs
    (fun q hq ↦ hw.trans_le (hwlo q hq)) (fun q hq ↦ hd.trans_le (hdlo q hq))
  have hj (m : ℕ) (hm : m ≤ 3) := graph_global_metric_jets hη hr hrR
    (fun _ _ ↦ le_rfl) (by simp) hψ hw hd hwlo hdlo hm
  have hB (i : Fin 3) : UniformMixedJets (t₀ + 2 * η) (N + 1) 3 (fun q ↦ B q i) := by
    refine ⟨?_, fun m hm ↦ (hj m hm).1 i⟩
    exact (contDiff_pi.mp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff.comp hBs)) i
  have hb (i j : Fin 3) : UniformMixedJets (t₀ + 2 * η) (N + 1) 3 (fun q ↦ b q i j) :=
    ⟨hbs i j, fun m hm ↦ (hj m hm).2 i j⟩
  have hT (i j : Fin 3) : UniformMixedJets (t₀ + 2 * η) N 2 (fun q ↦ T q i j) :=
    narrow_transport_mixed_jets hB hb δ i j
  exact ⟨hbs, fun i j ↦ (hT i j).smooth, fun i j ↦ (hb i j).jets, fun i j ↦ (hT i j).jets⟩


private theorem exists_uniform_graph_gradient_bound {t₀ R : ℝ} {N : WithTop ℕ} {ψ : ST → ℝ}
    (hN : 1 ≤ N) (hψ : GraphSpatialJets t₀ R (fun _ ↦ 1) N ψ) :
    ∃ G ≥ (0 : ℝ), ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      ‖gradient (fun x ↦ ψ (q.1, x)) q.2‖ ≤ G := by
  obtain ⟨A, hA, hb⟩ := hψ.bounds
  refine ⟨A 1, hA 1, fun q hq ↦ ?_⟩
  have he : ‖gradient (fun x ↦ ψ (q.1, x)) q.2‖ =
      ‖fderiv ℝ (fun x ↦ ψ (q.1, x)) q.2‖ := by
    rw [← (InnerProductSpace.toDual ℝ Space).norm_map, toDual_gradient]
  rw [he, ← norm_iteratedFDeriv_one]
  simpa only [one_pow, mul_one] using hb 1 hN q.1 hq.1 q.2 hq.2

/-- Time corresponding to a scale, evaluated at the initial time of the
late tail for scales outside that tail's range. -/
@[expose] def graphNarrowTimeAtScale (s h δ H : ℝ) : ℝ :=
  max s (Real.log (h / H) / δ)

/-- The physical scale recovers the original time throughout the late tail. -/
theorem graph_narrow_time_at_acoustic_scale {s h δ a : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ha : s ≤ a) :
    graphNarrowTimeAtScale s h δ (acousticScale h δ a) = a := by
  have hexp : 0 < Real.exp (-δ * a) := Real.exp_pos _
  have he : h / acousticScale h δ a = (Real.exp (-δ * a))⁻¹ := by
    unfold acousticScale
    field_simp [hh.ne', hexp.ne']
  rw [graphNarrowTimeAtScale, he, Real.log_inv, Real.log_exp]
  have ht : -(-δ * a) / δ = a := by
    apply (div_eq_iff hδ.ne').2
    ring
  rw [ht, max_eq_right ha]

private theorem uniform_slice_bound {s : ℝ} {f : Fin 3 → Fin 3 → ST → ℝ}
    (hf : ∀ i j, GraphAdjointGlobalJets s (fun _ ↦ 1) 30 (f i j)) :
    ∃ C ≥ (0 : ℝ), ∀ a > s, ∀ i j n, n ≤ 30 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ f i j (a, y)) x‖ ≤ C := by
  classical
  choose A hA hb using fun i j ↦ (hf i j).bounds
  let C := ∑ i : Fin 3, ∑ j : Fin 3, ∑ n ∈ Finset.range 31, A i j n
  refine ⟨C, Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦
    Finset.sum_nonneg (fun n _ ↦ hA i j n))), ?_⟩
  intro a ha i j n hn x
  have hn' : (n : WithTop ℕ) ≤ 30 := WithTop.coe_le_coe.mpr hn
  have h := hb i j n hn' a ha x
  simp only [one_pow, mul_one] at h
  refine h.trans ((Finset.single_le_sum (fun l _ ↦ hA i j l)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans ?_)
  refine (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg (fun k _ ↦ hA i l k))
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun k _ ↦
    Finset.sum_nonneg fun m _ ↦ hA l k m) (Finset.mem_univ i)

/-- The extended graph provides all metric hypotheses of the narrow-gap
symbol jet theorem, with one positive bound uniform in the scale parameter. -/
theorem graph_global_narrow_physical_metric_data {t₀ η r R w d h δ : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) 99 4 ψ)
    (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ q)
    (hdlo : ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ q) :
    let time := graphNarrowTimeAtScale (t₀ + 2 * η + 1) h δ
    let B := graphGlobalDrift t₀ η hr hrR ψ
    let b : ST → Mat := fun q i j ↦ graphGlobalMatrix t₀ η hr hrR ψ i j q
    let T := graphNarrowTransportMatrix B b δ
    ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ),
      (∀ H i j, ContDiff ℝ 30 (fun y ↦ b (time H, y) i j)) ∧
      (∀ H i j, ContDiff ℝ 30 (fun y ↦ T (time H, y) i j)) ∧
      (∀ H i j n, n ≤ 30 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ b (time H, y) i j) x‖ ≤ C) ∧
      (∀ H i j n, n ≤ 30 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ T (time H, y) i j) x‖ ≤ C) ∧
      ∀ H y (ζ : Fin 3 → ℝ), κ * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, b (time H, y) i j * ζ i * ζ j := by
  intro time B b T
  have htime (H : ℝ) : t₀ + 2 * η < time H :=
    lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one) (le_max_left _ _)
  obtain ⟨_, _, hb, hT⟩ :=
    graph_global_narrow_transport_jets (N := 98) hη hr hrR hψ hw hd hwlo hdlo δ
  have hb₀ (i j : Fin 3) : GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) 30
      (fun q ↦ b q i j) := by
    obtain ⟨hs, A, hA, hA'⟩ := hb i j 0 (by decide)
    exact ⟨hs, A, hA, fun n hn ↦ hA' n (hn.trans (by decide))⟩
  have hT₀ (i j : Fin 3) : GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) 30
      (fun q ↦ T q i j) := by
    obtain ⟨hs, A, hA, hA'⟩ := hT i j 0 (by decide)
    exact ⟨hs, A, hA, fun n hn ↦ hA' n (hn.trans (by decide))⟩
  obtain ⟨Cb, hCb, hbB⟩ := uniform_slice_bound hb₀
  obtain ⟨Ct, hCt, hTB⟩ := uniform_slice_bound hT₀
  obtain ⟨G, hG, hg⟩ := exists_uniform_graph_gradient_bound (by decide) hψ.spatial
  obtain ⟨κ, hκ, hell⟩ := exists_graph_global_matrix_narrow_ellipticity hη hr hrR hG hw hd
    hψ.1.1.1.1.1 hwlo hdlo hg
  refine ⟨1 + Cb + Ct, by positivity, κ, hκ,
    fun H i j ↦ ((hb₀ i j).smooth _ (htime H)).of_le (by simp),
    fun H i j ↦ ((hT₀ i j).smooth _ (htime H)).of_le (by simp),
    fun H i j n hn x ↦ (hbB _ (htime H) i j n hn x).trans (by linarith),
    fun H i j n hn x ↦ (hTB _ (htime H) i j n hn x).trans (by linarith),
    fun H y ↦ hell (time H, y)⟩

/-- Physical frequency and slow rate estimates through order 30 for the actual
extended graph coefficients, using the cotangent lift at the physical scale. -/
theorem graph_global_narrow_physical_jet_data {t₀ η r R w d h δ : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) 99 4 ψ)
    (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ q)
    (hdlo : ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ q)
    {n width : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) {J₀ : ℕ}
    (hwidth : ∀ j, J₀ ≤ j → width j ≤ 1)
    (hhigh : ∀ j, J₀ ≤ j → 1 ≤ n j - 3 * width j) :
    let time := graphNarrowTimeAtScale (t₀ + 2 * η + 1) h δ
    let B := graphGlobalDrift t₀ η hr hrR ψ
    let b : ℝ → Space → Mat := fun H y i j ↦ graphGlobalMatrix t₀ η hr hrR ψ i j (time H, y)
    let T : ℝ → Space → Mat := fun H y ↦ graphNarrowTransportMatrix B
      (fun q i j ↦ graphGlobalMatrix t₀ η hr hrR ψ i j q) δ (time H, y)
    let k (H : ℝ) (x : Space × (Fin 3 → ℝ)) := narrowGapFrequency (b H) H x.1 x.2
    let rate (H : ℝ) (x : Space × (Fin 3 → ℝ)) :=
      narrowGapQuadraticLogRate (b H) (T H) δ H x.1 x.2 * k H x
    ∃ D ≥ (1 : ℝ), ∃ U > (0 : ℝ), ∀ H, 0 < H → H ≤ 1 →
      ContDiff ℝ 30 (k H) ∧ ContDiff ℝ 30 (rate H) ∧
      ∀ j ∈ scaledNarrowWindowActive n hn hα J₀ H, ∀ x,
        |k H x - n j| ≤ 3 * width j →
        (∀ i, 1 ≤ i → i ≤ 30 →
          ‖iteratedFDeriv ℝ i (k H) x‖ ≤ (D * (1 + Real.log (1 / H) / α)) ^ i) ∧
        ∀ i ≤ 30, ‖iteratedFDeriv ℝ i (rate H) x‖ ≤
          U * (1 + Real.log (1 / H) / α) * (D * (1 + Real.log (1 / H) / α)) ^ i := by
  obtain ⟨C, hC, κ, hκ, hb, hT, hbB, hTB, hell⟩ :=
    graph_global_narrow_physical_metric_data (h := h) (δ := δ) hη hr hrR hψ hw hd hwlo hdlo
  exact narrowGap_trial_physical_jet_data hC hκ hb hT hbB hTB hell hn hα hwidth hhigh δ


/-- Scaling the covector adds minus the scale rate times the identity to the
unscaled cotangent velocity. -/
theorem graph_narrow_covector_matrix_sub_scale (B : ST → Space) (δ : ℝ) (q : ST) :
    graphNarrowCovectorMatrix B δ q = graphNarrowCovectorMatrix B 0 q - δ • (1 : Mat) := by
  ext i j
  simp only [graphNarrowCovectorMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    ite_self, sub_zero, smul_eq_mul]
  split <;> simp

/-- The two scaled cotangent slots contribute minus the scale rate times the
metric to the half Lie-transport coefficient. -/
theorem graph_narrow_transport_matrix_sub_scale
    (B : ST → Space) (b : ST → Mat) (δ : ℝ) (q : ST) :
    graphNarrowTransportMatrix B b δ q = graphNarrowTransportMatrix B b 0 q - δ • b q := by
  unfold graphNarrowTransportMatrix
  rw [graph_narrow_covector_matrix_sub_scale B δ q]
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- The physical log rate equals the unscaled drift contribution minus the
exponential scale rate. The log rate includes the full regularized radicand. -/
theorem graph_narrow_quadratic_log_rate_sub_scale
    (B : ST → Space) (b : ST → Mat) (δ H a : ℝ) (y : Space) (ζ : Fin 3 → ℝ)
    (hpos : 0 < H ^ 2 + ∑ i, ∑ j, b (a, y) i j * ζ i * ζ j) :
    narrowGapQuadraticLogRate (fun x ↦ b (a, x))
      (fun x ↦ graphNarrowTransportMatrix B b δ (a, x)) δ H y ζ =
    narrowGapQuadraticLogRate (fun x ↦ b (a, x))
      (fun x ↦ graphNarrowTransportMatrix B b 0 (a, x)) 0 H y ζ - δ := by
  simp only [narrowGapQuadraticLogRate, graph_narrow_transport_matrix_sub_scale B b δ,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, neg_zero, zero_mul, zero_add]
  field_simp
  ring

/-- The physical frequency is the scale times the unscaled Fourier
frequency, including its constant contribution under the square root. -/
theorem narrow_frequency_acoustic_scale_mul {b : Space → Mat} {H : ℝ}
    (hH : 0 ≤ H) (y : Space) (ξ : Fin 3 → ℝ) :
    narrowGapFrequency b H y (H • ξ) = H * narrowGapFrequency b 1 y ξ := by
  have h (i j : Fin 3) :
      b y i j * (H • ξ) i * (H • ξ) j = H ^ 2 * (b y i j * ξ i * ξ j) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [narrowGapFrequency, h, ← Finset.mul_sum, one_pow]
  calc
    _ = Real.sqrt (H ^ 2 * (1 + ∑ i, ∑ j, b y i j * ξ i * ξ j)) := by rw [mul_add, mul_one]
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH]


/-- Uniform joint bounds for a smooth evaluated trial give the fixed
coordinate jets used by the graph coefficient extension. -/
theorem graph_fixed_jets_of_uniform_joint {t₀ R : ℝ} {N k : ℕ} {ψ : ST → ℝ}
    (hψ : ContDiff ℝ ∞ ψ)
    (hbound : ∀ n ≤ N + k, ∃ C ≥ (0 : ℝ), ∀ a > t₀, ∀ y ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ n ψ (a, y)‖ ≤ C) :
    GraphFixedJets t₀ R (fun _ ↦ 1) N k ψ := by
  induction k generalizing ψ with
  | zero =>
    refine ⟨hψ.contDiffOn, GraphSpatialJets.of_contDiffOn hψ.contDiffOn ?_⟩
    classical
    have h (n : ℕ) (hn : (n : WithTop ℕ) ≤ N) := hbound n (WithTop.coe_le_coe.mp hn)
    choose C hC hb using h
    let L := ContinuousLinearMap.inr ℝ ℝ Space
    refine ⟨fun n ↦ if hn : (n : WithTop ℕ) ≤ N then C n hn * ‖L‖ ^ n else 0,
      fun n ↦ ?_, ?_⟩
    · dsimp only
      split
      · exact mul_nonneg (hC _ _) (pow_nonneg (norm_nonneg _) _)
      · exact le_rfl
    · intro n hn a ha y hy
      simp only [dite_eq_left hn, one_pow, mul_one]
      let F : ST → ℝ := fun q ↦ ψ ((a, 0) + q)
      have he : (fun x : Space ↦ ψ (a, x)) = F ∘ L := by
        funext x
        simp [F, L]
      have hF : ContDiff ℝ ∞ F := hψ.comp (contDiff_const.add contDiff_id)
      rw [he, L.iteratedFDeriv_comp_right hF y (by simp : (n : ℕ∞ω) ≤ ∞)]
      have hnorm := (iteratedFDeriv ℝ n F (L y)).norm_compContinuousLinearMap_le
        (fun _ ↦ L)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnorm
      refine hnorm.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _))
      change ‖iteratedFDeriv ℝ n (fun z : ST ↦ ψ ((a, 0) + z)) (L y)‖ ≤ _
      rw [iteratedFDeriv_comp_add_left]
      simpa [L] using hb n hn a ha y hy
  | succ k ih =>
    refine ⟨ih hψ (fun n hn ↦ hbound n (Nat.le_succ_of_le hn)), fun i ↦ ?_⟩
    apply ih (contDiff_graph_partial hψ i)
    intro n hn
    obtain ⟨C, hC, hb⟩ := hbound (n + 1) (Nat.succ_le_succ hn)
    let v := spacetimeBasisDirection i
    refine ⟨‖v‖ * C, mul_nonneg (norm_nonneg _) hC, fun a ha y hy ↦ ?_⟩
    change ‖iteratedFDeriv ℝ n (fun q ↦ fderiv ℝ ψ q v) (a, y)‖ ≤ _
    refine (norm_iteratedFDeriv_clm_apply_const
      (hψ.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hb a ha y hy) (norm_nonneg _)

/-- The actual graph frequency differentiates by the unscaled drift log rate
minus the exponential scale rate, along the scaled cotangent lift. -/
theorem hasDerivAt_graph_global_narrow_frequency
    {t₀ η r R w d h δ a : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) 99 4 ψ)
    (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ q)
    (hdlo : ∀ q ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ q)
    (hh : 0 < h) {y : ℝ → Space} {ζ : ℝ → Fin 3 → ℝ} :
    let B := graphGlobalDrift t₀ η hr hrR ψ
    let b : ST → Mat := fun q i j ↦ graphGlobalMatrix t₀ η hr hrR ψ i j q
    let H := acousticScale h δ
    let k (t : ℝ) := narrowGapFrequency (fun u ↦ b (u, y u)) (H t) t (ζ t)
    HasDerivAt y (B (a, y a)) a →
    (∀ i, HasDerivAt (fun t ↦ ζ t i) ((graphNarrowCovectorMatrix B δ (a, y a) *ᵥ ζ a) i) a) →
    HasDerivAt k (k a * (narrowGapQuadraticLogRate (fun x ↦ b (a, x))
      (fun x ↦ graphNarrowTransportMatrix B b 0 (a, x)) 0 (H a) (y a) (ζ a) - δ)) a := by
  intro B b H k hy hζ
  have hH : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hHd : HasDerivAt H (-δ * H a) a := by
    have hs : HasDerivAt H (h * (Real.exp (-δ * a) * (-δ * 1))) a :=
      ((Real.hasDerivAt_exp (-δ * a)).comp a
        ((hasDerivAt_id a).const_mul (-δ))).const_mul h
    apply hs.congr_deriv
    change h * (Real.exp (-δ * a) * (-δ * 1)) = -δ * (h * Real.exp (-δ * a))
    ring
  obtain ⟨G, hG, hg⟩ := exists_uniform_graph_gradient_bound (by decide) hψ.spatial
  have hψs : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R) := hψ.1.1.1.1.1
  obtain ⟨κ, hκ, hell⟩ := exists_graph_global_matrix_narrow_ellipticity hη hr hrR hG hw hd
    hψs hwlo hdlo hg
  obtain ⟨_, hb⟩ := contDiff_graph_global_metric hη hr hrR hψs
    (fun q hq ↦ hw.trans_le (hwlo q hq)) (fun q hq ↦ hd.trans_le (hdlo q hq))
  have hpos : 0 ≤ ∑ i, ∑ j, b (a, y a) i j * ζ a i * ζ a j :=
    (mul_nonneg hκ.le (sq_nonneg _)).trans (hell (a, y a) (ζ a))
  have hk := hasDerivAt_graph_narrow_frequency hH hHd hy
    (fun i j ↦ (hb i j).differentiable (by simp) (a, y a)) hζ hpos
  rw [graph_narrow_quadratic_log_rate_sub_scale B b δ (H a) a (y a) (ζ a)
    (add_pos_of_pos_of_nonneg (pow_pos hH 2) hpos)] at hk
  exact hk


/-- Multiplication by the physical scale turns an unscaled cotangent path
into a solution of the scaled covector velocity equation. -/
theorem hasDerivAt_graph_narrow_scaled_covector {B : ST → Space} {H : ℝ → ℝ}
    {ξ : ℝ → Fin 3 → ℝ} {q : ST} {a δ : ℝ}
    (hdH : HasDerivAt H (-δ * H a) a)
    (hξ : ∀ i, HasDerivAt (fun t ↦ ξ t i)
      ((graphNarrowCovectorMatrix B 0 q *ᵥ ξ a) i) a) (i : Fin 3) :
    HasDerivAt (fun t ↦ (H t • ξ t) i)
      ((graphNarrowCovectorMatrix B δ q *ᵥ (H a • ξ a)) i) a := by
  simp only [Pi.smul_apply, smul_eq_mul]
  apply (hdH.mul (hξ i)).congr_deriv
  rw [graph_narrow_covector_matrix_sub_scale B δ q, Matrix.mulVec_smul, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The evaluated smoothed trial supplies the mixed graph jets needed here.
The uniform joint budget through order 103 is sufficient for 99 spatial orders
after reserving four coordinate derivatives. -/
theorem graph_trial_evaluated_narrow_fixed_jets
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureTheory.MeasureSpace G] [BorelSpace G]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]
    (rate : E) {h δ t₀ R : ℝ} (hh : 0 < h)
    (hH : ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ C) :
    GraphFixedJets t₀ R (fun _ ↦ 1) 99 4
      (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h δ q.1), q)) := by
  obtain ⟨hψ, hlow⟩ := graph_trial_evaluated_joint_bounds rate hh hH L 103 hf hbd
  refine graph_fixed_jets_of_uniform_joint hψ (fun n hn ↦ ?_)
  obtain ⟨C, hC, hb⟩ := hlow n
  refine ⟨C, hC, fun a ha x _ ↦ ?_⟩
  simpa only [Nat.sub_eq_zero_of_le hn, pow_zero, mul_one] using hb a ha x

end NLW
