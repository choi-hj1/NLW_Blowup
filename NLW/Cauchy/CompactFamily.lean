module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth families of continuous functions on a compact space -/

public section

open Function
open scoped ContDiff Topology

namespace NLW

variable {K : Type*} [TopologicalSpace K]

section

variable {P G : Type*} [TopologicalSpace P] [TopologicalSpace G]

/-- A jointly continuous family, viewed as a map into continuous functions. -/
@[expose] def compactFamily {F : P → K → G} (hF : Continuous (uncurry F)) (p : P) : C(K, G) :=
  ⟨F p, hF.uncurry_left p⟩

/-- The value of a compact family at a parameter and an index. -/
@[simp] theorem compactFamily_apply {F : P → K → G} (hF : Continuous (uncurry F))
    (p : P) (k : K) : compactFamily hF p k = F p k :=
  rfl

/-- Joint continuity gives continuity for the supremum norm on the compact domain. -/
theorem continuous_compactFamily {F : P → K → G} (hF : Continuous (uncurry F)) :
    Continuous (compactFamily hF) :=
  ContinuousMap.continuous_of_continuous_uncurry _ hF

end

variable {P G : Type*} [CompactSpace K]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuous family of operators defines an operator into the continuous functions. -/
@[expose] noncomputable def compactFamilyCLM (D : C(K, P →L[ℝ] G)) : P →L[ℝ] C(K, G) :=
  let L : P →ₗ[ℝ] C(K, G) :=
    { toFun := fun v ↦ ⟨fun k ↦ D k v, ((ContinuousLinearMap.apply ℝ G) v).continuous.comp
        D.continuous⟩
      map_add' := fun v w ↦ ContinuousMap.ext fun k ↦ (D k).map_add v w
      map_smul' := fun c v ↦ ContinuousMap.ext fun k ↦ (D k).map_smul c v }
  L.mkContinuous ‖D‖ (fun v ↦
    (ContinuousMap.norm_le (L v) (mul_nonneg (norm_nonneg D) (norm_nonneg v))).2 fun k ↦
      ((D k).le_opNorm v).trans (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm k) (norm_nonneg v)))

/-- The operator defined by a family acts pointwise. -/
@[simp] theorem compactFamilyCLM_apply (D : C(K, P →L[ℝ] G)) (v : P) (k : K) :
    compactFamilyCLM D v k = D k v :=
  rfl

/-- The supremum norm bounds the operator norm of the assembled family. -/
theorem norm_compactFamilyCLM_le (D : C(K, P →L[ℝ] G)) : ‖compactFamilyCLM D‖ ≤ ‖D‖ := by
  refine (compactFamilyCLM D).opNorm_le_bound (norm_nonneg D) fun v ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg D) (norm_nonneg v))).2 fun k ↦ ?_
  rw [compactFamilyCLM_apply]
  exact ((D k).le_opNorm v).trans (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm k) (norm_nonneg v))

private noncomputable def compactFamilyCLMMap :
    C(K, P →L[ℝ] G) →L[ℝ] (P →L[ℝ] C(K, G)) := by
  let L : C(K, P →L[ℝ] G) →ₗ[ℝ] (P →L[ℝ] C(K, G)) :=
    { toFun := compactFamilyCLM
      map_add' := fun D D' ↦ ContinuousLinearMap.ext fun v ↦ ContinuousMap.ext fun k ↦ by
        simp only [compactFamilyCLM_apply, add_apply]
      map_smul' := fun c D ↦ ContinuousLinearMap.ext fun v ↦ ContinuousMap.ext fun k ↦ by
        simp only [compactFamilyCLM_apply, smul_apply, RingHom.id_apply] }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(K, P →L[ℝ] G)) (F := P →L[ℝ] C(K, G)) L 1 (fun D ↦ ?_)
  change ‖compactFamilyCLM D‖ ≤ 1 * ‖D‖
  rw [one_mul]
  exact norm_compactFamilyCLM_le D

private theorem compactFamilyCLMMap_apply (D : C(K, P →L[ℝ] G)) :
    compactFamilyCLMMap D = compactFamilyCLM D :=
  rfl

/-- A jointly continuous parameter derivative differentiates the compact family in the
supremum norm. The mean-value estimate is uniform in the compact index. -/
theorem hasFDerivAt_compactFamily {F : P → K → G} {D : P → K → P →L[ℝ] G}
    (hF : Continuous (uncurry F)) (hD : Continuous (uncurry D))
    (hderiv : ∀ p k, HasFDerivAt (F · k) (D p k) p) (p : P) :
    HasFDerivAt (compactFamily hF) (compactFamilyCLM (compactFamily hD p)) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hnear : ∀ᶠ q in 𝓝 p, dist (compactFamily hD q) (compactFamily hD p) < ε := by
    have hb : ∀ᶠ y in 𝓝 (compactFamily hD p), dist y (compactFamily hD p) < ε :=
      Metric.ball_mem_nhds (compactFamily hD p) hε
    exact (continuous_compactFamily hD).continuousAt.eventually hb
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2 fun k ↦ ?_
  simp only [sub_apply, compactFamilyCLM_apply, compactFamily_apply]
  refine (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun s _ ↦ (hderiv s k).hasFDerivWithinAt) (fun s hs ↦ ?_)
    (Metric.mem_ball_self hr) hq
  have hdist := ContinuousMap.dist_apply_le_dist
    (f := compactFamily hD s) (g := compactFamily hD p) k
  rw [← dist_eq_norm_sub]
  simpa only [compactFamily_apply] using hdist.trans (hball s hs).le

omit [CompactSpace K] in
private theorem continuous_uncurry_iteratedFDeriv_fderiv {F : P → K → G} {i : ℕ}
    (h : Continuous (fun z : P × K ↦ iteratedFDeriv ℝ (i + 1) (F · z.2) z.1)) :
    Continuous (fun z : P × K ↦ iteratedFDeriv ℝ i (fderiv ℝ (F · z.2)) z.1) := by
  let e := continuousMultilinearCurryRightEquiv' ℝ i P G
  have heq : (fun z : P × K ↦ iteratedFDeriv ℝ i (fderiv ℝ (F · z.2)) z.1) =
      e ∘ (fun z : P × K ↦ iteratedFDeriv ℝ (i + 1) (F · z.2) z.1) := by
    funext z
    rw [comp_apply, iteratedFDeriv_succ_eq_comp_right]
    exact (e.apply_symm_apply _).symm
  rw [heq]
  exact e.continuous.comp h

omit [CompactSpace K] in
private theorem continuous_uncurry_fderiv_of_iterated {F : P → K → G}
    (h : Continuous (fun z : P × K ↦ iteratedFDeriv ℝ 1 (F · z.2) z.1)) :
    Continuous (uncurry fun p k ↦ fderiv ℝ (F · k) p) := by
  let e := continuousMultilinearCurryFin0 ℝ P (P →L[ℝ] G)
  have h' := e.continuous.comp (continuous_uncurry_iteratedFDeriv_fderiv (i := 0) h)
  rw [uncurry_def]
  simp only [e, comp_def, iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.apply_symm_apply] at h'
  exact h'

private theorem contDiff_succ_compactFamily {F : P → K → G} {n : ℕ}
    (hF : Continuous (uncurry F))
    (hD : Continuous (uncurry fun p k ↦ fderiv ℝ (F · k) p))
    (hslice : ∀ k, Differentiable ℝ (F · k))
    (h : ContDiff ℝ n (compactFamily hD)) :
    ContDiff ℝ (n + 1 : ℕ) (compactFamily hF) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
  let T : C(K, P →L[ℝ] G) →L[ℝ] (P →L[ℝ] C(K, G)) := compactFamilyCLMMap
  refine ⟨T ∘ compactFamily hD, T.contDiff.comp h, fun p ↦ ?_⟩
  change HasFDerivAt _ (compactFamilyCLMMap (compactFamily hD p)) p
  rw [compactFamilyCLMMap_apply]
  exact hasFDerivAt_compactFamily hF hD (fun p k ↦ (hslice k p).hasFDerivAt) p

-- The codomain universe absorbs the parameter universe when passing to linear maps.
private theorem contDiff_compactFamily_nat_aux
    {K : Type w} {P : Type u} {G : Type (max u v)} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (n : ℕ) {F : P → K → G} (hF : Continuous (uncurry F))
    (hslice : ∀ k, ContDiff ℝ n (F · k))
    (hjoint : ∀ i < n, Continuous (fun z : P × K ↦ iteratedFDeriv ℝ (i + 1) (F · z.2) z.1)) :
    ContDiff ℝ n (compactFamily hF) := by
  induction n generalizing G with
  | zero =>
    simpa only [Nat.cast_zero, contDiff_zero] using continuous_compactFamily hF
  | succ n ih =>
    let hD := continuous_uncurry_fderiv_of_iterated (hjoint 0 (Nat.zero_lt_succ n))
    apply contDiff_succ_compactFamily hF hD
    · intro k
      exact (hslice k).differentiable (by simp)
    · apply ih hD
      · intro k
        exact (hslice k).fderiv_right (by simp [Nat.cast_succ])
      · intro i hi
        exact continuous_uncurry_iteratedFDeriv_fderiv (hjoint (i + 1) (Nat.succ_lt_succ hi))

/-- A compact family is `C^n` in the supremum norm if its slices are `C^n` and the
parameter derivatives through order `n` are jointly continuous. -/
theorem contDiff_compactFamily_nat {F : P → K → G} {n : ℕ}
    (hF : Continuous (uncurry F)) (hslice : ∀ k, ContDiff ℝ n (F · k))
    (hjoint : ∀ i < n, Continuous (fun z : P × K ↦ iteratedFDeriv ℝ (i + 1) (F · z.2) z.1)) :
    ContDiff ℝ n (compactFamily hF) := by
  cases n with
  | zero =>
    simpa only [Nat.cast_zero, contDiff_zero] using continuous_compactFamily hF
  | succ n =>
    let hD := continuous_uncurry_fderiv_of_iterated (hjoint 0 (Nat.zero_lt_succ n))
    apply contDiff_succ_compactFamily hF hD
    · intro k
      exact (hslice k).differentiable (by simp)
    · apply contDiff_compactFamily_nat_aux n hD
      · intro k
        exact (hslice k).fderiv_right (by simp [Nat.cast_succ])
      · intro i hi
        exact continuous_uncurry_iteratedFDeriv_fderiv (hjoint (i + 1) (Nat.succ_lt_succ hi))

/-- A compact family with smooth slices and jointly continuous parameter derivatives
of every order is smooth in the supremum norm. -/
theorem contDiff_compactFamily {F : P → K → G}
    (hF : Continuous (uncurry F)) (hslice : ∀ k, ContDiff ℝ ∞ (F · k))
    (hjoint : ∀ i : ℕ, Continuous (fun z : P × K ↦ iteratedFDeriv ℝ (i + 1) (F · z.2) z.1)) :
    ContDiff ℝ ∞ (compactFamily hF) :=
  contDiff_infty.mpr fun n ↦ contDiff_compactFamily_nat hF
    (fun k ↦ contDiff_infty.mp (hslice k) n) (fun i _ ↦ hjoint i)

/-- Applying a smooth function to a continuously indexed family of affine maps
gives a smooth map into the continuous functions on the compact index space. -/
theorem contDiff_compactFamily_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → G} {A : K → P →L[ℝ] E} {B : K → E}
    (hf : ContDiff ℝ ∞ f) (hA : Continuous A) (hB : Continuous B) :
    ContDiff ℝ ∞ (fun p ↦ (⟨fun k ↦ f (B k + A k p),
      hf.continuous.comp (hB.add (hA.clm_apply continuous_const))⟩ : C(K, G))) := by
  have hAffine : Continuous (fun z : P × K ↦ B z.2 + A z.2 z.1) :=
    (hB.comp continuous_snd).add ((hA.comp continuous_snd).clm_apply continuous_fst)
  have hF : Continuous (uncurry fun (p : P) (k : K) ↦ f (B k + A k p)) :=
    hf.continuous.comp hAffine
  change ContDiff ℝ ∞ (compactFamily hF)
  apply contDiff_compactFamily hF
  · intro k
    exact hf.comp (contDiff_const.add (A k).contDiff)
  · intro i
    have hformula (z : P × K) :
        iteratedFDeriv ℝ (i + 1) (fun p ↦ f (B z.2 + A z.2 p)) z.1 =
          (iteratedFDeriv ℝ (i + 1) f (B z.2 + A z.2 z.1)).compContinuousLinearMap
            (fun _ ↦ A z.2) := by
      have hshift : ContDiff ℝ ∞ (fun y ↦ f (B z.2 + y)) :=
        hf.comp (contDiff_const.add contDiff_id)
      calc
        _ = ContinuousMultilinearMap.compContinuousLinearMap
              (iteratedFDeriv ℝ (i + 1) (fun y ↦ f (B z.2 + y)) (A z.2 z.1))
              (fun _ ↦ A z.2) :=
          (A z.2).iteratedFDeriv_comp_right hshift z.1 (by simp)
        _ = _ := by rw [iteratedFDeriv_comp_add_left]
    simp only [hformula]
    have hcompose : Continuous (fun z : P × K ↦
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin (i + 1) ↦ P) (fun _ ↦ E) G (fun _ ↦ A z.2)) :=
      (map_continuous (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin (i + 1) ↦ P) (fun _ ↦ E) G)).comp
          (continuous_pi fun _ ↦ hA.comp continuous_snd)
    exact hcompose.clm_apply ((hf.continuous_iteratedFDeriv (by simp)).comp hAffine)

end NLW
