module

public import NLW.Acoustic.FiniteTrialCoefficientJets
public import NLW.Acoustic.FiniteTrialEmbedding

import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Cutoff-uniform spatial coefficient bounds for finite acoustic trials -/

public section

namespace NLW

open Set MeasureTheory
open scoped BigOperators ContDiff ENNReal NNReal

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "μ" => outerTransverseMeasure

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem eLpNorm_trialArrayLift_le {N : ℕ} (z : shiftedAcousticTrial N) :
    eLpNorm (shiftedAcousticTrialArrayLift N z) 2 μ ≤ 6 * ENNReal.ofReal ‖z‖ := by
  let f (i : Fin 6) (x : X) := ‖shiftedAcousticTrialLift N i z x‖
  have hcomponent (i : Fin 6) : eLpNorm (f i) 2 μ ≤ ENNReal.ofReal ‖z‖ := by
    rw [eLpNorm_norm _ (shiftedAcousticTrialLift N i z).continuous.aestronglyMeasurable]
    have he := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ
      (shiftedAcousticTrialLift N i z)
    rw [toLp_shiftedAcousticTrialLift] at he
    rw [← eLpNorm_congr_ae he, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (z : L2Array (Fin 6) μ) i)
  calc
    _ ≤ eLpNorm (∑ i, f i) 2 μ := by
      apply eLpNorm_mono_real (shiftedAcousticTrialArrayLift N z).continuous.aestronglyMeasurable
      intro x
      rw [Finset.sum_apply]
      apply (pi_norm_le_iff_of_nonempty _).mpr
      intro i
      change f i x ≤ ∑ j, f j x
      exact Finset.single_le_sum (fun j _ => norm_nonneg (shiftedAcousticTrialLift N j z x))
        (Finset.mem_univ i)
    _ ≤ ∑ i, eLpNorm (f i) 2 μ := eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ _i : Fin 6, ENNReal.ofReal ‖z‖ := Finset.sum_le_sum fun i _ => hcomponent i
    _ = _ := by simp

private theorem eLpNorm_prodMk_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : X → E} {g : X → F} (hf : Continuous f) (hg : Continuous g) :
    eLpNorm (fun x => (f x, g x)) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
  let a (x : X) := ‖f x‖
  let b (x : X) := ‖g x‖
  calc
    _ ≤ eLpNorm (a + b) 2 μ := by
      apply eLpNorm_mono_real (hf.prodMk hg).aestronglyMeasurable
      intro x
      exact max_le (le_add_of_nonneg_right (norm_nonneg (g x)))
        (le_add_of_nonneg_left (norm_nonneg (f x)))
    _ ≤ eLpNorm a 2 μ + eLpNorm b 2 μ := eLpNorm_add_le (by norm_num)
    _ = _ := by rw [eLpNorm_norm _ hf.aestronglyMeasurable, eLpNorm_norm _ hg.aestronglyMeasurable]

private theorem shiftedProjectedWordNorm_mono_order {N j m : ℕ} {J : ℝ}
    (hjm : j ≤ m) (z : shiftedAcousticTrial N) :
    shiftedProjectedWordNorm J j z ≤ shiftedProjectedWordNorm J m z := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ hw => mem_graphWordsThrough.mpr ((mem_graphWordsThrough.mp hw).trans hjm)
  · exact fun _ _ _ => sq_nonneg _

/-- On a fixed compact admissible point range, a smooth function of the trial
coefficients has a single bound for its spatial words in L² through order
`m` and pointwise through order `m - 4`. The bound holds for every cutoff
with the same radius, background word bounds, and projected Sobolev bound. -/
theorem exists_finiteAcousticTrialCoefficientWord_bounds_uniform
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    {G : FiniteAcousticCoefficientTuple → F} (hG : ContDiff ℝ ∞ G)
    {J : ℝ} (hJ : 4 ≤ J) {m : ℕ} (hm : 10 ≤ m)
    (background : ℝ → C(X, FiniteAcousticBackground)) (R Bsup : ℝ) (B₂ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (p : ℝ × shiftedAcousticTrial N),
      (∀ x, finiteAcousticTrialPoint N background p x ∈ K) →
      shiftedProjectedWordNorm J m p.2 ≤ R →
      (∀ v : List L, v.length ≤ m → Continuous (finiteTrialWord J v (background p.1))) →
      (∀ (v : List L) (j : L) (x : X), v.length < m →
        DifferentiableAt ℝ (fun s => finiteTrialWord J v (background p.1)
          (finiteTrialFlow J j s x)) 0) →
      (∀ v : List L, v.length ≤ m →
        eLpNorm (finiteTrialWord J v (background p.1)) 2 μ ≤ (B₂ : ℝ≥0∞)) →
      (∀ v : List L, v.length ≤ m - 4 → ∀ x, ‖finiteTrialWord J v (background p.1) x‖ ≤ Bsup) →
      let a := G ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘
        finiteAcousticTrialPoint N background p
      (∀ w : List L, w.length ≤ m → eLpNorm (finiteTrialWord J w a) 2 μ ≤ (C : ℝ≥0∞)) ∧
      (∀ w : List L, w.length ≤ m - 4 → ∀ x, ‖finiteTrialWord J w a x‖ ≤ (C : ℝ)) := by
  classical
  let S (J : ℝ) := 536 * √(4 * Real.pi * J ^ 2)
  let B := max 1 (max Bsup (S J * R))
  let M : ℝ≥0 := B₂ + 6 * R.toNNReal
  let W := graphWordsThrough L m
  have hword (w : ↥W) :=
    exists_eLpNorm_finiteAcousticCoefficientWord_le mode hε α ℓ δ γ hK hKU hG
      (m := m) (by omega) w.val (mem_graphWordsThrough.mp w.property) (le_max_left 1 (max Bsup (S J * R)))
  choose C hC using hword
  let A := W.attach.sup C
  refine ⟨A * max 1 M, ?_⟩
  intro N p hp hR hbc hbd hb₂ hbSup
  dsimp only
  let u := finiteAcousticTrialPoint N background p
  let z (v : List L) := graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) v p.2
  let g (v : List L) := shiftedAcousticTrialArrayLift N (z v)
  have hsplit (v : List L) (hv : v.length ≤ m) :
      finiteTrialWord J v u = fun x => (finiteTrialWord J v (background p.1) x, g v x) :=
    funext (finiteTrialWord_trialPoint N J v background p (fun r j x hr => hbd r j x (hr.trans_le hv)))
  have hc (v : List L) (hv : v.length ≤ m) : Continuous (finiteTrialWord J v u) := by
    rw [hsplit v hv]
    exact (hbc v hv).prodMk (g v).continuous
  have hd (v : List L) (j : L) (x : X) (hv : v.length < m) :
      DifferentiableAt ℝ (fun s => finiteTrialWord J v u (finiteTrialFlow J j s x)) 0 := by
    rw [hsplit v hv.le]
    apply (hbd v j x hv).prodMk
    have ha : HasDerivAt (fun s => g v (finiteTrialFlow J j s x)) (g (j :: v) x) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      exact (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_shiftedAcousticTrialLift N J j (z v) i)
    exact ha.differentiableAt
  have h₂ (v : List L) (hv : v.length ≤ m) :
      eLpNorm (finiteTrialWord J v u) 2 μ ≤ (M : ℝ≥0∞) := by
    rw [hsplit v hv]
    have hz : ‖z v‖ ≤ R := (norm_shifted_projected_word_le_word_norm hv p.2).trans hR
    calc
      _ ≤ eLpNorm (finiteTrialWord J v (background p.1)) 2 μ + eLpNorm (g v) 2 μ :=
        eLpNorm_prodMk_le (hbc v hv) (g v).continuous
      _ ≤ (B₂ : ℝ≥0∞) + 6 * ENNReal.ofReal R :=
        add_le_add (hb₂ v hv) (eLpNorm_trialArrayLift_le (z v) |>.trans
          (mul_le_mul_right (ENNReal.ofReal_le_ofReal hz) 6))
      _ = _ := by simp [M, ENNReal.ofReal]
  have hSup (v : List L) (hv : v.length ≤ m - 4) (x : X) :
      ‖finiteTrialWord J v u x‖ ≤ B := by
    rw [hsplit v (by omega)]
    apply max_le
    · exact (hbSup v hv x).trans ((le_max_left _ _).trans (le_max_right 1 _))
    · have hs : 0 ≤ S J := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      have hle := (shiftedProjectedWordNorm_mono_order (by omega : v.length + 4 ≤ m) p.2).trans hR
      exact (norm_shiftedAcousticTrialArrayLift_word_apply_le hJ v p.2 x).trans
        ((mul_le_mul_of_nonneg_left hle hs).trans ((le_max_right _ _).trans (le_max_right 1 _)))
  have hA (w : ↥W) : C w ≤ A := Finset.le_sup (Finset.mem_attach W w)
  have hest (w : ↥W) := hC w J u (fun x _ => hp x) hc hd (M : ℝ≥0∞) h₂ hSup
  constructor
  · intro w hw
    let v : ↥W := ⟨w, mem_graphWordsThrough.mpr hw⟩
    exact (hest v).1.trans (by
      rw [ENNReal.coe_mul, ENNReal.coe_max, ENNReal.coe_one]
      exact mul_le_mul_left (ENNReal.coe_le_coe.mpr (hA v)) _)
  · intro w hw x
    let v : ↥W := ⟨w, mem_graphWordsThrough.mpr (by omega)⟩
    have hle : C v ≤ A * max 1 M :=
      (hA v).trans (le_mul_of_one_le_right zero_le (le_max_left 1 M))
    exact ((hest v).2 hw x).trans (NNReal.coe_le_coe.mpr hle)

end NLW
