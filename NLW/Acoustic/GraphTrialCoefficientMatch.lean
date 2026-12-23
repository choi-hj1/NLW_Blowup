module

public import NLW.Acoustic.GraphTrialFiniteTaylor
public import NLW.Scalar.TrialIteration

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic.Ring

/-! # Coefficient matching for the graph trial residual

The slow derivatives are taken at fixed oscillator angle. Each normalized
operator coefficient is convolved with the degree-shifted jet of the profile.
-/

public section

open Finset Filter
open scoped ContDiff Topology

namespace NLW

private theorem trialTaylorCoeff_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (n : ℕ) (hF : ∀ i ∈ s, ContDiffAt ℝ n (F i) 0) :
    trialTaylorCoeff (fun H ↦ ∑ i ∈ s, F i H) n =
      ∑ i ∈ s, trialTaylorCoeff (F i) n := by
  rw [trialTaylorCoeff, iteratedDeriv_fun_sum hF, sum_div]
  rfl

/-- Coefficients of a contraction of a smooth coefficient path with a
polynomial jet path are the convolution of the two coefficient sequences. -/
theorem trialTaylorCoeff_operator_convolution {ι : Type*} (s : Finset ι)
    (C : ι → ℝ → ℝ) (U : ι → ℕ → ℝ) {n N : ℕ} (hn : n ≤ N)
    (hC : ∀ i ∈ s, ContDiffAt ℝ n (C i) 0) :
    trialTaylorCoeff (fun H ↦ ∑ i ∈ s, C i H *
      (∑ m ∈ range (N + 1), H ^ m * U i m)) n =
      ∑ k ∈ range (n + 1), ∑ i ∈ s, trialTaylorCoeff (C i) k * U i (n - k) := by
  have hpoly (i : ι) :
      ContDiffAt ℝ n (fun H : ℝ ↦ ∑ m ∈ range (N + 1), H ^ m * U i m) 0 :=
    ContDiffAt.sum fun m _ ↦ (contDiffAt_id.pow m).mul contDiffAt_const
  rw [trialTaylorCoeff_finset_sum s _ n (fun i hi ↦ (hC i hi).mul (hpoly i)),
    Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [trialTaylorCoeff_mul (hC i hi) (hpoly i), layerCauchyCoeff]
  apply sum_congr rfl
  intro k _
  rw [trialTaylorCoeff_polynomial N (n - k) (U i) ((Nat.sub_le _ _).trans hn)]

/-- Coefficients of the first lifted derivative of a polynomial profile
are the corresponding degree-shifted first derivatives. -/
theorem trialTaylorCoeff_trialClockField_polynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ r : ℝ) (v : E → E) (u : ℕ → E → ℝ) {z : E} {n N : ℕ} (hn : n ≤ N)
    (hu : ∀ m ≤ N, DifferentiableAt ℝ (u m) z) :
    trialTaylorCoeff (fun H ↦ acousticFieldDeriv (trialClockField δ r v)
      (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) (z, H)) n =
      acousticFieldDeriv v (u n) z - (n : ℝ) * δ * r * u n z := by
  simp_rw [acousticFieldDeriv_trialClockField_polynomial δ r v N u
    (z, _) hu]
  exact trialTaylorCoeff_polynomial N n _ hn

section Clock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative field on the coefficient of the specified scale degree. -/
@[expose] noncomputable def trialDegreeField (δ r : ℝ) (v : E → E) (m : ℕ)
    (u : E → ℝ) (z : E) : ℝ :=
  acousticFieldDeriv v u z - (m : ℝ) * δ * r * u z

/-- Two ordered clock derivatives act on each coefficient using its degree
in both slots. Only two spatial derivatives of the coefficients are needed. -/
theorem acousticFieldDeriv_trialClockField_second_polynomial
    (δ r s : ℝ) (v w : E → E) (N : ℕ) (u : ℕ → E → ℝ) (z : E × ℝ)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z.1) (hw : DifferentiableAt ℝ w z.1) :
    acousticFieldDeriv (trialClockField δ r v) (acousticFieldDeriv (trialClockField δ s w)
      (fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * u m q.1)) z =
      ∑ m ∈ range (N + 1), z.2 ^ m *
        trialDegreeField δ r v m (trialDegreeField δ s w m (u m)) z.1 := by
  have hnear : ∀ᶠ q in 𝓝 z, ∀ m ∈ range (N + 1), DifferentiableAt ℝ (u m) q.1 := by
    rw [eventually_all_finset]
    intro m hm
    exact (continuous_fst.continuousAt.eventually
      ((hu m (Nat.lt_succ_iff.mp (mem_range.mp hm))).eventually (by simp))).mono
      (fun _ h ↦ h.differentiableAt (by simp))
  have he : acousticFieldDeriv (trialClockField δ s w)
      (fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * u m q.1) =ᶠ[𝓝 z]
      fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * trialDegreeField δ s w m (u m) q.1 :=
    hnear.mono fun q h ↦ acousticFieldDeriv_trialClockField_polynomial δ s w N u q
      (fun m hm ↦ h m (mem_range.mpr (Nat.lt_succ_of_le hm)))
  calc
    _ = acousticFieldDeriv (trialClockField δ r v)
        (fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * trialDegreeField δ s w m (u m) q.1) z :=
      DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _
    _ = _ := by
      apply acousticFieldDeriv_trialClockField_polynomial
      intro m hm
      have h := hu m hm
      exact ((h.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply hw).sub
        ((h.differentiableAt (by simp)).const_mul ((m : ℝ) * δ * s))

end Clock

section Graph

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

/-- The unlifted coordinate directions of the graph operators. -/
@[expose] noncomputable def trialChartDirection (i : Fin 4) : ST → ST :=
  fun _ ↦ spacetimeBasisDirection i

/-- Each graph drift coefficient is convolved with the shifted first
derivative of the profile coefficient in the corresponding chart direction. -/
theorem trialTaylorCoeff_graphTrialLiftedDrift_polynomial
    (δ : ℝ) (ψ : Point → ℝ) (u : ℕ → ST → ℝ) (z : ST) {n N : ℕ} (hn : n ≤ N)
    (hu : ∀ m ≤ N, DifferentiableAt ℝ (u m) z)
    (hC : ∀ i, ContDiffAt ℝ n (fun H ↦ graphTrialLiftedDriftCoeff δ ψ i (z, H)) 0) :
    trialTaylorCoeff (fun H ↦ graphTrialLiftedDrift δ ψ
      (fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * u m q.1) (z, H)) n =
      ∑ k ∈ range (n + 1), ∑ i : Fin 4,
        trialTaylorCoeff (fun H ↦ graphTrialLiftedDriftCoeff δ ψ i (z, H)) k *
          trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i)
            (n - k) (u (n - k)) z := by
  simp_rw [graphTrialLiftedDrift_eq_sum]
  have he (i : Fin 4) (H : ℝ) := acousticFieldDeriv_trialClockField_polynomial δ
    (spacetimeBasisDirection i).1 (trialChartDirection i) N u (z, H) hu
  change trialTaylorCoeff (fun H ↦ ∑ i : Fin 4,
    graphTrialLiftedDriftCoeff δ ψ i (z, H) *
      acousticFieldDeriv (trialClockField δ (spacetimeBasisDirection i).1
        (trialChartDirection i)) _ (z, H)) n = _
  simp_rw [he]
  exact trialTaylorCoeff_operator_convolution univ _ _ hn (fun i _ ↦ hC i)

end Graph

/-- A Taylor coefficient only depends on the germ at the expansion point. -/
theorem trialTaylorCoeff_congr {F G : ℝ → ℝ} (h : F =ᶠ[𝓝 0] G) (n : ℕ) :
    trialTaylorCoeff F n = trialTaylorCoeff G n := by
  have hder (m : ℕ) : iteratedDeriv m F =ᶠ[𝓝 0] iteratedDeriv m G := by
    induction m with
    | zero => exact h
    | succ m ih => rw [iteratedDeriv_succ, iteratedDeriv_succ]; exact ih.deriv
  unfold trialTaylorCoeff
  rw [(hder n).eq_of_nhds]

section Wave

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Taylor coefficients of the zeroth, first, and ordered second derivative
pieces of a slow operator, all acting on the same polynomial profile. -/
theorem trialTaylorCoeff_trialClockField_eval_polynomial
    (C : AcousticVariationCoefficients ι (E × ℝ)) (δ : ℝ) (r : ι → ℝ) (v : ι → E → E)
    (u : ℕ → E → ℝ) (z : E) {n N : ℕ} (hn : n ≤ N)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z) (hv : ∀ i, DifferentiableAt ℝ (v i) z)
    (h₂ : ∀ i j, ContDiffAt ℝ n (fun H ↦ C.principal (z, H) i j) 0)
    (h₁ : ∀ i, ContDiffAt ℝ n (fun H ↦ C.first (z, H) i) 0)
    (h₀ : ContDiffAt ℝ n (fun H ↦ C.zeroth (z, H)) 0) :
    let D := fun i m ↦ trialDegreeField δ (r i) (v i) m
    trialTaylorCoeff (fun H ↦ C.eval (fun i ↦ trialClockField δ (r i) (v i))
      (fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * u m q.1) (z, H)) n =
      ∑ k ∈ range (n + 1),
        ((∑ i, ∑ j, trialTaylorCoeff (fun H ↦ C.principal (z, H) i j) k *
          D i (n - k) (D j (n - k) (u (n - k))) z) +
        (∑ i, trialTaylorCoeff (fun H ↦ C.first (z, H) i) k *
          D i (n - k) (u (n - k)) z) +
        trialTaylorCoeff (fun H ↦ C.zeroth (z, H)) k * u (n - k) z) := by
  let D := fun i m ↦ trialDegreeField δ (r i) (v i) m
  let F₂ := fun H : ℝ ↦ ∑ ij : ι × ι,
    C.principal (z, H) ij.1 ij.2 *
      (∑ m ∈ range (N + 1), H ^ m * D ij.1 m (D ij.2 m (u m)) z)
  let F₁ := fun H : ℝ ↦ ∑ i, C.first (z, H) i *
    (∑ m ∈ range (N + 1), H ^ m * D i m (u m) z)
  let F₀ := fun H : ℝ ↦ C.zeroth (z, H) * (∑ m ∈ range (N + 1), H ^ m * u m z)
  have he (H : ℝ) : C.eval (fun i ↦ trialClockField δ (r i) (v i))
      (fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * u m q.1) (z, H) =
      F₂ H + F₁ H + F₀ H := by
    unfold AcousticVariationCoefficients.eval
    simp_rw [acousticFieldDeriv_trialClockField_second_polynomial δ _ _ _ _ N u (z, H)
      hu (hv _), acousticFieldDeriv_trialClockField_polynomial δ _ _ N u (z, H)
      (fun m hm ↦ (hu m hm).differentiableAt (by simp))]
    rw [show F₂ H = _ from Fintype.sum_prod_type _]
    rfl
  have hpoly (a : ℕ → ℝ) :
      ContDiffAt ℝ n (fun H : ℝ ↦ ∑ m ∈ range (N + 1), H ^ m * a m) 0 :=
    ContDiffAt.sum fun m _ ↦ (contDiffAt_id.pow m).mul contDiffAt_const
  have hF₂ : ContDiffAt ℝ n F₂ 0 :=
    ContDiffAt.sum fun ij _ ↦ (h₂ ij.1 ij.2).mul (hpoly _)
  have hF₁ : ContDiffAt ℝ n F₁ 0 :=
    ContDiffAt.sum fun i _ ↦ (h₁ i).mul (hpoly _)
  have hF₀ : ContDiffAt ℝ n F₀ 0 := h₀.mul (hpoly _)
  have hcoeff₂ := trialTaylorCoeff_operator_convolution (univ : Finset (ι × ι))
    (fun ij H ↦ C.principal (z, H) ij.1 ij.2)
    (fun ij m ↦ D ij.1 m (D ij.2 m (u m)) z) hn (fun ij _ ↦ h₂ ij.1 ij.2)
  have hcoeff₁ := trialTaylorCoeff_operator_convolution (univ : Finset ι)
    (fun i H ↦ C.first (z, H) i) (fun i m ↦ D i m (u m) z) hn (fun i _ ↦ h₁ i)
  have hcoeff₀ : trialTaylorCoeff F₀ n =
      ∑ k ∈ range (n + 1), trialTaylorCoeff (fun H ↦ C.zeroth (z, H)) k * u (n - k) z := by
    rw [trialTaylorCoeff_mul h₀ (hpoly _), layerCauchyCoeff]
    apply sum_congr rfl
    intro k _
    rw [trialTaylorCoeff_polynomial N _ _ ((Nat.sub_le _ _).trans hn)]
  simp_rw [he]
  rw [show trialTaylorCoeff (fun H ↦ F₂ H + F₁ H + F₀ H) n =
      trialTaylorCoeff F₂ n + trialTaylorCoeff F₁ n + trialTaylorCoeff F₀ n by
    simp only [trialTaylorCoeff, iteratedDeriv_fun_add (hF₂.add hF₁) hF₀,
      iteratedDeriv_fun_add hF₂ hF₁, add_div]]
  change trialTaylorCoeff F₂ n + trialTaylorCoeff F₁ n + trialTaylorCoeff F₀ n = _
  rw [show trialTaylorCoeff F₂ n = _ from hcoeff₂,
    show trialTaylorCoeff F₁ n = _ from hcoeff₁, hcoeff₀]
  simp only [sum_add_distrib, Fintype.sum_prod_type]
  rfl

end Wave

section GraphWave

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

/-- Coefficientwise Taylor expansion of the ordered slow-wave coefficients. -/
@[expose] noncomputable def trialTaylorOperatorCoeff
    (C : AcousticVariationCoefficients (Fin 4) Point) (k : ℕ) :
    AcousticVariationCoefficients (Fin 4) ST where
  principal z i j := trialTaylorCoeff (fun H ↦ C.principal (z, H) i j) k
  first z i := trialTaylorCoeff (fun H ↦ C.first (z, H) i) k
  zeroth z := trialTaylorCoeff (fun H ↦ C.zeroth (z, H)) k

/-- The concrete slow wave has a coefficient convolution with ordered
shifted chart derivatives. The local graph conditions are used for the
amplitude-conjugated wave representation. -/
theorem trialTaylorCoeff_graphTrialSlowWave_polynomial
    (α δ : ℝ) (ψ : Point → ℝ) (u : ℕ → ST → ℝ) (z : ST) {n N : ℕ} (hn : n ≤ N)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      ContDiffAt ℝ 3 ψ (z, H) ∧
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (z, H) ≠ 0 ∧
      0 < graphTrialMassSq δ ψ (z, H) ∧
      ContDiffAt ℝ 2 (fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * u m q.1) (z, H))
    (h₂ : ∀ i j, ContDiffAt ℝ n
      (fun H ↦ (graphTrialSlowWaveCoeffs α δ ψ).principal (z, H) i j) 0)
    (h₁ : ∀ i, ContDiffAt ℝ n
      (fun H ↦ (graphTrialSlowWaveCoeffs α δ ψ).first (z, H) i) 0)
    (h₀ : ContDiffAt ℝ n (fun H ↦ (graphTrialSlowWaveCoeffs α δ ψ).zeroth (z, H)) 0) :
    let C := fun k ↦ trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ ψ) k
    let D := fun i m ↦ trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) m
    trialTaylorCoeff (fun H ↦ graphTrialSlowWave α δ ψ
      (fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * u m q.1) (z, H)) n =
      ∑ k ∈ range (n + 1),
        ((∑ i, ∑ j, (C k).principal z i j * D i (n - k) (D j (n - k) (u (n - k))) z) +
        (∑ i, (C k).first z i * D i (n - k) (u (n - k)) z) +
        (C k).zeroth z * u (n - k) z) := by
  refine (trialTaylorCoeff_congr (hNear.mono (fun H h ↦
    graphTrialSlowWave_eq_eval_finite α δ h.1 h.2.1 h.2.2.1 h.2.2.2)) n).trans ?_
  exact trialTaylorCoeff_trialClockField_eval_polynomial _ δ _ trialChartDirection u z hn hu
    (fun _ ↦ differentiableAt_const _) h₂ h₁ h₀

end GraphWave

private def trialCompositionDegrees {n : ℕ} (c : Composition n) (i : Fin c.length) : Fin n :=
  ⟨c.blocksFun i - 1, by
    have := c.one_le_blocksFun i
    have := c.blocksFun_le i
    omega⟩

private theorem trialCompositionDegrees_succ {n : ℕ} (c : Composition n) (i : Fin c.length) :
    (trialCompositionDegrees c i).val + 1 = c.blocksFun i :=
  Nat.sub_add_cancel (c.one_le_blocksFun i)

private theorem trialCompositionDegrees_sum {n : ℕ} (c : Composition n) :
    (∑ i, (trialCompositionDegrees c i).val) + c.length = n := by
  calc
    _ = ∑ i, ((trialCompositionDegrees c i).val + 1) := by
      simp [sum_add_distrib]
    _ = ∑ i, c.blocksFun i := sum_congr rfl fun i _ ↦ trialCompositionDegrees_succ c i
    _ = n := c.sum_blocksFun

private def trialCompositionOfDegrees {n k : ℕ} (d : Fin k → Fin n)
    (hd : (∑ i, (d i).val) + k = n) : Composition n where
  blocks := List.ofFn fun i ↦ (d i).val + 1
  blocks_pos := by
    intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact Nat.succ_pos _
  blocks_sum := by
    rw [List.sum_ofFn, sum_add_distrib]
    simpa using hd

private theorem trialCompositionOfDegrees_length {n k : ℕ} (d : Fin k → Fin n)
    (hd : (∑ i, (d i).val) + k = n) : (trialCompositionOfDegrees d hd).length = k :=
  List.length_ofFn

private theorem trialCompositionOfDegrees_blocksFun {n k : ℕ} (d : Fin k → Fin n)
    (hd : (∑ i, (d i).val) + k = n) (i : Fin (trialCompositionOfDegrees d hd).length) :
    (trialCompositionOfDegrees d hd).blocksFun i =
      (d (Fin.cast (trialCompositionOfDegrees_length d hd) i)).val + 1 :=
  List.get_ofFn _ _

/-- Reindex ordered Taylor terms by the number of slots and the positive
scale degrees of those slots, as used in the formal acoustic recursion. -/
theorem sum_trialComposition_degrees {A : Type*} [AddCommMonoid A] (n : ℕ)
    (g : (k : ℕ) → (Fin k → ℕ) → A) :
    (∑ c : Composition n, g c.length c.blocksFun) =
      ∑ k ∈ range (n + 1),
        ∑ d ∈ (univ : Finset (Fin k → Fin n)).filter
            (fun d ↦ (∑ i, (d i).val) + k = n),
          g k (fun i ↦ (d i).val + 1) := by
  classical
  rw [sum_sigma']
  refine sum_bij (fun c _ ↦ ⟨c.length, trialCompositionDegrees c⟩) ?_ ?_ ?_ ?_
  · intro c _
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le c.length_le),
      mem_filter.mpr ⟨mem_univ _, trialCompositionDegrees_sum c⟩⟩
  · intro c _ c' _ he
    have hc (a : Composition n) :
        (trialCompositionOfDegrees (trialCompositionDegrees a)
          (trialCompositionDegrees_sum a)).blocks = a.blocks := by
      change List.ofFn (fun i ↦ (trialCompositionDegrees a i).val + 1) = a.blocks
      simp_rw [trialCompositionDegrees_succ, Composition.ofFn_blocksFun]
    apply Composition.ext
    rw [← hc c, ← hc c']
    exact congrArg (fun x : Σ k, Fin k → Fin n ↦
      List.ofFn (fun i ↦ (x.2 i).val + 1)) he
  · rintro ⟨k, d⟩ hd
    have hsum := (mem_filter.mp (mem_sigma.mp hd).2).2
    let c := trialCompositionOfDegrees d hsum
    refine ⟨c, mem_univ _, ?_⟩
    have hlen : c.length = k := trialCompositionOfDegrees_length d hsum
    apply Fin.sigma_eq_of_eq_comp_cast hlen
    funext i
    apply Fin.ext
    exact Nat.add_right_cancel ((trialCompositionDegrees_succ c i).trans
      (trialCompositionOfDegrees_blocksFun d hsum i))
  · intro c _
    exact congrArg (g c.length) (funext (trialCompositionDegrees_succ c)).symm

private theorem sum_trialComposition_degrees_pos {A : Type*} [AddCommMonoid A]
    {n : ℕ} (hn : 0 < n) (g : (k : ℕ) → (Fin k → ℕ) → A) :
    (∑ c : Composition n, g c.length c.blocksFun) =
      g 1 (fun _ ↦ n) + ∑ k ∈ Icc 2 n,
        ∑ d ∈ (univ : Finset (Fin k → Fin n)).filter
            (fun d ↦ (∑ i, (d i).val) + k = n),
          g k (fun i ↦ (d i).val + 1) := by
  classical
  rw [sum_trialComposition_degrees, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (by omega),
    sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1), Ico_add_one_right_eq_Icc]
  have hzero : (univ : Finset (Fin 0 → Fin n)).filter
      (fun d ↦ (∑ i, (d i).val) + 0 = n) = ∅ := by
    ext d
    simp [hn.ne]
  let d₁ : Fin 1 → Fin n := fun _ ↦ ⟨n - 1, by omega⟩
  have hone : (univ : Finset (Fin 1 → Fin n)).filter
      (fun d ↦ (∑ i, (d i).val) + 1 = n) = {d₁} := by
    ext d
    simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_one, mem_singleton]
    constructor
    · intro hd
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      apply Fin.ext
      change (d 0).val = n - 1
      omega
    · rintro rfl
      change n - 1 + 1 = n
      omega
  rw [hzero, sum_empty, zero_add, hone, sum_singleton]
  congr 2
  funext i
  change n - 1 + 1 = n
  omega

section Acoustic

variable {A J E : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Identify the Taylor coefficient of an analytic acoustic jet map with
the formal acoustic recursion. The realizations concern the shifted graph
jet and the Taylor forms separately, including every nonlinear Taylor slot. -/
theorem trialTaylorCoeff_comp_eq_acousticCoeff
    (T : TrialFormalData A J) (ev : A →ₐ[ℚ] ℝ) (jet : J →+ E)
    (f : ℕ → A) {B : E → ℝ} {F : ℝ → E} {q : FormalMultilinearSeries ℝ E ℝ}
    {s : FormalMultilinearSeries ℝ ℝ E} {n : ℕ}
    (hB : HasFPowerSeriesAt B q (F 0)) (hF : HasFPowerSeriesAt F s 0)
    (hbase : B (F 0) = 0)
    (hjet : ∀ m, 0 < m → m ≤ n → s m (fun _ ↦ 1) =
      jet (T.acousticJet (trialShiftedTime T.slowTime T.decay m) (f m)))
    (hlinear : ∀ j : J, q 1 (fun _ ↦ jet j) = ev (T.acousticLinear j))
    (htaylor : ∀ k, 2 ≤ k → k ≤ n → ∀ d : Fin k → J,
      q k (fun i ↦ jet (d i)) = ev (T.acousticTaylor k d)) :
    trialTaylorCoeff (B ∘ F) n = ev (T.acousticCoeff f n) := by
  cases n with
  | zero => simpa only [trialTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, Function.comp_apply, TrialFormalData.acousticCoeff_zero, map_zero]
  | succ n =>
    classical
    rw [trialTaylorCoeff_comp_of_hasFPowerSeriesAt hB hF,
      sum_trialComposition_degrees_pos (Nat.succ_pos n)
        (fun k d ↦ q k (fun i ↦ s (d i) (fun _ ↦ 1)))]
    rw [TrialFormalData.acousticCoeff, TrialFormalData.shiftedAcoustic, map_add]
    congr 1
    · simp only [hjet _ (Nat.succ_pos _) le_rfl, hlinear, LinearMap.comp_apply]
    · unfold TrialFormalData.acousticHigherCoeff
      rw [map_sum]
      apply sum_congr rfl
      intro k hk
      rw [map_sum]
      apply sum_congr rfl
      intro d _
      rw [← htaylor k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2]
      congr 1
      funext i
      exact hjet _ (Nat.succ_pos _) (Nat.succ_le_of_lt (d i).isLt)

end Acoustic

section Profile

/-- The finite trial profile with its oscillator angle independent of the scale. -/
@[expose] noncomputable def trialProfilePolynomial {E : Type*}
    (N : ℕ) (u : ℕ → ℝ → E → ℝ) (θ : ℝ) (z : E × ℝ) : ℝ :=
  ∑ m ∈ range (N + 1), z.2 ^ m * u m θ z.1

/-- Angle differentiation takes derivatives of the profile coefficients
while leaving every scale monomial unchanged. -/
theorem deriv_trialProfilePolynomial {E : Type*}
    (N : ℕ) (u : ℕ → ℝ → E → ℝ) (θ : ℝ) (z : E × ℝ)
    (hu : ∀ m ≤ N, DifferentiableAt ℝ (fun t ↦ u m t z.1) θ) :
    deriv (fun t ↦ trialProfilePolynomial N u t z) θ =
      trialProfilePolynomial N (fun m t x ↦ deriv (fun η ↦ u m η x) t) θ z := by
  unfold trialProfilePolynomial
  rw [deriv_fun_sum]
  · apply sum_congr rfl
    intro m hm
    exact ((hu m (Nat.lt_succ_iff.mp (mem_range.mp hm))).hasDerivAt.const_mul _).deriv
  · intro m hm
    exact (hu m (Nat.lt_succ_iff.mp (mem_range.mp hm))).const_mul _

/-- Two angle derivatives also act coefficientwise on the trial profile. -/
theorem deriv_deriv_trialProfilePolynomial {E : Type*}
    (N : ℕ) (u : ℕ → ℝ → E → ℝ) (θ : ℝ) (z : E × ℝ)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (fun t ↦ u m t z.1) θ) :
    deriv (fun t ↦ deriv (fun η ↦ trialProfilePolynomial N u η z) t) θ =
      trialProfilePolynomial N (fun m t x ↦ deriv (fun ξ ↦ deriv (fun η ↦ u m η x) ξ) t) θ z := by
  have hnear : ∀ᶠ t in 𝓝 θ, ∀ m ∈ range (N + 1),
      DifferentiableAt ℝ (fun η ↦ u m η z.1) t := by
    rw [eventually_all_finset]
    intro m hm
    exact ((hu m (Nat.lt_succ_iff.mp (mem_range.mp hm))).eventually (by simp)).mono
      (fun _ hh ↦ hh.differentiableAt (by simp))
  have he : (fun t ↦ deriv (fun η ↦ trialProfilePolynomial N u η z) t) =ᶠ[𝓝 θ]
      fun t ↦ trialProfilePolynomial N (fun m t x ↦ deriv (fun η ↦ u m η x) t) t z :=
    hnear.mono fun t h ↦ deriv_trialProfilePolynomial N u t z
      (fun m hm ↦ h m (mem_range.mpr (Nat.lt_succ_of_le hm)))
  rw [he.deriv_eq]
  apply deriv_trialProfilePolynomial
  intro m hm
  exact ((hu m hm).fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply (differentiableAt_const 1)

end Profile

section Formal

variable {A J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]

/-- The actual correction equations cancel the formal coefficient at every
degree through the prescribed cutoff. The forcing is computed from the
strictly lower coefficients by the recursive residual formula. -/
theorem TrialFormalData.residualCoeff_eq_zero_of_corrections
    (T : TrialFormalData A J) (p N : ℕ) (f V : ℕ → A)
    (hOsc : T.angle (T.angle (V 0)) + V 0 ^ p = 0)
    (hFirst : V 1 = 0)
    (hDrift : ∀ k (b : Fin k → A), T.drift k 0 b (T.angle (V 0)) = 0)
    (hCorr : ∀ n, 2 ≤ n → n ≤ N →
      T.angleLinearization p (V 0) (V n) =
        -(T.angle (V 0) * T.shiftedAcoustic (n - 1) (f (n - 1)) +
          T.lowerResidualCoeff p f V n)) :
    ∀ n ≤ N, T.residualCoeff p f V n = 0 := by
  intro n hn
  rcases n with _ | n
  · rwa [T.residualCoeff_zero_degree]
  rcases n with _ | n
  · exact T.residualCoeff_one_of_one_eq_zero p f V hFirst (hDrift _ _)
  have hn₂ : 2 ≤ n + 1 + 1 := by omega
  rw [T.residualCoeff_eq_linear_add_lower p f V hn₂ hDrift, hCorr _ hn₂ hn]
  ring

private theorem map_cauchyPowCoeff (ev : A →ₐ[ℚ] ℝ) (V : ℕ → A) (p n : ℕ) :
    ev (cauchyPowCoeff V p n) = cauchyPowCoeff (fun j ↦ ev (V j)) p n := by
  induction p generalizing n with
  | zero => by_cases h : n = 0 <;> simp only [cauchyPowCoeff_zero, h, ite_true, ite_false,
      map_one, map_zero]
  | succ p ih =>
    simp only [cauchyPowCoeff_succ, map_sum, map_mul, ih]

private theorem map_trialLayerShift (ev : A →ₐ[ℚ] ℝ) (f : ℕ → A) (n : ℕ) :
    ev (layerShift f n) = layerShift (fun j ↦ ev (f j)) n := by
  cases n <;> simp only [layerShift, map_zero]

end Formal

section Residual

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

variable {A J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]

private theorem map_layerCauchyCoeff (ev : A →ₐ[ℚ] ℝ) (a b : ℕ → A) (n : ℕ) :
    ev (layerCauchyCoeff a b n) =
      layerCauchyCoeff (fun i ↦ ev (a i)) (fun i ↦ ev (b i)) n := by
  simp only [layerCauchyCoeff, map_sum, map_mul]

/-- Assemble the physical Taylor coefficient from the realizations of the
angle, acoustic, drift, and slow-wave components of the formal data. -/
theorem trialTaylorCoeff_graphTrialResidual_eq_residualCoeff
    (T : TrialFormalData A J) (ev : A →ₐ[ℚ] ℝ) (p : ℕ) (δ : ℝ) (f U : ℕ → A)
    (ψ : Point → ℝ) (V : ℝ → Point → ℝ) (θ : ℝ) (z : ST) (n : ℕ)
    (hψ : ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) ψ (z, 0))
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (z, 0) ≠ 0)
    (hm : 0 < graphTrialMassSq δ ψ (z, 0))
    (hV : ContDiffAt ℝ (n + 1 + 1 : ℕ∞ω) (V θ) (z, 0))
    (hVθ : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun w ↦ deriv (fun η ↦ V η w) θ) (z, 0))
    (hVθθ : ContDiffAt ℝ n
      (fun H ↦ deriv (fun η ↦ deriv (fun ξ ↦ V ξ (z, H)) η) θ) 0)
    (hprofile : ∀ j ≤ n, trialTaylorCoeff (fun H ↦ V θ (z, H)) j = ev (U j))
    (hangle : ∀ j ≤ n,
      trialTaylorCoeff (fun H ↦ deriv (fun η ↦ V η (z, H)) θ) j = ev (T.angle (U j)))
    (hangle₂ : trialTaylorCoeff (fun H ↦ deriv (fun η ↦ deriv (fun ξ ↦ V ξ (z, H)) η) θ) n =
      ev (T.angle (T.angle (U n))))
    (hAcoustic : ∀ j < n, trialTaylorCoeff (fun H ↦
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ ψ (z, H)) j = ev (T.acousticCoeff f j))
    (hDrift : ∀ j < n, trialTaylorCoeff (fun H ↦ graphTrialLiftedDrift δ ψ
      (fun w ↦ deriv (fun η ↦ V η w) θ) (z, H)) j =
      ev (TrialFormalData.trialSlowCoeff T.drift f (fun m ↦ T.angle (U m)) j))
    (hWave : ∀ j, j + 2 ≤ n → trialTaylorCoeff (fun H ↦
      graphTrialSlowWave (2 / ((p : ℝ) - 1)) δ ψ (V θ) (z, H)) j =
      ev (TrialFormalData.trialSlowCoeff T.slowWave f U j)) :
    trialTaylorCoeff (fun H ↦ graphTrialResidual p δ ψ V θ (z, H)) n =
      ev (T.residualCoeff p f U n) := by
  have hPow (m : ℕ) (hm : m ≤ n) (k : ℕ) :
      cauchyPowCoeff (trialTaylorCoeff (fun H ↦ V θ (z, H))) k m =
        cauchyPowCoeff (fun j ↦ ev (U j)) k m := by
    induction k generalizing m with
    | zero => simp only [cauchyPowCoeff_zero]
    | succ k ih =>
      simp only [cauchyPowCoeff_succ]
      apply sum_congr rfl
      intro j hj
      rw [hprofile j ((Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hm),
        ih (m - j) ((Nat.sub_le _ _).trans hm)]
  have hProduct (m : ℕ) (hm : m < n) :
      layerCauchyCoeff
        (trialTaylorCoeff (fun H ↦ graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ ψ (z, H)))
        (trialTaylorCoeff (fun H ↦ deriv (fun η ↦ V η (z, H)) θ)) m =
      layerCauchyCoeff (fun j ↦ ev (T.acousticCoeff f j))
        (fun j ↦ ev (T.angle (U j))) m := by
    unfold layerCauchyCoeff
    apply sum_congr rfl
    intro j hj
    rw [hAcoustic j ((Nat.lt_succ_iff.mp (mem_range.mp hj)).trans_lt hm),
      hangle (m - j) ((Nat.sub_le _ _).trans hm.le)]
  rw [trialTaylorCoeff_graphTrialResidual_finite p δ ψ V θ z n hψ hs hm hV hVθ hVθθ]
  dsimp only
  rw [hangle₂, hPow n le_rfl]
  simp only [TrialFormalData.residualCoeff, map_add, map_cauchyPowCoeff, map_trialLayerShift,
    map_layerCauchyCoeff, map_mul, map_ofNat]
  cases n with
  | zero => rfl
  | succ n =>
    rw [layerShift, layerShift, hDrift n (Nat.lt_succ_self n),
      hProduct n (Nat.lt_succ_self n)]
    cases n with
    | zero => rfl
    | succ n => exact congrArg (_ + ·) (hWave n le_rfl)

end Residual



section JetPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A finite vector-valued polynomial jet path has a power series whose
diagonal coefficients through the cutoff are exactly its vector coefficients. -/
theorem exists_hasFPowerSeriesAt_trialJetPolynomial (N : ℕ) (a : ℕ → E) :
    ∃ s : FormalMultilinearSeries ℝ ℝ E,
      HasFPowerSeriesAt (fun H : ℝ ↦ ∑ m ∈ range (N + 1), H ^ m • a m) s 0 ∧
      ∀ m ≤ N, s m (fun _ ↦ 1) = a m := by
  let F : ℝ → E := fun H ↦ ∑ m ∈ range (N + 1), H ^ m • a m
  have ha : AnalyticAt ℝ F 0 :=
    Finset.analyticAt_fun_sum _ fun m _ ↦ (analyticAt_id.pow m).smul analyticAt_const
  obtain ⟨s, hs⟩ := ha
  refine ⟨s, hs, fun m hm ↦ ?_⟩
  obtain ⟨_, hr⟩ := hs
  have hs' := hr.factorial_smul (y := 1) m
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hs'
  have hder : iteratedDeriv m F 0 = m.factorial • a m := by
    change iteratedDeriv m (fun H : ℝ ↦ ∑ j ∈ range (N + 1), H ^ j • a j) 0 = _
    rw [iteratedDeriv_fun_sum (fun j _ ↦ (contDiffAt_id.pow j).smul contDiffAt_const)]
    have he (j : ℕ) : iteratedDeriv m (fun H : ℝ ↦ H ^ j • a j) 0 =
          if m = j then m.factorial • a m else 0 := by
      rw [iteratedDeriv_smul_const (contDiffAt_id.pow j), iteratedDeriv_fun_pow_zero]
      by_cases hj : m = j
      · subst j
        simp only [ite_true, Nat.cast_smul_eq_nsmul]
      · simp only [ite_eq_right hj, Nat.cast_zero, zero_smul]
    simp_rw [he]
    rw [sum_eq_single m]
    · rw [ite_eq_left rfl]
    · intro j _ hj
      rw [ite_eq_right hj.symm]
    · exact fun hb ↦ (hb (mem_range.mpr (Nat.lt_succ_of_le hm))).elim
  rw [hder] at hs'
  simp only [← Nat.cast_smul_eq_nsmul ℝ] at hs'
  exact (smul_right_injective E (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0)) hs'

end JetPolynomial

section ClockJet

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph jet consisting of its value and its first and ordered second
derivatives in the lifted chart. -/
@[expose] noncomputable def trialClockJet (δ : ℝ) (r : ι → ℝ) (v : ι → E → E)
    (u : E × ℝ → ℝ) (z : E × ℝ) : ℝ × (ι → ℝ) × (ι → ι → ℝ) :=
  let d := fun i ↦ trialClockField δ (r i) (v i)
  (u z, fun i ↦ acousticFieldDeriv (d i) u z,
    fun i j ↦ acousticFieldDeriv (d i) (acousticFieldDeriv (d j) u) z)

/-- Each graph coefficient supplies the value and both orders of the
clock jet, with the shift determined by its scale degree. -/
@[expose] noncomputable def trialDegreeJet (δ : ℝ) (r : ι → ℝ) (v : ι → E → E)
    (m : ℕ) (u : E → ℝ) (z : E) : ℝ × (ι → ℝ) × (ι → ι → ℝ) :=
  let d := fun i ↦ trialDegreeField δ (r i) (v i) m
  (u z, fun i ↦ d i u z, fun i j ↦ d i (d j u) z)

/-- The lifted two-jet of a polynomial graph is the polynomial of shifted
coefficient jets. Spatial regularity of order two suffices. -/
 theorem trialClockJet_polynomial (δ : ℝ) (r : ι → ℝ) (v : ι → E → E)
    (N : ℕ) (u : ℕ → E → ℝ) (z : E) (H : ℝ)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z) (hv : ∀ i, DifferentiableAt ℝ (v i) z) :
    trialClockJet δ r v (fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * u m q.1) (z, H) =
      ∑ m ∈ range (N + 1), H ^ m • trialDegreeJet δ r v m (u m) z := by
  apply Prod.ext
  · simp only [trialClockJet, trialDegreeJet, Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
  · apply Prod.ext
    · funext i
      simp only [trialClockJet, trialDegreeJet, Prod.snd_sum, Prod.smul_snd, Prod.fst_sum, Prod.smul_fst,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact acousticFieldDeriv_trialClockField_polynomial δ (r i) (v i) N u (z, H)
        (fun m hm ↦ (hu m hm).differentiableAt (by simp))
    · funext i j
      simp only [trialClockJet, trialDegreeJet, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      exact acousticFieldDeriv_trialClockField_second_polynomial δ (r i) (r j)
        (v i) (v j) N u (z, H) hu (hv j)

/-- The actual lifted graph jet of a finite polynomial graph has the
normalized Taylor slots required by acoustic composition. -/
theorem exists_hasFPowerSeriesAt_trialClockJet_polynomial [Fintype ι]
    (δ : ℝ) (r : ι → ℝ) (v : ι → E → E) (N : ℕ) (u : ℕ → E → ℝ) (z : E)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z) (hv : ∀ i, DifferentiableAt ℝ (v i) z) :
    ∃ s : FormalMultilinearSeries ℝ ℝ (ℝ × (ι → ℝ) × (ι → ι → ℝ)),
      HasFPowerSeriesAt (fun H ↦
        trialClockJet δ r v (fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * u m q.1) (z, H)) s 0 ∧
      ∀ m ≤ N, s m (fun _ ↦ 1) = trialDegreeJet δ r v m (u m) z := by
  simp_rw [trialClockJet_polynomial δ r v N u z _ hu hv]
  exact exists_hasFPowerSeriesAt_trialJetPolynomial N
    (fun m ↦ trialDegreeJet δ r v m (u m) z)

/-- At zero scale the lifted jet of the graph polynomial is its frozen
degree-zero jet. -/
theorem trialClockJet_polynomial_at_zero
    (δ : ℝ) (r : ι → ℝ) (v : ι → E → E) (N : ℕ) (u : ℕ → E → ℝ) (z : E)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z) (hv : ∀ i, DifferentiableAt ℝ (v i) z) :
    trialClockJet δ r v (fun q ↦ ∑ m ∈ range (N + 1), q.2 ^ m * u m q.1) (z, 0) =
      trialDegreeJet δ r v 0 (u 0) z := by
  rw [trialClockJet_polynomial δ r v N u z 0 hu hv, sum_eq_single 0]
  · rw [pow_zero, one_smul]
  · intro j _ hj
    rw [zero_pow hj, zero_smul]
  · exact fun h ↦ (h (mem_range.mpr (Nat.succ_pos N))).elim

end ClockJet

section GraphAcoustic

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)

variable {A J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]

/-- For a polynomial graph, the acoustic Taylor recursion uses the actual
lifted two-jet of the graph. The jet map is evaluated at the frozen graph
and each Taylor slot uses the shifted jet of its own graph coefficient. -/
theorem trialTaylorCoeff_graphTrialAcoustic_polynomial_eq_acousticCoeff
    (T : TrialFormalData A J) (ev : A →ₐ[ℚ] ℝ) (jet : J →+ Jet)
    (α δ : ℝ) (f : ℕ → A) (u : ℕ → ST → ℝ) (z : ST) {n N : ℕ} (hn : n ≤ N)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z)
    {B : Jet → ℝ} {q : FormalMultilinearSeries ℝ Jet ℝ}
    (hB : HasFPowerSeriesAt B q
      (trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection 0 (u 0) z))
    (hBase : B (trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1)
      trialChartDirection 0 (u 0) z) = 0)
    (hAcoustic : (fun H ↦ graphTrialAcoustic α δ
      (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) (z, H)) =ᶠ[𝓝 0]
      (fun H ↦ B (trialClockJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection
        (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) (z, H))))
    (hJet : ∀ m, 0 < m → m ≤ n →
      trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection m (u m) z =
        jet (T.acousticJet (trialShiftedTime T.slowTime T.decay m) (f m)))
    (hLinear : ∀ j : J, q 1 (fun _ ↦ jet j) = ev (T.acousticLinear j))
    (hTaylor : ∀ k, 2 ≤ k → k ≤ n → ∀ d : Fin k → J,
      q k (fun i ↦ jet (d i)) = ev (T.acousticTaylor k d)) :
    trialTaylorCoeff (fun H ↦ graphTrialAcoustic α δ
        (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) (z, H)) n =
      ev (T.acousticCoeff f n) := by
  let r := fun i ↦ (spacetimeBasisDirection i).1
  let ψ : Point → ℝ := fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1
  let F : ℝ → Jet := fun H ↦ trialClockJet δ r trialChartDirection ψ (z, H)
  have hv (i : Fin 4) : DifferentiableAt ℝ (trialChartDirection i) z :=
    differentiableAt_const _
  obtain ⟨s, hs, hCoeffs⟩ :=
    exists_hasFPowerSeriesAt_trialClockJet_polynomial δ r trialChartDirection N u z hu hv
  have h₀ : F 0 = trialDegreeJet δ r trialChartDirection 0 (u 0) z :=
    trialClockJet_polynomial_at_zero δ r trialChartDirection N u z hu hv
  have hB' : HasFPowerSeriesAt B q (F 0) := by rw [h₀]; exact hB
  have hBase' : B (F 0) = 0 := by rw [h₀]; exact hBase
  exact (trialTaylorCoeff_congr hAcoustic n).trans
    (trialTaylorCoeff_comp_eq_acousticCoeff T ev jet f hB' hs hBase'
      (fun m hm hmn ↦ (hCoeffs m (hmn.trans hn)).trans (hJet m hm hmn)) hLinear hTaylor)

end GraphAcoustic

section AcousticMap

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "State" => ST × ℝ × (Fin 4 → ℝ)
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)

/-- The inverse-chart Cartesian velocity computed from the first graph jet. -/
@[expose] noncomputable def trialAcousticVelocity (v : ST) (s : State) : ST :=
  let w := v.2 + v.1 • s.1.2
  let t := Real.exp (-(s.1.1 + s.2.1))
  ((v.1 - ∑ i, boxCoordinates (0, w) i * s.2.2 i) / (t * (1 + s.2.2 0)),
    t⁻¹ • w)

/-- The mass square expressed in the first graph jet. -/
@[expose] noncomputable def trialAcousticMassSq (s : State) : ℝ :=
  graphWaveTrace (fun v ↦ (trialAcousticVelocity v s).1 ^ 2)

/-- A Cartesian velocity acting on the graph state by the ordered two-jet. -/
@[expose] noncomputable def trialAcousticJetDirection (s : State) (K : Fin 4 → Fin 4 → ℝ)
    (v : ST) : State :=
  ∑ i, boxCoordinates (trialAcousticVelocity v s) i •
    (spacetimeBasisDirection i, s.2.2 i, K i)

/-- The normalized acoustic map on the value, gradient, and ordered Hessian
of the graph in the lifted chart, with the base spacetime point fixed. -/
@[expose] noncomputable def graphTrialAcousticJetMap (α δ : ℝ) (z : ST) (J : Jet) : ℝ :=
  let s : State := (z, J.1, J.2.1)
  let D := trialAcousticJetDirection s J.2.2
  let M := trialAcousticMassSq s
  (graphWaveTrace (fun v ↦ fderiv ℝ (fun s ↦ (trialAcousticVelocity v s).1) s (D v)) +
    α * graphWaveTrace (fun v ↦ (trialAcousticVelocity v s).1 *
      (fderiv ℝ trialAcousticMassSq s (D v) / M))) / M + (1 + 2 * α) * δ

private theorem trial_spacetime_sum_basis (v : ST) :
    ∑ i : Fin 4, boxCoordinates v i • spacetimeBasisDirection i = v := by
  apply boxCoordinates.injective
  rw [map_sum]
  simp only [map_smul, boxCoordinates_spacetimeBasisDirection]
  ext j
  simp [Pi.single_apply]

private noncomputable def trialAcousticState (δ : ℝ) (ψ : Point → ℝ) (w : Point) : State :=
  (w.1, ψ w, fun i ↦ acousticFieldDeriv (graphTrialBasis δ i) ψ w)

private theorem trialAcousticVelocity_state (δ : ℝ) (ψ : Point → ℝ) (w : Point) (v : ST) :
    trialAcousticVelocity v (trialAcousticState δ ψ w) = (graphTrialVector δ ψ v w).1 := by
  let X : ST →L[ℝ] Point := (ContinuousLinearMap.id ℝ ST).prod
    ((-δ * w.2) • ContinuousLinearMap.fst ℝ ℝ Space)
  have hX (v : ST) : X v = (v, -δ * v.1 * w.2) := by
    change (v, (-δ * w.2) * v.1) = _
    congr 1
    ring
  have he (v : ST) :
      fderiv ℝ ψ w (X v) = ∑ i, boxCoordinates v i *
        acousticFieldDeriv (graphTrialBasis δ i) ψ w := by
    conv_lhs => rw [← trial_spacetime_sum_basis v]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply sum_congr rfl
    intro i _
    rw [hX]
    rfl
  let y := v.2 + v.1 • w.1.2
  have hy := he (0, y)
  rw [hX] at hy
  change fderiv ℝ ψ w ((0, y), -δ * 0 * w.2) = _ at hy
  rw [mul_zero, zero_mul] at hy
  unfold trialAcousticVelocity trialAcousticState graphTrialVector
  dsimp only
  rw [← show _ = _ from hy, graphTrialBasis, spacetimeBasisDirection_zero]

private theorem trialAcousticMassSq_state (δ : ℝ) (ψ : Point → ℝ) (w : Point) :
    trialAcousticMassSq (trialAcousticState δ ψ w) = graphTrialMassSq δ ψ w := by
  simp only [trialAcousticMassSq, graphTrialMassSq, trialAcousticVelocity_state]

private theorem trialAcousticState_fderiv {δ : ℝ} {ψ : Point → ℝ} {w : Point}
    (hψ : ContDiffAt ℝ 2 ψ w) (v : ST) :
    fderiv ℝ (trialAcousticState δ ψ) w (graphTrialVector δ ψ v w) =
      trialAcousticJetDirection (trialAcousticState δ ψ w)
        (fun i j ↦ acousticFieldDeriv (graphTrialBasis δ i)
          (acousticFieldDeriv (graphTrialBasis δ j) ψ) w) v := by
  let d := graphTrialBasis δ
  let p := fun i ↦ acousticFieldDeriv (d i) ψ
  have hd (i : Fin 4) : DifferentiableAt ℝ (d i) w := by
    change DifferentiableAt ℝ (fun q : Point ↦
      (spacetimeBasisDirection i, -δ * (spacetimeBasisDirection i).1 * q.2)) w
    exact (differentiableAt_const _).prodMk (differentiableAt_snd.const_mul _)
  have hp (i : Fin 4) : DifferentiableAt ℝ (p i) w :=
    (hψ.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply (hd i)
  have hstate := hasFDerivAt_fst.prodMk
    ((hψ.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hasFDerivAt_pi.mpr (fun i ↦ (hp i).hasFDerivAt)))
  change fderiv ℝ (fun q ↦ (q.1, ψ q, fun i ↦ p i q)) w _ = _
  rw [hstate.fderiv]
  let X := graphTrialVector δ ψ v
  change ((X w).1, acousticFieldDeriv X ψ w, fun j ↦ acousticFieldDeriv X (p j) w) = _
  unfold trialAcousticJetDirection
  simp only [trialAcousticVelocity_state]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sum, Prod.smul_fst]
    exact (trial_spacetime_sum_basis _).symm
  · simp only [Prod.snd_sum, Prod.smul_snd, Prod.fst_sum, Prod.smul_fst, smul_eq_mul,
      trialAcousticState]
    exact acousticFieldDeriv_graphTrialVector δ ψ ψ v w
  · funext j
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact acousticFieldDeriv_graphTrialVector δ ψ (p j) v w

private theorem analyticAt_trialAcousticVelocity {s : State} (hs : 1 + s.2.2 0 ≠ 0)
    (v : ST) : AnalyticAt ℝ (trialAcousticVelocity v) s := by
  let w : State → Space := fun t ↦ v.2 + v.1 • t.1.2
  let T : State → ℝ := fun t ↦ Real.exp (-(t.1.1 + t.2.1))
  have h_space : AnalyticAt ℝ (fun t : State ↦ t.1.2) s :=
    analyticAt_snd.comp analyticAt_fst
  have h_time : AnalyticAt ℝ (fun t : State ↦ t.1.1) s :=
    analyticAt_fst.comp analyticAt_fst
  have h_value : AnalyticAt ℝ (fun t : State ↦ t.2.1) s :=
    analyticAt_fst.comp analyticAt_snd
  have hw : AnalyticAt ℝ w s := analyticAt_const.add (analyticAt_const.fun_smul h_space)
  have ht : AnalyticAt ℝ T s := (h_time.add h_value).neg.rexp
  have hp (i : Fin 4) : AnalyticAt ℝ (fun t : State ↦ t.2.2 i) s :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_snd)
  have hb (i : Fin 4) : AnalyticAt ℝ (fun t : State ↦ boxCoordinates (0, w t) i) s :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).analyticAt _).comp (analyticAt_const.prod hw)
  have ht₀ : T s ≠ 0 := Real.exp_ne_zero _
  exact ((analyticAt_const.sub (Finset.analyticAt_fun_sum _ (fun i _ ↦ (hb i).mul (hp i)))).div
    (ht.mul (analyticAt_const.add (hp 0))) (mul_ne_zero ht₀ hs)).prod ((ht.inv ht₀).fun_smul hw)

private theorem analyticAt_trialAcousticMassSq {s : State} (hs : 1 + s.2.2 0 ≠ 0) :
    AnalyticAt ℝ trialAcousticMassSq s := by
  have hv (v : ST) := (analyticAt_fst.comp (analyticAt_trialAcousticVelocity hs v)).pow 2
  exact (hv (1, 0)).sub
    (Finset.analyticAt_fun_sum _ fun i _ ↦ hv (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

private theorem trial_analyticAt_trace {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {w : W} {F : ST → W → ℝ} (hF : ∀ v, AnalyticAt ℝ (F v) w) :
    AnalyticAt ℝ (fun q ↦ graphWaveTrace (fun v ↦ F v q)) w :=
  (hF (1, 0)).sub (Finset.analyticAt_fun_sum _ fun i _ ↦ hF (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

private theorem trial_analyticAt_clm_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {w : W} {L : W → State →L[ℝ] ℝ} {V : W → State}
    (hL : AnalyticAt ℝ L w) (hV : AnalyticAt ℝ V w) :
    AnalyticAt ℝ (fun q ↦ L q (V q)) w :=
  (((ContinuousLinearMap.apply ℝ ℝ (E' := State)).analyticAt_bilinear _).comp₂ hV hL)

/-- The acoustic map is analytic in the real graph jet wherever the chart
slope and the normalized mass square are nonzero. -/
theorem analyticAt_graphTrialAcousticJetMap (α δ : ℝ) (z : ST) (J : Jet)
    (hs : 1 + J.2.1 0 ≠ 0) (hm : trialAcousticMassSq (z, J.1, J.2.1) ≠ 0) :
    AnalyticAt ℝ (graphTrialAcousticJetMap α δ z) J := by
  let S : Jet → State := fun j ↦ (z, j.1, j.2.1)
  let V : ST → Jet → ST := fun v j ↦ trialAcousticVelocity v (S j)
  let D : ST → Jet → State := fun v j ↦ trialAcousticJetDirection (S j) j.2.2 v
  have hS : AnalyticAt ℝ S J :=
    analyticAt_const.prod (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  have hV (v : ST) : AnalyticAt ℝ (V v) J :=
    (analyticAt_trialAcousticVelocity hs v).comp hS
  have hD (v : ST) : AnalyticAt ℝ (D v) J := by
    apply Finset.analyticAt_fun_sum
    intro i _
    have hC := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).analyticAt _).comp (hV v)
    have hp : AnalyticAt ℝ (fun j : Jet ↦ j.2.1 i) J :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).analyticAt _).comp
        (analyticAt_fst.comp analyticAt_snd)
    have hK : AnalyticAt ℝ (fun j : Jet ↦ j.2.2 i) J :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ Fin 4 → ℝ) i).analyticAt _).comp
        (analyticAt_snd.comp analyticAt_snd)
    exact hC.fun_smul (analyticAt_const.prod (hp.prod hK))
  have hM := analyticAt_trialAcousticMassSq (s := S J) hs
  have hMs := hM.comp hS
  have hAcc (v : ST) := trial_analyticAt_clm_apply
    ((analyticAt_fst.comp (analyticAt_trialAcousticVelocity hs v)).fderiv.comp hS) (hD v)
  have hLog (v : ST) := (analyticAt_fst.comp (hV v)).mul
    ((trial_analyticAt_clm_apply (hM.fderiv.comp hS) (hD v)).div hMs hm)
  exact (((trial_analyticAt_trace hAcc).add
    (analyticAt_const.mul (trial_analyticAt_trace hLog))).div hMs hm).add analyticAt_const

/-- The physical lifted acoustic term is the acoustic map applied to the
actual ordered two-jet. The logarithmic mass derivative is evaluated on
the timelike branch. -/
theorem graphTrialAcoustic_eq_jetMap (α δ : ℝ) {ψ : Point → ℝ} {w : Point}
    (hψ : ContDiffAt ℝ 2 ψ w)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ w ≠ 0)
    (hm : graphTrialMassSq δ ψ w ≠ 0) :
    graphTrialAcoustic α δ ψ w =
      graphTrialAcousticJetMap α δ w.1
        (trialClockJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection ψ w) := by
  let S := trialAcousticState δ ψ
  let X := graphTrialVector δ ψ
  let M := trialAcousticMassSq
  let K : Fin 4 → Fin 4 → ℝ := fun i j ↦
    acousticFieldDeriv (graphTrialBasis δ i) (acousticFieldDeriv (graphTrialBasis δ j) ψ) w
  let D := trialAcousticJetDirection (S w) K
  have hS (v : ST) : fderiv ℝ S w (X v w) = D v := trialAcousticState_fderiv hψ v
  have hSd : DifferentiableAt ℝ S w := by
    have hd (i : Fin 4) : DifferentiableAt ℝ (graphTrialBasis δ i) w :=
      (differentiableAt_const _).prodMk (differentiableAt_snd.const_mul _)
    exact differentiableAt_fst.prodMk ((hψ.differentiableAt (by simp)).prodMk
      (differentiableAt_pi.mpr fun i ↦
        (hψ.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply (hd i)))
  have hs' : 1 + (S w).2.2 0 ≠ 0 := by
    change 1 + acousticFieldDeriv (graphTrialBasis δ 0) ψ w ≠ 0
    simpa only [graphTrialBasis, spacetimeBasisDirection_zero] using hs
  have hm' : M (S w) ≠ 0 := by
    simpa only [M, S, trialAcousticMassSq_state] using hm
  have hphase (v : ST) : acousticFieldDeriv (X v) (fun q ↦ q.1.1) =
      (fun s ↦ (trialAcousticVelocity v s).1) ∘ S := by
    funext q
    change fderiv ℝ (fun q : Point ↦ q.1.1) q (X v q) =
      (trialAcousticVelocity v (S q)).1
    rw [trialAcousticVelocity_state]
    exact DFunLike.congr_fun ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fst.fderiv) (X v q)
  have hWave (v : ST) :
      acousticFieldDeriv (X v) (acousticFieldDeriv (X v) (fun q ↦ q.1.1)) w =
        fderiv ℝ (fun s ↦ (trialAcousticVelocity v s).1) (S w) (D v) := by
    rw [hphase, acousticFieldDeriv,
      fderiv_comp w (analyticAt_trialAcousticVelocity hs' v).differentiableAt.fst hSd,
      ContinuousLinearMap.comp_apply, hS]
  have hmass : graphTrialMassSq δ ψ = M ∘ S :=
    funext fun q ↦ (trialAcousticMassSq_state δ ψ q).symm
  have hLog (v : ST) :
      acousticFieldDeriv (X v) (fun q ↦ Real.log (graphTrialMassSq δ ψ q)) w =
        fderiv ℝ M (S w) (D v) / M (S w) := by
    rw [hmass]
    change fderiv ℝ ((fun s ↦ Real.log (M s)) ∘ S) w (X v w) = _
    have hd : HasFDerivAt M (fderiv ℝ M (S w)) (S w) :=
      (analyticAt_trialAcousticMassSq hs').differentiableAt.hasFDerivAt
    rw [fderiv_comp w (hd.log hm').differentiableAt hSd,
      ContinuousLinearMap.comp_apply, hS, (hd.log hm').fderiv]
    simp only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  dsimp only [X] at hWave hLog
  unfold graphTrialAcoustic graphTrialWave graphTrialPhasePair
  simp_rw [hWave, hLog]
  have hvel (v : ST) : (graphTrialVector δ ψ v w).1.1 = (trialAcousticVelocity v (S w)).1 :=
    congrArg Prod.fst (trialAcousticVelocity_state δ ψ w v).symm
  simp_rw [hvel]
  rw [hmass]
  rfl

end AcousticMap

section NormalizedTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The multilinear Taylor forms with the reciprocal factorial included. -/
@[expose] noncomputable def trialNormalizedTaylorSeries (B : E → ℝ) (x : E) :
    FormalMultilinearSeries ℝ E ℝ :=
  fun n ↦ (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n B x

/-- The normalized derivatives form a convergent power series for an
analytic scalar map. Averaging over permutations bounds their norm by
the norm of the corresponding term in an existing power series. -/
theorem hasFPowerSeriesAt_trialNormalizedTaylorSeries
    {B : E → ℝ} {x : E} (hB : AnalyticAt ℝ B x) :
    HasFPowerSeriesAt B (trialNormalizedTaylorSeries B x) x := by
  obtain ⟨p, r, hr⟩ := hB
  obtain ⟨a, ha, har⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr.r_pos
  let q := trialNormalizedTaylorSeries B x
  have hnorm (n : ℕ) : ‖q n‖ ≤ ‖p n‖ := by
    have he : iteratedFDeriv ℝ n B x =
        ∑ σ : Equiv.Perm (Fin n), ContinuousMultilinearMap.domDomCongr σ (p n) := by
      ext v
      simp only [_root_.sum_apply, ContinuousMultilinearMap.domDomCongr_apply]
      exact hr.iteratedFDeriv_eq_sum_of_completeSpace v
    have hsum : ‖∑ σ : Equiv.Perm (Fin n), ContinuousMultilinearMap.domDomCongr σ (p n)‖ ≤
        (n.factorial : ℝ) * ‖p n‖ := by
      calc
        _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖ContinuousMultilinearMap.domDomCongr σ (p n)‖ :=
          norm_sum_le _ _
        _ = _ := by
          simp only [ContinuousMultilinearMap.norm_domDomCongr, sum_const, card_univ,
            Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
    have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    change ‖(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n B x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), he]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul])
  obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius (har.trans_le hr.r_le)
  refine ⟨a, q.le_radius_of_bound C (fun n ↦ ?_), ha, fun hy ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right (hnorm n) (pow_nonneg a.coe_nonneg n)).trans (hC n)
  · have hs := hr.hasSum_iteratedFDeriv (lt_trans hy har)
    exact hs

end NormalizedTaylor

section PhysicalAcoustic

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)

variable {A J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]

/-- The normalized acoustic Taylor forms of the physical graph, based at
the degree-zero coefficient of the graph polynomial. -/
@[expose] noncomputable def graphTrialAcousticTaylorSeries (α δ : ℝ) (ψ₀ : ST → ℝ) (z : ST) :
    FormalMultilinearSeries ℝ Jet ℝ :=
  trialNormalizedTaylorSeries (graphTrialAcousticJetMap α δ z)
    (trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection 0 ψ₀ z)

/-- The Taylor coefficient of the physical acoustic term equals the formal
acoustic coefficient when the latter uses the shifted graph jets and the
normalized derivatives of the physical acoustic map. -/
theorem trialTaylorCoeff_graphTrialAcoustic_eq_acousticCoeff
    (T : TrialFormalData A J) (ev : A →ₐ[ℚ] ℝ) (jet : J →+ Jet)
    (α δ : ℝ) (f : ℕ → A) (u : ℕ → ST → ℝ) (z : ST) {n N : ℕ} (hn : n ≤ N)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
        (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) (z, H) ≠ 0 ∧
      graphTrialMassSq δ (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) (z, H) ≠ 0)
    (hBase : graphTrialAcoustic α δ (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1)
      (z, 0) = 0)
    (hJet : ∀ m, 0 < m → m ≤ n →
      trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection m (u m) z =
        jet (T.acousticJet (trialShiftedTime T.slowTime T.decay m) (f m)))
    (hLinear : ∀ j : J,
      graphTrialAcousticTaylorSeries α δ (u 0) z 1 (fun _ ↦ jet j) =
        ev (T.acousticLinear j))
    (hTaylor : ∀ k, 2 ≤ k → k ≤ n → ∀ d : Fin k → J,
      graphTrialAcousticTaylorSeries α δ (u 0) z k (fun i ↦ jet (d i)) =
        ev (T.acousticTaylor k d)) :
    trialTaylorCoeff (fun H ↦ graphTrialAcoustic α δ
        (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) (z, H)) n =
      ev (T.acousticCoeff f n) := by
  let r := fun i ↦ (spacetimeBasisDirection i).1
  let ψ : Point → ℝ := fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1
  let F : ℝ → Jet := fun H ↦ trialClockJet δ r trialChartDirection ψ (z, H)
  let J₀ := trialDegreeJet δ r trialChartDirection 0 (u 0) z
  let B := graphTrialAcousticJetMap α δ z
  have hF₀ : F 0 = J₀ :=
    trialClockJet_polynomial_at_zero δ r trialChartDirection N u z hu
      (fun _ ↦ differentiableAt_const _)
  have hNear' := mem_of_mem_nhds hNear
  have hB : AnalyticAt ℝ B J₀ := by
    apply analyticAt_graphTrialAcousticJetMap
    · rw [← hF₀]
      change 1 + acousticFieldDeriv (graphTrialBasis δ 0) ψ (z, 0) ≠ 0
      simpa only [graphTrialBasis, spacetimeBasisDirection_zero] using hNear'.1
    · rw [← hF₀]
      exact (trialAcousticMassSq_state δ ψ (z, 0)).trans_ne hNear'.2
  have he : (fun H ↦ graphTrialAcoustic α δ ψ (z, H)) =ᶠ[𝓝 0] fun H ↦ B (F H) :=
    hNear.mono fun H h ↦ graphTrialAcoustic_eq_jetMap α δ
      (contDiffAt_trialPolynomial_finite N u hu) h.1 h.2
  have hBase' : B J₀ = 0 := by
    rw [← hF₀, ← he.eq_of_nhds]
    exact hBase
  exact trialTaylorCoeff_graphTrialAcoustic_polynomial_eq_acousticCoeff
    T ev jet α δ f u z hn hu (hasFPowerSeriesAt_trialNormalizedTaylorSeries hB)
    hBase' he hJet hLinear hTaylor

end PhysicalAcoustic

section DriftPrefix

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "State" => ST × ℝ × (Fin 4 → ℝ)
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)

private noncomputable def trialDriftJetMap (i : Fin 4) (z : ST) (J : Jet) : ℝ :=
  let S : State := (z, J.1, J.2.1)
  graphWaveTrace (fun v ↦ (trialAcousticVelocity v S).1 *
    boxCoordinates (trialAcousticVelocity v S) i) / trialAcousticMassSq S

private theorem analyticAt_trialDriftJetMap (i : Fin 4) (z : ST) (J : Jet)
    (hs : 1 + J.2.1 0 ≠ 0) (hm : trialAcousticMassSq (z, J.1, J.2.1) ≠ 0) :
    AnalyticAt ℝ (trialDriftJetMap i z) J := by
  let S : Jet → State := fun j ↦ (z, j.1, j.2.1)
  have hS : AnalyticAt ℝ S J :=
    analyticAt_const.prod (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  have hV (v : ST) := (analyticAt_trialAcousticVelocity (s := S J) hs v).comp hS
  have hC (v : ST) := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
    boxCoordinates.toContinuousLinearMap).analyticAt _).comp (hV v)
  exact (trial_analyticAt_trace fun v ↦ (analyticAt_fst.comp (hV v)).mul (hC v)).div
    ((analyticAt_trialAcousticMassSq (s := S J) hs).comp hS) hm

private theorem graphTrialLiftedDriftCoeff_eq_jetMap
    (δ : ℝ) (ψ : Point → ℝ) (i : Fin 4) (w : Point) :
    graphTrialLiftedDriftCoeff δ ψ i w =
      trialDriftJetMap i w.1
        (trialClockJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection ψ w) := by
  change graphTrialLiftedDriftCoeff δ ψ i w =
    graphWaveTrace (fun v ↦ (trialAcousticVelocity v (trialAcousticState δ ψ w)).1 *
      boxCoordinates (trialAcousticVelocity v (trialAcousticState δ ψ w)) i) /
      trialAcousticMassSq (trialAcousticState δ ψ w)
  simp only [trialAcousticVelocity_state, trialAcousticMassSq_state, graphTrialLiftedDriftCoeff]

/-- A graph drift coefficient of degree at most the prefix cutoff only uses
the phase coefficients in that prefix. -/
theorem trialTaylorCoeff_graphTrialLiftedDriftCoeff_prefix
    (δ : ℝ) (u : ℕ → ST → ℝ) (z : ST) (i : Fin 4) {n M N : ℕ}
    (hn : n ≤ M) (hMN : M ≤ N) (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
      (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) (z, 0) ≠ 0) :
    trialTaylorCoeff (fun H ↦ graphTrialLiftedDriftCoeff δ
      (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) i (z, H)) n =
    trialTaylorCoeff (fun H ↦ graphTrialLiftedDriftCoeff δ
      (fun w ↦ ∑ m ∈ range (M + 1), w.2 ^ m * u m w.1) i (z, H)) n := by
  let r := fun j ↦ (spacetimeBasisDirection j).1
  let Ψ := fun k (w : Point) ↦ ∑ m ∈ range (k + 1), w.2 ^ m * u m w.1
  let F := fun k H ↦ trialClockJet δ r trialChartDirection (Ψ k) (z, H)
  let J₀ := trialDegreeJet δ r trialChartDirection 0 (u 0) z
  have hv (j : Fin 4) : DifferentiableAt ℝ (trialChartDirection j) z := differentiableAt_const _
  have hF₀ (k : ℕ) (hk : k ≤ N) : F k 0 = J₀ :=
    trialClockJet_polynomial_at_zero δ r trialChartDirection k u z (fun m hm ↦ hu m (hm.trans hk)) hv
  have hB : AnalyticAt ℝ (trialDriftJetMap i z) J₀ := by
    rw [← hF₀ N le_rfl]
    apply analyticAt_trialDriftJetMap
    · change 1 + acousticFieldDeriv (graphTrialBasis δ 0) (Ψ N) (z, 0) ≠ 0
      simpa only [graphTrialBasis, spacetimeBasisDirection_zero] using hs
    · exact (trialAcousticMassSq_state δ (Ψ N) (z, 0)).trans_ne hm
  obtain ⟨q, hq⟩ := hB
  obtain ⟨pN, hN, hcN⟩ := exists_hasFPowerSeriesAt_trialClockJet_polynomial
    δ r trialChartDirection N u z hu hv
  obtain ⟨pM, hM, hcM⟩ := exists_hasFPowerSeriesAt_trialClockJet_polynomial
    δ r trialChartDirection M u z (fun m hm ↦ hu m (hm.trans hMN)) hv
  have hqN : HasFPowerSeriesAt (trialDriftJetMap i z) q (F N 0) := by
    rw [hF₀ N le_rfl]
    exact hq
  have hqM : HasFPowerSeriesAt (trialDriftJetMap i z) q (F M 0) := by
    rw [hF₀ M hMN]
    exact hq
  simp_rw [graphTrialLiftedDriftCoeff_eq_jetMap]
  change trialTaylorCoeff (trialDriftJetMap i z ∘ F N) n =
    trialTaylorCoeff (trialDriftJetMap i z ∘ F M) n
  rw [trialTaylorCoeff_comp_of_hasFPowerSeriesAt hqN hN,
    trialTaylorCoeff_comp_of_hasFPowerSeriesAt hqM hM]
  apply sum_congr rfl
  intro c _
  congr 1
  funext j
  have hj := (c.blocksFun_le j).trans hn
  exact (hcN _ (hj.trans hMN)).trans (hcM _ hj).symm

end DriftPrefix

section PolynomialResidual

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)

variable {A J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]

/-- Match the polynomial trial residual to the formal recursion using
realizations of the individual differential operators and acoustic jet map.
The two angle derivative identities are required only for the profile
coefficients through degree `N`. -/
theorem trialTaylorCoeff_graphTrialResidual_polynomial_eq_residualCoeff_of_profile_angles
    (T : TrialFormalData A J) (ev : ℝ → ST → A →ₐ[ℚ] ℝ)
    (p : ℕ) (δ : ℝ) (f U : ℕ → A) (ψ : Point → ℝ) (θ : ℝ) (z : ST)
    {n N : ℕ} (hn : n ≤ N)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) ψ (z, H) ∧
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (z, H) ≠ 0 ∧
      0 < graphTrialMassSq δ ψ (z, H))
    (hAngle : ∀ m ≤ N, ∀ t x,
      HasDerivAt (fun η ↦ ev η x (U m)) (ev t x (T.angle (U m))) t ∧
      HasDerivAt (fun η ↦ ev η x (T.angle (U m))) (ev t x (T.angle (T.angle (U m)))) t)
    (hU : ∀ m ≤ N, ContDiffAt ℝ (n + 1 + 1 : ℕ∞ω) (fun x ↦ ev θ x (U m)) z)
    (hUθ : ∀ m ≤ N, ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun x ↦ ev θ x (T.angle (U m))) z)
    (u : ℕ → ST → ℝ)
    (hGraph : ψ = fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z)
    (jet : J →+ Jet)
    (hBase : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ ψ (z, 0) = 0)
    (hJet : ∀ m, 0 < m → m ≤ n →
      trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection m (u m) z =
        jet (T.acousticJet (trialShiftedTime T.slowTime T.decay m) (f m)))
    (hLinear : ∀ j : J,
      graphTrialAcousticTaylorSeries (2 / ((p : ℝ) - 1)) δ (u 0) z 1 (fun _ ↦ jet j) =
        ev θ z (T.acousticLinear j))
    (hTaylor : ∀ k, 2 ≤ k → k ≤ n → ∀ d : Fin k → J,
      graphTrialAcousticTaylorSeries (2 / ((p : ℝ) - 1)) δ (u 0) z k (fun i ↦ jet (d i)) =
        ev θ z (T.acousticTaylor k d))
    (hDrift : ∀ k m, k + m < n →
      ev θ z (T.drift k m (fun i ↦ f (i.val + 1)) (T.angle (U m))) =
        ∑ i : Fin 4, trialTaylorCoeff (fun H ↦ graphTrialLiftedDriftCoeff δ
          (fun w ↦ ∑ m ∈ range (k + 1), w.2 ^ m * u m w.1) i (z, H)) k *
          trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i)
            m (fun x ↦ ev θ x (T.angle (U m))) z)
    (hWave : ∀ k m, k + m + 2 ≤ n →
      let C := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs (2 / ((p : ℝ) - 1)) δ ψ) k
      let D := fun i ↦ trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) m
      let u := fun x ↦ ev θ x (U m)
      ev θ z (T.slowWave k m (fun i ↦ f (i.val + 1)) (U m)) =
        (∑ i, ∑ j, C.principal z i j * D i (D j u) z) +
          (∑ i, C.first z i * D i u z) + C.zeroth z * u z) :
    trialTaylorCoeff (fun H ↦ graphTrialResidual p δ ψ
      (trialProfilePolynomial N (fun m t x ↦ ev t x (U m))) θ (z, H)) n =
      ev θ z (T.residualCoeff p f U n) := by
  let v := fun m t x ↦ ev t x (U m)
  let v₁ := fun m t x ↦ ev t x (T.angle (U m))
  let v₂ := fun m t x ↦ ev t x (T.angle (T.angle (U m)))
  let V := trialProfilePolynomial N v
  let V₁ := trialProfilePolynomial N v₁
  let V₂ := trialProfilePolynomial N v₂
  have hθ (t : ℝ) (w : Point) : deriv (fun η ↦ V η w) t = V₁ t w := by
    rw [deriv_trialProfilePolynomial N v t w (fun m hm ↦ (hAngle m hm t w.1).1.differentiableAt)]
    unfold V₁ trialProfilePolynomial
    apply Finset.sum_congr rfl
    intro m hm
    exact congrArg (fun a : ℝ ↦ w.2 ^ m * a) (hAngle m (mem_range_succ_iff.mp hm) t w.1).1.deriv
  have hθθ (w : Point) : deriv (fun t ↦ deriv (fun η ↦ V η w) t) θ = V₂ θ w := by
    simp_rw [hθ]
    rw [deriv_trialProfilePolynomial N v₁ θ w
      (fun m hm ↦ (hAngle m hm θ w.1).2.differentiableAt)]
    unfold V₂ trialProfilePolynomial
    apply Finset.sum_congr rfl
    intro m hm
    exact congrArg (fun a : ℝ ↦ w.2 ^ m * a) (hAngle m (mem_range_succ_iff.mp hm) θ w.1).2.deriv
  have hpoly {l : ℕ∞ω} (u : ℕ → ST → ℝ)
      (hu : ∀ m ≤ N, ContDiffAt ℝ l (u m) z) (H : ℝ) :
      ContDiffAt ℝ l (fun w : Point ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1) (z, H) :=
    contDiffAt_trialPolynomial_finite N u hu
  have he := mem_of_mem_nhds hNear
  have hslice : ContDiffAt ℝ n (fun H : ℝ ↦ (z, H)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hDriftSmooth (i : Fin 4) :=
    (contDiffAt_graphTrialLiftedDriftCoeff_finite
      (he.1.of_le (le_self_add.trans le_self_add)) he.2.1 he.2.2.ne' i).comp 0 hslice
  have hWave₂ (i j : Fin 4) :=
    (contDiffAt_graphTrialSlowWaveCoeffs_principal_finite (α := 2 / ((p : ℝ) - 1))
      (he.1.of_le (le_self_add.trans le_self_add)) he.2.1 he.2.2.ne' i j).comp 0 hslice
  have hWave₁ (i : Fin 4) :=
    (contDiffAt_graphTrialSlowWaveCoeffs_first_finite (α := 2 / ((p : ℝ) - 1))
      (he.1.of_le le_self_add) he.2.1 he.2.2.ne' i).comp 0 hslice
  have hWave₀ :=
    (contDiffAt_graphTrialSlowWaveCoeffs_zeroth_finite (α := 2 / ((p : ℝ) - 1))
      he.1 he.2.1 he.2.2.ne').comp 0 hslice
  apply trialTaylorCoeff_graphTrialResidual_eq_residualCoeff T (ev θ z) p δ f U ψ V θ z n
    he.1 he.2.1 he.2.2 (hpoly _ hU 0)
  · simp_rw [hθ]
    exact hpoly _ hUθ 0
  · simp_rw [hθθ]
    change ContDiffAt ℝ n (fun H : ℝ ↦ ∑ m ∈ range (N + 1),
      H ^ m * ev θ z (T.angle (T.angle (U m)))) 0
    exact ContDiffAt.sum fun m _ ↦ (contDiffAt_id.pow m).mul contDiffAt_const
  · intro j hj
    exact trialTaylorCoeff_polynomial N j (fun m ↦ ev θ z (U m)) (hj.trans hn)
  · intro j hj
    simp_rw [hθ]
    exact trialTaylorCoeff_polynomial N j (fun m ↦ ev θ z (T.angle (U m))) (hj.trans hn)
  · simp_rw [hθθ]
    exact trialTaylorCoeff_polynomial N n (fun m ↦ ev θ z (T.angle (T.angle (U m)))) hn
  · intro j hj
    rw [hGraph]
    exact trialTaylorCoeff_graphTrialAcoustic_eq_acousticCoeff T (ev θ z) jet
      (2 / ((p : ℝ) - 1)) δ f u z (hj.le.trans hn) hu
      (by rw [← hGraph]; exact hNear.mono fun _ h ↦ ⟨h.2.1, h.2.2.ne'⟩)
      (by rwa [← hGraph]) (fun m hp hm ↦ hJet m hp (hm.trans hj.le)) hLinear
      (fun k h₂ hk ↦ hTaylor k h₂ (hk.trans hj.le))
  · intro j hj
    simp_rw [hθ]
    change trialTaylorCoeff (fun H ↦ graphTrialLiftedDrift δ ψ
      (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * ev θ w.1 (T.angle (U m))) (z, H)) j = _
    rw [trialTaylorCoeff_graphTrialLiftedDrift_polynomial δ ψ _ z
      (hj.le.trans hn) (fun m hm ↦ (hUθ m hm).differentiableAt (by simp))
      (fun i ↦ (hDriftSmooth i).of_le (by exact_mod_cast hj.le))]
    rw [TrialFormalData.trialSlowCoeff, map_sum]
    apply sum_congr rfl
    intro k hk
    have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [hDrift k (j - k) (by omega)]
    apply sum_congr rfl
    intro i _
    congr 1
    rw [hGraph]
    exact trialTaylorCoeff_graphTrialLiftedDriftCoeff_prefix δ u z i le_rfl
      (hk'.trans (hj.le.trans hn)) hu (by rw [← hGraph]; exact he.2.1) (by
        rw [← hGraph]
        exact he.2.2.ne')
  · intro j hj
    have hj' : j ≤ n := by omega
    have hU₂ (m : ℕ) (hm : m ≤ N) : ContDiffAt ℝ 2 (fun x ↦ ev θ x (U m)) z :=
      (hU m hm).of_le (by exact_mod_cast (show 2 ≤ n + 1 + 1 by omega))
    have hNear' : ∀ᶠ H : ℝ in 𝓝 0,
        ContDiffAt ℝ 3 ψ (z, H) ∧
        1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (z, H) ≠ 0 ∧
        0 < graphTrialMassSq δ ψ (z, H) ∧ ContDiffAt ℝ 2 (V θ) (z, H) :=
      hNear.mono fun H h ↦ ⟨h.1.of_le (by exact_mod_cast
        (show 3 ≤ n + 1 + 1 + 1 by omega)), h.2.1, h.2.2, hpoly _ hU₂ H⟩
    change trialTaylorCoeff (fun H ↦ graphTrialSlowWave (2 / ((p : ℝ) - 1)) δ ψ
      (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * ev θ w.1 (U m)) (z, H)) j = _
    rw [trialTaylorCoeff_graphTrialSlowWave_polynomial _ δ ψ _ z
      (hj'.trans hn) hU₂ hNear'
      (fun i j ↦ (hWave₂ i j).of_le (by exact_mod_cast hj'))
      (fun i ↦ (hWave₁ i).of_le (by exact_mod_cast hj'))
      (hWave₀.of_le (by exact_mod_cast hj'))]
    rw [TrialFormalData.trialSlowCoeff, map_sum]
    apply sum_congr rfl
    intro k hk
    have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact (hWave k (j - k) (by omega)).symm

/-- Match the polynomial trial residual when evaluation realizes the angle
derivative on the entire formal algebra. -/
theorem trialTaylorCoeff_graphTrialResidual_polynomial_eq_residualCoeff
    (T : TrialFormalData A J) (ev : ℝ → ST → A →ₐ[ℚ] ℝ)
    (p : ℕ) (δ : ℝ) (f U : ℕ → A) (ψ : Point → ℝ) (θ : ℝ) (z : ST)
    {n N : ℕ} (hn : n ≤ N)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) ψ (z, H) ∧
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (z, H) ≠ 0 ∧
      0 < graphTrialMassSq δ ψ (z, H))
    (hAngle : ∀ (a : A) t x,
      HasDerivAt (fun η ↦ ev η x a) (ev t x (T.angle a)) t)
    (hU : ∀ m ≤ N, ContDiffAt ℝ (n + 1 + 1 : ℕ∞ω) (fun x ↦ ev θ x (U m)) z)
    (hUθ : ∀ m ≤ N, ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun x ↦ ev θ x (T.angle (U m))) z)
    (u : ℕ → ST → ℝ)
    (hGraph : ψ = fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z)
    (jet : J →+ Jet)
    (hBase : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ ψ (z, 0) = 0)
    (hJet : ∀ m, 0 < m → m ≤ n →
      trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection m (u m) z =
        jet (T.acousticJet (trialShiftedTime T.slowTime T.decay m) (f m)))
    (hLinear : ∀ j : J,
      graphTrialAcousticTaylorSeries (2 / ((p : ℝ) - 1)) δ (u 0) z 1 (fun _ ↦ jet j) =
        ev θ z (T.acousticLinear j))
    (hTaylor : ∀ k, 2 ≤ k → k ≤ n → ∀ d : Fin k → J,
      graphTrialAcousticTaylorSeries (2 / ((p : ℝ) - 1)) δ (u 0) z k (fun i ↦ jet (d i)) =
        ev θ z (T.acousticTaylor k d))
    (hDrift : ∀ k m, k + m < n →
      ev θ z (T.drift k m (fun i ↦ f (i.val + 1)) (T.angle (U m))) =
        ∑ i : Fin 4, trialTaylorCoeff (fun H ↦ graphTrialLiftedDriftCoeff δ
          (fun w ↦ ∑ m ∈ range (k + 1), w.2 ^ m * u m w.1) i (z, H)) k *
          trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i)
            m (fun x ↦ ev θ x (T.angle (U m))) z)
    (hWave : ∀ k m, k + m + 2 ≤ n →
      let C := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs (2 / ((p : ℝ) - 1)) δ ψ) k
      let D := fun i ↦ trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) m
      let u := fun x ↦ ev θ x (U m)
      ev θ z (T.slowWave k m (fun i ↦ f (i.val + 1)) (U m)) =
        (∑ i, ∑ j, C.principal z i j * D i (D j u) z) +
          (∑ i, C.first z i * D i u z) + C.zeroth z * u z) :
    trialTaylorCoeff (fun H ↦ graphTrialResidual p δ ψ
      (trialProfilePolynomial N (fun m t x ↦ ev t x (U m))) θ (z, H)) n =
      ev θ z (T.residualCoeff p f U n) :=
  trialTaylorCoeff_graphTrialResidual_polynomial_eq_residualCoeff_of_profile_angles
    T ev p δ f U ψ θ z hn hNear (fun m _ t x ↦ ⟨hAngle (U m) t x, hAngle (T.angle (U m)) t x⟩)
    hU hUθ u hGraph hu jet hBase hJet hLinear hTaylor hDrift hWave

/-- The recursive oscillator corrections cancel the Taylor coefficients of
the polynomial trial residual through the prescribed degree, when the
graph operators realize the formal operator data and the two angle identities
hold for the profile coefficients through degree `N`. -/
theorem trialTaylorCoeff_graphTrialResidual_polynomial_eq_zero_of_corrections_of_profile_angles
    (T : TrialFormalData A J) (ev : ℝ → ST → A →ₐ[ℚ] ℝ)
    (p : ℕ) (δ : ℝ) (f U : ℕ → A) (ψ : Point → ℝ) (θ : ℝ) (z : ST)
    (N : ℕ)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      ContDiffAt ℝ (N + 1 + 1 + 1 : ℕ∞ω) ψ (z, H) ∧
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (z, H) ≠ 0 ∧
      0 < graphTrialMassSq δ ψ (z, H))
    (hAngle : ∀ m ≤ N, ∀ t x,
      HasDerivAt (fun η ↦ ev η x (U m)) (ev t x (T.angle (U m))) t ∧
      HasDerivAt (fun η ↦ ev η x (T.angle (U m))) (ev t x (T.angle (T.angle (U m)))) t)
    (hU : ∀ m ≤ N, ContDiffAt ℝ (N + 1 + 1 : ℕ∞ω) (fun x ↦ ev θ x (U m)) z)
    (hUθ : ∀ m ≤ N, ContDiffAt ℝ (N + 1 : ℕ∞ω) (fun x ↦ ev θ x (T.angle (U m))) z)
    (u : ℕ → ST → ℝ)
    (hGraph : ψ = fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z)
    (jet : J →+ Jet)
    (hBase : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ ψ (z, 0) = 0)
    (hJet : ∀ m, 0 < m → m ≤ N →
      trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection m (u m) z =
        jet (T.acousticJet (trialShiftedTime T.slowTime T.decay m) (f m)))
    (hLinear : ∀ j : J,
      graphTrialAcousticTaylorSeries (2 / ((p : ℝ) - 1)) δ (u 0) z 1 (fun _ ↦ jet j) =
        ev θ z (T.acousticLinear j))
    (hTaylor : ∀ k, 2 ≤ k → k ≤ N → ∀ d : Fin k → J,
      graphTrialAcousticTaylorSeries (2 / ((p : ℝ) - 1)) δ (u 0) z k (fun i ↦ jet (d i)) =
        ev θ z (T.acousticTaylor k d))
    (hDrift : ∀ k m, k + m < N →
      ev θ z (T.drift k m (fun i ↦ f (i.val + 1)) (T.angle (U m))) =
        ∑ i : Fin 4, trialTaylorCoeff (fun H ↦ graphTrialLiftedDriftCoeff δ
          (fun w ↦ ∑ m ∈ range (k + 1), w.2 ^ m * u m w.1) i (z, H)) k *
          trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i)
            m (fun x ↦ ev θ x (T.angle (U m))) z)
    (hWave : ∀ k m, k + m + 2 ≤ N →
      let C := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs (2 / ((p : ℝ) - 1)) δ ψ) k
      let D := fun i ↦ trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) m
      let u := fun x ↦ ev θ x (U m)
      ev θ z (T.slowWave k m (fun i ↦ f (i.val + 1)) (U m)) =
        (∑ i, ∑ j, C.principal z i j * D i (D j u) z) +
          (∑ i, C.first z i * D i u z) + C.zeroth z * u z)
    (hOsc : T.angle (T.angle (U 0)) + U 0 ^ p = 0)
    (hFirst : U 1 = 0)
    (hLeadingDrift : ∀ k (b : Fin k → A), T.drift k 0 b (T.angle (U 0)) = 0)
    (hCorrection : ∀ m, 2 ≤ m → m ≤ N →
      T.angleLinearization p (U 0) (U m) =
        -(T.angle (U 0) * T.shiftedAcoustic (m - 1) (f (m - 1)) +
          T.lowerResidualCoeff p f U m)) :
    ∀ n ≤ N, trialTaylorCoeff (fun H ↦ graphTrialResidual p δ ψ
      (trialProfilePolynomial N (fun m t x ↦ ev t x (U m))) θ (z, H)) n = 0 := by
  intro n hn
  have hn' : (n : ℕ∞ω) ≤ (N : ℕ∞ω) := by exact_mod_cast hn
  rw [trialTaylorCoeff_graphTrialResidual_polynomial_eq_residualCoeff_of_profile_angles
    T ev p δ f U ψ θ z hn
    (hNear.mono fun _ h ↦ ⟨h.1.of_le (by gcongr), h.2.1, h.2.2⟩) hAngle
    (fun m hm ↦ (hU m hm).of_le (by gcongr))
    (fun m hm ↦ (hUθ m hm).of_le (by gcongr)) u hGraph hu jet hBase
    (fun m hm hb ↦ hJet m hm (hb.trans hn)) hLinear
    (fun k hk hb ↦ hTaylor k hk (hb.trans hn))
    (fun k m h ↦ hDrift k m (h.trans_le hn))
    (fun k m h ↦ hWave k m (h.trans hn)),
    T.residualCoeff_eq_zero_of_corrections p N f U hOsc hFirst hLeadingDrift hCorrection n hn,
    map_zero]

/-- Cancel the polynomial trial residual coefficients when evaluation realizes
the angle derivative on the entire formal algebra. -/
theorem trialTaylorCoeff_graphTrialResidual_polynomial_eq_zero_of_corrections
    (T : TrialFormalData A J) (ev : ℝ → ST → A →ₐ[ℚ] ℝ)
    (p : ℕ) (δ : ℝ) (f U : ℕ → A) (ψ : Point → ℝ) (θ : ℝ) (z : ST)
    (N : ℕ)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      ContDiffAt ℝ (N + 1 + 1 + 1 : ℕ∞ω) ψ (z, H) ∧
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) ψ (z, H) ≠ 0 ∧
      0 < graphTrialMassSq δ ψ (z, H))
    (hAngle : ∀ (a : A) t x,
      HasDerivAt (fun η ↦ ev η x a) (ev t x (T.angle a)) t)
    (hU : ∀ m ≤ N, ContDiffAt ℝ (N + 1 + 1 : ℕ∞ω) (fun x ↦ ev θ x (U m)) z)
    (hUθ : ∀ m ≤ N, ContDiffAt ℝ (N + 1 : ℕ∞ω) (fun x ↦ ev θ x (T.angle (U m))) z)
    (u : ℕ → ST → ℝ)
    (hGraph : ψ = fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * u m w.1)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (u m) z)
    (jet : J →+ Jet)
    (hBase : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ ψ (z, 0) = 0)
    (hJet : ∀ m, 0 < m → m ≤ N →
      trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection m (u m) z =
        jet (T.acousticJet (trialShiftedTime T.slowTime T.decay m) (f m)))
    (hLinear : ∀ j : J,
      graphTrialAcousticTaylorSeries (2 / ((p : ℝ) - 1)) δ (u 0) z 1 (fun _ ↦ jet j) =
        ev θ z (T.acousticLinear j))
    (hTaylor : ∀ k, 2 ≤ k → k ≤ N → ∀ d : Fin k → J,
      graphTrialAcousticTaylorSeries (2 / ((p : ℝ) - 1)) δ (u 0) z k (fun i ↦ jet (d i)) =
        ev θ z (T.acousticTaylor k d))
    (hDrift : ∀ k m, k + m < N →
      ev θ z (T.drift k m (fun i ↦ f (i.val + 1)) (T.angle (U m))) =
        ∑ i : Fin 4, trialTaylorCoeff (fun H ↦ graphTrialLiftedDriftCoeff δ
          (fun w ↦ ∑ m ∈ range (k + 1), w.2 ^ m * u m w.1) i (z, H)) k *
          trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i)
            m (fun x ↦ ev θ x (T.angle (U m))) z)
    (hWave : ∀ k m, k + m + 2 ≤ N →
      let C := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs (2 / ((p : ℝ) - 1)) δ ψ) k
      let D := fun i ↦ trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) m
      let u := fun x ↦ ev θ x (U m)
      ev θ z (T.slowWave k m (fun i ↦ f (i.val + 1)) (U m)) =
        (∑ i, ∑ j, C.principal z i j * D i (D j u) z) +
          (∑ i, C.first z i * D i u z) + C.zeroth z * u z)
    (hOsc : T.angle (T.angle (U 0)) + U 0 ^ p = 0)
    (hFirst : U 1 = 0)
    (hLeadingDrift : ∀ k (b : Fin k → A), T.drift k 0 b (T.angle (U 0)) = 0)
    (hCorrection : ∀ m, 2 ≤ m → m ≤ N →
      T.angleLinearization p (U 0) (U m) =
        -(T.angle (U 0) * T.shiftedAcoustic (m - 1) (f (m - 1)) +
          T.lowerResidualCoeff p f U m)) :
    ∀ n ≤ N, trialTaylorCoeff (fun H ↦ graphTrialResidual p δ ψ
      (trialProfilePolynomial N (fun m t x ↦ ev t x (U m))) θ (z, H)) n = 0 :=
  trialTaylorCoeff_graphTrialResidual_polynomial_eq_zero_of_corrections_of_profile_angles
    T ev p δ f U ψ θ z N hNear (fun m _ t x ↦ ⟨hAngle (U m) t x, hAngle (T.angle (U m)) t x⟩)
    hU hUθ u hGraph hu jet hBase hJet hLinear hTaylor hDrift hWave
    hOsc hFirst hLeadingDrift hCorrection

end PolynomialResidual



end NLW
