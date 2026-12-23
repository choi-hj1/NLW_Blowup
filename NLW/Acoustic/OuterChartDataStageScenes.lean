module

public import NLW.Acoustic.OuterChartDataStageUnion
import Mathlib.Tactic.Linarith

/-! # The outgoing data and the transition layers of a sequence of histories

Sections 4.2 and 4.3. For a sequence of histories and for one transition layer for the initial
radius `R₀ = n + 2` for each member `n`, the outgoing data and the graphs of all members form one
family with uniform bounds, after the restriction to small `ε`. The second free trace of the member
`n` depends on its layer and has the factor `ε`; its derivatives are bounded uniformly over the
family for `ε ≤ e n` with suitable numbers `e n`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

universe u

variable {N Λ : ℕ} {ℓ : ℝ} {q J : ℕ} {B : ℕ → ℝ} {c : ℝ}

/-- Scenes for a sequence of histories `A n` with the transition layer `D n` near `R₀ = n + 2` for the member `n`. The
cutoffs of all scenes have common bounds. Near the other initial radii the scene has the layers `layers n`. -/
structure OuterChartStageScenes (A : ℕ → OuterChartStage.{u} N Λ ℓ q B c)
    (D : ∀ n, OuterChartLayer (A n).T J n) where
  scene : ∀ n, OuterChartScene N Λ (A n).T (A n).lam (A n).mean (A n).heat (A n).rest (A n).j (A n).r ℓ
  layers : ∀ n k, OuterChartLayer (A n).T J k
  facts : ∀ n, (scene n).Facts (layers n)
  layer : ∀ n, OuterChartHasLayer (D n) (scene n).X
  cutoffs : OuterChartCutoffs (fun p : Σ n, (A n).P ↦ (A p.1).inner p.2) (fun p ↦ (A p.1).disk p.2)
    fun p ↦ (scene p.1).χ p.2

theorem exists_outerChartStageScenes (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (A : ℕ → OuterChartStage.{u} N Λ ℓ q B c) (D : ∀ n, OuterChartLayer (A n).T J n) :
    Nonempty (OuterChartStageScenes A D) := by
  classical
  obtain ⟨χ, hχ₀, -⟩ := exists_outerChartDiskCutoffs (r := fun p : Σ n, (A n).P ↦ (A p.1).r p.2)
    (fun p ↦ (A p.1).one_le p.2) (a := 3 / 4) (b := 1) (by norm_num) (by norm_num)
  have hχ : OuterChartCutoffs (fun p : Σ n, (A n).P ↦ (A p.1).inner p.2)
      (fun p ↦ (A p.1).disk p.2) χ := by
    have h₁ : (fun p : Σ n, (A n).P ↦ (A p.1).disk p.2) = fun p ↦ outerChartDisk (1 * (A p.1).r p.2) :=
      funext fun p ↦ by
        rw [one_mul]
        exact (A p.1).disk_eq p.2
    rw [h₁]
    exact hχ₀
  let D' (n : ℕ) : ∀ k, OuterChartLayer (A n).T J k := Function.update
    (fun k ↦ (exists_outerChartLayer (A n).T J k one_pos (le_refl (outerChartStart k + 2))).choose) n (D n)
  choose Z hZχ hZ using fun n ↦ (A n).link.exists_scene_of_cutoffs hN hΛ (A n).one_le (A n).disk_eq ℓ
    (D' n) (hχ.reindex (Sigma.mk n))
  have hχZ : (fun p : Σ n, (A n).P ↦ (Z p.1).χ p.2) = χ :=
    funext fun p ↦ congrFun (hZχ p.1) p.2
  refine ⟨⟨Z, D', hZ, fun n ↦ ?_, ?_⟩⟩
  · have h₁ := (hZ n).layer n
    rwa [show D' n n = D n from Function.update_self _ _ _] at h₁
  · rw [hχZ]
    exact hχ

namespace OuterChartStageScenes

variable {A : ℕ → OuterChartStage.{u} N Λ ℓ q B c} {D : ∀ n, OuterChartLayer (A n).T J n}
  (U : OuterChartStageScenes A D) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hA : ∀ n, (A n).Normal n)

/-- The function `C₂` over all charts, which is the function `β` of (4.16). -/
@[expose] noncomputable def matchConstant (p : Σ n, (A n).P) : InwardTraceParameters → ℝ :=
  (A p.1).matchConstant (U.scene p.1).χ (U.scene p.1).f p.2

/-- The index of a chart of scale at most `e n` of the member `n` in the scene of this member. -/
@[expose] def index {e : ℕ → ℝ} (he : ∀ n, e n ≤ (U.scene n).e n)
    (p : Σ n, {i : (A n).P // (A n).scale i ≤ e n}) :
    OuterChartIndexed (U.scene p.1).e (fun i ↦ outerChartScale (A p.1).S ((A p.1).j i)) :=
  ⟨(p.1, p.2.1), p.2.2.trans (he p.1)⟩

include hN hΛ hA

theorem first_bounded : OuterChartSlabBounded (fun p : Σ n, (A n).P ↦ (A p.1).disk p.2)
    fun p ↦ (U.scene p.1).f p.2 :=
  OuterChartStage.first_bounded hN hΛ hA (f := fun n ↦ (U.scene n).f) fun n ↦
    (U.facts n).arrival.first_eq

theorem matchConstant_bounded :
    OuterChartSlabBounded (fun p : Σ n, (A n).P ↦ (A p.1).disk p.2) U.matchConstant := by
  have hft (n : ℕ) (i : (A n).P) (z : InwardTraceParameters) (hz : z ∈ outerChartSlab ((A n).disk i))
      (k : Fin 2) : (U.scene n).f i (z + (outerChartTurn k).2) = (U.scene n).f i z :=
    (U.facts n).arrival.first_turn i z hz k
  exact OuterChartStage.matchConstant_sigma (f := fun n ↦ (U.scene n).f)
    (χ := fun p ↦ (U.scene p.1).χ p.2) hN hΛ hA U.cutoffs (U.first_bounded hN hΛ hA) hft

/-- There are positive numbers `e n`, at most the thresholds of the scenes, such that the outgoing data of all
charts of scale at most `e n` of the members `n` satisfy the uniform input bounds. -/
theorem exists_input : ∃ (e : ℕ → ℝ) (he : ∀ n, e n ≤ (U.scene n).e n), (∀ n, 0 < e n) ∧
    OuterChartInputBounds (fun p : Σ n, {i : (A n).P // (A n).scale i ≤ e n} ↦ (A p.1).scale p.2.1)
      fun p ↦ (U.scene p.1).input (U.index he p) := by
  choose hs Bd hBd hd using fun n ↦ (U.facts n).arrival.second_decay hN hΛ
    ((U.facts n).transition.reindex (A n).j) ℓ n
  obtain ⟨e₀, he₀, hS⟩ := exists_outerChartDiagonal Bd hBd
  let e : ℕ → ℝ := fun n ↦ min (e₀ n) ((U.scene n).e n)
  have he (n : ℕ) : e n ≤ (U.scene n).e n := min_le_right _ _
  refine ⟨e, he, fun n ↦ lt_min (he₀ n).1 ((U.scene n).e_pos n), ?_⟩
  let ν : (Σ n, {i : (A n).P // (A n).scale i ≤ e n}) → Σ n, (A n).P := fun p ↦ ⟨p.1, p.2.1⟩
  have hle (p : Σ n, {i : (A n).P // (A n).scale i ≤ e n}) :
      (A p.1).scale p.2.1 ≤ (U.scene p.1).X.threshold p.1 :=
    (U.index he p).2.trans ((U.scene p.1).e_le p.1)
  have hfirst := (outerChartFirstValue_traces (f := fun p : Σ n, (A n).P ↦ (U.scene p.1).f p.2) U.cutoffs
    (fun p ↦ (A p.1).isOpen_disk p.2) (U.first_bounded hN hΛ hA)
      (fun p ↦ (U.facts p.1).arrival.first_turn p.2) N Λ fun p ↦ (A p.1).scale p.2).reindex ν
  refine OuterChartStage.matched_sigma (f := fun n ↦ (U.scene n).f) hA U.cutoffs (U.first_bounded hN hΛ hA) ν
    (a := fun p ↦ outerChartFullCoeff N Λ (A p.1).scale (fun i ↦ (A p.1).lam ((A p.1).j i)) (A p.1).inner
      (U.scene p.1).χ (fun i ↦ (A p.1).heat ((A p.1).j i)) (A p.1).entry (U.scene p.1).f ℓ
        ((U.scene p.1).X.reindex (A p.1).j) (U.index he p)) fun b ↦ match b with
      | true => outerChartTraces_zero _ _ _
      | false => outerChartCombined_traces hfirst (fun p k ↦ hs p.1 p.2.1 (hle p) k) fun i d ↦ ?_
  obtain ⟨M, hM, hMb⟩ := hS i d
  refine ⟨M, hM, fun p k y ↦ ?_⟩
  have hε := (A p.1).scale_mem p.2.1
  have h₁ := hd p.1 p.2.1 (hle p) i d k y
  have h₂ := hMb p.1 ((A p.1).scale p.2.1) hε.1.le (p.2.2.trans (min_le_left _ _))
  have h₃ : |(A p.1).scale (U.index he p).1.2| = (A p.1).scale p.2.1 := abs_of_pos hε.1
  rw [h₃]
  refine (mul_le_mul_of_nonneg_left h₁ hε.1.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (outerChartLabelWeight_nonneg k)

omit hN hΛ in
/-- The graphs of all charts satisfy the uniform bounds for the graphs. -/
theorem shift_bounds {e : ℕ → ℝ} (he : ∀ n, e n ≤ (U.scene n).e n) : OuterChartShiftBounds N Λ
    (fun p : Σ n, {i : (A n).P // (A n).scale i ≤ e n} ↦ (A p.1).scale p.2.1)
      (fun p ↦ (A p.1).scale p.2.1 ^ 2) (fun p ↦ (U.scene p.1).input (U.index he p))
        fun p ↦ (U.scene p.1).shift (U.index he p) where
  clamp p := (U.facts p.1).shift.clamp (U.index he p)
  const := ⟨B 0, fun p ↦ (A p.1).bounds.shift⟩
  H k := by
    have hc := OuterChartStage.correction_sigma hA
    have hdo (p : Σ n, (A n).P) := (A p.1).isOpen_disk p.2
    let ν : (Σ n, {i : (A n).P // (A n).scale i ≤ e n}) → Σ n, (A n).P := fun p ↦ ⟨p.1, p.2.1⟩
    refine outerBounded_of_slow (fun p ↦ ?_) (fun p ↦ U.cutoffs.contDiff_cut hdo (ν p) ((hc 0).1 (ν p)))
      (fun k ↦ (U.cutoffs.cut_bounded hdo hc k).imp fun _ h p ↦ h (ν p)) k
    have hε := (A p.1).scale_mem p.2.1
    rw [abs_of_pos hε.1]
    exact hε.2
  periodic p := (U.facts p.1).shift.periodic (U.index he p)
  top p := (U.facts p.1).shift.top (U.index he p)

/-- One constant for the functions `C₂` over all charts, and one for the comparison functions of all charts: the
derivatives of the extended coefficients `Γ` of the orders `1` to `m + 1` and those of the cut functions `C₂` through
order `m`. The extension uses the lower bound `c` and cutoffs `χ₂` with values one on a smaller disk. -/
theorem exists_comparison {Y₂ : (Σ n, (A n).P) → Set (ℝ × ℝ)} {χ₂ : (Σ n, (A n).P) → ℝ × ℝ → ℝ}
    (hχ₂ : OuterChartCutoffs Y₂ (fun p ↦ (A p.1).inner p.2) χ₂) (m : ℕ) : ∃ C₂ Dm : ℝ, 0 ≤ C₂ ∧ 1 ≤ Dm ∧
      (∀ p, ∀ z ∈ outerChartSlab ((A p.1).disk p.2), |U.matchConstant p z| ≤ C₂) ∧
      (∀ p k, 1 ≤ k → k ≤ m + 1 → ∀ z, ‖iteratedFDeriv ℝ k
        (outerChartExtendedDensity c χ₂ (fun p ↦ (A p.1).density p.2) p) z‖ ≤ Dm) ∧
      ∀ p, ∀ k ≤ m, ∀ z, ‖iteratedFDeriv ℝ k (outerChartCut (χ₂ p) (U.matchConstant p)) z‖ ≤ Dm := by
  have hop (p : Σ n, (A n).P) := (A p.1).isOpen_inner p.2
  have hCc := U.matchConstant_bounded hN hΛ hA
  obtain ⟨C₂, hC₂, hCb⟩ := (hCc 0).bound
  obtain ⟨D₁, hD₁, hD₁b⟩ := outerChart_finite_orders (m + 1) fun k hk ↦
    (OuterChartStage.density_sigma hA).extended_jets hχ₂ hop k hk
  choose D₂ hD₂ using hχ₂.cut_bounded hop fun k ↦ (hCc k).mono_set
    (fun p _ hz ↦ (A p.1).inner_subset p.2 hz) fun p _ hz ↦ (A p.1).inner_subset p.2 hz
  have hS₂ : 0 ≤ ∑ k ∈ Finset.range (m + 1), |D₂ k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C₂, 1 + D₁ + ∑ k ∈ Finset.range (m + 1), |D₂ k|, hC₂, by linarith, hCb,
    fun p k h₁ hk z ↦ (hD₁b k h₁ hk p z).trans (by linarith), fun p k hk z ↦ ?_⟩
  have h₁ := Finset.single_le_sum (f := fun k ↦ |D₂ k|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  linarith [hD₂ k p z, le_abs_self (D₂ k)]

end OuterChartStageScenes

end NLW
