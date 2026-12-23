module

public import NLW.Acoustic.OuterChartDataStageFirst
public import NLW.Acoustic.OuterChartDataMatch
public import NLW.Acoustic.OuterChartDataCollar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outgoing data of a sequence of histories as one family

Section 4.4. For a sequence of histories with the same bounds of the traces, restricted to small
`ε`, all quantities which enter the constants of the outgoing problem are bounded uniformly over the
family of all charts: the heat trace, the coefficient `Γ`, the correction `B₁`, the function `β` of
(4.16), and the outgoing data with given free traces.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

universe u

variable {N Λ : ℕ} {ℓ : ℝ} {q : ℕ} {B : ℕ → ℝ} {c : ℝ}

namespace OuterChartStage

/-- The disk of radius `3 r / 4` in a chart. -/
@[expose] noncomputable def inner (A : OuterChartStage.{u} N Λ ℓ q B c) : A.P → Set (ℝ × ℝ) :=
  outerChartInner (3 / 4) A.r

/-- The coefficient `Γ` over the charts. -/
@[expose] def density (A : OuterChartStage.{u} N Λ ℓ q B c) (i : A.P) : ℝ × ℝ → ℝ :=
  outerChartSeedDensity A.T (A.j i)

/-- The outgoing data with the first free trace only, for cutoffs `χ` and a function `f`. -/
@[expose] noncomputable def firstInput (A : OuterChartStage.{u} N Λ ℓ q B c) (χ : A.P → ℝ × ℝ → ℝ)
    (f : A.P → InwardTraceParameters → ℝ) : A.P → OuterChartInput :=
  outerChartFirstInput N Λ A.scale (fun i ↦ A.lam (A.j i)) A.inner χ (fun i ↦ A.heat (A.j i)) A.entry f ℓ
    fun _ _ ↦ 0

/-- The function `β` of (4.16) for cutoffs `χ` and a function `f`. -/
@[expose] noncomputable def matchConstant (A : OuterChartStage.{u} N Λ ℓ q B c) (χ : A.P → ℝ × ℝ → ℝ)
    (f : A.P → InwardTraceParameters → ℝ) : A.P → InwardTraceParameters → ℝ :=
  outerChartMatchConstant N Λ A.scale A.entry (A.firstInput χ f)
    (fun i ↦ outerChartSeedShape A.T (A.j i)) A.T.shift

theorem isOpen_inner (A : OuterChartStage.{u} N Λ ℓ q B c) (i : A.P) : IsOpen (A.inner i) :=
  isOpen_outerChartDisk _

theorem inner_subset (A : OuterChartStage.{u} N Λ ℓ q B c) (i : A.P) : A.inner i ⊆ A.disk i := by
  have h₀ : 0 ≤ A.r i := zero_le_one.trans (A.one_le i)
  have h₁ := A.disk_eq i
  unfold disk
  rw [h₁]
  exact outerChartDisk_subset (mul_nonneg (by norm_num) h₀) (mul_le_of_le_one_left h₀ (by norm_num))

variable {A : ℕ → OuterChartStage.{u} N Λ ℓ q B c}

/-- The heat traces of a sequence of histories as one family. -/
theorem heat_sigma (hA : ∀ n, (A n).Normal n) : OuterChartHeat (fun p : Σ n, (A n).P ↦ (A p.1).scale p.2)
    (fun p ↦ (A p.1).disk p.2) (fun p ↦ (A p.1).mean ((A p.1).j p.2))
      fun p ↦ (A p.1).heat ((A p.1).j p.2) where
  mean p := (A p.1).link.heat_trace.mean _
  bounded m := OuterChartJetBounded.sigma (V := fun n i ↦ (A n).disk i) (K := fun n i ↦ (A n).disk i)
    (g := fun n i ↦ (A n).heat ((A n).j i)) (fun n ↦ ((A n).link.heat_trace.bounded m).reindex (A n).j)
      (hC := fun n hn i z hz l hl ↦ (hA n).heat m hn i z hz l hl)
  laplacian p := (A p.1).link.heat_trace.laplacian _

/-- The coefficients `Γ` of a sequence of histories as one family, between `c` and the larger one of `c` and `B 0`. -/
theorem density_sigma (hA : ∀ n, (A n).Normal n) : OuterChartDensity
    (fun p : Σ n, (A n).P ↦ (A p.1).inner p.2) (fun p ↦ (A p.1).density p.2) c (max c (B 0)) := by
  have hslice := slice_bounded (fun n ↦ ⟨(A n).T.gap_prop.cls, (A n).T.gap_global⟩) fun n ↦ (hA n).gap
  have hm (p : Σ n, (A n).P) (y : ℝ × ℝ) (hy : y ∈ (A p.1).disk p.2) :
      (((0, y), 0) : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) ∈ (A p.1).S.dom ((A p.1).j p.2) :=
    outerChartNear_mem_dom (x := (0, (y, 0))) (A p.1).T ⟨⟨by norm_num, by norm_num⟩, hy⟩
  refine ⟨?_, fun m ↦ ?_, fun p y hy ↦ ⟨(hA p.1).gap_ge p.2 _ (hm p y ((A p.1).inner_subset _ hy)), ?_⟩⟩
  · exact (A 0).bounds.pos
  · have h₁ := (hslice m).comp_slope (V := fun p : Σ n, (A n).P ↦ (A p.1).disk p.2)
      (K := fun p ↦ (A p.1).disk p.2) (OuterChartJetSlope.linear (fun _ ↦
        ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)) fun _ ↦ le_rfl)
      (fun p ↦ isOpen_outerChartSlab ((A p.1).isOpen_disk p.2)) (fun _ ↦ subset_rfl)
        (fun p ↦ (A p.1).isOpen_disk p.2) (fun _ ↦ subset_rfl) (fun _ _ hy ↦ hy) fun _ _ hy ↦ hy
    exact h₁.mono_set (fun p ↦ (A p.1).inner_subset p.2) fun p ↦ (A p.1).inner_subset p.2
  · have h₁ := (hA p.1).gap 0 (Nat.zero_le _) p.2 _ (hm p y ((A p.1).inner_subset _ hy)) 0 le_rfl
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₁
    exact ((le_abs_self _).trans h₁).trans (le_max_right _ _)

/-- The corrections `B₁` of a sequence of histories as one family. -/
theorem correction_sigma (hA : ∀ n, (A n).Normal n) :
    OuterChartSlabBounded (fun p : Σ n, (A n).P ↦ (A p.1).disk p.2)
      fun p ↦ outerChartSeedCorrection (A p.1).T ((A p.1).j p.2) :=
  slice_bounded (fun n ↦ (A n).T.correction_good) fun n ↦ (hA n).correction

variable {χ : (Σ n, (A n).P) → ℝ × ℝ → ℝ} {f : ∀ n, (A n).P → InwardTraceParameters → ℝ}

/-- Outgoing data for a family of charts of a sequence of histories: for free traces with uniform bounds the data
satisfy the uniform bounds. -/
theorem matched_sigma (hA : ∀ n, (A n).Normal n)
    (hχ : OuterChartCutoffs (fun p : Σ n, (A n).P ↦ (A p.1).inner p.2) (fun p ↦ (A p.1).disk p.2) χ)
    (hf : OuterChartSlabBounded (fun p : Σ n, (A n).P ↦ (A p.1).disk p.2) fun p ↦ f p.1 p.2)
    {P' : Type*} (ν : P' → Σ n, (A n).P) {a : P' → Bool → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (ht : ∀ b, OuterChartTraces fun i ↦ a i b) :
    OuterChartInputBounds (fun i ↦ (A (ν i).1).scale (ν i).2) (outerChartMatched
      (fun i ↦ (A (ν i).1).scale (ν i).2) (fun i ↦ (A (ν i).1).lam ((A (ν i).1).j (ν i).2))
        (fun i ↦ (A (ν i).1).inner (ν i).2) (fun i ↦ χ (ν i))
          (fun i ↦ (A (ν i).1).mean ((A (ν i).1).j (ν i).2))
            (fun i ↦ (A (ν i).1).heat ((A (ν i).1).j (ν i).2)) (fun i ↦ f (ν i).1 (ν i).2) ℓ a) :=
  outerChartMatched_bounds (fun i ↦ (A (ν i).1).scale_mem _) ((envelopes_sigma A).reindex ν)
    (fun i ↦ (A (ν i).1).isOpen_inner _) (fun i ↦ (A (ν i).1).isOpen_disk _)
      (fun i ↦ (A (ν i).1).inner_subset _) (hχ.reindex ν) ((heat_sigma hA).reindex ν)
        (fun m ↦ (hf m).reindex ν) ℓ ht

/-- The functions `β` of (4.16) of a sequence of histories as one family. -/
theorem matchConstant_sigma (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hA : ∀ n, (A n).Normal n)
    (hχ : OuterChartCutoffs (fun p : Σ n, (A n).P ↦ (A p.1).inner p.2) (fun p ↦ (A p.1).disk p.2) χ)
    (hf : OuterChartSlabBounded (fun p : Σ n, (A n).P ↦ (A p.1).disk p.2) fun p ↦ f p.1 p.2)
    (hft : ∀ n i, ∀ z ∈ outerChartSlab ((A n).disk i), ∀ k, f n i (z + (outerChartTurn k).2) = f n i z) :
    OuterChartSlabBounded (fun p : Σ n, (A n).P ↦ (A p.1).disk p.2)
      fun p ↦ (A p.1).matchConstant (fun i ↦ χ ⟨p.1, i⟩) (f p.1) p.2 := fun m ↦ by
  let ε : (Σ n, (A n).P) → ℝ := fun p ↦ (A p.1).scale p.2
  have hε (p : Σ n, (A n).P) : 0 < ε p ∧ ε p ≤ 1 := (A p.1).scale_mem p.2
  have ho (p : Σ n, (A n).P) := isOpen_outerChartSlab ((A p.1).isOpen_disk p.2)
  have hs (p : Σ n, (A n).P) :
      outerChartSlab ((A p.1).disk p.2) ⊆ outerChartSlab ((A p.1).disk p.2) := subset_rfl
  have hI : OuterChartInputBounds ε fun p ↦ (A p.1).firstInput (fun i ↦ χ ⟨p.1, i⟩) (f p.1) p.2 :=
    matched_sigma hA hχ hf id (a := fun p ↦ outerChartPairCoeff N Λ (A p.1).scale
      (outerChartFirstValue (fun i ↦ χ ⟨p.1, i⟩) (f p.1)) (fun _ _ ↦ 0) p.2) fun b ↦ match b with
        | false => outerChartFirstValue_traces (f := fun p : Σ n, (A n).P ↦ f p.1 p.2) hχ
            (fun p ↦ (A p.1).isOpen_disk p.2) hf (fun p ↦ hft p.1 p.2) N Λ ε
        | true => outerChartTraces_zero _ _ _
  have hz : OuterChartJetSlope m (fun p : Σ n, (A n).P ↦ outerChartSlab ((A p.1).disk p.2))
      (fun p ↦ outerChartSlab ((A p.1).disk p.2)) fun p (z : InwardTraceParameters) ↦
        ((-ε p, z) : OutgoingJetPoint) :=
    (OuterChartJetSlope.const fun p ↦ -ε p).prodMk (OuterChartJetSlope.linear (fun _ ↦
      ContinuousLinearMap.id ℝ InwardTraceParameters) fun _ ↦ le_rfl) ho hs
  have hm (p : Σ n, (A n).P) (z : InwardTraceParameters) :
      ((-ε p, z) : OutgoingJetPoint) ∈ outerChartJetDomain (ε p) := by
    have h₁ := hε p
    constructor <;> dsimp only <;> nlinarith
  have hC := (hI.correction_bounded (n := m) hN hΛ).comp_slope hz
    (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ subset_rfl) ho hs (fun i z _ ↦ hm i z)
      fun i z _ ↦ hm i z
  have h₁ : ∀ _ : (Σ n, (A n).P), |(-1 : ℝ)| ≤ 1 := fun _ ↦ by simp
  have hv := slice_bounded (fun n ↦ (A n).T.value_good) (fun n ↦ (hA n).value) m
  have hq := slice_bounded (fun n ↦ (A n).T.outgoing_good) (fun n ↦ (hA n).outgoing) m
  refine (((hv.add (hq.const_mul ho hs h₁) ho hs).add (OuterChartJetBounded.const
    (c := fun p : Σ n, (A n).P ↦ -(A p.1).T.shift) fun p ↦ by
      rw [abs_neg]
      exact (A p.1).bounds.shift) ho hs).add (hC.const_mul ho hs h₁) ho hs).congr ho hs
        fun p z _ ↦ ?_
  have key (a b s t : ℝ) : a - b - s - t = ((a + -1 * b) + -s) + -1 * t := by ring
  exact key _ _ _ _

end OuterChartStage

end NLW
