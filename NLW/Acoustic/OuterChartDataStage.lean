module

public import NLW.Acoustic.OuterChartDataLayerPotential
public import NLW.Acoustic.OuterChartDataSeedApprox
public import NLW.Acoustic.OuterChartDataSeedControl
public import NLW.Acoustic.OuterChartDataStageBounds
public import NLW.Acoustic.OuterChartDataStageGlue
public import NLW.Acoustic.OuterChartDataReindex
import Mathlib.Tactic.Linarith

/-! # The outgoing problem for one inward history, and sequences of histories

Sections 3.4 and 4.3. An `OuterChartStage` consists of the data of the outgoing problem which come
from one inward history: the traces at `κ = 1` with their link to the outgoing profiles, a family of
large disks, and the bounds `OuterChartStageBounds` with given `B` and `c`. For a sequence of such
data, one for each number `n`, the charts are restricted to small `ε`, depending on `n`, such that
the bounds through order `n` hold on all charts. Then the traces of all members of the sequence form
one family with bounded derivatives of every order.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

universe u

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The data of the outgoing problem which come from one inward history: an atlas `S` of slices, the traces `T` at
`κ = 1` with the angular envelopes, the mean, the heat trace and the term of order `ε³` of the potential, linked to
the outgoing profiles; the angular speed of the atlas; the charts `j i`, which are disks of radius `r i ≥ 1` with
`r²/J²` smaller than every power of `ε`; polynomial growth of the mean; the residual `O(ε^q)` of the inward
potential near `κ = 1`; and the bounds `B` and `c` of the traces. -/
structure OuterChartStage (N Λ : ℕ) (ℓ : ℝ) (q : ℕ) (B : ℕ → ℝ) (c : ℝ) where
  ι : Type u
  K : Type u
  P : Type u
  S : SeedTaperAtlas ι K
  T : SeedTaperTraces S
  lam : K → ℝ × ℝ → ℝ
  mean : K → ℝ × ℝ → ℝ
  heat : K → ℝ × ℝ → ℝ
  rest : K → InwardTraceParameters → ℝ
  j : P → K
  r : P → ℝ
  link : OuterChartSeedLink T N Λ lam mean heat rest
  shear : S.shear = (Λ : ℝ) / ((10 * N : ℕ) : ℝ)
  one_le : ∀ i, 1 ≤ r i
  disk_eq : ∀ i, S.disk (j i) = outerChartDisk (r i)
  flat : OuterChartFlatScale S j r
  growth : OuterChartMeanGrowth (fun i ↦ outerChartScale S (j i)) (fun i ↦ S.disk (j i))
    fun i ↦ mean (j i)
  residual : OuterChartInwardResidual T ℓ q
  bounds : OuterChartStageBounds T lam heat rest B c

variable {N Λ : ℕ} {ℓ : ℝ} {q : ℕ} {B : ℕ → ℝ} {c : ℝ}

namespace OuterChartStage

/-- The scale `ε` of a chart. -/
@[expose] def scale (A : OuterChartStage.{u} N Λ ℓ q B c) (i : A.P) : ℝ := outerChartScale A.S (A.j i)

/-- The disk of a chart. -/
@[expose] def disk (A : OuterChartStage.{u} N Λ ℓ q B c) (i : A.P) : Set (ℝ × ℝ) := A.S.disk (A.j i)

/-- The inward fields near `κ = 1` over the charts. -/
@[expose] noncomputable def entry (A : OuterChartStage.{u} N Λ ℓ q B c) : OuterChartEntry A.P :=
  (outerChartSeedEntry A.T A.mean A.rest).reindex A.j

theorem scale_mem (A : OuterChartStage.{u} N Λ ℓ q B c) (i : A.P) : 0 < A.scale i ∧ A.scale i ≤ 1 :=
  outerChartScale_mem A.S _

theorem isOpen_disk (A : OuterChartStage.{u} N Λ ℓ q B c) (i : A.P) : IsOpen (A.disk i) :=
  A.S.disk_open _

theorem entry_bounds (A : OuterChartStage.{u} N Λ ℓ q B c) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) :
    OuterChartEntryBounds N Λ A.scale (fun i ↦ A.lam (A.j i)) A.disk A.entry :=
  (A.link.entry_bounds hN hΛ).reindex A.j

/-- The data with the charts of scale at most `t`. -/
@[expose] def restrict (A : OuterChartStage.{u} N Λ ℓ q B c) (t : ℝ) : OuterChartStage.{u} N Λ ℓ q B c :=
  { A with
    P := {i // A.scale i ≤ t}
    j := fun i ↦ A.j i.1
    r := fun i ↦ A.r i.1
    one_le := fun i ↦ A.one_le i.1
    disk_eq := fun i ↦ A.disk_eq i.1
    flat := fun a ↦ (A.flat a).imp fun _ h i ↦ h i.1
    growth := fun a ↦ (A.growth a).imp fun _ h ↦ OuterChartJetBounded.reindex h Subtype.val }

/-- The bounds of the traces through order `n` and the lower bound of `Γ` hold on all charts. -/
structure Normal (A : OuterChartStage.{u} N Λ ℓ q B c) (n : ℕ) : Prop where
  outgoing : ∀ m ≤ n, ∀ i, ∀ p ∈ A.S.dom (A.j i), LayerMovingJetLE m p (A.T.outgoing (A.j i)) (B m)
  wave : ∀ m ≤ n, ∀ i, ∀ p ∈ A.S.dom (A.j i), LayerMovingJetLE m p (A.T.wave (A.j i)) (B m)
  value : ∀ m ≤ n, ∀ i, ∀ p ∈ A.S.dom (A.j i), LayerMovingJetLE m p (A.T.value (A.j i)) (B m)
  correction : ∀ m ≤ n, ∀ i, ∀ p ∈ A.S.dom (A.j i), LayerMovingJetLE m p (A.T.correction (A.j i)) (B m)
  gap : ∀ m ≤ n, ∀ i, ∀ p ∈ A.S.dom (A.j i), LayerMovingJetLE m p (A.T.gap (A.j i)) (B m)
  gap_ge : ∀ i, ∀ p ∈ A.S.dom (A.j i), c ≤ A.T.gap (A.j i) p
  rest : ∀ m ≤ n, ∀ i, ∀ z ∈ outerChartSlab (A.disk i), ∀ l ≤ m,
    ‖iteratedFDeriv ℝ l (A.rest (A.j i)) z‖ ≤ B m
  heat : ∀ m ≤ n, ∀ i, ∀ y ∈ A.disk i, ∀ l ≤ m, ‖iteratedFDeriv ℝ l (A.heat (A.j i)) y‖ ≤ B m

/-- For a sequence of data there are positive numbers `e n` such that the bounds through order `n` and the lower
bound of `Γ` hold on all charts of the member `n` with scale at most `e n`. -/
theorem exists_normal (A : ℕ → OuterChartStage.{u} N Λ ℓ q B c) :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ ∀ n, ((A n).restrict (e n)).Normal n := by
  obtain ⟨e₁, p₁, k₁⟩ := exists_outerChart_thresholds (Q := fun n m s ↦ ∀ k,
    outerChartScale (A n).S k ≤ s → ∀ p ∈ (A n).S.dom k,
      LayerMovingJetLE m p ((A n).T.outgoing k) (B m)) fun n m ↦
        ((A n).bounds.outgoing m).imp fun t ht ↦ ⟨ht.1, fun s hs k hk ↦ ht.2 k (hk.trans hs)⟩
  obtain ⟨e₂, p₂, k₂⟩ := exists_outerChart_thresholds (Q := fun n m s ↦ ∀ k,
    outerChartScale (A n).S k ≤ s → ∀ p ∈ (A n).S.dom k,
      LayerMovingJetLE m p ((A n).T.wave k) (B m)) fun n m ↦
        ((A n).bounds.wave m).imp fun t ht ↦ ⟨ht.1, fun s hs k hk ↦ ht.2 k (hk.trans hs)⟩
  obtain ⟨e₃, p₃, k₃⟩ := exists_outerChart_thresholds (Q := fun n m s ↦ ∀ k,
    outerChartScale (A n).S k ≤ s → ∀ p ∈ (A n).S.dom k,
      LayerMovingJetLE m p ((A n).T.value k) (B m)) fun n m ↦
        ((A n).bounds.value m).imp fun t ht ↦ ⟨ht.1, fun s hs k hk ↦ ht.2 k (hk.trans hs)⟩
  obtain ⟨e₄, p₄, k₄⟩ := exists_outerChart_thresholds (Q := fun n m s ↦ ∀ k,
    outerChartScale (A n).S k ≤ s → ∀ p ∈ (A n).S.dom k,
      LayerMovingJetLE m p ((A n).T.correction k) (B m)) fun n m ↦
        ((A n).bounds.correction m).imp fun t ht ↦ ⟨ht.1, fun s hs k hk ↦ ht.2 k (hk.trans hs)⟩
  obtain ⟨e₅, p₅, k₅⟩ := exists_outerChart_thresholds (Q := fun n m s ↦ ∀ k,
    outerChartScale (A n).S k ≤ s → ∀ p ∈ (A n).S.dom k,
      LayerMovingJetLE m p ((A n).T.gap k) (B m)) fun n m ↦
        ((A n).bounds.gap m).imp fun t ht ↦ ⟨ht.1, fun s hs k hk ↦ ht.2 k (hk.trans hs)⟩
  obtain ⟨e₆, p₆, k₆⟩ := exists_outerChart_thresholds (Q := fun n m s ↦ ∀ k,
    outerChartScale (A n).S k ≤ s → ∀ z ∈ outerChartSlab ((A n).S.disk k), ∀ l ≤ m,
      ‖iteratedFDeriv ℝ l ((A n).rest k) z‖ ≤ B m) fun n m ↦
        ((A n).bounds.rest m).imp fun t ht ↦ ⟨ht.1, fun s hs k hk ↦ ht.2 k (hk.trans hs)⟩
  obtain ⟨e₇, p₇, k₇⟩ := exists_outerChart_thresholds (Q := fun n m s ↦ ∀ k,
    outerChartScale (A n).S k ≤ s → ∀ z ∈ (A n).S.disk k, ∀ l ≤ m,
      ‖iteratedFDeriv ℝ l ((A n).heat k) z‖ ≤ B m) fun n m ↦
        ((A n).bounds.heat m).imp fun t ht ↦ ⟨ht.1, fun s hs k hk ↦ ht.2 k (hk.trans hs)⟩
  choose e₈ p₈ k₈ using fun n ↦ (A n).bounds.gap_ge
  let e : ℕ → ℝ := fun n ↦ min (min (min (e₁ n) (e₂ n)) (min (e₃ n) (e₄ n)))
    (min (min (e₅ n) (e₆ n)) (min (e₇ n) (e₈ n)))
  have q₁ (n) : e n ≤ e₁ n := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have q₂ (n) : e n ≤ e₂ n := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have q₃ (n) : e n ≤ e₃ n := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have q₄ (n) : e n ≤ e₄ n := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have q₅ (n) : e n ≤ e₅ n := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have q₆ (n) : e n ≤ e₆ n := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have q₇ (n) : e n ≤ e₇ n := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have q₈ (n) : e n ≤ e₈ n := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨e, fun n ↦ lt_min (lt_min (lt_min (p₁ n) (p₂ n)) (lt_min (p₃ n) (p₄ n)))
    (lt_min (lt_min (p₅ n) (p₆ n)) (lt_min (p₇ n) (p₈ n))), fun n ↦ ?_⟩
  exact
    { outgoing := fun m hm i ↦ k₁ n m hm _ (q₁ n) _ i.2
      wave := fun m hm i ↦ k₂ n m hm _ (q₂ n) _ i.2
      value := fun m hm i ↦ k₃ n m hm _ (q₃ n) _ i.2
      correction := fun m hm i ↦ k₄ n m hm _ (q₄ n) _ i.2
      gap := fun m hm i ↦ k₅ n m hm _ (q₅ n) _ i.2
      gap_ge := fun i ↦ k₈ n _ (i.2.trans (q₈ n))
      rest := fun m hm i ↦ k₆ n m hm _ (q₆ n) _ i.2
      heat := fun m hm i ↦ k₇ n m hm _ (q₇ n) _ i.2 }

section Family

variable {A : ℕ → OuterChartStage.{u} N Λ ℓ q B c}

/-- A sequence of families of the class of the slices, with the bounds `B` through order `n` for the member `n`,
is one family with bounded derivatives on the slices `|x| < 2`. -/
theorem window_bounded {F : ∀ n, (A n).K → Lift → ℝ} (hF : ∀ n, (A n).S.Good (F n))
    (hB : ∀ n, ∀ m ≤ n, ∀ i, ∀ p ∈ (A n).S.dom ((A n).j i),
      LayerMovingJetLE m p (F n ((A n).j i)) (B m)) (m : ℕ) :
    OuterChartJetBounded m (fun p : Σ n, (A n).P ↦ outerChartNear ((A p.1).disk p.2))
      (fun p ↦ outerChartNear ((A p.1).disk p.2))
        fun p x ↦ F p.1 ((A p.1).j p.2) (outerChartLiftPoint x) := by
  have h₂ : OuterChartJetBounded m (fun p : Σ n, (A n).P ↦ (A p.1).S.dom ((A p.1).j p.2))
      (fun p ↦ (A p.1).S.dom ((A p.1).j p.2)) fun p ↦ F p.1 ((A p.1).j p.2) := by
    refine OuterChartJetBounded.sigma (V := fun n i ↦ (A n).S.dom ((A n).j i))
      (K := fun n i ↦ (A n).S.dom ((A n).j i)) (g := fun n i ↦ F n ((A n).j i)) (fun n ↦ ?_)
        (C := B m) fun n hn i z hz l hl ↦ hB n m hn i z hz l hl
    obtain ⟨hr, C, hC, b, hb⟩ := (hF n).1 m
    refine ⟨fun i ↦ hr.smooth _, C * 5 ^ b, fun l hl i z hz ↦ (hb _ z hz l hl).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans
        ((A n).S.one_le_wt hz)) ?_ b) hC)⟩
    have h₃ : (A n).S.lo _ < z.1.1 := hz.1.1.1
    rw [(A n).T.lo_eq] at h₃
    unfold SeedTaperWindow.wt
    rw [(A n).T.hi_eq]
    linarith
  have ho (p : Σ n, (A n).P) := isOpen_outerChartNear ((A p.1).isOpen_disk p.2)
  have hm (p : Σ n, (A n).P) (x : OutgoingJetPoint) (hx : x ∈ outerChartNear ((A p.1).disk p.2)) :
      outerChartLiftMap x ∈ (A p.1).S.dom ((A p.1).j p.2) := by
    rw [outerChartLiftMap_apply]
    exact outerChartNear_mem_dom (A p.1).T hx
  refine (h₂.comp_slope (OuterChartJetSlope.linear (fun _ ↦ outerChartLiftMap) fun _ ↦ le_rfl)
    (fun p ↦ (A p.1).S.isOpen_dom _) (fun _ ↦ subset_rfl) ho (fun _ ↦ subset_rfl) hm hm).congr ho
      (fun _ ↦ subset_rfl) fun p x _ ↦ ?_
  dsimp only
  rw [outerChartLiftMap_apply]

/-- The values at `κ = 1` of a sequence of families as in `window_bounded`. -/
theorem slice_bounded {F : ∀ n, (A n).K → Lift → ℝ} (hF : ∀ n, (A n).S.Good (F n))
    (hB : ∀ n, ∀ m ≤ n, ∀ i, ∀ p ∈ (A n).S.dom ((A n).j i),
      LayerMovingJetLE m p (F n ((A n).j i)) (B m)) :
    OuterChartSlabBounded (fun p : Σ n, (A n).P ↦ (A p.1).disk p.2)
      fun p z ↦ F p.1 ((A p.1).j p.2) (outerChartLiftPoint ((0, z) : OutgoingJetPoint)) := fun m ↦ by
  have ho (p : Σ n, (A n).P) := isOpen_outerChartSlab ((A p.1).isOpen_disk p.2)
  exact (window_bounded hF hB m).comp_slope ((OuterChartJetSlope.const fun _ ↦ (0 : ℝ)).prodMk
    (OuterChartJetSlope.linear (fun _ ↦ ContinuousLinearMap.id ℝ InwardTraceParameters)
      fun _ ↦ le_rfl) ho fun _ ↦ subset_rfl) (fun p ↦ isOpen_outerChartNear ((A p.1).isOpen_disk p.2))
        (fun _ ↦ subset_rfl) ho (fun _ ↦ subset_rfl)
          (fun _ _ hz ↦ ⟨⟨by norm_num, by norm_num⟩, hz⟩) fun _ _ hz ↦ ⟨⟨by norm_num, by norm_num⟩, hz⟩

end Family

end OuterChartStage

end NLW
